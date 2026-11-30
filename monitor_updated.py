#!/usr/bin/env python3
"""
Мониторинг аренды кресел и коммерческих помещений в Гданьске под парикмахерскую.
Поддерживает кресло/место, помещения в ТЦ на любом этаже и отдельные помещения на parter.
Otodom, OLX, Trojmiasto, Gratka, Morizon, Adresowo, Nieruchomosci-online -> фильтр (цена/метраж) -> перевод и оценка через Gemini (запасной: Grok/xAI) -> Telegram.

Для каждого объявления считается полная стоимость аренды в месяц (netto+VAT, czynsz, медиа, залог),
отсекается явно неподходящее (склад, хала, кресло, офис...), определяются частник/агентство, район,
координаты, конкуренты рядом (OpenStreetMap), ссылка на карту. Под сообщением есть кнопки
⭐ интересно / 📞 позвонил / ❌ не подходит (нажатия учитываются при следующем запуске),
а при снижении цены на уже присланное объявление приходит отдельное уведомление.
Строка 'sale: <ссылка>' в urls.txt - выдача готового бизнеса на продажу.

Настройки берутся из файла settings.env рядом со скриптом или из переменных окружения:
  TELEGRAM_TOKEN, TELEGRAM_CHAT_ID  - обязательно
  GEMINI_API_KEY                    - основной ИИ для перевода и оценки
  XAI_API_KEY                       - запасной ИИ (Grok), если Gemini не отвечает
  (без обоих ключей объявления приходят на польском)
  MAX_PRICE (4000) - лимит ПОЛНОЙ суммы в месяц, MIN_AREA (15), MAX_SEND_PER_RUN (15), GEMINI_MODEL
  MIN_FIT (3) - не присылать объявления с оценкой ниже; PHOTO_DIST (8) - порог схожести фото (0-64, меньше = строже)
  CITY (Gdańsk), DISTRICTS (список районов через запятую; пусто = любые),
  OSM_COMPETITORS (1), COMP_RADIUS (300), STALE_DAYS (30), RECHECK_PER_RUN (5)
"""
import hashlib
import html
import io
import json
import os
import random
import re
import socket
import sys
import difflib
import time
import unicodedata
from datetime import date, timedelta
from pathlib import Path
from urllib.parse import urljoin, urlparse

import requests
from bs4 import BeautifulSoup

try:  # имитирует TLS-отпечаток Chrome: нужно против 403 на OLX
    from curl_cffi import requests as cffi_requests
except ImportError:  # работает и без него, но OLX скорее всего заблокирует
    cffi_requests = None

try:  # нужен для сравнения объявлений по фото
    from PIL import Image
except ImportError:
    Image = None

BASE = Path(__file__).parent


def load_env():
    """Минимальный загрузчик settings.env (KEY=VALUE), чтобы не хранить ключи в командах."""
    f = BASE / "settings.env"
    if not f.exists():
        return
    for line in f.read_text("utf-8-sig").splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


load_env()

MAX_PRICE = float(os.getenv("MAX_PRICE", 4500))
CHAIR_MAX_PRICE = float(os.getenv("CHAIR_MAX_PRICE", 0))
POP_RADIUS = int(os.getenv("POP_RADIUS", 500))
MIN_AREA = float(os.getenv("MIN_AREA", 15))
MAX_SEND = int(os.getenv("MAX_SEND_PER_RUN", 30))
MODEL = os.getenv("GEMINI_MODEL", "").strip()  # пусто = подобрать автоматически
TG_TOKEN = os.getenv("TELEGRAM_TOKEN", "")
TG_CHAT = os.getenv("TELEGRAM_CHAT_ID", "")
TG_CHATS = [c.strip() for c in TG_CHAT.split(",") if c.strip()]
GEMINI_KEY = os.getenv("GEMINI_API_KEY", "")
XAI_KEY = os.getenv("XAI_API_KEY", "")
XAI_MODEL = os.getenv("XAI_MODEL", "").strip()  # пусто = подобрать автоматически
FLOOR_UNKNOWN = os.getenv("FLOOR_UNKNOWN", "send")  # этаж не указан: send = слать с пометкой, skip = пропускать
SEND_RAW = os.getenv("SEND_WITHOUT_TRANSLATION", "0") == "1"  # слать польский оригинал, если ИИ недоступен
STALE_DAYS = int(os.getenv("STALE_DAYS", 30))  # сколько дней объявление висит, чтобы пометить "можно торговаться"
RECHECK_PER_RUN = int(os.getenv("RECHECK_PER_RUN", 15))  # сколько старых объявлений перепроверять за запуск
MIN_FIT = int(os.getenv("MIN_FIT", 1))  # объявления с итоговой оценкой ниже не присылаются
PHOTO_DIST = int(os.getenv("PHOTO_DIST", 8))  # макс. различие хэшей фото (из 64 бит), чтобы считать фото одним и тем же
FIT_ICON = {5: "🟢", 4: "🟢", 3: "🟡", 2: "🟠", 1: "🔴"}  # значок оценки в начале сообщения

RUN_BUDGET = int(os.getenv("RUN_BUDGET_MIN", 20)) * 60  # не начинать новые объявления позже этого (сек.)
RUN_START = time.time()
STATE_FILE = BASE / "seen.json"
URLS_FILE = BASE / "urls_updated.txt"

S = requests.Session()
S.headers.update({
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                  "(KHTML, like Gecko) Chrome/124.0 Safari/537.36",
    "Accept-Language": "pl-PL,pl;q=0.9,en;q=0.5",
})


# ---------- утилиты ----------

def log(*a):
    msg = " ".join(str(x) for x in a)
    for secret in (TG_TOKEN, GEMINI_KEY, XAI_KEY):
        if secret:
            msg = msg.replace(secret, "***")
    line = f"[{time.strftime('%Y-%m-%d %H:%M:%S')}] {msg}"
    try:
        log_file = BASE / "monitor.log"
        if log_file.exists() and log_file.stat().st_size > 2_000_000:
            log_file.replace(BASE / "monitor.log.1")
        with log_file.open("a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass
    print(line, file=sys.stderr, flush=True)


def wait_for_network(timeout=240):
    """После включения/пробуждения ПК сеть поднимается не сразу: ждём DNS, а не гоняем запросы вхолостую."""
    end = time.time() + timeout
    while True:
        try:
            socket.getaddrinfo("api.telegram.org", 443)
            return True
        except OSError:
            if time.time() > end:
                return False
            time.sleep(10)


def get(url, tries=2):
    for i in range(tries):
        try:
            time.sleep(random.uniform(1.0, 2.5))
            if cffi_requests is not None:
                r = cffi_requests.get(
                    url, impersonate="chrome", timeout=25,
                    headers={"Accept-Language": "pl-PL,pl;q=0.9,en;q=0.5"},
                )
            else:
                r = S.get(url, timeout=25)
            if r.status_code == 200:
                return r.text
            log(f"HTTP {r.status_code} for {url[:100]}")
        except Exception as e:  # noqa: BLE001
            log(f"request error {e} for {url[:100]}")
        time.sleep(3 * (i + 1))
    return None


def to_num(s):
    """'3 500,50 zł' -> 3500.5 ; None если чисел нет."""
    if s is None:
        return None
    if isinstance(s, (int, float)):
        return float(s)
    m = re.search(r"\d[\d\s\u00a0]*(?:[.,]\d+)?", str(s))
    if not m:
        return None
    t = m.group(0).replace("\u00a0", "").replace(" ", "").replace(",", ".")
    try:
        return float(t)
    except ValueError:
        return None


AREA_RE = re.compile(r"(\d{1,4}(?:[.,]\d{1,2})?)\s?(?:m2|m²|m\s?kw|mkw)", re.I)


def find_area(text):
    m = AREA_RE.search(text or "")
    return to_num(m.group(1)) if m else None


BAD_IMG_RE = re.compile(r"placeholder|no[_-]?(?:photo|thumbnail|image)", re.I)


def clean_img(url, base=None):
    """Ссылка на картинку -> абсолютный http(s) URL. Заглушки, svg, data: и пустые хосты -> None
    (Telegram sendPhoto на такие отвечает 'URL host is empty' / 'wrong file type')."""
    if not url:
        return None
    parts = str(url).strip().split()
    if not parts or parts[0].startswith("data:"):
        return None
    url = urljoin(base, parts[0]) if base else parts[0]
    if url.startswith("//"):
        url = "https:" + url
    pu = urlparse(url)
    if pu.scheme not in ("http", "https") or not pu.netloc:
        return None
    if pu.path.lower().endswith(".svg") or BAD_IMG_RE.search(pu.path):
        return None
    return url


def card_img(el, base):
    """Первая нормальная картинка в карточке выдачи (src, data-src, srcset)."""
    for img in el.find_all("img"):
        for attr in ("src", "data-src", "data-lazy-src", "srcset", "data-srcset"):
            u = clean_img(img.get(attr), base)
            if u:
                return u
    return None


def load_state():
    st = {}
    if STATE_FILE.exists():
        try:
            st = json.loads(STATE_FILE.read_text("utf-8"))
        except json.JSONDecodeError:
            st = {}
    st.setdefault("seen", {})      # id объявления -> дата
    st.setdefault("warned", {})    # ссылка -> дата предупреждения о пустой выдаче
    st.setdefault("sent", [])      # отправленные объявления (для поиска дублей)
    st.setdefault("tracked", {})   # отправленные: цена, статус кнопок, ключ для callback
    st.setdefault("over", {})      # отсеянные по цене: id -> цена (если подешевеют, смотрим заново)
    st.setdefault("models", {"good": None, "bad": {}})  # рабочая и сбойные модели Gemini
    return st


def save_state(st):
    STATE_FILE.write_text(json.dumps(st, ensure_ascii=False, indent=1), "utf-8")


# ---------- даты и этаж ----------

MONTHS = {"stycznia": 1, "lutego": 2, "marca": 3, "kwietnia": 4, "maja": 5, "czerwca": 6,
          "lipca": 7, "sierpnia": 8, "wrzesnia": 9, "pazdziernika": 10, "listopada": 11,
          "grudnia": 12}


def norm(t):
    t = (t or "").lower().replace("ł", "l")
    t = unicodedata.normalize("NFKD", t)
    t = "".join(c for c in t if not unicodedata.combining(c))
    return re.sub(r"\s+", " ", re.sub(r"[^a-z0-9 ]", " ", t)).strip()


def parse_date(text):
    """Дата из ISO-строки или польского текста ('dzisiaj', 'wczoraj', '10 listopada 2026')."""
    if not text:
        return None
    t = str(text).lower()
    today = date.today()
    if "dzisiaj" in t or "dziś" in t or "dzis" in t:
        return today
    if "wczoraj" in t:
        return today - timedelta(days=1)
    m = re.search(r"(\d{4})-(\d{2})-(\d{2})", t)
    if m:
        try:
            return date(int(m.group(1)), int(m.group(2)), int(m.group(3)))
        except ValueError:
            return None
    m = re.search(r"(?<!\d)(\d{1,2})\.(\d{1,2})\.(\d{4})(?!\d)", t)  # 10.11.2026
    if m:
        try:
            return date(int(m.group(3)), int(m.group(2)), int(m.group(1)))
        except ValueError:
            return None
    m = re.search(r"(\d{1,2})\s+([a-ząćęłńóśźż]+)(?:\s+(\d{4}))?", t)
    if m:
        month = MONTHS.get(norm(m.group(2)))
        if month:
            year = int(m.group(3)) if m.group(3) else today.year
            try:
                d = date(year, month, int(m.group(1)))
            except ValueError:
                return None
            if not m.group(3) and d > today:
                d = date(year - 1, month, d.day)
            return d
    return None


def fmt_date(d):
    if d is None:
        return "дата не указана"
    days = (date.today() - d).days
    rel = "сегодня" if days == 0 else "вчера" if days == 1 else f"{days} дн. назад" if days > 1 else ""
    return f"{d:%d.%m.%Y}" + (f" ({rel})" if rel else "")


def floor_kind(label):
    """'ground' - первый этаж (parter), 'other' - любой другой, None - неизвестно."""
    t = str(label or "").strip().lower()
    if not t:
        return None
    if re.search(r"parter|ground|^0$|floor_0", t):
        return "ground"
    if re.search(r"suteren|piwnic|cellar|basement|poddasz|garret|attic|pi[eę]tr|floor_?\d|first|second|"
                 r"third|fourth|fifth|sixth|seventh|eighth|ninth|tenth|above|higher|^-?\d+$", t):
        return "other"
    return None


def finalize_floor(l):
    """Определяет l['floor_kind'] по явному полю, а если его нет - по слову 'parter' в тексте."""
    kind = floor_kind(l.get("floor"))
    if kind is None:
        blob = norm(l.get("title", "") + " " + l.get("text", "")[:1500])
        if re.search(r"\bparter", blob) and not re.search(r"\b(i|ii|iii|iv|\d)\s*pietr", blob):
            kind = "ground"
            l["floor"] = l.get("floor") or "parter (по тексту)"
    l["floor_kind"] = kind
    return kind


def walk_find(obj, keys):
    """Первое значение ключа из keys (в любом регистре) во вложенном JSON."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k.lower() in keys and v not in (None, "", [], {}):
                return v
        for v in obj.values():
            r = walk_find(v, keys)
            if r is not None:
                return r
    elif isinstance(obj, list):
        for v in obj:
            r = walk_find(v, keys)
            if r is not None:
                return r
    return None


# ---------- парсеры выдачи ----------

def flat_label(v):
    if isinstance(v, (list, tuple)):
        return ", ".join(str(x) for x in v if x not in (None, ""))
    if isinstance(v, dict):
        return ""
    return str(v) if v not in (None, "") else ""


def parse_otodom(page, base):
    soup = BeautifulSoup(page, "html.parser")
    tag = soup.find("script", id="__NEXT_DATA__")
    if not tag or not tag.string:
        return []
    try:
        data = json.loads(tag.string)
    except json.JSONDecodeError:
        return []
    found = []

    def walk(o):
        if isinstance(o, dict):
            if "slug" in o and "title" in o and ("areaInSquareMeters" in o or "totalPrice" in o):
                found.append(o)
                return
            for v in o.values():
                walk(v)
        elif isinstance(o, list):
            for v in o:
                walk(v)

    walk(data)
    out, seen_ids = [], set()
    for o in found:
        oid = str(o.get("id") or o["slug"])
        if oid in seen_ids:
            continue
        seen_ids.add(oid)
        price = o.get("totalPrice") or o.get("rentPrice") or {}
        price = price.get("value") if isinstance(price, dict) else price
        img = None
        imgs = o.get("images") or []
        if imgs and isinstance(imgs[0], dict):
            img = clean_img(imgs[0].get("large") or imgs[0].get("medium") or imgs[0].get("small"), base)
        loc = otodom_list_location(o)
        out.append({
            "id": f"otodom:{oid}",
            "source": "Otodom",
            "url": urljoin("https://www.otodom.pl/pl/oferta/", o["slug"]),
            "title": o.get("title") or "",
            "price": to_num(price),
            "area": to_num(o.get("areaInSquareMeters")),
            "location": str(loc),
            "image": img,
            "owner": owner_from_flag(o.get("isPrivateOwner")),
            "floor": flat_label(o.get("floorNumber") or o.get("floor")),
            "posted": parse_date(str(o.get("dateCreatedFirst") or o.get("dateCreated")
                                     or o.get("createdAt") or "")),
        })
    return out


def parse_olx(page, base):
    soup = BeautifulSoup(page, "html.parser")
    out = []
    for card in soup.select('div[data-cy="l-card"]'):
        a = card.find("a", href=True)
        if not a:
            continue
        url = urljoin(base, a["href"]).split("#")[0]
        title_el = card.find(["h4", "h6"])
        price_el = card.select_one('[data-testid="ad-price"]')
        loc_el = card.select_one('[data-testid="location-date"]')
        text = card.get_text(" ", strip=True)
        loc_text = loc_el.get_text(" ", strip=True) if loc_el else ""
        out.append({
            "id": f"olx:{url}",
            "source": "OLX",
            "url": url,
            "title": title_el.get_text(" ", strip=True) if title_el else text[:80],
            "price": to_num(price_el.get_text(" ", strip=True)) if price_el else None,
            "area": find_area(text),
            "location": loc_text.split(" - ")[0].strip(),
            "image": card_img(card, base),
            "floor": "",
            "posted": parse_date(loc_text),
            "date_label": "Обновлено" if "odświeżono" in loc_text.lower() else "Размещено",
        })
    return out


AREA_M2_RE = re.compile(r"(\d{1,5}(?:[.,]\d{1,2})?)\s*m\s?(?:2|²)(?!\d)", re.I)
FLOOR_WORD_RE = re.compile(r"\b(?:parter|suterena|piwnica|poddasze|pi[eę]tro)", re.I)


def pick_area(texts):
    for t in texts:
        m = AREA_M2_RE.search(t)
        if m:
            return to_num(m.group(1))
    return None


def pick_floor(texts):
    for t in texts:
        if len(t) <= 25 and FLOOR_WORD_RE.search(t):
            return t
    return ""


def sel_text(el, css):
    x = el.select_one(css)
    return re.sub(r"\s+", " ", x.get_text(" ", strip=True)) if x else ""


def parse_trojmiasto(page, base):
    soup = BeautifulSoup(page, "html.parser")
    out = []
    for c in soup.select("article.list__item[data-id]"):
        a = c.select_one("a.list__item__content__title__name") or c.select_one("a[href]")
        if not a or not a.get("href"):
            continue
        url = urljoin(base, a["href"]).split("#")[0]
        icons = [re.sub(r"\s+", " ", e.get_text(" ", strip=True))
                 for e in c.select(".list__item__details__icons__element")]
        foot = sel_text(c, ".listItemFooter__date")
        d = re.search(r"(Dodano|Zaktualizowano)\s*:?\s*(\d{1,2}\.\d{1,2}\.\d{4})\s*(.*)$", foot)
        item = {
            "id": f"trojmiasto:{c['data-id']}",
            "source": "Trojmiasto",
            "url": url,
            "title": a.get("title") or a.get_text(" ", strip=True),
            "price": to_num(sel_text(c, ".list__item__price__value") or sel_text(c, ".list__item__picture__price__currency")),
            "area": pick_area(icons),
            "location": sel_text(c, ".list__item__content__subtitle"),
            "image": card_img(c, base),
            "floor": pick_floor(icons),
            "posted": parse_date(d.group(2)) if d else None,
            "date_label": "Обновлено" if d and d.group(1) == "Zaktualizowano" else "Размещено",
        }
        if d and d.group(3).strip():  # после даты в подвале стоит название агентства/компании
            item["owner"], item["owner_name"] = "agency", d.group(3).strip()
        out.append(item)
    return out


def parse_gratka_morizon(page, base, source):
    """Gratka и Morizon - один движок и одна вёрстка карточек (a.property-card)."""
    soup = BeautifulSoup(page, "html.parser")
    out = []
    for c in soup.select("a.property-card[href]"):
        url = urljoin(base, c["href"]).split("#")[0].split("?")[0]
        m = re.search(r"/ob/(\d+)", url) or re.search(r"mzn(\d+)", url)
        info = [e.get_text(" ", strip=True) for e in c.select(".offer-info__item")]
        out.append({
            "id": f"{source.lower()}:{m.group(1) if m else urlparse(url).path}",
            "source": source,
            "url": url,
            "title": sel_text(c, ".property-card__title"),
            "price": to_num(sel_text(c, ".property-card__price--main")),
            "area": pick_area(info) or find_area(" ".join(info)),
            "location": sel_text(c, ".property-card__location"),
            "image": card_img(c, base),
            "floor": pick_floor(info),
            "posted": None,
        })
    return out


def parse_adresowo(page, base):
    """Выдача Adresowo - по всему Поморью (Гдыня, Слупск...), оставляем только свой город."""
    soup = BeautifulSoup(page, "html.parser")
    out, seen = [], set()
    for a in soup.select('a[data-track="offer-link"][href]'):
        url = urljoin(base, a["href"]).split("#")[0].split("?")[0]
        if url in seen:
            continue
        seen.add(url)
        root = a  # корень карточки: самый большой предок, где ещё одно объявление
        while root.parent is not None and len(root.parent.select('a[data-track="offer-link"]')) <= 1:
            root = root.parent
        names = [x.get_text(" ", strip=True) for x in a.select("span.line-clamp-1")]
        if len(names) < 2:
            names = [x.get_text(" ", strip=True) for x in a.find_all("span") if not x.find("span")]
            names = [x for x in names if x][:2]
        place = names[0] if names else ""
        street = names[1] if len(names) > 1 else ""
        pn = norm(place)
        if not (pn == CITY_N or pn.startswith(CITY_N + " ")):
            continue
        price = area = None
        for p in root.find_all("p"):
            t = p.get_text(" ", strip=True).replace("\xa0", " ")
            if price is None and re.fullmatch(r"[\d ]+\s*zł", t):
                price = to_num(t)
            elif area is None and re.fullmatch(r"[\d.,]+\s*m²", t):
                area = to_num(t)
        atxt = norm(a.get_text(" ", strip=True))
        item = {
            "id": f"adresowo:{urlparse(url).path}",
            "source": "Adresowo",
            "url": url,
            "title": "Lokal do wynajęcia, " + ", ".join(x for x in (place, street) if x),
            "price": price,
            "area": area,
            "location": ", ".join(x for x in (place, street) if x),
            "image": card_img(root, base),
            "floor": "",
            "posted": None,
        }
        if "bez posrednikow" in atxt:
            item["owner"] = "private"
        elif "przez agenta" in atxt:
            item["owner"] = "agency"
        out.append(item)
    return out


def parse_nieruchomosci_online(page, base):
    soup = BeautifulSoup(page, "html.parser")
    out = []
    for t in soup.select("div.tile[data-id]"):
        a = t.select_one("h2.name a[href]")
        if not a:
            continue
        url = urljoin(base, a["href"]).split("#")[0].split("?")[0]
        spans = [x.get_text(" ", strip=True).replace("\xa0", " ") for x in t.select("p.primary-display span")]
        area = pick_area([x for x in spans if "m²" in x and "zł" not in x] or [])
        if area is None:
            area = to_num(next((x for x in spans if "m²" in x and "zł" not in x), None))
        per_m2 = next((to_num(x) for x in spans if "zł/m" in x), None)
        total = next((to_num(x) for x in spans if "zł" in x and "zł/m" not in x), None)
        if total is None and per_m2 is not None and area is not None:
            total = round(per_m2 * area)  # полной суммы нет - считаем по цене за м²
        prov = re.sub(r"\s+,", ",", sel_text(t, "p.province"))
        out.append({
            "id": f"nieruchomosci-online:{re.sub(r'^a', '', t['data-id'])}",
            "source": "Nieruchomosci-online",
            "url": url,
            "title": a.get_text(" ", strip=True),
            "price": total,
            "area": area,
            "location": prov.rstrip(","),
            "image": card_img(t, base),
            "floor": "",
            "posted": None,
        })
    return out


def parse_listing_page(url, page):
    host = urlparse(url).netloc.lower()
    if "otodom.pl" in url:
        return parse_otodom(page, url)
    if "olx.pl" in url:
        return parse_olx(page, url)
    if host.endswith("trojmiasto.pl"):
        return parse_trojmiasto(page, url)
    if host.endswith("gratka.pl"):
        return parse_gratka_morizon(page, url, "Gratka")
    if host.endswith("morizon.pl"):
        return parse_gratka_morizon(page, url, "Morizon")
    if host.endswith("adresowo.pl"):
        return parse_adresowo(page, url)
    if host.endswith("nieruchomosci-online.pl"):
        return parse_nieruchomosci_online(page, url)
    log(f"Нет парсера для {url} - пропускаю")
    return []


# ---------- детали объявления ----------

def clean_html(s):
    if not s:
        return ""
    t = BeautifulSoup(str(s).replace("<br", " <br"), "html.parser").get_text(" ", strip=True)
    return re.sub(r"\s+", " ", t)


def nm(v):
    if isinstance(v, dict):
        return str(v.get("name") or v.get("value") or v.get("label") or "").strip()
    return str(v or "").strip()


def money_val(x):
    return to_num(x.get("value") if isinstance(x, dict) else x)


def owner_from_flag(is_private):
    if is_private is None:
        return None
    return "private" if is_private else "agency"


def otodom_list_location(o):
    """Локация из карточки выдачи Otodom (может быть пустой - тогда её дозаполнит страница объявления)."""
    loc = o.get("locationLabel")
    if isinstance(loc, dict):
        loc = loc.get("value") or loc.get("label") or ""
    if loc:
        return str(loc)
    l2 = o.get("location")
    if isinstance(l2, dict):
        addr = l2.get("address") or {}
        parts = [nm(addr.get(k)) for k in ("street", "district", "subdistrict", "city")]
        return ", ".join(p for p in parts if p)
    return ""


STREET_RE = re.compile(
    r"\b(?:ul\.|ulicy|ulica|al\.|aleja|alei)\s+"
    r"([A-ZĄĆĘŁŃÓŚŹŻ][\w'’.-]*(?:\s+(?:[A-ZĄĆĘŁŃÓŚŹŻ][\w'’.-]*|de|im\.|św\.)){0,3})"
    r"(?:\s+(\d+[a-zA-Z]?))?")


def guess_street(text):
    m = STREET_RE.search(text or "")
    if not m:
        return None
    return (m.group(1) + (" " + m.group(2) if m.group(2) else "")).strip()


def fill_otodom(l, data):
    """Берёт из __NEXT_DATA__ страницы объявления Otodom: координаты, район, улицу, тип продавца,
    залог/чиншу, даты, описание."""
    pp = (data.get("props") or {}).get("pageProps") or {}
    ad = pp.get("ad") or {}
    if not ad:  # структура изменилась: хотя бы этаж и дата общим поиском
        if not l.get("floor"):
            l["floor"] = flat_label(walk_find(data, {"floor_no", "floornumber", "floor"}))
        if not l.get("posted"):
            l["posted"] = parse_date(str(walk_find(
                data, {"datecreatedfirst", "createdat", "datecreated"}) or ""))
        return
    loc = ad.get("location") or {}
    co = loc.get("coordinates") or {}
    if co.get("latitude") is not None and co.get("longitude") is not None:
        l["lat"], l["lon"], l["approx"] = float(co["latitude"]), float(co["longitude"]), False
    lv = {x.get("locationLevel"): x.get("name")
          for x in (loc.get("reverseGeocoding") or {}).get("locations") or []}
    l["city"] = lv.get("city_or_village") or l.get("city")
    l["district"] = lv.get("district") or lv.get("residential") or lv.get("subdistrict")
    st = (loc.get("address") or {}).get("street")
    street = " ".join(x for x in (nm(st.get("name")), nm(st.get("number"))) if x) \
        if isinstance(st, dict) else nm(st)
    l["street"] = street or None
    label = ", ".join(x for x in (street, l.get("district"), l.get("city")) if x)
    if label:
        l["location"] = label

    adv = str(ad.get("advertiserType") or "").lower()
    at = str(ad.get("advertType") or "").upper()
    ow = ad.get("owner") or {}
    ot = str(ow.get("type") or "").lower()
    if at == "PRIVATE" or adv == "private" or ot == "private":
        l["owner"] = "private"
    elif at in ("AGENCY", "DEVELOPER") or adv == "business" or ot in ("agency", "developer"):
        l["owner"] = "agency"
        l["owner_name"] = nm(ow.get("name")) or nm((ad.get("agency") or {}).get("name"))

    target = ad.get("target") or {}
    if not l.get("floor"):
        l["floor"] = flat_label(target.get("Floor_no")) or flat_label(
            walk_find(ad, {"floor_no", "floornumber", "floor"}))
    if l.get("area") is None:
        l["area"] = to_num(target.get("Area"))
    facts = []
    for key, label in (("Use_types", "Назначение (Otodom)"), ("Extras_types", "Допы"),
                       ("Security_types", "Охрана")):
        v = flat_label(target.get(key))
        if v:
            facts.append(f"{label}: {v}")
    l["facts"] = facts

    up = (pp.get("unifiedAd") or {}).get("price") or {}
    fees = {"admin": money_val(up.get("totalMaintenanceFee")), "deposit": money_val(up.get("deposit"))}
    l["fees"] = {k: v for k, v in fees.items() if v}
    rp = (up.get("rentalPrice") or {}).get("value") if isinstance(up.get("rentalPrice"), dict) else None
    l["detail_price"] = to_num(rp if rp is not None else target.get("Price"))

    l["created"] = parse_date(str(ad.get("createdAt") or ""))
    if not l.get("posted"):
        l["posted"] = parse_date(str(ad.get("pushedUpAt") or ad.get("modifiedAt")
                                     or ad.get("createdAt") or ""))
    if not l.get("title"):
        l["title"] = ad.get("title") or ""
    if str(ad.get("status") or "active").lower() != "active":
        l["inactive"] = True
    l["desc"] = clean_html(ad.get("description"))


def olx_state(soup):
    """window.__PRERENDERED_STATE__ на странице объявления OLX -> dict."""
    for sc in soup.find_all("script"):
        t = sc.string or ""
        i = t.find("__PRERENDERED_STATE__")
        if i < 0:
            continue
        j = t.find('"', i)
        if j < 0:
            continue
        try:
            raw, _ = json.JSONDecoder().raw_decode(t[j:])
            return json.loads(raw)
        except (json.JSONDecodeError, TypeError):
            return None
    return None


def fill_olx(l, state):
    ad = (state.get("ad") or {}).get("ad") or {}
    if not ad:
        return
    m = ad.get("map") or {}
    if m.get("lat") is not None and m.get("lon") is not None:
        l["lat"], l["lon"] = float(m["lat"]), float(m["lon"])
        l["approx"] = not m.get("show_detailed")  # OLX часто даёт лишь круг по району
    loc = ad.get("location") or {}
    l["city"] = loc.get("cityName") or l.get("city")
    l["district"] = loc.get("districtName") or None
    if not l.get("location"):
        l["location"] = ", ".join(x for x in (l["city"], l["district"]) if x)
    user = ad.get("user") or {}
    if ad.get("isBusiness") or user.get("company_name") or user.get("b2c_business_page"):
        l["owner"] = "agency"
        l["owner_name"] = user.get("company_name") or ""
    else:
        l["owner"] = "private"
    facts = []
    for p in ad.get("params") or []:
        key, val = p.get("key"), p.get("value")
        if key == "floor" and not l.get("floor"):
            l["floor"] = flat_label(p.get("normalizedValue") or val)
        elif key == "m" and l.get("area") is None:
            l["area"] = to_num(p.get("normalizedValue") or val)
        elif key == "price":
            continue
        if p.get("name") and val:
            facts.append(f"{p['name']}: {flat_label(val)}")
    l["facts"] = facts
    pr = ((ad.get("price") or {}).get("regularPrice") or {}).get("value")
    l["detail_price"] = to_num(pr)
    l["created"] = parse_date(str(ad.get("createdTime") or ""))
    refreshed = parse_date(str(ad.get("lastRefreshTime") or ""))
    if refreshed and not l.get("posted"):
        l["posted"] = refreshed
    if ad.get("isActive") is False or str(ad.get("status") or "active").lower() not in ("active",):
        l["inactive"] = True
    if not l.get("title"):
        l["title"] = ad.get("title") or ""
    l["desc"] = clean_html(ad.get("description"))


def enrich(l):
    page = get(l["url"])
    l["text"] = ""
    if not page:
        return l
    l["fetched"] = True
    soup = BeautifulSoup(page, "html.parser")
    og_img = soup.find("meta", property="og:image")
    if og_img and not l.get("image"):
        l["image"] = clean_img(og_img.get("content"), l["url"])

    nd = soup.find("script", id="__NEXT_DATA__")
    if nd and nd.string:  # Otodom
        try:
            fill_otodom(l, json.loads(nd.string))
        except (json.JSONDecodeError, TypeError, AttributeError, ValueError) as e:
            log(f"Otodom: не разобрал данные объявления: {e}")
    else:  # OLX
        try:
            state = olx_state(soup)
            if state:
                fill_olx(l, state)
        except (TypeError, AttributeError, ValueError) as e:
            log(f"OLX: не разобрал данные объявления: {e}")
    posted_el = soup.select_one('[data-cy="ad-posted-at"]')
    if posted_el and not l.get("posted"):
        txt = posted_el.get_text(" ", strip=True)
        l["posted"] = parse_date(txt)
        l["date_label"] = "Обновлено" if "odświeżono" in txt.lower() else "Размещено"

    for t in soup(["script", "style", "noscript", "svg", "header", "footer", "nav"]):
        t.decompose()
    page_text = re.sub(r"\s+", " ", soup.get_text(" ", strip=True))
    text = l.get("desc") or page_text
    l["text"] = text[:3500]
    if l.get("area") is None:
        l["area"] = find_area(l["title"]) or find_area(text) or find_area(page_text)
    if not l.get("floor"):  # параметр вида "Poziom: Parter" / "Piętro: 2"
        m = re.search(r"(?:Poziom|Piętro)\s*:?\s*(wysoki parter|parter|suterena|poddasze|-?\d+)",
                      page_text, re.I)
        if m:
            l["floor"] = m.group(1)
    if not l.get("street"):
        l["street"] = guess_street(l["title"] + ". " + (l.get("desc") or page_text[:1500]))
    return l


# ---------- отбор: цена, метраж, этаж, город/район, стоп-слова ----------

DISTRICTS = [norm(x) for x in os.getenv("DISTRICTS", "").split(",") if x.strip()]
CITY_N = norm(os.getenv("CITY", "Gdańsk"))

# (шаблон по нормализованному заголовку, причина). Жёстко режем только по заголовку,
# в описании эти слова встречаются и у подходящих помещений (например, "magazyn" как подсобка).
TITLE_REJECT = [
    (r"\bmagazyn", "склад"),
    (r"\bhal[aeiy]\b|\bhala\b", "хала"),
    (r"\bklub", "клуб"),
    (r"\bsal[aeiy]\s+(?:weseln|bankiet|na impre|impre|event|taneczn)", "зал для мероприятий"),
    (r"coworking|co working", "коворкинг"),
]
# Кабинеты и офисы не отбрасываем автоматически: дешёвый вариант может подойти
# после адаптации или согласования назначения. ИИ должен отметить ограничения.
TITLE_REJECT_UNLESS = []


def title_reject_reason(title):
    t = norm(title)
    for rx, why in TITLE_REJECT:
        if re.search(rx, t):
            return why
    for rx, unless, why in TITLE_REJECT_UNLESS:
        if re.search(rx, t) and not re.search(unless, t):
            return why
    return None


SIGNALS = [
    ("витрина", r"witryn|wystaw|przeszklon|front szklan"),
    ("вход с улицы", r"wejsci\w*\s(?:\w+\s){0,4}(?:z|od)\s(?:strony\s)?(?:ulic|chodnik)|"
                     r"(?:z|od)\sulicy|bezposrednio z ulicy"),
    ("отдельный вход", r"osobne wejscie|oddzielne wejscie|wlasne wejscie|niezalezne wejscie|samodzielne wejscie"),
    ("вода/канализация", r"\bwod[aey]\b|wodociag|kanalizac|zlew|umywalk"),
    ("салон/beauty упомянуты", r"po salonie|salon\w* (?:fryzjersk|kosmetyczn|urody|beauty)|fryzjer|barber|"
                               r"beauty|kosmetyczn|studio urody"),
    ("WC", r"\bwc\b|toalet|lazienk"),
]


def signals(l):
    blob = norm(l.get("title", "") + " " + l.get("text", ""))
    return [lab for lab, rx in SIGNALS if re.search(rx, blob)]


def district_ok(l):
    """True/False, если район известен; None, если определить нельзя."""
    if not DISTRICTS:
        return True
    d = norm(l.get("district"))
    if d:
        return any(x in d or d in x for x in DISTRICTS)
    blob = norm(l.get("location", "") + " " + l.get("title", "") + " " + l.get("text", "")[:400])
    return True if any(x in blob for x in DISTRICTS) else None


def city_in(text):
    """CITY есть в тексте как слово: 'Gdańsk Wrzeszcz' - да, 'Pruszcz Gdański' - нет."""
    return re.search(rf"(?<![a-z]){re.escape(CITY_N)}(?!i(?![a-z]))", norm(text)) is not None


CHAIR_RE = re.compile(
    r"(?:fotel\s+fryzjersk|stanowisk(?:o|a)?\s+fryzjersk|"
    r"miejsce\s+(?:dla|do)\s+fryzjer|wynajem\s+(?:fotela|stanowiska|miejsca))", re.I)
CHAIR_RENT_RE = re.compile(r"wynajm|wynajem|do\s+wynaj[eę]cia|odst[aę]pni|najem", re.I)
MALL_RE = re.compile(
    r"galeri\w*|centrum\s+handlow\w*|\bch\s+[a-z0-9]|retail\s+park|"
    r"shopping\s+(?:centre|center|mall)|\bmall\b|park\s+handlow\w*", re.I)


def classify_offer(l):
    blob = " ".join(str(l.get(k) or "") for k in ("title", "text", "location"))
    normalized = norm(blob)
    if CHAIR_RE.search(normalized) and CHAIR_RENT_RE.search(normalized):
        return "chair"
    if MALL_RE.search(blob):
        return "mall"
    return "street"


def passes(l, strict=False):
    """Фильтр: аренда кресла; помещение в ТЦ; отдельное помещение на parter."""
    sale = l.get("kind") == "sale"
    l["reject"] = None
    offer = classify_offer(l) if not sale else "sale"
    l["offer_type"] = offer
    if not sale:
        if offer == "chair":
            if CHAIR_MAX_PRICE > 0 and l.get("price") is not None and l["price"] > CHAIR_MAX_PRICE:
                l["reject"] = "chair_price"
                return False
        else:
            if l.get("price") is not None and l["price"] > MAX_PRICE:
                l["reject"] = "price"
                return False
            if l.get("area") is not None and l["area"] < MIN_AREA:
                l["reject"] = "area"
                return False
    if offer not in ("chair", "sale"):
        why = title_reject_reason(l.get("title"))
        if why:
            l["reject"] = f"title: {why}"
            return False
    loc = l.get("location") or ""
    if l.get("city"):
        if not city_in(l["city"]):
            l["reject"] = f"город: {l['city']}"
            return False
    elif "," in loc and not city_in(loc):
        l["reject"] = f"город: {loc}"
        return False
    if not sale and offer == "street":
        kind = finalize_floor(l)
        if kind == "other" and strict:
            l["reject"] = "не parter (не ТЦ)"
            return False
        if strict and kind is None and FLOOR_UNKNOWN == "skip":
            l["reject"] = "этаж не указан"
            return False
    if strict and district_ok(l) is False:
        l["reject"] = f"район: {l.get('district')}"
        return False
    return True


# ---------- полная стоимость аренды ----------

VAT = 0.23


def money(x):
    return f"{x:,.0f}".replace(",", " ")


def norm_basis(v):
    t = norm(str(v or ""))
    if t.startswith("netto") or t in ("net", "plus vat"):
        return "netto"
    if t.startswith("brutto") or t in ("gross", "z vat"):
        return "brutto"
    return "unknown"


def regex_cost(l):
    """Запасной вариант без ИИ: netto/brutto, czynsz administracyjny и kaucja по тексту."""
    low = (l.get("title", "") + " " + l.get("text", "")[:2500]).lower().replace("\u00a0", " ")
    basis = "unknown"
    if re.search(r"brutto|z vat|zawiera vat|w tym vat", low):
        basis = "brutto"
    elif re.search(r"netto|\+\s?vat|plus vat", low):
        basis = "netto"
    num = r"(\d[\d ]*(?:[.,]\d+)?)"
    adm = re.search(r"czynsz administracyjny\D{0,25}" + num, low)
    dep = re.search(r"kaucj\w*\D{0,20}" + num, low)
    return {"basis": basis,
            "admin": to_num(adm.group(1)) if adm else None,
            "deposit": to_num(dep.group(1)) if dep else None}


def calc_cost(l, a):
    """Сводит аренду + czynsz administracyjny + фиксированные медиа с учётом VAT (netto -> x1.23).
    Числа достаёт ИИ из текста (поле cost), арифметика считается здесь, чтобы не зависеть от ИИ."""
    c = a.get("cost") if isinstance(a, dict) and isinstance(a.get("cost"), dict) else {}
    rx = regex_cost(l)
    fees = l.get("fees") or {}
    price, area = l.get("price"), l.get("area")
    rent = to_num(c.get("rent"))
    if rent is not None and price and not (0.4 * price <= rent <= 2.5 * price):
        rent = None  # ИИ мог взять цену за м² или ошибиться - верим цене из объявления
    if rent is None:
        rent = price
    if rent is None:
        return None
    basis = norm_basis(c.get("rent_basis"))
    if basis == "unknown":
        basis = rx["basis"]
    assumed = False
    if basis == "unknown" and l.get("owner") == "private":
        basis, assumed = "brutto", True  # частник обычно не плательщик VAT
    admin = to_num(c.get("admin"))
    if admin is None:
        admin = fees.get("admin") or rx["admin"]
    admin_basis = norm_basis(c.get("admin_basis"))
    if admin_basis == "unknown":
        admin_basis = basis
    media_fixed, media_note = 0.0, None
    media = c.get("media")
    if isinstance(media, (int, float)) and not isinstance(media, bool):
        media_fixed = float(media)
    elif media not in (None, ""):
        mt = norm(str(media))
        if to_num(media) is not None and re.search(r"\d", str(media)):
            media_fixed = to_num(media)
        elif re.search(r"included|w cenie|wliczon|w czynszu", mt):
            media_note = "в цене"
        elif re.search(r"usage|zuzyc|licznik|odbior", mt):
            media_note = "по счётчику"
        else:
            media_note = "не указаны"
    k_rent = 1 + VAT if basis == "netto" else 1
    k_adm = 1 + VAT if admin_basis == "netto" else 1
    total = rent * k_rent + (admin or 0) * k_adm + media_fixed
    deposit = to_num(c.get("deposit")) or fees.get("deposit") or rx["deposit"]
    months = to_num(c.get("deposit_months"))
    if months is None and deposit and rent:
        months = deposit / rent
    out = {
        "rent": rent, "basis": basis, "assumed": assumed, "admin": admin, "admin_basis": admin_basis,
        "media_fixed": media_fixed, "media_note": media_note, "total": total,
        "per_m2": total / area if area else None, "deposit": deposit, "months": months,
        "unsure": basis == "unknown",
    }
    if out["unsure"]:
        out["total_if_netto"] = rent * (1 + VAT) + (admin or 0) * (1 + VAT) + media_fixed
    return out


def fmt_cost(cst):
    if not cst:
        return []
    t = f"💶 ≈ {money(cst['total'])} zł/мес всего"
    if cst["per_m2"]:
        t += f" · {cst['per_m2']:.0f} zł/м²"
    if cst["months"]:
        mm = f"{cst['months']:.1f}".rstrip("0").rstrip(".")
        t += f" · залог {mm} мес." + (f" (≈{money(cst['deposit'])} zł)" if cst["deposit"] else "")
    parts = []
    if cst["basis"] == "netto":
        parts.append(f"аренда {money(cst['rent'])} netto +23% = {money(cst['rent'] * (1 + VAT))}")
    elif cst["basis"] == "brutto":
        parts.append(f"аренда {money(cst['rent'])} brutto" + (" (предположение: частник)" if cst["assumed"] else ""))
    else:
        parts.append(f"аренда {money(cst['rent'])} (netto/brutto не указано)")
    if cst["admin"]:
        parts.append(f"czynsz adm. {money(cst['admin'])}" + (" netto" if cst["admin_basis"] == "netto" else ""))
    if cst["media_fixed"]:
        parts.append(f"медиа {money(cst['media_fixed'])}")
    elif cst["media_note"]:
        parts.append(f"медиа: {cst['media_note']}")
    lines = [t, "└ " + ", ".join(parts)]
    if cst["unsure"]:
        lines.append(f"⚠️ если окажется netto: ≈ {money(cst['total_if_netto'])} zł/мес")
    return lines


# ---------- карта, OpenStreetMap, конкуренты ----------

OSM_ON = os.getenv("OSM_COMPETITORS", "1") == "1"
COMP_RADIUS = int(os.getenv("COMP_RADIUS", 300))
OSM_UA = {"User-Agent": "hair-salon-monitor/1.0 (personal rental search)"}
OVERPASS = ["https://overpass-api.de/api/interpreter",
            "https://overpass.private.coffee/api/interpreter",
            "https://overpass.kumi.systems/api/interpreter"]
OSM_FAILS = 0          # подряд неудачных обращений к Overpass за этот запуск
OSM_MAX_FAILS = 2      # после этого OSM отключается до конца запуска (иначе запуск тянется десятки минут)
GDANSK = (54.352, 18.646)


def haversine(lat1, lon1, lat2, lon2):
    import math
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp, dl = p2 - p1, math.radians(lon2 - lon1)
    h = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 6371000 * 2 * math.asin(math.sqrt(h))


def geocode(q):
    """Nominatim (OSM): адрес -> (lat, lon) в пределах ~30 км от Гданьска, иначе None."""
    cache = STATE.setdefault("geo", {})
    if q in cache:
        return tuple(cache[q]) if cache[q] else None
    res = None
    try:
        r = requests.get("https://nominatim.openstreetmap.org/search", headers=OSM_UA, timeout=25,
                         params={"format": "jsonv2", "limit": 1, "countrycodes": "pl", "q": q})
        time.sleep(1.1)  # правило Nominatim: не чаще 1 запроса в секунду
        j = r.json() if r.ok else []
        if j:
            lat, lon = float(j[0]["lat"]), float(j[0]["lon"])
            if haversine(lat, lon, *GDANSK) < 30000:
                res = (lat, lon)
    except (requests.RequestException, ValueError, KeyError) as e:
        log(f"Nominatim: {e}")
        return None
    cache[q] = list(res) if res else None
    if len(cache) > 500:
        cache.pop(next(iter(cache)))
    return res


def ensure_coords(l):
    """Если у объявления нет координат, а улица известна - ищем через Nominatim.
    У OLX координаты часто примерные (круг по району): улицу из текста считаем точнее."""
    street = l.get("street")
    need = l.get("lat") is None or l.get("approx")
    if OSM_ON and need and street:
        pt = geocode(f"{street}, {os.getenv('CITY', 'Gdańsk')}")
        if pt:
            l["lat"], l["lon"], l["approx"], l["geo_src"] = pt[0], pt[1], False, "street"


def map_url(l):
    if l.get("lat") is not None:
        q = f"{l['lat']:.6f},{l['lon']:.6f}"
    else:
        q = ", ".join(x for x in (l.get("street"), l.get("district"), os.getenv("CITY", "Gdańsk")) if x)
        if not l.get("street") and not l.get("district"):
            return None
    from urllib.parse import quote_plus
    return "https://www.google.com/maps/search/?api=1&query=" + quote_plus(q)


def overpass(q):
    """Один запрос к Overpass с коротким таймаутом. После нескольких подряд сбоев
    OSM отключается до конца запуска, чтобы не тормозить отправку объявлений."""
    global OSM_FAILS
    if OSM_FAILS >= OSM_MAX_FAILS:
        return None
    for url in OVERPASS:
        try:
            r = requests.post(url, data={"data": q}, headers=OSM_UA, timeout=25)
            if r.ok:
                OSM_FAILS = 0
                return r.json()
            log(f"Overpass {url[8:30]}: HTTP {r.status_code}")
        except (requests.RequestException, ValueError) as e:
            log(f"Overpass {url[8:30]}: {type(e).__name__}")
    OSM_FAILS += 1
    if OSM_FAILS >= OSM_MAX_FAILS:
        log("Overpass недоступен: анализ конкурентов/плотности пропускаю до следующего запуска")
    return None


def osm_info(l):
    """Парикмахерские/beauty в радиусе COMP_RADIUS м, грубый индикатор проходимости и
    число жилых зданий в POP_RADIUS м. ОДИН объединённый запрос вместо трёх. Кэш по координатам."""
    lat, lon = l.get("lat"), l.get("lon")
    if not OSM_ON or lat is None:
        return None
    key = f"{lat:.4f},{lon:.4f},v3"
    cache = STATE.setdefault("osm", {})
    if key in cache:
        return cache[key]
    ar = f"(around:{COMP_RADIUS},{lat},{lon})"
    rp = f"(around:{POP_RADIUS},{lat},{lon})"
    q = ('[out:json][timeout:25];'
         f'(nwr["shop"~"^(hairdresser|beauty|barber)$"]{ar};nwr["amenity"="hairdresser"]{ar};);out tags center;'
         f'(nwr["shop"]{ar};'
         f'nwr["amenity"~"^(restaurant|cafe|fast_food|pharmacy|bank|clinic|dentist|pub|post_office)$"]{ar};'
         f'nwr["public_transport"="platform"]{ar};);out count;'
         f'nwr["building"~"^(apartments|residential|house|terrace|detached|semidetached_house)$"]{rp};out count;')
    d = overpass(q)
    if d is None:
        return None
    comps, seen, counts = [], set(), []
    for e in d.get("elements", []):
        if e.get("type") == "count":
            try:
                counts.append(int((e.get("tags") or {})["total"]))
            except (KeyError, ValueError, TypeError):
                counts.append(None)
            continue
        tags = e.get("tags") or {}
        c = e.get("center") or e
        if c.get("lat") is None:
            continue
        dist = int(haversine(lat, lon, c["lat"], c["lon"]))
        name = tags.get("name") or tags.get("brand") or "без названия"
        if (name, dist // 20) in seen:
            continue
        seen.add((name, dist // 20))
        hair = tags.get("shop") in ("hairdresser", "barber") or tags.get("amenity") == "hairdresser"
        comps.append((dist, name, hair))
    comps.sort()
    poi = counts[0] if len(counts) > 0 else None
    residential = counts[1] if len(counts) > 1 else None
    res = {"hair": sum(1 for c in comps if c[2]), "beauty": sum(1 for c in comps if not c[2]),
           "near": [f"{n} ({dd} м)" for dd, n, _ in comps[:3]], "poi": poi,
           "residential_buildings": residential}
    cache[key] = res
    if len(cache) > 400:
        cache.pop(next(iter(cache)))
    time.sleep(1)
    return res


def fmt_osm(o, l):
    if not o:
        if OSM_ON:
            return ["ℹ️ конкуренты и плотность населения: OpenStreetMap сейчас не ответил/нет координат"]
        return []
    total = o["hair"] + o["beauty"]
    t = f"💈 Конкуренты в {COMP_RADIUS} м: {total}"
    if total:
        t += f" (парикмахерских {o['hair']}, beauty {o['beauty']}): " + ", ".join(o["near"])
    lines = [t]
    if o.get("poi") is not None:
        lines.append(f"🚶 Магазинов/кафе/аптек/остановок рядом: {o['poi']}")
    if o.get("residential_buildings") is not None:
        import math
        area_km2 = math.pi * (POP_RADIUS / 1000) ** 2
        density = round(o["residential_buildings"] / area_km2) if area_km2 else 0
        lines.append(f"🏘 Жилая застройка: {o['residential_buildings']} зданий "
                     f"(≈{density} зданий/км² в радиусе {POP_RADIUS} м; прокси, не число жителей)")
    if l.get("approx"):
        lines.append("ℹ️ координаты примерные (точный адрес не указан), цифры ориентировочные")
    elif l.get("geo_src") == "street":
        lines.append("ℹ️ точка найдена по названию улицы, номер дома может отличаться")
    return lines


def adjust_fit(a, sig, osm):
    """Итоговая оценка 1-5: оценка ИИ + бонус за признаки готового салона + поправка за окружение."""
    try:
        base = int(a.get("fit"))
    except (TypeError, ValueError, AttributeError):
        return None, ""
    notes, delta = [], 0
    if len(sig) >= 4 or ("салон/beauty упомянуты" in sig and len(sig) >= 3):
        delta += 1
        notes.append("+1 признаки готового под салон")
    if osm and osm.get("poi") is not None and osm["poi"] < 6:
        delta -= 1
        notes.append("-1 рядом почти нет магазинов/людей")
    if osm and osm["hair"] + osm["beauty"] >= 8:
        delta -= 1
        notes.append("-1 много конкурентов")
    fit = max(1, min(5, base + delta))
    return fit, (f" (ИИ {base}; " + ", ".join(notes) + ")") if notes else ""


# ---------- Gemini: перевод + оценка ----------

SYSTEM = (
    "Ты помощник предпринимателя, который ищет варианты для парикмахерского бизнеса в Гданьске. "
    "Верни строго один JSON-объект без markdown:\n"
    '{"ru_title": str, "ru_summary": str, "fit": int 1-5, "pros": [str], "cons": [str], '
    '"traffic": str, "check": [str], "unsuitable": bool, "unsuitable_reason": str, '
    '"seller": "частник"|"агентство"|"неизвестно", '
    '"cost": {"rent": число|null, "rent_basis": "netto"|"brutto"|"unknown", '
    '"admin": число|null, "admin_basis": "netto"|"brutto"|"unknown", '
    '"media": число|"included"|"by_usage"|"unknown", "deposit": число|null, "deposit_months": число|null}}\n'
    "Если offer_type=chair, это АРЕНДА ПАРИКМАХЕРСКОГО КРЕСЛА/РАБОЧЕГО МЕСТА: "
    "это целевой вариант, НЕ объявляй его неподходящим только потому, что это не отдельное помещение. "
    "Оцени цену за месяц, что входит в аренду, доступ к мойке, оборудованию, клиентам, графику, "
    "хранению вещей, коммунальным платежам и условиям договора. Не требуй parter, витрину или площадь.\n"
    "Если offer_type=mall, помещение находится в торговом центре/галерее: допустим любой этаж. "
    "Оцени видимость, поток посетителей, расположение относительно входов/эскалаторов, условия ТЦ, "
    "вывеску, воду/канализацию, вентиляцию и дополнительные платежи.\n"
    "Если offer_type=street, это отдельное помещение: требуется parter. Оцени витрину, отдельный вход, "
    "воду/канализацию для мойки, электрическую мощность, вентиляцию, туалет и возможность услуг.\n"
    "Не отбрасывай дешёвые варианты только из-за плохого состояния или отсутствия части удобств. "
    "Дешёвое помещение под адаптацию тоже интересно. fit 1-5 отражает коммерческую пригодность.\n"
    "Поле cost: только факты из объявления. rent = ежемесячная аренда за всё помещение/кресло в zł; "
    "если указана цена за м², умножь на площадь только для отдельного помещения. rent_basis=netto/brutto/unknown; "
    "admin = отдельный ежемесячный czynsz; media = сумма, included, by_usage или unknown; deposit = kaucja. "
    "Не выдумывай суммы. Если данных нет, null/unknown.\n"
    "unsuitable=true только при явной невозможности использовать вариант для парикмахерских услуг. "
    "Не ставь unsuitable=true из-за этажа, отсутствия ремонта, цены, кресла или неполного описания. "
    "Для kind=sale оцени продажу готового бизнеса отдельно от аренды: состав оборудования, клиентскую базу, "
    "условия передачи и ежемесячную аренду, если она указана. Цена продажи не является месячной арендой. "
    "Пиши по-русски кратко, отделяй факты от предположений."
)

GEMINI_BASE = "https://generativelanguage.googleapis.com/v1beta/"
_models = None  # модели-кандидаты по приоритету


def discover_models(items):
    """Из списка моделей аккаунта выбирает текстовые flash-модели с generateContent."""
    ranked, other = [], []
    for m in items:
        n = m.get("name", "").split("/")[-1]
        if "generateContent" not in m.get("supportedGenerationMethods", []):
            continue
        mm = re.fullmatch(r"gemini-(\d+(?:\.\d+)?)-flash(-lite)?", n)
        if mm:
            ranked.append((bool(mm.group(2)), float(mm.group(1)), n))
        elif "flash" in n and not any(x in n for x in (
                "tts", "image", "audio", "live", "embed", "robotics", "thinking", "computer")):
            other.append(n)
    ranked.sort(reverse=True)
    return [n for _, _, n in ranked] + sorted(other, reverse=True)


STATE = {}          # общее состояние; main() подставляет сюда загруженный seen.json
BAD_TTL = 3600      # сек.: сбойную модель не трогаем час


def mstate():
    return STATE.setdefault("models", {"good": None, "bad": {}})


def model_list():
    """Все доступные модели по приоритету: закреплённая в settings.env,
    последняя рабочая, затем остальные (сначала lite, потом flash)."""
    global _models
    if _models is None:
        found = []
        try:
            r = requests.get(GEMINI_BASE + "models?pageSize=200",
                             headers={"x-goog-api-key": GEMINI_KEY}, timeout=30)
            r.raise_for_status()
            found = discover_models(r.json().get("models", []))
            log(f"Gemini: доступно моделей: {len(found)}: " + ", ".join(found))
        except Exception as e:  # noqa: BLE001
            log(f"Gemini: не удалось получить список моделей: {e}")
        _models = found or ["gemini-2.5-flash"]
    good = mstate().get("good")
    order = []
    for n in [MODEL, good] + _models:
        if n and n not in order and (n in _models or n == MODEL):
            order.append(n)
    return order


_reset_done = False


def usable_models():
    """Модели без свежих сбоев. В начале каждого запуска, если все модели числились
    сбойными, сбрасываем пометки и пробуем заново (один раз за запуск)."""
    global _reset_done
    bad = mstate()["bad"]
    now = time.time()
    if not _reset_done:
        _reset_done = True
        if model_list() and all(now - bad.get(m, 0) <= BAD_TTL for m in model_list()):
            bad.clear()
    return [m for m in model_list() if now - bad.get(m, 0) > BAD_TTL]


def build_body(l):
    kind = ("ПРОДАЖА готового бизнеса (цена - стоимость продажи, не аренда)"
            if l.get("kind") == "sale" else "аренда помещения")
    owner = {"private": "частное лицо", "agency": "агентство/компания"}.get(l.get("owner"), "не определён")
    return (
        f"Тип объявления: {kind}\n"
        f"Тип варианта: {l.get('offer_type') or classify_offer(l)}\n"
        f"Заголовок: {l['title']}\nЦена в списке: {l.get('price')} zł\nПлощадь: {l.get('area')} m²\n"
        f"Локация: {l.get('location')}\nЭтаж (из объявления): {l.get('floor') or 'не указан'}\n"
        f"Продавец (по данным сайта): {owner}\n"
        f"Параметры сайта: {'; '.join(l.get('facts') or []) or 'нет'}\n"
        f"Дата размещения: {fmt_date(l.get('created') or l.get('posted'))}\n"
        f"Источник: {l['source']}\n\nТекст объявления:\n{l.get('text', '')}"
    )


def parse_json_reply(txt):
    txt = re.sub(r"^```(?:json)?|```$", "", (txt or "").strip(), flags=re.M).strip()
    data = json.loads(txt)
    return data if isinstance(data, dict) else None


def analyze_gemini(body):
    if not GEMINI_KEY:
        return None
    payload = {
        "systemInstruction": {"parts": [{"text": SYSTEM}]},
        "contents": [{"role": "user", "parts": [{"text": body}]}],
        "generationConfig": {
            "temperature": 0.2,
            "maxOutputTokens": 3072,
            "responseMimeType": "application/json",
        },
    }
    ms = mstate()
    deadline = time.time() + 120  # не больше двух минут на одно объявление
    for model in usable_models():
        if time.time() > deadline:
            log("Gemini: вышло время на это объявление")
            break
        for attempt in range(2):
            try:
                r = requests.post(
                    f"{GEMINI_BASE}models/{model}:generateContent",
                    headers={"x-goog-api-key": GEMINI_KEY, "content-type": "application/json"},
                    json=payload, timeout=45,
                )
                if r.status_code == 429:  # лимит бесплатного тарифа
                    if attempt == 0:
                        log(f"Gemini {model}: 429, жду 20 c")
                        time.sleep(20)
                        continue
                    log(f"Gemini {model}: 429 - лимит, пропускаю модель на час")
                    ms["bad"][model] = time.time()
                    break
                if r.status_code in (400, 403, 404) or r.status_code >= 500:
                    log(f"Gemini {model}: HTTP {r.status_code} {r.text[:150]} - пропускаю на час")
                    ms["bad"][model] = time.time()
                    break
                r.raise_for_status()
                parts = r.json()["candidates"][0]["content"]["parts"]
                data = parse_json_reply("".join(p.get("text", "") for p in parts))
                if data:
                    ms["good"] = model
                    ms["bad"].pop(model, None)
                    return data
            except (requests.exceptions.Timeout, requests.exceptions.ConnectionError) as e:
                log(f"Gemini {model}: нет ответа ({type(e).__name__}) - пропускаю на час")
                ms["bad"][model] = time.time()
                break
            except Exception as e:  # noqa: BLE001 (например, битый JSON) - одна повторная попытка
                log(f"Gemini {model}: {e}")
                time.sleep(2)
    return None


# ---------- Grok (xAI): запасной ИИ ----------

XAI_BASE = "https://api.x.ai/v1/"
_xai_models = None


def xstate():
    return STATE.setdefault("xai", {"good": None, "bad": {}})


def discover_xai(items):
    """Текстовые grok-модели: сначала быстрые non-reasoning, потом fast/mini, потом остальные."""
    skip = ("image", "imagine", "vision", "embed", "video", "audio", "multi-agent", "tts", "stt")
    ids = [m.get("id", "") for m in items if m.get("id", "").startswith("grok")]
    ids = [i for i in ids if not any(x in i for x in skip)]

    def tier(i):
        if "non-reasoning" in i:
            return 0
        if "fast" in i or "mini" in i:
            return 1
        return 2

    return sorted(ids, key=lambda i: (tier(i), [-ord(c) for c in i]))


def xai_model_list():
    global _xai_models
    if _xai_models is None:
        found = []
        try:
            r = requests.get(XAI_BASE + "models", headers={"Authorization": f"Bearer {XAI_KEY}"}, timeout=30)
            r.raise_for_status()
            found = discover_xai(r.json().get("data", []))
            log(f"Grok: доступно моделей: {len(found)}: " + ", ".join(found[:8]))
        except Exception as e:  # noqa: BLE001
            log(f"Grok: не удалось получить список моделей: {e}")
        _xai_models = found or ["grok-4-1-fast-non-reasoning", "grok-4"]
    order = []
    for n in [XAI_MODEL, xstate().get("good")] + _xai_models:
        if n and n not in order and (n in _xai_models or n == XAI_MODEL):
            order.append(n)
    return order


def xai_usable():
    bad = xstate()["bad"]
    now = time.time()
    ok = [m for m in xai_model_list() if now - bad.get(m, 0) > BAD_TTL]
    if not ok:
        bad.clear()  # у Grok моделей мало: пробуем заново
        ok = xai_model_list()
    return ok[:4]


def analyze_grok(body):
    if not XAI_KEY:
        return None
    xs = xstate()
    deadline = time.time() + 120
    for model in xai_usable():
        if time.time() > deadline:
            break
        use_json = True
        for attempt in range(2):
            payload = {
                "model": model,
                "messages": [{"role": "system", "content": SYSTEM},
                             {"role": "user", "content": body}],
                "temperature": 0.2,
                "max_tokens": 3000,
            }
            if use_json:
                payload["response_format"] = {"type": "json_object"}
            try:
                r = requests.post(XAI_BASE + "chat/completions",
                                  headers={"Authorization": f"Bearer {XAI_KEY}"},
                                  json=payload, timeout=60)
                if r.status_code == 401:
                    log("Grok: ключ xAI не принят (401). Проверьте XAI_API_KEY")
                    return None
                if r.status_code == 400 and use_json:
                    use_json = False  # модель не поддерживает JSON-режим: без него
                    continue
                if r.status_code == 429 and attempt == 0:
                    log(f"Grok {model}: 429, жду 20 c")
                    time.sleep(20)
                    continue
                if r.status_code in (400, 403, 404, 429) or r.status_code >= 500:
                    log(f"Grok {model}: HTTP {r.status_code} {r.text[:150]} - пропускаю на час")
                    xs["bad"][model] = time.time()
                    break
                r.raise_for_status()
                data = parse_json_reply(r.json()["choices"][0]["message"]["content"])
                if data:
                    xs["good"] = model
                    xs["bad"].pop(model, None)
                    return data
            except (requests.exceptions.Timeout, requests.exceptions.ConnectionError) as e:
                log(f"Grok {model}: нет ответа ({type(e).__name__}) - пропускаю на час")
                xs["bad"][model] = time.time()
                break
            except Exception as e:  # noqa: BLE001
                log(f"Grok {model}: {e}")
                time.sleep(2)
    return None


def analyze(l):
    """Перевод и оценка: сначала Gemini, если не ответил - Grok."""
    if not (GEMINI_KEY or XAI_KEY):
        return None
    body = build_body(l)
    data = analyze_gemini(body)
    if data:
        return data
    if XAI_KEY:
        if GEMINI_KEY:
            log("Gemini не ответил, пробую Grok (xAI)")
        return analyze_grok(body)
    return None


def test_ai():
    """python monitor.py --test-ai : какие модели отвечают и как быстро (оба сервиса)."""
    if not (GEMINI_KEY or XAI_KEY):
        sys.exit("Нет ключей GEMINI_API_KEY / XAI_API_KEY в settings.env")
    if GEMINI_KEY:
        for model in model_list()[:15]:
            t = time.time()
            try:
                r = requests.post(
                    f"{GEMINI_BASE}models/{model}:generateContent",
                    headers={"x-goog-api-key": GEMINI_KEY, "content-type": "application/json"},
                    json={"contents": [{"parts": [{"text": "Ответь одним словом: ок"}]}]}, timeout=40)
                log(f"Gemini {model}: HTTP {r.status_code}, {time.time() - t:.1f} c")
            except Exception as e:  # noqa: BLE001
                log(f"Gemini {model}: ошибка {type(e).__name__} через {time.time() - t:.1f} c")
    if XAI_KEY:
        for model in xai_model_list()[:6]:
            t = time.time()
            try:
                r = requests.post(
                    XAI_BASE + "chat/completions", headers={"Authorization": f"Bearer {XAI_KEY}"},
                    json={"model": model, "max_tokens": 50,
                          "messages": [{"role": "user", "content": "Ответь одним словом: ок"}]}, timeout=40)
                log(f"Grok {model}: HTTP {r.status_code}, {time.time() - t:.1f} c"
                    + ("" if r.ok else f" {r.text[:120]}"))
            except Exception as e:  # noqa: BLE001
                log(f"Grok {model}: ошибка {type(e).__name__} через {time.time() - t:.1f} c")


# ---------- Telegram ----------

def tg(method, **payload):
    """Шлёт во все чаты из TELEGRAM_CHAT_ID (через запятую). True, если дошло хотя бы в один."""
    delivered = False
    for chat in TG_CHATS:
        try:
            r = requests.post(f"https://api.telegram.org/bot{TG_TOKEN}/{method}",
                              json={"chat_id": chat, **payload}, timeout=30)
        except requests.RequestException as e:
            log(f"Telegram {method} -> {chat}: {e}")
            continue
        if r.ok:
            delivered = True
        else:
            log(f"Telegram {method} -> {chat} failed: {r.status_code} {r.text[:200]}")
    return delivered


def tg_raw(method, **payload):
    """Один вызов Bot API без перебора чатов; возвращает result или None."""
    try:
        r = requests.post(f"https://api.telegram.org/bot{TG_TOKEN}/{method}", json=payload, timeout=30)
        if r.ok:
            return r.json().get("result")
        log(f"Telegram {method} failed: {r.status_code} {r.text[:200]}")
    except (requests.RequestException, ValueError) as e:
        log(f"Telegram {method}: {e}")
    return None


def send_photo(url):
    """Фото перед сообщением. Если Telegram сам не смог скачать ссылку - качаем и загружаем файлом.
    Любая неудача с фото не мешает отправке самого объявления."""
    url = clean_img(url)
    if not url:
        return
    base = f"https://api.telegram.org/bot{TG_TOKEN}/sendPhoto"
    blob = None
    for chat in TG_CHATS:
        try:
            r = requests.post(base, json={"chat_id": chat, "photo": url}, timeout=30)
            if r.ok:
                continue
            if blob is None:
                img = requests.get(url, timeout=20, headers={"User-Agent": "Mozilla/5.0"})
                ok = img.ok and img.headers.get("content-type", "").startswith("image/") \
                    and len(img.content) < 9_000_000
                blob = img.content if ok else b""
            if blob:
                requests.post(base, data={"chat_id": chat}, files={"photo": ("photo.jpg", blob)}, timeout=60)
            else:
                log(f"Telegram sendPhoto -> {chat}: фото пропущено ({r.status_code}) {url[:80]}")
        except requests.RequestException as e:
            log(f"Telegram sendPhoto -> {chat}: {e}")


def esc(s):
    return html.escape(str(s if s is not None else ""))


def bullets(items, sign):
    return "\n".join(f"{sign} {esc(i)}" for i in (items or [])[:4])


# ---------- кнопки статуса ----------

STATUS_BTNS = [("i", "⭐ интересно"), ("c", "📞 позвонил"), ("x", "❌ не подходит")]
STATUS_NAME = {"i": "⭐ интересно", "c": "📞 позвонил", "x": "❌ не подходит"}


def item_key(listing_id):
    return hashlib.sha1(listing_id.encode("utf-8")).hexdigest()[:10]


def kb(key, status=None):
    return {"inline_keyboard": [[
        {"text": ("✅ " if status == code else "") + label, "callback_data": f"s:{key}:{code}"}
        for code, label in STATUS_BTNS]]}


def process_callbacks(st):
    """Нажатия кнопок накапливаются в Telegram между запусками; разбираем их в начале запуска.
    Статус пишется в seen.json, а на самой кнопке появляется ✅."""
    if not TG_TOKEN:
        return
    payload = {"timeout": 0, "allowed_updates": ["callback_query"]}
    if st.get("tg_offset"):
        payload["offset"] = st["tg_offset"]
    updates = tg_raw("getUpdates", **payload)
    if not updates:
        return
    by_key = {t["key"]: lid for lid, t in st["tracked"].items()}
    handled = 0
    for u in updates:
        st["tg_offset"] = max(st.get("tg_offset", 0), u["update_id"] + 1)
        cb = u.get("callback_query")
        if not cb:
            continue
        msg = cb.get("message") or {}
        chat = str((msg.get("chat") or {}).get("id", ""))
        parts = (cb.get("data") or "").split(":")
        if len(parts) != 3 or parts[0] != "s" or (TG_CHATS and chat not in TG_CHATS):
            continue
        t = st["tracked"].get(by_key.get(parts[1]))
        if not t:
            tg_raw("answerCallbackQuery", callback_query_id=cb["id"],
                   text="Это объявление уже не отслеживается")
            continue
        new = None if t.get("status") == parts[2] else parts[2]
        t["status"] = new
        t["marked"] = date.today().isoformat() if new else None
        tg_raw("answerCallbackQuery", callback_query_id=cb["id"],
               text=("Отмечено: " + STATUS_NAME[new]) if new else "Отметка снята")
        tg_raw("editMessageReplyMarkup", chat_id=msg["chat"]["id"], message_id=msg["message_id"],
               reply_markup=kb(parts[1], new))
        handled += 1
    log(f"нажатий кнопок обработано: {handled}")


# ---------- сообщения ----------

def age_days(d):
    return (date.today() - d).days if d else None


def freshness_date(l):
    """Самая поздняя известная дата публикации/обновления объявления."""
    dates = [d for d in (l.get("posted"), l.get("created")) if isinstance(d, date)]
    return max(dates) if dates else date.min


def freshness_label(l):
    d = freshness_date(l)
    if d == date.min:
        return "дата неизвестна"
    days = max(0, age_days(d) or 0)
    return "сегодня" if days == 0 else "вчера" if days == 1 else f"{days} дн. назад"


def owner_line(l, a):
    o = l.get("owner")
    if o is None and isinstance(a, dict):
        o = {"частник": "private", "агентство": "agency"}.get(str(a.get("seller", "")).lower())
        if o:
            l["owner_guess"] = True
    if o == "private":
        return "👤 Частное лицо" + (" (по тексту)" if l.get("owner_guess") else "")
    if o == "agency":
        name = f" — {l['owner_name']}" if l.get("owner_name") else ""
        return "💼 Агентство/компания" + name + (" (по тексту)" if l.get("owner_guess") else "")
    return "👤 Частник или агентство: не определено"


def floor_text(l):
    if l.get("floor_kind") == "ground":
        return "parter (1-й этаж)" + (" — по тексту" if "по тексту" in str(l.get("floor")) else "")
    return l.get("floor")


def stale_line(l):
    days = age_days(l.get("created"))
    if days is not None and days >= STALE_DAYS:
        return f"🕓 Висит {days} дн. — есть повод торговаться"
    return None


def send_listing(l, a, info):
    price = f"{l['price']:.0f} zł" if l.get("price") is not None else "цена не указана"
    area = f"{l['area']:g} м²" if l.get("area") is not None else "площадь не указана"
    sale = l.get("kind") == "sale"
    head = f"📐 {area}" + (f" · 📍 {esc(l['location'])}" if l.get("location") else "")
    money_lines = ([f"🏪 ГОТОВЫЙ БИЗНЕС · цена {esc(price)}"] if sale else
                   [esc(x) for x in fmt_cost(info.get("cost"))] or [f"💰 {esc(price)} (как в объявлении)"])
    offer = l.get("offer_type") or classify_offer(l)
    offer_label = {"chair": "💺 АРЕНДА КРЕСЛА / РАБОЧЕГО МЕСТА",
                   "mall": "🏬 ПОМЕЩЕНИЕ В ТОРГОВОМ ЦЕНТРЕ",
                   "street": "🏬 ОТДЕЛЬНОЕ ПОМЕЩЕНИЕ НА УЛИЦЕ"}.get(offer, "")
    floor = (f"🏢 Этаж: {esc(floor_text(l))}" if l.get("floor") else
             ("🏢 Этаж: любой / уточнить" if offer == "mall" else
              ("🏢 Этаж: несущественно для кресла" if offer == "chair" else "🏢 Этаж: не указан, уточнить")))
    when = f"📅 {l.get('date_label', 'Размещено')}: {fmt_date(l.get('posted'))}"
    if l.get("created") and l.get("created") != l.get("posted"):
        when = f"📅 Создано: {fmt_date(l['created'])} · обновлено: {fmt_date(l.get('posted'))}"
    sig = info.get("sig") or []
    fit, fit_note = info.get("fit") or (None, "")
    if a:
        mark = f"{FIT_ICON[fit]} {fit}/5 · " if fit in FIT_ICON else ""
        parts = [f"{mark}<b>{esc(a.get('ru_title') or l['title'])}</b>", offer_label, *money_lines, head,
                 floor + " · " + when, esc(owner_line(l, a)), stale_line(l) or "",
                 f"⭐ Подходит под парикмахерскую: {fit if fit else esc(a.get('fit', '?'))}/5{esc(fit_note)}",
                 ("🔎 Признаки: " + esc(", ".join(sig))) if sig else "",
                 *[esc(x) for x in fmt_osm(info.get("osm"), l)],
                 esc(a.get("ru_summary", "")),
                 bullets(a.get("pros"), "➕"), bullets(a.get("cons"), "➖"),
                 f"🚶 {esc(a.get('traffic', 'нет данных'))}",
                 ("❓ Уточнить:\n" + bullets(a.get("check"), "•")) if a.get("check") else ""]
    else:
        parts = [f"<b>{esc(l['title'])}</b>", offer_label, *money_lines, head, floor + " · " + when,
                 esc(owner_line(l, None)), stale_line(l) or "",
                 ("🔎 Признаки: " + esc(", ".join(sig))) if sig else "",
                 *[esc(x) for x in fmt_osm(info.get("osm"), l)],
                 "(перевод недоступен, текст оригинала ниже)", esc(l.get("text", "")[:700])]
    if l.get("also"):
        parts.append("🔁 Это же объявление есть на нескольких сайтах:\n" + sites_text(site_entry(l), l["also"]))
    links = f'<a href="{esc(l["url"])}">Открыть на {l["source"]}</a>'
    mu = map_url(l)
    if mu:
        links += f' · <a href="{esc(mu)}">🗺 Открыть на карте</a>' + (" (примерно)" if l.get("approx") else "")
    parts.append(links)
    msg = "\n".join(p for p in parts if p)[:4000]
    send_photo(l.get("image"))
    return tg("sendMessage", text=msg, parse_mode="HTML", disable_web_page_preview=True,
              reply_markup=kb(info["key"]))


def send_price_drop(t, old, new):
    pct = (old - new) / old * 100 if old else 0
    lines = [f"📉 <b>Цена упала</b>: {money(old)} → {money(new)} zł (−{money(old - new)}, −{pct:.0f}%)",
             f"<b>{esc(t['title'])}</b>"]
    if t.get("total"):
        est = t["total"] - (old - new) * t.get("vat_mult", 1)
        lines.append(f"💶 Полная сумма была ≈ {money(t['total'])}, теперь ≈ {money(est)} zł/мес")
        t["total"] = est
    created = parse_date(t.get("created"))
    if created and age_days(created) >= STALE_DAYS:
        lines.append(f"🕓 Висит {age_days(created)} дн.")
    if t.get("status"):
        lines.append(f"Ваша отметка: {STATUS_NAME[t['status']]}")
    lines.append(f'<a href="{esc(t["url"])}">Открыть объявление</a>')
    tg("sendMessage", text="\n".join(lines), parse_mode="HTML", disable_web_page_preview=True,
       reply_markup=kb(t["key"], t.get("status")))


def send_gone(t):
    tg("sendMessage", disable_web_page_preview=True, parse_mode="HTML",
       text=f"🚫 Объявление, похоже, снято или недоступно:\n<b>{esc(t['title'])}</b>\n"
            f'<a href="{esc(t["url"])}">{esc(t["url"][:80])}</a>',
       reply_markup=kb(t["key"], t.get("status")))


# ---------- поиск дублей ----------

def photo_hash(url):
    """dHash фото (64 бита, hex). Одно фото на разных сайтах (другой размер/сжатие) даёт почти одинаковый хэш."""
    if Image is None:
        return None
    url = clean_img(url)
    if not url:
        return None
    cache = STATE.setdefault("ph", {})
    if url in cache:
        return cache[url]
    try:
        r = requests.get(url, timeout=15, headers={"User-Agent": "Mozilla/5.0"})
        if not (r.ok and r.headers.get("content-type", "").startswith("image/") and len(r.content) < 6_000_000):
            return None
        px = list(Image.open(io.BytesIO(r.content)).convert("L").resize((9, 8), Image.LANCZOS).getdata())
    except Exception as e:  # noqa: BLE001
        log(f"фото не удалось обработать: {e} ({url[:80]})")
        return None
    bits = 0
    for row in range(8):
        for col in range(8):
            bits = (bits << 1) | int(px[row * 9 + col] > px[row * 9 + col + 1])
    h = f"{bits:016x}"
    cache[url] = h
    while len(cache) > 600:
        cache.pop(next(iter(cache)))
    return h


def hdist(a, b):
    return bin(int(a, 16) ^ int(b, 16)).count("1")


def same_photo(a, b):
    ha, hb = a.get("ph"), b.get("ph")
    if not ha or not hb or ha in ("0" * 16, "f" * 16) or hb in ("0" * 16, "f" * 16):  # пустые/однотонные картинки не считаем
        return False
    if hdist(ha, hb) > PHOTO_DIST:
        return False
    pa, pb, aa, ab = a.get("price"), b.get("price"), a.get("area"), b.get("area")
    if aa is not None and ab is not None and abs(aa - ab) > 2:  # то же здание, но другое помещение
        return False
    if pa is not None and pb is not None and abs(pa - pb) > 0.3 * max(pa, pb):
        return False
    return True


def site_entry(l):
    return {"source": l["source"], "url": l["url"], "price": l.get("price")}


def sites_text(first, also):
    out = []
    for e in [first, *also]:
        p = f" · {e['price']:.0f} zł" if e.get("price") is not None else ""
        out.append(f'• <a href="{esc(e["url"])}">{esc(e["source"])}</a>{p}')
    return "\n".join(out)


def note_other_site(dup, entries):
    """Уже присланное объявление нашлось на другом сайте: шлём короткое сообщение со списком всех сайтов."""
    if not dup.get("source"):
        return
    known = {dup.get("url"), *[e["url"] for e in dup.get("also", [])]}
    fresh = [e for e in entries if e["url"] not in known and e["source"] != dup["source"]]
    if not fresh:
        return
    dup.setdefault("also", []).extend(fresh)
    first = {"source": dup["source"], "url": dup["url"], "price": dup.get("price")}
    tg("sendMessage", parse_mode="HTML", disable_web_page_preview=True,
       text="🔁 Это же объявление нашлось ещё на другом сайте:\n"
            f"<b>{esc(dup['title'])}</b>\n" + sites_text(first, dup["also"]))


def same_listing(a, b):
    """Одно и то же объявление (в т.ч. выложенное на двух сайтах или обновлённое заново)."""
    if a.get("url") and a.get("url") == b.get("url"):
        return True
    ta, tb = norm(a.get("title")), norm(b.get("title"))
    pa, pb, aa, ab = a.get("price"), b.get("price"), a.get("area"), b.get("area")
    if ta and ta == tb and pa == pb and aa == ab:
        return True
    if same_photo(a, b):
        return True
    if None in (pa, pb, aa, ab):
        return False
    if abs(pa - pb) > 1 or abs(aa - ab) > 0.6:
        return False
    return difflib.SequenceMatcher(None, ta, tb).ratio() >= 0.6


def find_dup(l, pool):
    return next((x for x in pool if same_listing(l, x)), None)


def record(l):
    return {"title": l["title"], "price": l.get("price"), "area": l.get("area"),
            "location": l.get("location"), "url": l["url"], "date": date.today().isoformat(),
            "source": l.get("source"), "ph": l.get("ph"), "also": list(l.get("also", []))}


# ---------- слежение за ценой ----------

def track(st, l, cst):
    today = date.today().isoformat()
    st["tracked"][l["id"]] = {
        "key": item_key(l["id"]), "url": l["url"], "title": l["title"], "source": l["source"],
        "list_price": l.get("price"),                       # цена, как её видно в выдаче
        "price": l.get("detail_price") or l.get("price"),   # цена на странице объявления
        "total": cst["total"] if cst else None,
        "vat_mult": (1 + VAT) if cst and cst["basis"] == "netto" else 1,
        "created": l["created"].isoformat() if l.get("created") else None,
        "first": today, "last_check": today, "status": None, "miss": 0,
    }


def check_price_drops(st, candidates):
    """Сравнивает цену в свежей выдаче с ценой при отправке (бесплатно, без лишних запросов)."""
    for c in candidates:
        t = st["tracked"].get(c["id"])
        if not t or t.get("gone") or c.get("price") is None:
            continue
        old = t.get("list_price")
        t["list_price"] = c["price"]
        if old is not None and c["price"] < old - 0.5:
            if t.get("price") is not None:
                t["price"] = max(0.0, t["price"] - (old - c["price"]))  # чтобы перепроверка не продублировала
            if t.get("status") != "x":
                log(f"цена упала: {t['title'][:50]} {old} -> {c['price']}")
                send_price_drop(t, old, c["price"])


def recheck_tracked(st, live_ids):
    """Объявления, которые уже сползли с первой страницы выдачи, перепроверяем по их странице
    (не чаще раза в день, не больше RECHECK_PER_RUN за запуск): цена и «снято»."""
    today = date.today().isoformat()
    due = sorted((t.get("last_check") or "", lid) for lid, t in st["tracked"].items()
                 if lid not in live_ids and t.get("status") != "x" and not t.get("gone")
                 and t.get("last_check") != today)
    for _, lid in due[:RECHECK_PER_RUN]:
        t = st["tracked"][lid]
        d = {"url": t["url"], "title": t["title"], "source": t["source"]}
        enrich(d)
        t["last_check"] = today
        if not d.get("fetched"):
            t["miss"] = t.get("miss", 0) + 1
            if t["miss"] >= 3:
                t["gone"] = True
                send_gone(t)
            continue
        t["miss"] = 0
        if d.get("inactive"):
            t["gone"] = True
            send_gone(t)
            continue
        newp = d.get("detail_price")
        if newp is not None and t.get("price") is not None and newp < t["price"] - 0.5:
            log(f"цена упала (перепроверка): {t['title'][:50]} {t['price']} -> {newp}")
            send_price_drop(t, t["price"], newp)
        if newp is not None:
            t["price"] = newp


# ---------- main ----------

def read_urls():
    """urls.txt: по строке на ссылку. Префикс 'sale:' - выдача готового бизнеса на продажу
    (цена/метраж/этаж не проверяются)."""
    out = []
    for raw in URLS_FILE.read_text("utf-8").splitlines():
        raw = raw.strip()
        if not raw or raw.startswith("#"):
            continue
        if raw.lower().startswith("sale:"):
            out.append((raw[5:].strip(), "sale"))
        else:
            out.append((raw, "rent"))
    return out


def _main_impl():
    global STATE
    if "--test-ai" in sys.argv or "--test-gemini" in sys.argv:
        STATE = load_state()
        test_ai()
        return
    if not (TG_TOKEN and TG_CHAT):
        sys.exit("Задайте TELEGRAM_TOKEN и TELEGRAM_CHAT_ID")
    if not wait_for_network():
        log("нет сети: пропускаю запуск")
        return
    urls = read_urls()
    st = load_state()
    # Re-run the current feed once after changing filters: older versions marked chair/upper-floor
    # ads as seen before the new rules existed. Already-sent listings are still deduplicated.
    if st.get("filter_version") != 2:
        st["seen"] = {}
        st["over"] = {}
        st["filter_version"] = 2
        log("обновлены правила поиска: повторно проверяю активные объявления")
    STATE = st
    today = date.today().isoformat()

    process_callbacks(st)  # кнопки ⭐ / 📞 / ❌, нажатые с прошлого запуска

    candidates, ids = [], set()
    per_site = []
    for u, kind in urls:
        page = get(u)
        items = parse_listing_page(u, page) if page else []
        log(f"{u[:80]} -> {len(items)} объявлений")
        if page and not items and st["warned"].get(u) != today:  # нет страницы = нет сети/сайт лёг, это не вёрстка
            if tg("sendMessage", text=f"⚠️ Парсер не нашёл объявлений (блокировка или изменилась "
                                      f"вёрстка):\n{u}", disable_web_page_preview=True):
                st["warned"][u] = today
        lst = []
        for it in items:
            if it["id"] not in ids:
                ids.add(it["id"])
                it["kind"] = kind
                lst.append(it)
        per_site.append(lst)
    # чередуем сайты (1-е с каждого, 2-е с каждого...): при равной дате первыми идут самые верхние в выдачах
    for i in range(max((len(x) for x in per_site), default=0)):
        for lst in per_site:
            if i < len(lst):
                candidates.append(lst[i])

    check_price_drops(st, candidates)
    for c in candidates:  # отсеянное по цене объявление подешевело - смотрим заново
        cid = c["id"]
        if cid in st["over"] and cid in st["seen"] and c.get("price") is not None \
                and c["price"] < st["over"][cid] - 0.5:
            st["seen"].pop(cid, None)
            st["over"].pop(cid, None)
            log(f"цена снизилась у ранее отсеянного: {c['title'][:50]}")

    new = [c for c in candidates if c["id"] not in st["seen"]]
    # Приоритет свежести: объявления с самой поздней датой публикации/обновления
    # обрабатываются первыми. Без даты идут после объявлений с известной датой.
    new.sort(key=freshness_date, reverse=True)
    log(f"новых: {len(new)}; сортировка по свежести включена")
    if new:
        log("первое по свежести: " + freshness_label(new[0]) + " — " + new[0]["title"][:70])

    def reject(l, why=None):
        st["seen"][l["id"]] = today
        for i in l.get("also_ids", []):
            st["seen"][i] = today
        if (why or l.get("reject")) == "price" and l.get("price") is not None:
            st["over"][l["id"]] = l["price"]
        elif why:
            log(f"отсеяно ({why}): {l['title'][:60]}")

    def merge_into_sent(l):
        """Объявление уже присылали (возможно, с другого сайта) - дописываем сайт к прежнему."""
        dup = find_dup(l, st["sent"])
        if not dup:
            return False
        for i in [l["id"], *l.get("also_ids", [])]:
            st["seen"][i] = today
        note_other_site(dup, [site_entry(l), *l.get("also", [])])
        return True

    sent = dups = fails = 0
    try:
        pending = []
        for l in new:  # копии одного объявления на разных сайтах склеиваем в одно сообщение
            if not passes(l):
                reject(l)
                continue
            l["ph"] = photo_hash(l.get("image"))
            twin = next((p for p in pending if p.get("kind") == l.get("kind") and same_listing(l, p)), None)
            if twin is None:
                pending.append(l)
            elif twin["source"] == l["source"]:
                st["seen"][l["id"]] = today
                dups += 1
            else:
                twin.setdefault("also", []).append(site_entry(l))
                twin.setdefault("also_ids", []).append(l["id"])
                dups += 1
        # Дедупликация могла собрать копии с разных сайтов; повторно сортируем
        # объединённый список, чтобы лимит MAX_SEND не вытеснял свежие объявления.
        pending.sort(key=freshness_date, reverse=True)
        for l in pending:
            if merge_into_sent(l):
                dups += 1
                continue
            if sent >= MAX_SEND:
                break  # остальные останутся непросмотренными до следующего запуска
            if time.time() - RUN_START > RUN_BUDGET:
                log("лимит времени запуска исчерпан: остальные объявления обработаю в следующий раз")
                break
            enrich(l)
            if not passes(l, strict=True):
                reject(l, l.get("reject"))
                continue
            if not l.get("ph"):
                l["ph"] = photo_hash(l.get("image"))
            if merge_into_sent(l):  # после загрузки страницы площадь/фото могли уточниться
                dups += 1
                continue
            analysis = analyze(l)
            time.sleep(5 if (GEMINI_KEY or XAI_KEY) else 0)  # щадим лимит запросов в минуту
            if (GEMINI_KEY or XAI_KEY) and analysis is None and not SEND_RAW:
                fails += 1
                log("ИИ не ответил: объявление отложено до следующего запуска")
                if fails >= 2:
                    break
                continue
            if isinstance(analysis, dict) and analysis.get("unsuitable") is True:
                reject(l, "ИИ: " + str(analysis.get("unsuitable_reason") or "не подходит"))
                continue
            sale = l.get("kind") == "sale"
            cst = None if sale else calc_cost(l, analysis)
            if cst and cst["total"] > MAX_PRICE and l.get("offer_type") != "chair":
                reject(l, f"полная стоимость ≈{cst['total']:.0f} zł")
                if l.get("price") is not None:
                    st["over"][l["id"]] = l["price"]
                continue
            try:  # даже с бонусом +1 до порога не дотянуть - не тратим запросы к OSM
                base_fit = int(analysis.get("fit")) if isinstance(analysis, dict) else None
            except (TypeError, ValueError):
                base_fit = None
            if base_fit is not None and base_fit + 1 < MIN_FIT:
                reject(l, f"оценка ИИ {base_fit}/5")
                continue
            ensure_coords(l)
            osm = osm_info(l)
            sig = signals(l)
            fit = adjust_fit(analysis, sig, osm) if analysis else None
            if fit and fit[0] is not None and fit[0] < MIN_FIT:
                reject(l, f"оценка {fit[0]}/5 ниже порога {MIN_FIT}")
                continue
            info = {"cost": cst, "sig": sig, "osm": osm, "fit": fit, "key": item_key(l["id"])}
            if send_listing(l, analysis, info):
                sent += 1
                st["sent"].append(record(l))
                st["seen"][l["id"]] = today
                for i in l.get("also_ids", []):
                    st["seen"][i] = today
                track(st, l, cst)
            else:
                log("Telegram не принял сообщение: повторю в следующий запуск")
        recheck_tracked(st, ids)
    finally:  # состояние сохраняется даже при Ctrl+C
        st["sent"] = st["sent"][-400:]
        st["over"] = dict(list(st["over"].items())[-800:])
        cutoff = (date.today() - timedelta(days=150)).isoformat()
        st["tracked"] = {k: v for k, v in st["tracked"].items()
                         if v.get("first", today) >= cutoff or v.get("status") in ("i", "c")}
        save_state(st)
    log(f"отправлено: {sent}, дублей пропущено: {dups}")


LOCK_FILE = BASE / "monitor.lock"
TASK_NAME = "SalonSpaceMonitor25m"


def install_task():
    """Скрытая задача Планировщика Windows каждые 25 минут: работает на батарее, догоняет
    пропущенный запуск после включения ПК, не запускает вторую копию поверх первой."""
    if os.name != "nt":
        raise SystemExit("Автозапуск этой командой поддерживается только в Windows.")
    import subprocess
    exe = Path(sys.executable)
    pythonw = exe.with_name("pythonw.exe")
    if not pythonw.exists():
        pythonw = exe
        print("Внимание: pythonw.exe не найден, запуск может быть с консолью.")
    script = Path(__file__).resolve()
    ps = (
        f"$a = New-ScheduledTaskAction -Execute '{pythonw}' -Argument '\"{script}\" --scheduled' "
        f"-WorkingDirectory '{script.parent}'; "
        "$t = New-ScheduledTaskTrigger -Once -At (Get-Date).AddMinutes(1) "
        "-RepetitionInterval (New-TimeSpan -Minutes 25); "
        "$s = New-ScheduledTaskSettingsSet -Hidden -StartWhenAvailable -AllowStartIfOnBatteries "
        "-DontStopIfGoingOnBatteries -MultipleInstances IgnoreNew -ExecutionTimeLimit (New-TimeSpan -Minutes 40); "
        f"Register-ScheduledTask -TaskName '{TASK_NAME}' -Action $a -Trigger $t -Settings $s -Force | Out-Null"
    )
    r = subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", ps],
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode == 0:
        print(f"Задача {TASK_NAME} установлена: скрытый запуск каждые 25 минут (в т.ч. на батарее).")
        print("ПК должен быть включён; после включения пропущенный запуск выполнится сам.")
        return
    print("PowerShell не сработал, пробую schtasks:", (r.stderr or r.stdout).strip()[:200])
    cmd = ["schtasks", "/Create", "/SC", "MINUTE", "/MO", "25", "/TN", TASK_NAME,
           "/TR", f'"{pythonw}" "{script}" --scheduled', "/F", "/RL", "LIMITED"]
    result = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace")
    if result.returncode:
        raise SystemExit((result.stderr or result.stdout or "Не удалось создать задачу").strip())
    print(result.stdout.strip() or f"Задача {TASK_NAME} установлена: каждые 25 минут.")


def remove_task():
    if os.name != "nt":
        raise SystemExit("Удаление задачи поддерживается только в Windows.")
    import subprocess
    result = subprocess.run(["schtasks", "/Delete", "/TN", TASK_NAME, "/F"],
                            capture_output=True, text=True, encoding="utf-8", errors="replace")
    print((result.stdout or result.stderr).strip())


def main():
    if "--install-task" in sys.argv:
        install_task()
        return
    if "--remove-task" in sys.argv:
        remove_task()
        return
    try:
        fd = os.open(str(LOCK_FILE), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        os.write(fd, str(os.getpid()).encode("ascii"))
        os.close(fd)
    except FileExistsError:
        try:
            if time.time() - LOCK_FILE.stat().st_mtime > 3 * 3600:
                LOCK_FILE.unlink(missing_ok=True)
                return main()
        except OSError:
            pass
        log("предыдущий запуск ещё работает; этот запуск пропущен")
        return
    try:
        _main_impl()
    finally:
        try:
            LOCK_FILE.unlink(missing_ok=True)
        except OSError:
            pass


if __name__ == "__main__":
    main()
