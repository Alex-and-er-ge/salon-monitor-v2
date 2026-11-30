import importlib.util
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("monitor_updated.py")
spec = importlib.util.spec_from_file_location("monitor_updated", SCRIPT)
monitor = importlib.util.module_from_spec(spec)
spec.loader.exec_module(monitor)


class OfferClassificationTests(unittest.TestCase):
    def test_chair_rental(self):
        item = {"title": "Wynajem fotela fryzjerskiego", "text": "Wynajmę fotel fryzjerski",
                "location": "Gdańsk", "price": 6000}
        self.assertEqual(monitor.classify_offer(item), "chair")
        self.assertTrue(monitor.passes(item, strict=True))

    def test_mall_any_floor(self):
        item = {"title": "Lokal usługowy w Galerii Bałtyckiej", "text": "Piętro 2",
                "location": "Gdańsk", "floor": "2", "price": 4500, "area": 20}
        self.assertEqual(monitor.classify_offer(item), "mall")
        self.assertTrue(monitor.passes(item, strict=True))

    def test_non_mall_upper_floor_rejected(self):
        item = {"title": "Lokal usługowy", "text": "Lokal do wynajęcia",
                "location": "Gdańsk", "floor": "2", "price": 3000, "area": 20}
        self.assertEqual(monitor.classify_offer(item), "street")
        self.assertFalse(monitor.passes(item, strict=True))

    def test_ground_floor_under_budget(self):
        item = {"title": "Lokal usługowy parter", "text": "Lokal do wynajęcia",
                "location": "Gdańsk", "floor": "parter", "price": 4400, "area": 15}
        self.assertTrue(monitor.passes(item, strict=True))

    def test_freshness_prefers_newer_publication_or_refresh(self):
        from datetime import date
        old = {"created": date(2026, 11, 20), "posted": date(2026, 11, 20)}
        refreshed = {"created": date(2026, 11, 10), "posted": date(2026, 11, 29)}
        unknown = {"title": "No date"}
        ordered = sorted([old, unknown, refreshed], key=monitor.freshness_date, reverse=True)
        self.assertEqual(ordered, [refreshed, old, unknown])


if __name__ == "__main__":
    unittest.main()
