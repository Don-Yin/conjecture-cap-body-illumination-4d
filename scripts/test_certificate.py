"""Check the published table and two in-memory corruptions with interval quadrature."""
import unittest
from pathlib import Path

from capbody.independent import verify_lean_data


class CertificateChecks(unittest.TestCase):
    def test_enclosures_and_negative_controls(self):
        data = (Path(__file__).resolve().parents[1] / "lean/CapBody/Numbers.lean").read_text(encoding="utf-8")
        self.assertEqual(verify_lean_data(data)["independently_enclosed_rows"], {"paperRows": 50, "gaugeRows": 73})
        first = "⟨896, 1482, 1464111,"
        self.assertEqual(data.count(first), 1)
        for replacement, reason in (("⟨896, 1482, 0,", "failed enclosure"), ("⟨897, 1482, 1464111,", "gap")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                verify_lean_data(data.replace(first, replacement, 1))


if __name__ == "__main__":
    unittest.main()
