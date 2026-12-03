"""Registration and axiom-report contract for the standalone command model."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class RateLimitedLeanContract(unittest.TestCase):
    def test_registered_probe(self):
        workflow = (ROOT / ".github/workflows/lean-livestore-model.yml").read_text()
        self.assertIn("- rate-limited-command", workflow)
        self.assertRegex(workflow, r"(?m)^\s+rate-limited-command\|[^\n]+\)\n\s+printf .*ELABORATES")

    def test_axiom_report_covers_all_theorems(self):
        source = (ROOT / "lean-calculator/probes/rate-limited-command.lean").read_text()
        theorems = set(re.findall(r"(?m)^theorem (\w+)", source))
        reports = set(re.findall(r"(?m)^#print axioms (\w+)", source))
        self.assertTrue({"compose", "variationExact", "runArrivalIff",
                         "nearestFeasible", "quantizationCounterexample",
                         "decreasingCommandCounterexample"} <= theorems)
        self.assertEqual(theorems, reports)
        self.assertNotRegex(source, r"\b(?:sorry|admit|axiom)\b")
