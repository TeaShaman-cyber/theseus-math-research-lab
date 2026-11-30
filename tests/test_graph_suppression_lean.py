"""Contract for the registered standalone directed-graph proof."""
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

class GraphSuppressionLeanContract(unittest.TestCase):
    def test_registered_standalone_probe(self):
        workflow = (ROOT / ".github/workflows/lean-livestore-model.yml").read_text()
        self.assertIn("- graph-suppression", workflow)
        self.assertIn("hermes-livestore-lifecycle|graph-suppression|", workflow)
        self.assertIn("tools/research/run_standalone_lean_probe.py", workflow)
        source = (ROOT / "lean-calculator/probes/graph-suppression.lean").read_text()
        self.assertIn("import Init", source)
        for name in ("reach_iff", "deletion_reach_iff", "retained_loss_iff",
                     "retained_bottleneck_iff", "one_edge_counterexample"):
            self.assertIn(f"#print axioms {name}", source)
        self.assertNotIn("sorry", source)

    def test_registered_weighted_probe(self):
        workflow = (ROOT / ".github/workflows/lean-livestore-model.yml").read_text()
        self.assertIn("- graph-suppression-weighted", workflow)
        self.assertIn("|graph-suppression-weighted)", workflow)
        source = (ROOT / "lean-calculator/probes/graph-suppression-weighted.lean").read_text()
        self.assertIn("import Init", source)
        for name in ("affordable_iff", "deletion_affordable_iff", "shortest_iff",
                     "deletion_shortest_iff", "cheaper_edges_affordable_iff"):
            self.assertIn(f"#print axioms {name}", source)
        self.assertNotIn("sorry", source)
