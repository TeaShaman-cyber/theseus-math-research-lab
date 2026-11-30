import json
from pathlib import Path
import unittest
from unittest.mock import patch

import fit


class ReplayTests(unittest.TestCase):
    def test_exact_input_uses_sha256_not_legacy_md5(self):
        meta = json.loads(Path("metadata.json").read_text())
        record = next(x for x in meta["files"] if x["key"] == "dlc.json")
        record["checksum"] = "md5:" + "0" * 32
        _, _, digest = fit.read("dlc.json", meta)
        self.assertEqual(digest, "acd317227b1ad94fe1eb827b0a0a36626488fee147baa1c3ae29d8fa263895d2")

    def test_changed_input_rejected(self):
        meta = json.loads(Path("metadata.json").read_text())
        raw = Path("dlc.json").read_bytes()
        original = Path.read_bytes
        def tampered(path):
            if path.name == "dlc.json":
                return raw.replace(b"978.53", b"978.54", 1)
            return original(path)
        with patch.object(Path, "read_bytes", tampered), self.assertRaises(ValueError):
            fit.read("dlc.json", meta)
