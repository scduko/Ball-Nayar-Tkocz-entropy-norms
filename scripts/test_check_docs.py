"""Regression tests for the documentation checks. Run with python3 scripts/test_check_docs.py."""
import pathlib
import tempfile
import unittest
from unittest.mock import patch

import check_docs


class DocumentationChecks(unittest.TestCase):
    def test_implicit_binders(self):
        signature = "{q : ℝ} [C q] (h : 0 < q) : P q"
        for allowed in (signature, "[C q] (h : 0 < q) : P q", "(h : 0 < q) : P q"):
            self.assertTrue(check_docs.matches_signature(allowed, signature))
        for changed in ("{extra : False} " + signature, signature.replace("[C q]", "[D q]"),
                        signature.replace("0 < q", "0 ≤ q"), signature.replace("P q", "Q q")):
            self.assertFalse(check_docs.matches_signature(changed, signature))

    def test_relative_links(self):
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            docs = root / "docs"
            docs.mkdir()
            guide = docs / "guide.md"
            guide.write_text("# Guide\n## The theorem\n")
            readme = root / "README.md"
            with patch.object(check_docs, "ROOT", root):
                readme.write_text("[Guide](docs/guide.md#the-theorem)\n")
                self.assertEqual(check_docs.check_links(), 0)
                readme.write_text("[Guide](docs/guid.md)\n[Proof](docs/guide.md#proof)\n")
                self.assertEqual(check_docs.check_links(), 2)


if __name__ == "__main__":
    unittest.main()
