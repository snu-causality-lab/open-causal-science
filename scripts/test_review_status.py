"""Small offline regression tests for the incremental review report."""

import csv
import hashlib
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("review-status.py").resolve()
URL = "https://example.org/article"
FIELDS = ("document sha256 reviewed model effort runner revision edition verdict scope finding "
          "sources inputs inputs_sha256").split()


class ReviewStatusTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        subprocess.run(["git", "init", "-q", self.root], check=True)
        (self.root / "docs").mkdir()
        self.doc = self.root / "guide.md"
        self.doc.write_text("A claim.\n")
        self.code = self.root / "model file.py"
        self.code.write_text("x = 1\n")
        self.source = self.root / "article"
        self.source.write_bytes(b"v1")
        h = hashlib.sha256(self.code.read_bytes()).hexdigest()
        self.row = dict(
            document=self.doc.name, sha256=hashlib.sha256(self.doc.read_bytes()).hexdigest(),
            reviewed="2027-01-01", model="model-a", effort="high", runner="tool@1",
            revision="f" * 40, edition="First edition", verdict="checked", scope="Table 1",
            finding="The entry matches.", inputs="'model file.py'",
            inputs_sha256=hashlib.sha256(f"{h}  {self.code.name}\n".encode()).hexdigest(),
            sources=URL + "#sha256=" + hashlib.sha256(self.source.read_bytes()).hexdigest(),
        )
        self.write_rows(self.row)

    def write_rows(self, *rows):
        with (self.root / "docs/fact-checks.tsv").open("w", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=FIELDS, delimiter="\t")
            writer.writeheader()
            writer.writerows(rows)

    def report(self, *args, code=0):
        result = subprocess.run([sys.executable, "-B", SCRIPT, "--repo", self.root, *args],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, code, result.stdout + result.stderr)
        return result.stdout + result.stderr

    def test_document_and_evidence(self):
        expected = f"{self.row['sha256']}\t{self.row['inputs_sha256']}\n"
        self.assertEqual(self.report("--fingerprint", self.doc.name), expected)
        self.assertIn("1 reusable", self.report("--model", "model-a", "--source", URL, self.source))
        self.doc.write_text("Revised.\n")
        self.code.write_text("x = 2\n")
        self.source.write_bytes(b"v2")
        out = self.report("--model", "model-b", "--source", URL, self.source, code=1)
        self.assertIn("changed,inputs,model,edition guide.md", out)
        self.code.unlink()
        self.assertIn("inputs", self.report(code=1))

    def test_open_and_unpinned(self):
        self.write_rows(dict(self.row, verdict="open", sources=URL))
        self.assertIn("0 reusable, 1 open", self.report())
        self.assertIn("edition guide.md", self.report("--source", URL, self.source, code=1))
        self.assertIn("unrecorded source", self.report("--source", URL + "/2", self.source, code=1))

    def test_show_one_document(self):
        (self.root / "other.MD").touch()
        out = self.report("--show", self.doc.name)
        for field in ("sha256", "reviewed", "model", "effort", "runner", "edition", "scope",
                      "finding", "sources"):
            self.assertIn(self.row[field], out)
        self.assertIn(self.code.name, out)
        self.assertNotIn("other.MD", out)
        self.assertIn("new other.MD", self.report(code=1))
        subprocess.run(["git", "-C", self.root, "add", self.doc.name], check=True)
        self.doc.unlink()
        self.assertIn("removed guide.md", self.report(code=1))
        self.report("--show", "missing.md", code=2)

    def test_invalid_table_or_path(self):
        self.report("--fingerprint", "../escape.md", code=2)
        self.write_rows(self.row, self.row)
        self.assertIn("Duplicate", self.report(code=2))
        self.write_rows(dict(self.row, sources=URL + "#sha256=bad"))
        self.assertIn("Invalid source", self.report(code=2))


if __name__ == "__main__":
    unittest.main()
