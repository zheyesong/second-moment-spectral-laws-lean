"""Regression tests for report freshness, audit coverage and the theorem map."""

from contextlib import redirect_stderr
import io
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import check


class ReportTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory(dir=check.ROOT)
        self.addCleanup(temp.cleanup)
        folder = Path(temp.name)
        for path in check.VERIFICATION.glob("*-status.json"):
            shutil.copyfile(path, folder / path.name)
        for module in check.CHECKS:
            name = f"{module}.lean"
            shutil.copyfile(check.VERIFICATION / name, folder / name)
        self.summary = folder / "summary.json"
        self.hashes = folder / "source-sha256.json"
        self.summary.write_text('{"build":"passed"}')
        self.hashes.write_text('{}')
        verification = patch.object(check, "VERIFICATION", folder)
        verification.start()
        self.addCleanup(verification.stop)

    def test_failed_build_invalidates_previous_success(self):
        failure = subprocess.CompletedProcess(["lake", "build"], 1, "build failed")
        with patch.object(check.subprocess, "run", return_value=failure) as run:
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as exit_info:
                check.main()
        self.assertEqual(exit_info.exception.code, 1)
        self.assertEqual(run.call_args.args[0], ["lake", "build"])
        self.assertFalse(self.summary.exists())
        self.assertFalse(self.hashes.exists())

    def test_missing_input_invalidates_previous_success(self):
        (check.VERIFICATION / "ArxivCore.lean").unlink()
        with self.assertRaises(FileNotFoundError):
            check.main()
        self.assertFalse(self.summary.exists())
        self.assertFalse(self.hashes.exists())


class AuditTests(unittest.TestCase):
    def test_duplicate_result_does_not_mask_missing_declaration(self):
        with self.assertRaises(SystemExit):
            check.check_axioms("'A' does not depend on any axioms\n" * 2, ["A", "B"])

    def test_multiline_dependencies(self):
        log = "'A' depends on axioms: [propext,\n Quot.sound]\n"
        self.assertEqual(check.check_axioms(log, ["A"]), {"propext", "Quot.sound"})
        for name in ("sorryAx", "ExtraAxiom"):
            with self.subTest(name=name), self.assertRaises(SystemExit):
                check.check_axioms(log.replace("Quot.sound", name), ["A"])

    def test_every_mapped_declaration_has_a_check(self):
        doc = (check.ROOT / "docs/ARXIV_2611_25547.md").read_text(encoding="utf-8")
        mapped = []
        for line in doc.splitlines():
            if line.startswith("| ") and "| `EllipticLaw" in line:
                _, _, namespace, names, _ = line.split("|")
                for name in re.findall(r"`([\w.]+)`", names):
                    mapped.append(namespace.strip(" `") + "." + name)
        core = (check.VERIFICATION / "ArxivCore.lean").read_text(encoding="utf-8")
        self.assertTrue(mapped)
        self.assertCountEqual(mapped, re.findall(r"^#check (\S+)$", core, re.M))
