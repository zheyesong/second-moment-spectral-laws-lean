#!/usr/bin/env python3
"""Build EllipticLaw and report machine-checked results for this run only."""

from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
VERIFICATION = ROOT / "verification"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKS = {
    "MainStatements": "statements.log",
    "Section3Core": "section3-core.log",
    "Section4Core": "section4-core.log",
    "Section5Core": "section5-core.log",
    "AbstractBridgeCore": "abstract-bridge-core.log",
    "ArxivCore": "arxiv-core.log",
    "LoadedModules": "loaded-modules.log",
}


def library_sources():
    return [ROOT / "EllipticLaw.lean", *sorted((ROOT / "EllipticLaw").rglob("*.lean"))]


def project_source_hashes():
    paths = library_sources()
    paths.extend(VERIFICATION / f"{name}.lean" for name in CHECKS)
    paths.extend(sorted(VERIFICATION.glob("*-status.json")))
    paths.extend(sorted(VERIFICATION.glob("*-statement-review.json")))
    paths.extend(ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "scripts/check.py",
        "README.md", "LICENSE", "docs/ARXIV_2611_25547.md", "verification/README.md",
        "verification/section3-notes.json", "pdf/second-moment-spectral-laws.pdf",
    ))
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def source_declarations():
    """Index the library's one-namespace files. LoadedModules checks the actual environment."""
    declarations = []
    theorems = []
    for path in library_sources():
        source = re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.S)
        source = re.sub(r"--[^\n]*", "", source)
        prohibited = re.search(
            r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b"
            r"|\bdebug\.skipKernel(?:TC|TypeChecker)\b", source)
        if prohibited:
            sys.exit(f"Prohibited proof bypass in {path}: {prohibited.group(0)}")
        if path == ROOT / "EllipticLaw.lean":
            continue
        namespaces = re.findall(r"^namespace\s+([\w.]+)", source, re.M)
        if len(namespaces) != 1:
            sys.exit(f"Expected one namespace in {path}")
        for kind, name in re.findall(
            r"\b(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z_][A-Za-z_0-9.]*)",
            source,
        ):
            qualified = f"{namespaces[0]}.{name}"
            declarations.append(qualified)
            if kind in {"theorem", "lemma"}:
                theorems.append(qualified)
    if not declarations or len(set(declarations)) != len(declarations):
        sys.exit("The named declaration index is empty or contains duplicates.")
    return declarations, theorems


def check_indexes(declarations, theorems):
    """Check counts and references in the earlier manuscript's indexes."""
    for group, file, prefix, completion in (
        ("Section4", "section4-status.json", "section4_", "full_section_4_proved"),
        ("Section5", "section5-status.json", "section5_", "full_section_5_proved"),
        ("Abstract", "abstract-bridge-status.json", "", None),
    ):
        status = json.loads((VERIFICATION / file).read_bytes())
        paths = list((ROOT / "EllipticLaw" / group).glob("*.lean"))
        namespace = f"EllipticLaw.{group}."
        counts = {
            "modules": len(paths),
            "source_lines": sum(len(p.read_bytes().splitlines()) for p in paths),
            "proved_theorems": sum(name.startswith(namespace) for name in theorems),
        }
        for key, count in counts.items():
            if status[prefix + key] != count:
                sys.exit(f"Outdated {prefix + key} in {file}, found {count}")
        if completion and status[completion] and status["remaining"]:
            sys.exit(f"Inconsistent completion and remaining items in {file}")
        for result in status["proved"]:
            for entry in result["entry_points"]:
                if namespace + entry not in declarations:
                    sys.exit(f"Unknown entry point in {file}: {entry}")


def run(command, logfile):
    result = subprocess.run(command, cwd=ROOT, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (VERIFICATION / logfile).write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        sys.exit(result.returncode)
    return result.stdout


def check_axioms(output, declarations):
    reports = re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output, re.M)
    if Counter(name for name, _ in reports) != Counter(declarations):
        sys.exit("Expected exactly one Lean axiom report for each named declaration.")
    axioms = {a.strip() for _, deps in reports for a in deps.split(",") if a.strip()}
    if axioms - ALLOWED or "sorryAx" in output:
        sys.exit(f"Unexpected axiom dependencies: {sorted(axioms - ALLOWED)}")
    return axioms


def write_report(path, data):
    """Replace the destination only after the complete JSON file is closed."""
    with NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as temp:
        temp.write(json.dumps(data, indent=2) + "\n")
    Path(temp.name).replace(path)


def main():
    # Invalidate both previous reports before any input reads, checks or builds.
    summary = VERIFICATION / "summary.json"
    hashes = VERIFICATION / "source-sha256.json"
    summary.unlink(missing_ok=True)
    hashes.unlink(missing_ok=True)
    initial = project_source_hashes()
    declarations, theorems = source_declarations()
    names = set(declarations)
    check_indexes(names, theorems)

    build = run(["lake", "build"], "build.log")
    for module, log in CHECKS.items():
        run(["lake", "env", "lean", f"verification/{module}.lean"], log)
    coverage = (VERIFICATION / CHECKS["LoadedModules"]).read_text(encoding="utf-8")
    counts = re.search(r"Checked (\d+) constants in (\d+) loaded modules\.", coverage)
    if not counts:
        sys.exit("Lean did not report the loaded library coverage.")
    constants, modules = map(int, counts.groups())
    if modules != len(library_sources()) or constants < len(names):
        sys.exit("Incomplete library coverage.")
    core = (VERIFICATION / "ArxivCore.lean").read_text(encoding="utf-8")
    entries = re.findall(r"^#check (EllipticLaw\.[\w.]+)$", core, re.M)
    if not entries or set(entries) - names:
        sys.exit("Missing or unaudited arXiv entry points.")

    audit = VERIFICATION / "Audit.lean"
    audit.write_text(
        "module\n\nimport EllipticLaw\n\n" +
        "".join(f"#print axioms {name}\n" for name in declarations), encoding="utf-8")
    output = run(["lake", "env", "lean", "verification/Audit.lean"], "axioms.log")
    axioms = check_axioms(output, declarations)
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    report = {
        "public_paper": "https://arxiv.org/abs/2611.25547v1",
        "public_paper_theorem_map": "docs/ARXIV_2611_25547.md",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "build": "passed",
        "build_warnings": len(re.findall(r"^warning:", build, re.M)),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "project_modules": modules - 1,
        "loaded_modules_including_root": modules,
        "checked_constants": constants,
        "verification_logs": CHECKS,
        "arxiv_checked_declarations": entries,
        "audited_declarations": len(declarations),
        "proved_theorems": len(theorems),
        "axioms": sorted(axioms),
        "sorryAx": "sorryAx" in axioms,
        "custom_axioms": bool(axioms - ALLOWED),
        "source_hash_manifest": "verification/source-sha256.json",
    }
    if project_source_hashes() != initial:
        sys.exit("Project inputs changed during verification. Rerun on the final sources.")
    report["sources_unchanged_during_verification"] = True
    write_report(hashes, initial)
    write_report(summary, report)

    print(f"Build passed with {report['build_warnings']} warnings.")
    print(f"Checked {constants} constants in {modules} modules including the root.")
    print(f"Checked {len(entries)} arXiv entry points and audited {len(declarations)} "
          f"named declarations, including {len(theorems)} proved theorems.")
    print("Axioms found: " + ", ".join(sorted(axioms)))
    print("See verification/summary.json and verification/loaded-modules.log.")


if __name__ == "__main__":
    main()
