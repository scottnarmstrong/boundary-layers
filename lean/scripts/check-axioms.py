#!/usr/bin/env python3
"""Check the axioms of the main theorems in the built library.

Generate a Lean probe from the theorem manifest. Require exactly one report per
theorem, with only propext, Classical.choice and Quot.sound permitted.
Run lake build first. Exit status: 0 PASS, 1 FAIL.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from checks import AXIOMS, manifest, require

ROOT = Path(__file__).resolve().parents[1]
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\[\]]+)\]|does not depend on any axioms)")


def parse_reports(names, stdout, stderr, returncode):
    require(returncode == 0, f"Lean exited with status {returncode}")
    require(not stderr, f"unexpected Lean stderr: {stderr}")
    found = {}
    for line in stdout.removesuffix("\n").split("\n"):
        match = REPORT.fullmatch(line)
        require(match is not None, f"unexpected Lean output: {line}")
        name, raw = match.groups()
        require(name in names and name not in found, f"unexpected or duplicate report: {name}")
        axioms = raw.split(", ") if raw else []
        require(len(axioms) == len(set(axioms)) and set(axioms) <= AXIOMS,
                f"{name}: unexpected axioms {axioms}")
        found[name] = axioms
    require(set(found) == set(names), f"missing reports: {sorted(set(names) - found.keys())}")
    return found


def main():
    try:
        names = ["BoundaryLayers." + n for group in manifest(ROOT).values() for n in group]
        with tempfile.TemporaryDirectory() as tmp:
            probe = Path(tmp) / "Axioms.lean"
            probe.write_text("import BoundaryLayers\n" + "".join(f"#print axioms {n}\n" for n in names),
                             encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                                 capture_output=True, text=True)
        reports = parse_reports(names, run.stdout, run.stderr, run.returncode)
        for name in names:
            print("ok  ", name, sorted(reports[name]))
        print("check-axioms: PASS")
        return 0
    except (ValueError, OSError, TypeError, KeyError) as error:
        print(f"FAIL {error}")
        print("check-axioms: FAIL")
        return 1


if __name__ == "__main__":
    sys.exit(main())
