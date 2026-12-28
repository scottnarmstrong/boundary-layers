#!/usr/bin/env python3
"""Compare the elaborated definitions of the comparator files with those of the library.

check-sources.py compares the texts. A text can change its meaning if a name in it
refers to something else, so this script compares what Lean made of the texts: for
every constant of a SolutionBasic file, the type and the value must be those of the
library constant of the same name. Proofs inside of definitions may differ.
Run lake build first. Exit status: 0 PASS, 1 FAIL.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
from checks import items, lines, manifest, require, sources, statement_files, validate_comparators

ROOT = Path(__file__).resolve().parents[1]
PROBE = r"""import Lean
STATEMENTS
import Comparator.GROUP.SolutionBasic
open Lean

def library (n : Name) : Name := n.replacePrefix `BoundaryLayersComparator `BoundaryLayers

/-- Lemmas which Lean generates for proofs inside of definitions. -/
def isProof : Name → Bool
  | .str _ s => "_proof_".isPrefixOf s
  | _ => false

/-- The same term with the names of the library. -/
partial def rename (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (if isProof n then n else library n) ls)
    | .proj s i b => some (.proj (library s) i (rename b))
    | .mdata _ b => some (rename b)
    | _ => none

/-- Equal terms, or terms which the kernel identifies because they differ only in proofs. -/
def same (env : Environment) (a b : Expr) : Bool :=
  let a := rename a
  let b := rename b
  a == b || match Kernel.isDefEq env {} a b with
    | .ok r => r
    | .error _ => false

run_cmd do
  let env ← getEnv
  let mut definitions : Array Name := #[]
  let mut bad : Array Name := #[]
  for (n, c) in env.constants.toList do
    if (`BoundaryLayersComparator).isPrefixOf n && !isProof n then
      let equal := match env.find? (library n) with
        | none => false
        | some c' =>
          c.levelParams.length == c'.levelParams.length && same env c.type c'.type &&
          match c, c' with
          | .defnInfo d, .defnInfo d' => same env d.value d'.value && d.safety == d'.safety
          | .thmInfo _, .thmInfo _ => true
          | .inductInfo d, .inductInfo d' =>
            d.ctors.map library == d'.ctors && d.numParams == d'.numParams && d.numIndices == d'.numIndices
          | .ctorInfo d, .ctorInfo d' => d.numFields == d'.numFields && d.numParams == d'.numParams
          | .recInfo _, .recInfo _ => true
          | _, _ => false
      if !equal then bad := bad.push n
      if !n.isInternal && c matches .defnInfo _ | .inductInfo _ then
        definitions := definitions.push (library n)
  for n in bad do IO.println s!"different {n}"
  for n in definitions do IO.println s!"compared {n}"
"""


def parse_report(group, expected, stdout, stderr, returncode):
    """Require one line for every copied definition, and nothing else than lines of this form."""
    require(returncode == 0, f"{group}: Lean exited with status {returncode}: {stdout[-2000:]}")
    require(not stderr, f"{group}: unexpected Lean stderr: {stderr}")
    found = set()
    for line in stdout.splitlines():
        match = re.fullmatch(r"(different|compared) (\S+)", line)
        require(match is not None, f"{group}: unexpected Lean output: {line}")
        require(match[1] == "compared", f"{group}: {match[2]} differs from the library")
        found.add(match[2])
    missing = {"BoundaryLayers." + n for n in expected} - found
    require(expected and not missing, f"{group}: not compared: {sorted(missing)}")
    return len(expected)


def copied(code, group):
    text = lines(code[f"Comparator/{group}/SolutionBasic.lean"])
    sections = re.findall(r"(?ms)^section\n(.*?)\nend$", text)
    return {n for section in sections for n, _ in items(section) if n is not None}


def main():
    try:
        groups = manifest(ROOT)
        code = sources(ROOT, groups)
        validate_comparators(ROOT, groups, code)
        with tempfile.TemporaryDirectory() as tmp:
            for group in groups:
                probe = Path(tmp) / f"{group}.lean"
                statements = "\n".join("import " + f.removesuffix(".lean").replace("/", ".")
                                       for f in statement_files(group))
                probe.write_text(PROBE.replace("STATEMENTS", statements).replace("GROUP", group), encoding="utf-8")
                run = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT,
                                     capture_output=True, text=True)
                n = parse_report(group, copied(code, group), run.stdout, run.stderr, run.returncode)
                print(f"ok   {group}: {n} definitions and statements")
        print("check-terms: PASS")
        return 0
    except (ValueError, OSError, TypeError, KeyError) as error:
        print(f"FAIL {error}")
        print("check-terms: FAIL")
        return 1


if __name__ == "__main__":
    sys.exit(main())
