#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Audit.zero_coeffs
Audit.scale_foci
Audit.extra_distance
Audit.eliminate
Audit.affine_hits
Audit.three_hits
Audit.profile_size
Audit.incidence'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(not set(s.split(", ")) <= standard for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ("zero_coeffs", "a = 0 ∧ b = 0 ∧ c = 0", "a = 0 ∧ b = 0 ∧ c = 1"),
    ("scale_foci", "2*L*x = L^2-1-2*m ∧", "2*L*x = L^2-1-m ∧"),
    ("extra_distance", "d*(2*L*y)", "d*(2*L*y) + 1"),
    ("eliminate", "A^2 + (d*(L^2-1))^2", "A^2 - (d*(L^2-1))^2"),
    ("affine_hits", "d = 0 ∧ A = 0 ∧ B = 0", "d = 0 ∧ A = 0 ∧ B = 1"),
    ("three_hits", "c = L ∧ k = 1", "c = L ∧ k = -1"),
    ("profile_size", "d^2 ≤ 2*(d*(q-1))*(m+1)", "d^2 ≤ (d*(q-1))*(m+1)"),
    ("incidence", "d^2*u ≤ 8*N*D", "d^2*u ≤ 4*N*D"),
]:
    if source.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
