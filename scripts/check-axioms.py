#!/usr/bin/env python3
"""Run the five axiom reports and require the complete list with only approved axioms."""
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(config["permitted_axioms"]) != allowed:
    sys.exit("Unexpected permitted axioms.")
result = subprocess.run(["lake", "env", "lean", "-j1", "Audit.lean"], cwd=root,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
print(result.stdout, end="")
result.check_returncode()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
if sorted(x for x, _ in reports) != sorted(config["theorem_names"]):
    sys.exit("Missing, repeated or unexpected axiom report.")
for theorem, listing in reports:
    bad = {name.strip() for name in listing.split(",")} - allowed
    if bad:
        sys.exit(f"{theorem} uses unexpected axioms {sorted(bad)}")
print(f"Verified the axiom lists of all {len(reports)} solutions.")
