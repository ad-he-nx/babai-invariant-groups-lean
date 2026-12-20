#!/usr/bin/env python3
"""Check the inventory, import closure, pins and declaration lists before a build.

With --registry PATH, use an existing checkout of PalomarSubmission (PyYAML
required) to run the registry's metadata and Comparator configuration readers.
"""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
FOLDERS = ("Babai",)
EXPECTED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", type=Path, help="trusted PalomarSubmission checkout")
    args = parser.parse_args()
    with (ROOT / "provenance/sources.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    files = {f.relative_to(ROOT).as_posix(): f
             for d in FOLDERS for f in (ROOT / d).rglob("*.lean")}
    files["Babai.lean"] = ROOT / "Babai.lean"
    imported = set(files)
    require(len(rows) == len(imported) == 17 and {r["file"] for r in rows} == imported,
            "The inventory does not match the imported Lean files.")
    for row in rows:
        path = row["file"]
        digest = sha256(files[path].read_bytes()).hexdigest()
        require(row["project_sha256"] == digest, f"Source hash mismatch for {path}")
        require(bool(re.fullmatch("[0-9a-f]{64}", row["input_sha256"])), path)
        require((row["input_sha256"] == digest) == (row["change"] == "unchanged"), path)
        require(row["change"] in {"unchanged", "module", "module-api"}, path)

    config = json.loads((ROOT / "comparator.json").read_text())
    require(set(config["permitted_axioms"]) == EXPECTED, "Unexpected axiom policy.")
    require(not config["definition_names"], "Unexpected definition holes.")
    names = config["theorem_names"]
    require(len(set(names)) == len(names) == 5, "Expected five unique theorem names.")
    challenge = config["challenge_module"]
    solution = config["solution_module"]
    require(challenge != solution, "Comparator needs two distinct modules.")
    for stem in (challenge, solution, "Audit"):
        files[stem + ".lean"] = ROOT / (stem + ".lean")
    texts = {name[:-5].replace("/", "."): f.read_text(encoding="utf-8")
             for name, f in files.items()}
    for stem in (challenge, solution):
        main_block = texts[stem].split("namespace BabaiPalomar", 1)[-1]
        declared = re.findall(r"^theorem\s+(\w+)\b", main_block, re.M)
        require(["BabaiPalomar." + n for n in declared] == names,
                f"Declaration list mismatch in {stem}")
    require(re.findall(r"^#print axioms (\S+)", texts["Audit"], re.M) == names,
            "Audit.lean must cover the selected theorems.")
    require(len(re.findall(r"^\s*sorry\s*$", texts[challenge], re.M)) == len(names),
            "Check challenge holes.")
    queue = [solution]
    closure = set()
    while queue:
        mod = queue.pop()
        if mod in closure:
            continue
        require(mod in texts, f"Missing local import {mod}")
        closure.add(mod)
        body = texts[mod]
        require(not re.search(r"\b(?:sorry|native_decide|sorryAx|ofReduceBool)\b", body)
                and not re.search(r"^\s*(?:axiom|admit|unsafe)\b", body, re.M),
                f"Inspect the proof source in {mod}.")
        for dep in re.findall(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)",
                              body, re.M):
            if dep.split(".")[0] not in {"Mathlib", "Lean", "Init", "Std", "Batteries"}:
                queue.append(dep)
    require(closure == set(texts) - {challenge, "Audit"}, "Unexpected solution dependencies.")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text())
    require(manifest["name"] == lake["name"], "Package names differ.")
    pins = {d["name"]: d["rev"] for d in manifest["packages"]}
    require(all(re.fullmatch("[0-9a-f]{40}", rev) for rev in pins.values()),
            "Dependencies must use commit pins.")
    require(pins["mathlib"] == lake["require"][0]["rev"], "Mathlib pins differ.")
    print(f"{len(rows)} imported files match. {len(closure)} solution modules, "
          f"{len(names)} comparisons and {len(pins)} dependency pins.")

    if args.registry:
        checkout = args.registry.resolve()
        sys.path[:0] = [str(checkout), str(checkout / "scripts")]
        from scripts.submission_contract import load_formalization_metadata
        from scripts.verify_submission import load_comparator_config
        meta = load_formalization_metadata(ROOT / "formalization.yaml")
        require(config == load_comparator_config(ROOT / "comparator.json"),
                "Comparator configuration differs.")
        entries = meta["alignment"]["statements"]
        require([entry["lean"] for entry in entries] == names, "Metadata statements differ.")
        require(all(e["module"] == solution for e in entries), "Wrong alignment module.")
        require(set(meta["status"]["axioms"]) == EXPECTED, "Metadata axioms differ.")
        print("Palomar metadata and Comparator configuration passed the registry readers.")


if __name__ == "__main__":
    main()
