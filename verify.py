"""Check release contents or rebuild all proof modules in an empty library."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import csv
from graphlib import TopologicalSorter
from replay import ROOT, check, require, read


def integrity():
    entries = Path("SHA256SUMS").read_text(encoding="utf8").splitlines()
    expected = {name: digest for digest, name in (line.split("  ", 1) for line in entries)}
    actual = {f.as_posix() for base in Path(".").iterdir()
              if base.name not in {".git", ".lake", "__pycache__", "SHA256SUMS"}
              for f in ([base] if base.is_file() else base.rglob("*")) if f.is_file()}
    require(len(entries) == len(expected) and actual == expected.keys(), actual ^ expected.keys())
    for name, digest in expected.items():
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest, name)
    print(f"Verified {len(entries)} file digests", flush=True)


def evidence(manifest):
    import verify_manuscript
    summary = read("summary.json")
    require(summary["word_tests"]==9, "word regressions")
    pins = Path("setup/pins.txt").read_text(encoding="utf8")
    packages = read("lake-manifest.json")["packages"]
    require(len(packages)==9 and all(
        f"{d['name']}: checking out revision '{d['rev']}'" in pins for d in packages), "setup pins")
    require(read("setup/guards.json").keys()=={"cache"}, "setup guard")
    with open("declarations.tsv", encoding="utf8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    inv = {r["name"]:r for r in rows}
    require(len(inv)==len(rows)==summary["declarations"], "inventory")
    require({r["module"] for r in rows}==set(manifest["order"]), "module coverage")
    require(summary["modules"]==399, "module count")
    for r in rows:
        require(set(r["axioms"].split(",")) <= {"-","Classical.choice","propext","Quot.sound"}, r["name"])
    verify_manuscript.correspondence(inv)
    ids = {r["registry"]:r["name"] for r in rows if r["registry"]!="-"}
    reg = read("registry.json")
    require(ids=={k:v["name"] for k,v in reg.items()} and len(reg)==summary["registry"]==3123,"registry")
    dag = {k:v["dependencies"] for k,v in reg.items()}
    require(set(TopologicalSorter(dag).static_order())==reg.keys(),"registry dependencies")
    proofs = read("proofs.json")
    names = {n for n,r in inv.items() if r["kind"]=="proof"}
    require(set(TopologicalSorter(proofs).static_order())==proofs.keys()==names,"proof dependencies")
    require(len(proofs)==summary["proofs"] and sum(map(len,proofs.values()))==summary["proof_edges"],"proof count")
    require({k:len(v) for k,v in read("paths.json").items()}==summary["reachable"],"reachability")
    guards = read("guards.json")
    expected = set(manifest["order"]) | {"Research","audit0","audit1"} | {f"graph{j}" for j in range(0,399,90)}
    require(guards.keys()==expected, "guard coverage")
    for name,g in (guards | read("setup/guards.json")).items():
        require(g["exit_code"]==0 and g["stop_reason"] is None and g["minimum_available_gib"]>=3
                and g["peak_job_commit_gib"]<5 and g["elapsed_seconds"]<=1801, name)
    for name in manifest["sources"]:
        if name.endswith(".lean"):
            require(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b",
                                  Path(name).read_text(encoding="utf8")), name)
    print(summary)


if __name__ == "__main__":
    os.chdir(ROOT)
    require(__debug__, "Run Python without optimization")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    integrity()
    evidence(check())
    subprocess.run([sys.executable,"-X","utf8","-B","-m","unittest","-v","test_v2"],check=True)
    if args.replay:
        import replay
        replay.main()
        work = max(Path(".lake/checks").iterdir(), key=lambda d:int(d.name))
        for name in ["manifest.json","declarations.tsv","registry.json","paths.json","proofs.json","summary.json"]:
            require((work/name).read_bytes()==Path(name).read_bytes(), name)
        integrity()
        print("Clean results match the v2 release inventory and dependencies.")
