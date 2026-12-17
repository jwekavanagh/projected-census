"""Check elaborated references including private helpers and both reduction paths."""
from collections import defaultdict
import csv
from graphlib import TopologicalSorter
import json
from pathlib import Path
from replay import require, read


def audit_graph(work, run):
    p = "ProjectedCensusFV2"
    evaluations = (work / (p+"Word.stdout")).read_text(encoding="utf8").splitlines()
    require([s for s in evaluations if s in ("true","false")]==["true"]*9, "word regressions")
    files = sorted((work/"lib/Research/Combinatorics").glob("*.olean"))
    require(len(files) == 399, "wrong project library")
    edges = defaultdict(set)
    for j in range(0, len(files), 90):
        log = run(work, f"graph{j}", ["lean", "-j1", "--run", "Graph.lean",
                  *map(str, files[j:j+90])], 1800, {})
        for line in log.read_text(encoding="utf8").splitlines():
            name, *deps = line.split("\t")
            require("sorryAx" not in deps, name)
            edges[name].update(deps)
    with (work/"declarations.tsv").open(encoding="utf8") as f:
        inventory = {r["name"]: r for r in csv.DictReader(f, delimiter="\t")}
    require(edges.keys() == inventory.keys(), "compiled declaration inventory")
    local = {n: ds & edges.keys() for n, ds in edges.items()}
    # Inductive types and constructors can be mutually recursive. Collapse
    # intermediate definitions only as far as the next theorem.
    proofs = {n for n,r in inventory.items() if r["kind"] == "proof"}
    def reach(n, stops):
        todo = list(local[n])
        seen = set()
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                if x not in stops:
                    todo.extend(local[x])
        return seen
    dag = {n: reach(n, proofs) & proofs for n in proofs}
    list(TopologicalSorter(dag).static_order())
    ids = {n:r["registry"] for n,r in inventory.items() if r["registry"] != "-"}
    registered = {}
    for n,key in ids.items():
        refs = {ids[x] for x in reach(n, ids) if x in ids and x != n}
        registered[key] = dict(name=n,dependencies=sorted(refs))
    require(len(registered)==len(ids)==3123, "registry scope")
    list(TopologicalSorter({k:r["dependencies"] for k,r in registered.items()}).static_order())
    (work/"registry.json").write_text(json.dumps(registered,sort_keys=True,indent=1)+"\n",newline="\n")
    paths = {}
    for t in ["Published.appendix","Published.witness","Published.principal",
              "Principal.selective","EventualThreshold.quantitative","ArbitraryCover.decoder",
              "CensusReview.direct","CensusReview.alternative"]:
        n = t if t.startswith("CensusReview") else p+t
        paths[t] = sorted(reach(n, set()) | {n})
    for t in ("Published.appendix","ArbitraryCover.decoder","CensusReview.alternative"):
        for n in ("RootSearch.extract_spec","Short.survival","WitnessShortening.reconstructTime"):
            require(p+n in paths[t], (t,n))
        for n in ("LayerSpec.included","Published.principal","Principal.comparison"):
            require(p+n not in paths[t], (t,n))
    for t in ("Published.appendix","CensusReview.alternative"):
        require(p+"ForcedCover.included" in paths[t], t)
    for t in ("EventualThreshold.quantitative","CensusReview.direct"):
        require(p+"LayerSpec.included" in paths[t], t)
    summary = dict(modules=len(files), declarations=len(local), proofs=len(proofs), word_tests=9,
                   registry=len(ids), proof_edges=sum(map(len,dag.values())),
                   reachable={k:len(v) for k,v in paths.items()})
    for name,data in [("paths",paths),("summary",summary),
                      ("proofs",{k:sorted(v) for k,v in dag.items()})]:
        (work/(name+".json")).write_text(json.dumps(data,sort_keys=True,ensure_ascii=False)+"\n",
                                         encoding="utf8", newline="\n")
    print(summary)
