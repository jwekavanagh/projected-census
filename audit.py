"""Compare the safe declarations of a new build with the archived inventory."""
import csv, re
from pathlib import Path
AUDIT = """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "Research.Combinatorics.ProjectedCensus" then
      IO.println s!"PCMODULE {mod}"
      for info in data.constants do
        if info.isUnsafe then continue
        let deps ← collectAxioms info.name
        for ax in deps do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {info.name}"
        let kind := if info.isTheorem then "proof" else "other"
        IO.println s!"PCDECL {mod} {kind} {info.name} {deps}"
"""



def audit(work, modules, invoke):
    with Path("baseline.tsv").open(encoding="utf8",newline="") as f:
        ids = {r["name"]: r["registry"] for r in csv.DictReader(f, delimiter="\t")}
        f.seek(0)
        expected = {r["name"]: (r["module"], r["kind"], sorted(set(r["axioms"].split(",")) - {"-"}))
                    for r in csv.DictReader(f, delimiter="\t")}
    audit = work
    prefix = "Research.Combinatorics."
    broad = {"ProjectedCensusFV2" + t for t in ("Field", "Span", "Tower")}
    lines = []
    records = {}
    for index, group in enumerate(([m for m in modules if m not in broad],
                                   [m for m in modules if m in broad])):
        source = audit / f"Declarations{index}.lean"
        source.write_text("import Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n" + "".join(f"import {prefix}{m}\n" for m in group)
                          + AUDIT, encoding="utf-8")
        result = invoke(audit, f"audit{index}", ["lean", "-j1", str(source)], 1800, records)
        lines.extend(result.read_text(encoding="utf-8").splitlines())
    names = {line.split()[1] for line in lines if line.startswith("PCMODULE ")}
    if names != {prefix + m for m in modules}:
        raise ValueError("Module set mismatch")
    entries = {}
    for line in lines:
        if not line.startswith("PCDECL "):
            continue
        head, axioms = line.rsplit(" #[", 1)
        _, mod, kind, decl = head.split(" ", 3)
        entries[decl] = (mod.removeprefix(prefix), kind, sorted(re.findall(r"[\w.]+", axioms)))
    extra = entries.keys() - expected.keys()
    if not {"CensusReview." + n for n in ("UnaryPadded","adapt","direct","alternative")} <= extra:
        raise ValueError("Missing supplement")
    for name in extra:
        if entries[name][0] != "ProjectedCensusFV2UnaryPadded":
            raise ValueError(name)
        expected[name] = entries[name]
    if entries != expected:
        diff = sorted(n for n in entries.keys() | expected.keys() if entries.get(n) != expected.get(n))
        raise ValueError(f"Inventory mismatch ({len(diff)}): {diff[:10]}")
    for i, name in enumerate(("UnaryPadded","adapt","direct","alternative"), 1):
        ids["CensusReview."+name] = f"PCFV2-UNARY-L{i:02}"
    with (work / "declarations.tsv").open("w",encoding="utf8",newline="") as f:
        writer = csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(["module","kind","name","registry","axioms"])
        for name,(module,kind,axes) in sorted(entries.items()):
            writer.writerow([module,kind,name,ids.get(name,"-"),",".join(axes) or "-"])
    print(f"Audited {len(entries)} safe declarations including {sum(v[1]=='proof' for v in entries.values())} proofs")
