"""Check release contents or rebuild all proof modules in an empty library."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    return json.loads(Path(path).read_text(encoding="utf8"))



def check():
    m = read("manifest.json")
    for path, digest in m["sources"].items():
        require(hashlib.sha256(Path(path).read_bytes()).hexdigest() == digest, path)
    files = {p.stem for p in Path("Research").rglob("*.lean")}
    require(len(m["order"]) == 399 and set(m["order"]) == files and
            len(m["sources"]) == 403 and all(
                f"Research/Combinatorics/{name}.lean" in m["sources"] for name in files), "scope")
    done = set()
    for name in m["order"]:
        src = Path("Research/Combinatorics", name + ".lean").read_text(encoding="utf-8-sig")
        deps = set(re.findall(r"^(?:public )?(?:meta )?import Research\.Combinatorics\.(\w+)", src, re.M))
        require(deps <= done, (name, deps - done))
        done.add(name)
    return m


def paths(packages, manifest):
    def output(*cmd):
        return subprocess.check_output(cmd, encoding="utf8").strip()
    require(sys.version_info[:3] == (3, 14, 3), "use Python 3.14.3")
    require("0b77e12952ad39077d80d8bd6b66d601f225c321" in output("lean", "--version"), "Lean revision")
    require(output("lake", "--version") == manifest["lake"], "Lake version")
    dirs = []
    for pkg in sorted(read("lake-manifest.json")["packages"], key=lambda p: p["name"]):
        path = (packages / pkg["name"]).resolve()
        require(output("git", "-C", str(path), "rev-parse", "HEAD") == pkg["rev"], path)
        require(not output("git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"), path)
        dirs.append(path / ".lake/build/lib/lean")
    return dirs


def replay(manifest, packages):
    os.environ["LEAN_NUM_THREADS"] = "1"
    deps = paths(packages, manifest)
    work = ROOT / ".lake" / "checks" / str(time.time_ns())
    out = work / "lib"
    (out / "Research/Combinatorics").mkdir(parents=True)
    print(work, flush=True)
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [out, *deps]))
    records = {}

    def run(folder, name, command, seconds, ledger):
        try:
            if os.name == "nt":
                from guard import invoke
                return invoke(folder, name, command, seconds, records)
            log = folder / (name + ".stdout")
            with log.open("xb") as stdout, (folder / (name + ".stderr")).open("xb") as stderr:
                subprocess.run(command, timeout=seconds, check=True, stdout=stdout, stderr=stderr)
            print(name, flush=True)
            return log
        except Exception:
            for f in [folder / (name + ext) for ext in [".stdout", ".stderr"]] + [folder / "guards.json"]:
                if f.exists():
                    print(f.read_text(encoding="utf8", errors="replace"), file=sys.stderr)
            raise

    (work / "manifest.json").write_bytes(Path("manifest.json").read_bytes())
    for name in manifest["order"]:
        f = Path("Research/Combinatorics", name + ".lean")
        run(work, name, ["lean", "-j1", "-o", str(out / f.with_suffix(".olean")), str(f)], 1800, records)
    run(work, "Research", ["lean", "-j1", "Research.lean"], 1800, records)

    require((work / "ProjectedCensusFV2UnaryPadded.stdout").read_text(encoding="utf8").splitlines() ==
            Path("UnaryPadded.axioms.txt").read_text(encoding="utf8").splitlines(), "supplement axioms")
    check()
    paths(packages, manifest)
    from audit import audit
    audit(work, manifest["order"], run)
    from graph import audit_graph
    audit_graph(work, run)


def main():
    os.chdir(ROOT)
    require(os.name == "nt", "Reference guard requires Windows")
    import msvcrt
    Path(".lake").mkdir(exist_ok=True)
    with open(".lake/replay.lock", "a+b") as lock:
        lock.seek(0)
        msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        replay(check(), Path(".lake/packages"))
    print("Full replay passed")


if __name__ == "__main__":
    main()
