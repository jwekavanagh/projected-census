"""Materialize the lockfile and external cache in a fresh Windows extraction."""
import os
import sys
from pathlib import Path
import guard
from replay import ROOT, check, paths, require

os.chdir(ROOT)
manifest = check()
packages = Path(".lake/packages")
cache = ROOT / ".lake/fresh-cache"
require(not packages.exists() and not cache.exists(), "Use a fresh extraction")
os.environ.update(LEAN_NUM_THREADS="1", MATHLIB_CACHE_DIR=str(cache))
work = ROOT / ".lake/setup"
work.mkdir(parents=True)
try:
    guard.invoke(work, "cache", ["lake","exe","cache","get"], 1800, {})
except Exception:
    for f in work.iterdir():
        print(f.read_text(encoding="utf8",errors="replace"), file=sys.stderr)
    raise
paths(packages, manifest)
check()
