"""Finite edge cases and counterexamples to the superseded proof instructions."""
from math import isqrt
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


def remainder(p,q):
    while p.bit_length() >= q.bit_length():
        p ^= q << (p.bit_length()-q.bit_length())
    return p


def moduli(b,first):
    return [p for p in range(1<<b,2<<b) if all(
        remainder(p,q) for d in range(first,b//2+1) for q in range(1<<d,2<<d))]


class Regression(unittest.TestCase):
    def test_unit_excludes_every_candidate(self):
        for b in range(1,9):
            self.assertEqual(moduli(b,0),[])

    def test_positive_degree_factor_counts(self):
        self.assertEqual([len(moduli(b,1)) for b in range(1,9)], [2,1,2,3,6,9,18,30])

    def test_sweep_does_not_stop_at_noise(self):
        for good in range(1,7):
            trials = [["10"] if r==good else ["01"] for r in range(1,7)]
            self.assertIn("10",sum(trials,[]))
            if good>1:
                self.assertNotIn("10",trials[0])

    def test_branch_boundary_and_omission(self):
        for r in range(1,20):
            q=2**r
            cap=isqrt(isqrt(q))
            if r==7: self.assertEqual(cap,3)
            self.assertLess(cap,q)
            self.assertLessEqual(cap**4,q)
            self.assertGreater((cap+1)**4,q)
            for m in [q*q-1,q*q,q*q+1]:
                self.assertEqual(q*q>=m, m!=q*q+1)

    def test_short_group(self):
        for q in [2,4,8]:
            for k in range(q+1):
                for live in combinations(range(q),k):
                    for erased in range(q):
                        if k==1 and erased in live:
                            continue
                        self.assertEqual(bool(set(live)-{erased}),bool(live))

    def test_unique_census(self):
        for occupied in combinations(range(1,9),5):
            for d in range(1,6):
                cut=occupied[d-1]
                self.assertEqual(list(combinations([i for i in occupied if i<=cut],d)),[occupied[:d]])

    def test_greedy_with_duplicate_records(self):
        for rows in product(list(combinations(range(4),2)),repeat=3):
            rest=list(rows)
            chosen=[]
            while rest:
                label=max(range(4), key=lambda i:sum(i in r for r in rest))
                chosen.append(label)
                left=[r for r in rest if label not in r]
                self.assertLessEqual(2*len(left),len(rest))
                rest=left
            self.assertTrue(all(set(r)&set(chosen) for r in rows))
            self.assertEqual(len(chosen),len(set(chosen)))

    def test_selector_cutoff(self):
        pairs=list(combinations(range(4),2))
        for y in product([0,1],repeat=4):
            for choices in product([0,1],repeat=len(pairs)):
                score=[0]*4
                for (i,j),c in zip(pairs,choices):
                    winner=(i,j)[c] if y[i]==y[j] else (i if y[i] else j)
                    score[winner]+=1
                order=sorted(range(4),key=score.__getitem__,reverse=True)
                self.assertEqual([y[i] for i in order], sorted(y,reverse=True))

    def test_render_roundtrip(self):
        with tempfile.TemporaryDirectory() as folder:
            d=Path(folder)
            for f in ("render.py","manuscript.txt"):
                (d/f).write_bytes(Path(f).read_bytes())
            subprocess.run([sys.executable,"-X","utf8","-B",str(d/"render.py")],check=True)
            f="Projected-Census-v2.html"
            self.assertEqual((d/f).read_bytes(),Path(f).read_bytes())

