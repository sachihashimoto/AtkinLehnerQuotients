#!/usr/bin/env python3
"""
Finds every rational point of height at most B on one committed model of
X_0(N)*, and proves none is missed. The height of a point is the largest
absolute value among its coordinates, written as coprime integers. The search
lifts points mod p to points mod higher powers of p and keeps only lifts that
can still come from a small integer point (scripts/lattice_search.gp does
this and its header explains why nothing is missed;
scripts/certified_point_search.m does the same in Magma).

Entry points:  load_models(path) -> (variable names, {N: (special_points, equations)})
               run(path, N, p, n, B) -> (special_points, points, classes, vectors tested,
                                         maximal depth, seconds)
p is a prime at which the model has no singular point mod p (otherwise run
raises), and the search starts from points mod p^n; p and n affect running
time only.  scripts/batch.py runs it over a whole models file.

Needs: cypari.  Reads data/genus<g>_models.m; finds lattice_search.gp next to this file.
Usage, from the repo root:
    python3 scripts/run_search.py data/genus5_models.m 157 7 6 1000000
"""
import os, re, sys, time
from cypari import pari
pari.allocatemem(2*10**9, silent=True)     # silent: the size message would go to stdout
def load_models(path):
    s = open(path).read()
    names = re.search(r'P<([^>]*)>', s).group(1).replace(' ', '').split(',')
    out = {}
    for m in re.finditer(r'models\[(\d+)\] := rec<.*?special_points := (\d+), curve := Curve\(P, \[(.*?)\]\) >;', s, re.S):
        out[int(m.group(1))] = (int(m.group(2)), ' '.join(m.group(3).split()))
    return names, out
def run(path, N, p, n, B):
    names, models = load_models(path)
    spec, polys = models[N]
    pari(f"vars=[{','.join(names)}]; g={len(names)}; F=[{polys}];")
    pari('read("' + os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lattice_search.gp') + '")'); pari("setupcurve()")
    t = time.time()
    r = pari(f"search({p},{n},{B})")
    return spec, [list(map(int, v)) for v in r[0]], int(r[1]), int(r[2]), int(r[3]), time.time() - t
if __name__ == "__main__":
    path, N, p, n, B = sys.argv[1], *map(int, sys.argv[2:6])
    spec, pts, ncl, ntest, box, dt = run(path, N, p, n, B)
    print(f"N={N} p={p} n={n} B={B}: {len(pts)} points (special: {spec}); classes {ncl}, vectors tested {ntest}, max depth {box}, {dt:.1f}s")
    for v in pts: print("  ", v, "height", max(map(abs, v)))
