#!/usr/bin/env python3
"""
Where is the obstruction c of Lemma [lem: obstruction] nonzero?
For every squarefree N allowed by Lemma [lem:supersingularbd], every d | N and every rational newform f of
level d with all Atkin-Lehner eigenvalues +1, compute |C| = #{ phi_d(w_n oo) : n | d } in E_f[2].
Expected: c != 0 exactly for the Cremona classes 65a, 185c, 265a, 481a.

Usage, from the repo root:
       python3 scripts/c_obstruction_check.py ECDATA_DIR     (same data and requirements as the other two scripts)
"""
import sys
from isogeny_height_check import *
ap, deg, cur = load(sys.argv[1]); plus = {}
for k in ap:
    fs = sqfree_factors(k[0])
    if fs and all(a_p(k, p, ap, cur) == -1 for p in fs): plus.setdefault(k[0], []).append(k[1])
ds = set()
for N in range(2, 10000):
    fs = sqfree_factors(N)
    if fs and lemma_ok(N, fs): ds |= {d for d in divisors(fs) if d in plus}
bad = [(d, c, C_order(d, cur[(d, c)])) for d in sorted(ds) for c in plus[d]]
print(len(ds), "levels d checked, largest", max(ds))
print("c != 0 at (d, Cremona class, |C|):", [b for b in bad if b[2] > 1])
