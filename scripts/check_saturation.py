#!/usr/bin/env python3
"""
Is a committed model of X_0^*(N) the canonical model in the saturated Hermite-form basis?

Independent recomputation: the star forms are built from newforms (for d | N and a newform F of level d with
a_p(F) = -1 for all p | d, the form sum_{m | N/d} m F(mz)), the lattice of integral q-expansions is saturated,
put in row Hermite form, and the committed equations are evaluated on the resulting q-expansions.

Usage, from the repo root:
       python3 scripts/check_saturation.py data/genus7_models.m 530 [more levels ...]
Needs cypari; it imports starforms.py and run_search.py from scripts/.
Uses 400 q-expansion terms (the Sturm bound is 176 for N = 645 and 162 for N = 530; raise L for larger levels).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from starforms import star_forms, saturated_hnf, pari
from run_search import load_models
L = 400
names, models = load_models(sys.argv[1])
for N in map(int, sys.argv[2:]):
    A = saturated_hnf(star_forms(N, L), L)
    S = [pari('(v,L)->Ser(concat([0],v),q) + O(q^(L+1))')(pari(r), L) for r in A]
    vals = pari(f"(S)->my([{','.join(names)}]=S); [{models[N][1]}]")(S)
    ok = all(int(pari('(s)->s==0')(x)) for x in vals)
    piv = [next((j + 1, a) for j, a in enumerate(row) if a) for row in A]
    print(f"N={N}: Hermite pivots (q-exponent, value) {piv}; committed equations "
          + ("vanish on the saturated Hermite basis: the committed model is the stated one" if ok
             else "do NOT vanish on the saturated Hermite basis"))
