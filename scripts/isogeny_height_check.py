#!/usr/bin/env python3
"""
Finite check used in the proof of Proposition [prop: triple cover classification]
(Manin-constant route).

For every triple (N, d, f) allowed by Lemma [lem:supersingularbd] put
    T = E_f,      D = deg(pi_f') = deg(phi_d)/2^omega(d) * prod (l+1+a_l)   if d != N,
    T = E_f^C,    D = delta_f = |C| deg(phi_N)/2^omega(N)                    if d  = N.
A triple cover hidden behind an isogeny mu : E -> T needs D = 3m with m = deg(mu) > 1 and
(by Lemma [lem: manin] with Manin constant 1, when T = E_f)  mu^* omega_T = +-omega_E,  i.e.
    covol(Lambda_E) = m * covol(Lambda_T)   <=>   h_Faltings(E) = h_Faltings(T) - (1/2) log m.
The script lists, for each triple with 3 | D and D > 3, whether the isogeny class contains a
curve E other than T with a cyclic isogeny of degree m to T, and if so the Faltings height
difference h(E) - h(T).  A hidden cover would need  -(1/2) log m  when T = E_f.  When
T = E_f^C only  covol(Lambda_E) / covol(Lambda_T)  in  { m/u^2 : u | m }  is known, so the
'needed' column then lists  -(1/2) log(m/u^2)  for every u | m.

Usage, from the repo root:
       python3 scripts/isogeny_height_check.py ECDATA_DIR     (same data files as star_period_certificates.py)
Class labels are Cremona's. Cross-check the flagged rows against the LMFDB.
"""
import sys
from math import log
from fractions import Fraction as Fr
from star_period_certificates import *

def C_order(d, ainvs):
    """|C| for the optimal curve of level d: image of n -> phi_d(w_n oo) in E_f[2]."""
    pari(f"E=ellinit({ainvs}); [M,X]=msfromell(E); LE=X[3];")
    pts = set()
    for n in divisors(sqfree_factors(d)):
        v = pari(f"ev({Fr(1, d // n) if n < d else 0})")
        pts.add((Fr(str(v[0])) % 1, Fr(str(v[1])) % 1))
    assert all(2 * x % 1 == 0 and 2 * y % 1 == 0 for x, y in pts)
    return len(pts)          # C is a group, so the number of distinct points is |C|

def target_index(C, k, label):
    """Index j of T = E_f/C in IS[1], for IS = ellisomat(E) with E = E_f set in PARI."""
    tors2 = int(pari("2^#select(x -> x % 2 == 0, elltors(E)[2])"))     # #E_f(Q)[2]
    if C == 1 or C == tors2 == 4:
        return 1             # C = 0, or C = E_f[2] and E_f/E_f[2] is isomorphic to E_f
    if C == tors2 == 2:      # C is the only rational subgroup of order 2, so one 2-isogeny
        js = [j for j in range(1, k + 1) if int(pari(f"IS[2][1,{j}]")) == 2]
        if len(js) == 1: return js[0]
    raise ValueError(f"{label}: cannot identify E_f/C with |C| = {C} and #E_f(Q)[2] = {tors2}")

if __name__ == "__main__":
    ap, deg, cur = load(sys.argv[1])
    plus = {}
    for k in ap:
        fs = sqfree_factors(k[0])
        if fs and all(a_p(k, p, ap, cur) == -1 for p in fs): plus.setdefault(k[0], []).append(k[1])
    stats = dict(total=0, div3=0, trivial_class=0, no_isogeny=0, flagged=0); cne0 = []
    print("N,d,class,target,D,m,cyclic_degrees_from_T,flag,height_diffs_of_degree_m_curves,needed")
    for N in range(2, 10000):
        fs = sqfree_factors(N)
        if not fs or not lemma_ok(N, fs): continue
        for d in sorted(divisors(fs)):
            if d == 1 or d not in plus: continue
            for c in plus[d]:
                n = Fr(deg[(d, c)], 2 ** len(sqfree_factors(d)))
                for l in fs:
                    if d % l: n *= l + 1 + a_p((d, c), l, ap, cur)
                stats["total"] += 1; target = "E_f"
                if d == N:
                    C = C_order(d, cur[(d, c)]); n *= C
                    if C > 1: target = "E_f^C"; cne0.append((N, c, C, str(n)))
                assert n.denominator == 1
                if n % 3 or n <= 3: continue
                stats["div3"] += 1; m = int(n) // 3
                pari(f"E=ellinit({cur[(d, c)]}); IS=ellisomat(E);")
                k = int(pari("#IS[1]"))
                t = target_index(C, k, f"{d}{c}") if target == "E_f^C" else 1     # IS[1][1] is E_f
                degs = [int(pari(f"IS[2][{t},{j}]")) for j in range(1, k + 1)]
                hd = [round(float(pari(f"ellheight(ellminimalmodel(ellinit(IS[1][{j}][1]))) - ellheight(ellminimalmodel(ellinit(IS[1][{t}][1])))")), 4)
                      for j in range(1, k + 1) if degs[j - 1] == m and j != t]
                flag = "TRIVIAL_CLASS" if k == 1 else ("NO_ISOGENY_OF_DEGREE_m" if not hd else "CHECK_HEIGHT")
                stats[{"TRIVIAL_CLASS": "trivial_class", "NO_ISOGENY_OF_DEGREE_m": "no_isogeny", "CHECK_HEIGHT": "flagged"}[flag]] += 1
                us = [1] if target == "E_f" else [u for u in range(1, m + 1) if m % u == 0]
                needed = ' '.join(str(round(-0.5 * log(m / u**2), 4)) for u in us) if hd else ''
                print(f"{N},{d},{c},{target},{n},{m},{' '.join(map(str, degs))},{flag},{' '.join(map(str, hd))},{needed}", flush=True)
    print("#", stats, file=sys.stderr); print("# d = N with c != 0 (N, class, |C|, delta_f):", cne0, file=sys.stderr)
