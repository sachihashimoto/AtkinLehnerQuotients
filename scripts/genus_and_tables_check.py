#!/usr/bin/env python3
"""
Independent checks of the counting statements in the paper (no elliptic-curve data needed).

 1. genus of X_0^*(N) for all squarefree N, by Riemann-Hurwitz with the fixed points of the w_m;
    number of star curves of each genus 0..16     (paper: 44, 38, 39, 31, 36, 39, 27, 33 for g = 0..7)
 2. for every special hyperplane of Table [tab:all_planes]: the degrees of the CM points involved,
    from Proposition [prop:degreeexact], must sum (with multiplicity) to 2g-3
 3. the CM points of Table [tab:exceptional_cm_fibers] have the degree the fibre type requires
 4. star curves of genus 2..16 with no rational CM point      (paper: N = 923, 1007)

Needs: cypari.     Usage, from the repo root: python3 scripts/genus_and_tables_check.py
"""
from math import isqrt
from collections import Counter
from cypari import pari

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(20000)
def sqfree_factors(N):
    f, n = [], N
    for p in PR:
        if p * p > n: break
        if n % p == 0:
            n //= p; f.append(p)
            if n % p == 0: return None
    if n > 1: f.append(n)
    return f
def divisors(fs):
    ds = [1]
    for p in fs: ds += [d * p for d in ds]
    return ds
kron = lambda a, b: int(pari.kronecker(a, b))

BOUND = 200000           # all discriminants -BOUND <= D < 0 are considered
H, FD = {}, {}           # class number h(D) of the order;  (fundamental discriminant, conductor)
for d in range(3, BOUND + 1):
    if (-d) % 4 in (0, 1):
        H[-d] = int(pari.qfbclassno(-d)); c = pari.coredisc(-d, 1); FD[-d] = (int(c[0]), int(c[1]))

def eichler(D, p):                      # Eichler symbol {R/p} for the order R of discriminant D
    D0, f = FD[D]
    return 1 if f % p == 0 else kron(D0, p)
def Delta(m):                           # eq. (delta_m) of the paper
    if m == 2: return [-4, -8]
    return [-m, -4 * m] if m % 4 == 3 else [-4 * m]

def genus_star(N, fs):
    mu = n2 = n3 = 1
    for p in fs:
        mu *= p + 1; n2 *= 1 + kron(-4, p); n3 *= 1 + kron(-3, p)
    w = len(fs)
    g0 = 1 + (mu - 3 * n2 - 4 * n3 - 6 * 2**w) // 12            # genus of X_0(N)
    fixed = 0
    for m in divisors(fs):
        if m == 1: continue
        for D in Delta(m):                                        # fixed points of w_m on X_0(N)
            t = H[D]
            for p in fs:
                if m % p: t *= 1 + eichler(D, p)
            fixed += t
    x = 2 * g0 - 2 - fixed
    assert x % 2**w == 0 and (x // 2**w) % 2 == 0
    return (x // 2**w + 2) // 2

def cm_degree(N, fs, D):
    """[Q(P):Q] for P in CM-bar(R) on X_0^*(N), disc(R) = D (Prop. degreeexact); None if CM(R) is empty."""
    k = 0
    for p in fs:
        e = eichler(D, p)
        if e == -1: return None
        if e == 0: k += 1                                         # p | N/N(R)
    eps = 1 if any(D in Delta(m) for m in divisors(fs) if m > 1) else 0
    assert H[D] % 2**(k - eps) == 0
    return H[D] // 2**(k - eps)

# ---- 1. genera
G = {}
for N in range(1, 40000):
    fs = sqfree_factors(N)
    if fs is None: continue
    mu = 1.0
    for p in fs: mu *= (p + 1) / 2
    if mu > 1100: continue          # genus <= 16 forces prod (p+1)/2 <= (2^15/325)*9 = 907.4  (Remark rem:genus)
    G[N] = genus_star(N, fs)
cnt = Counter(G.values())
print("1. number of star curves by genus:", {g: cnt[g] for g in range(17)})
print("   genus 2..7 total:", sum(cnt[g] for g in range(2, 8)), " genus 5..7 total:", sum(cnt[g] for g in range(5, 8)))
for g in (2, 3, 4): print(f"   genus {g}:", sorted(N for N in G if G[N] == g))

# ---- 2. Table all_planes:  entries are D, 'c' (cusp), or (D or 'c', multiplicity)
PLANES = {
 178: [[-136, -72], [-180, -36], [-388, -40], [-292, -100], [-64, 'c']],
 183: [[-483, -75], [-408, -48]],
 246: [[-564, -36], [-264, -168], [-39, -20]],
 290: [[-1060, -180], [-64, -24], [-1240, -100]],
 310: [[-55, 'c'], [-136, -120], [-840, -15]],
 318: [[-600, -312], [-852, -372]],
 329: [[-203, 'c'], [-52, -35]],
 430: [[-220, -120], [-820, 'c'], [-260, -20]],
 455: [[-819, -195], [-595, -259]],
 510: [[-480, 'c']],
 137: [[-32, -11, -4, 'c'], [-112, -19, -11, -7], [-427, -19, (-4, 2)], [-72, (-7, 2), -4], [-112, -8, ('c', 2)]],
 311: [[-232, -123, -19]], 370: [[-340, -260, -16, 'c']], 399: [[-1995, -483, -147, -84]]}
bad = 0; nplanes = 0
for N, planes in PLANES.items():
    fs = sqfree_factors(N); g = G[N]
    for pl in planes:
        nplanes += 1; tot = 0; ds = []
        for x in pl:
            D, m = x if isinstance(x, tuple) else (x, 1)
            d = 1 if D == 'c' else cm_degree(N, fs, D)
            ds.append((D, d, m)); tot += (d or 0) * m
        ok = tot == 2 * g - 3 and all(d for _, d, _ in ds)
        bad += not ok
        print(f"2. N={N} g={g} (D, degree, mult)={ds} sum={tot} {'OK' if ok else '<<< MISMATCH, need %d' % (2*g-3)}")
print(f"   {nplanes} hyperplanes, {bad} mismatches; levels with more than one: {sum(1 for v in PLANES.values() if len(v) > 1)}")

# ---- 3. Table exceptional_cm_fibers: (N, discriminants, expected degree of each CM point)
for N, Ds, exp in [(154, [-63], 2), (154, [-28], 1), (285, [-219], 2), (285, [-15], 1), (286, [-39], 2), (286, [-220], 2),
                   (246, [-228], 1), (310, [-520], 1), (318, [-15], 1), (430, [-280], 1), (399, [-75, -483], 1)]:
    got = [cm_degree(N, sqfree_factors(N), D) for D in Ds]
    print(f"3. N={N} D={Ds} degrees={got} expected={exp} {'OK' if all(x == exp for x in got) else '<<< MISMATCH'}")

# ---- 4. curves without rational CM points (a rational CM point needs h(D) | 2^omega(N) <= 32)
SMALLH = [D for D in H if H[D] in (1, 2, 4, 8, 16, 32)]
def rational_cm(N):
    fs = sqfree_factors(N); return [D for D in SMALLH if cm_degree(N, fs, D) == 1]
none = [(N, G[N]) for N in sorted(G) if 2 <= G[N] <= 16 and not rational_cm(N)]
print("4. (N, genus) with 2 <= genus <= 16 and no rational CM point:", none)
