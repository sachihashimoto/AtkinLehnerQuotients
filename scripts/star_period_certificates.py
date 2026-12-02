#!/usr/bin/env python3
"""
Certificates for Lemma [lem: optimal](c): surjectivity of the period map

    P : Gamma_0^*(N) -> H_1(E_f, Z),   P(gamma) = sum_{m | N/d} phi_{d,*}{oo, m*gamma(oo)}

for every triple (N, d, f) with N squarefree, d | N, d != N, f a rational newform of
level d with all Atkin-Lehner eigenvalues +1, N allowed by Lemma [lem:supersingularbd],
and 3 | deg(pi_f'),  deg(pi_f') = deg(phi_d)/2^omega(d) * prod_{l | N/d} (l+1+a_l(f)).

Output (CSV on stdout): N, d, Cremona class, deg(pi_f'), status, r1, r2
  status = SURJECTIVE : r1, r2 are cusps gamma_i(oo), gamma_i in Gamma_0^*(N), with
                        det(P(gamma_1), P(gamma_2)) = +-1 in a Z-basis of H_1(E_f, Z).
                        Since im(P) is contained in H_1(E_f,Z), this proves mu_f is an isomorphism.
  status = INDEX>=k   : no certificate found; sampled lattice has index k (needs a closer look).
A cusp a/c' lies in (w_n Gamma_0(N))(oo) iff c' = (N/n)*c with gcd(a,c') = gcd(c,n) = 1.

Needs: cypari and three files from https://github.com/JohnCremona/ecdata
       (aplist/aplist.00000-09999, degphi/degphi.00000-09999, allcurves/allcurves.00000-09999);
       scripts/run_all.sh fetches them from a fixed commit into outputs/revision/ecdata.
Usage, from the repo root:
       python3 scripts/star_period_certificates.py ECDATA_DIR [--all]     (--all: do not require 3 | degree)
A saved run is data/certificates/period_certificates.csv (stderr: period_certificates.log).
Coordinates on H_1(E_f,Z) are those of PARI's msfromell (third component); cross-check in Magma.
"""
import sys, random
from fractions import Fraction as Fr
from math import gcd, isqrt
from itertools import combinations
from cypari import pari
pari.allocatemem(2 * 10**9, silent=True)     # silent: the size message would go to stdout
pari("ev(r)= [mseval(M,LE[,1],[oo,r]), mseval(M,LE[,2],[oo,r])]~;")
pari("PP(r,ms)= my(s=[0,0]~); for(i=1,#ms, s+=ev(ms[i]*r)); s;")

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(10000)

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

def load(ecd):
    P25 = PR[:25]; ap, deg, cur = {}, {}, {}
    for line in open(f"{ecd}/aplist.00000-09999"):
        t = line.split(); ap[(int(t[0]), t[1])] = dict(zip(P25, t[2:]))
    for line in open(f"{ecd}/degphi.00000-09999"):
        t = line.split(); deg[(int(t[0]), t[1])] = int(t[3])
    for line in open(f"{ecd}/allcurves.00000-09999"):
        t = line.split()
        if t[2] == "1": cur[(int(t[0]), t[1])] = t[3]       # Gamma_0(N)-optimal curve (true for squarefree N)
    return ap, deg, cur

def a_p(k, p, ap, cur):
    if p < 100 and ap[k][p] not in "+-": return int(ap[k][p])
    return int(pari.ellap(pari.ellinit(pari(cur[k])), p))    # bad p: a_p = -w_p

def lemma_ok(N, fs):
    mu = Fr(1)
    for q in fs: mu *= Fr(q + 1, 2)
    return all(mu <= Fr(12 * (3 * (p + 1)**2 - 1), p - 1) for p in PR[:40] if N % p)

def certificate(N, d, ainvs, K=3, S=80, seed=1):
    rnd = random.Random(seed)
    pari(f"E=ellinit({ainvs}); [M,X]=msfromell(E); LE=X[3];")
    fs = sqfree_factors(N); ms = [m for m in divisors(fs) if (N // d) % m == 0]
    vecs = []
    for n in divisors(fs):
        for k in range(1, K + 1):
            if gcd(k, n) > 1: continue
            cc = (N // n) * k
            A = {a for a in range(0, min(cc, 12)) if gcd(a, cc) == 1}
            A |= {a for a in (rnd.randrange(cc) for _ in range(S)) if gcd(a, cc) == 1}
            for a in sorted(A):
                v = pari(f"PP({a}/{cc},{ms})")
                vecs.append((Fr(str(v[0])), Fr(str(v[1])), f"{a}/{cc}"))
    assert all(x.denominator == 1 and y.denominator == 1 for x, y, _ in vecs), "P not integral?!"
    best = 0
    for (x1, y1, r1), (x2, y2, r2) in combinations(vecs, 2):
        dt = abs(x1 * y2 - x2 * y1)
        if dt == 1: return "SURJECTIVE", r1, r2
        best = gcd(best, int(dt))
    return f"INDEX>={best}", "", ""

if __name__ == "__main__":
    ap, deg, cur = load(sys.argv[1]); allflag = "--all" in sys.argv
    plus = {}
    for k in ap:
        fs = sqfree_factors(k[0])
        if fs and all(a_p(k, p, ap, cur) == -1 for p in fs): plus.setdefault(k[0], []).append(k[1])
    print("N,d,class,deg_pi_prime,status,r1,r2"); cnt = [0, 0, 0]
    for N in range(2, 10000):
        fs = sqfree_factors(N)
        if not fs or not lemma_ok(N, fs): continue
        for d in sorted(divisors(fs)):
            if d in (1, N) or d not in plus: continue
            for c in plus[d]:
                n = Fr(deg[(d, c)], 2 ** len(sqfree_factors(d)))
                for l in fs:
                    if d % l: n *= l + 1 + a_p((d, c), l, ap, cur)
                cnt[0] += 1
                if n.numerator % 3 and not allflag: continue
                cnt[1] += 1
                if n == 3 and not allflag:
                    print(f"{N},{d},{c},{n},DEGREE3,,", flush=True); continue
                st, r1, r2 = certificate(N, d, cur[(d, c)])
                cnt[2] += st == "SURJECTIVE"
                print(f"{N},{d},{c},{n},{st},{r1},{r2}", flush=True)
    print(f"# triples with d != N: {cnt[0]}; with 3 | deg: {cnt[1]}; certified surjective: {cnt[2]}", file=sys.stderr)
