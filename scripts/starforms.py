"""Saturated lattice of integral q-expansions of S_2(Gamma_0^*(N)), N squarefree, computed from newforms.
For each d | N and each newform F of level d with a_p(F) = -1 for all p | d (i.e. all w_p = +1), the form
h_F = sum_{m | N/d} m F(mz) is invariant under all Atkin-Lehner involutions of level N; the traces
Tr(y^i h_F) span the rational structure of its Galois orbit."""
import sys
from cypari import pari
pari.allocatemem(3 * 10**9)
def divisors_sqfree(N):
    ds = [1]
    for p in [int(x) for x in pari.factor(N)[0]]: ds += [d * p for d in ds]
    return sorted(ds)
def star_forms(N, L):
    rows = []
    for d in divisors_sqfree(N):
        if d < 11: continue
        pari(f"mf = mfinit([{d},2],0)")
        if int(pari("mfdim(mf)")) == 0: continue
        pari("E = mfeigenbasis(mf); P = mfsplit(mf)[2]")
        for i in range(1, int(pari("#E")) + 1):
            pari(f"co = mfcoefs(E[{i}], {L}); pol = P[{i}]; n = poldegree(pol)")
            if not all(int(pari(f"co[{p}+1] == -1")) for p in [int(x) for x in pari.factor(d)[0]]): continue
            n = int(pari("n"))
            ms = [m for m in divisors_sqfree(N // d)]
            for j in range(n):
                # trace of y^j * a_k
                pari(f"tr = vector({L}, k, my(c = co[k+1]); if(type(c)==\"t_POLMOD\", trace(Mod(variable(pol)^{j}, pol) * c), if({n}==1, c, trace(Mod(variable(pol)^{j} * c, pol)))))")
                tr = [pari(f"tr[{k}]") for k in range(1, L + 1)]
                h = [0] * L
                for m in ms:
                    for k in range(1, L // m + 1):
                        h[k * m - 1] += m * tr[k - 1]
                rows.append(h)
    return rows
def saturated_hnf(rows, L):
    g = len(rows)
    M = pari.matrix(g, L, [x for r in rows for x in r])
    B = pari("(M)->matrixqz(M~, -2)~")(M)         # rows: Z-basis of Z^L intersect Q-span
    assert int(pari.matrank(M)) == g
    # row-echelon Hermite form (pivots positive, entries above a pivot reduced to [0, pivot))
    A = [[int(B[i, j]) for j in range(L)] for i in range(g)]
    r = 0
    for c in range(L):
        if r == g: break
        while True:
            nz = [i for i in range(r, g) if A[i][c] != 0]
            if len(nz) <= 1: break
            i0 = min(nz, key=lambda i: abs(A[i][c]))
            for i in nz:
                if i != i0:
                    q = A[i][c] // A[i0][c]
                    A[i] = [a - q * b for a, b in zip(A[i], A[i0])]
        nz = [i for i in range(r, g) if A[i][c] != 0]
        if not nz: continue
        A[r], A[nz[0]] = A[nz[0]], A[r]
        if A[r][c] < 0: A[r] = [-a for a in A[r]]
        for i in range(r):
            q = A[i][c] // A[r][c]
            A[i] = [a - q * b for a, b in zip(A[i], A[r])]
        r += 1
    return A
if __name__ == "__main__":
    N, L = int(sys.argv[1]), int(sys.argv[2])
    rows = star_forms(N, L); A = saturated_hnf(rows, L)
    print(N, 'genus', len(A))
    for r in A: print(r[:14])
