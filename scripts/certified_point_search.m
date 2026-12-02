// scripts/certified_point_search.m
//
// Certified search for the rational points of bounded height on a curve X in P^(g-1) over Q.
// Magma port of lattice_search.gp, checked against brute force in tests/test_certified_point_search.m.
// Entry point: CertifiedPointSearch.  Loadable standalone: no dependencies.
//
//   pts, info := CertifiedPointSearch(X, p, n, B);
//
// returns ALL P in X(Q) with H(P) <= B, where H is the sup-norm of the primitive integer coordinate
// vector, provided the function returns without error.  p is a prime, n >= 1 the initial depth
// (p^n ~ 10^5 is a good choice at B = 10^6; the choice affects running time only).
//
// Why the output is complete.  Let F be integer generators of the ideal of X.
//  (1) PointsModP lists every solution of F = 0 in P^(g-1)(F_p) and checks that the Jacobian matrix has
//      rank g-2 at each of them.  So the scheme F = 0 over Z_p is smooth of relative dimension 1 along its
//      F_p-points, and every solution mod p^k has exactly p lifts to solutions mod p^(k+1) (LiftData).
//  (2) Fix a solution P0 mod p^m, normalised by P0[c] = 1.  If A, A' are solutions mod p^(2m) lifting P0 that
//      differ mod p^(m+1), then by first-order Taylor expansion the solutions mod p^(2m) lifting P0 are
//      exactly A + s(A' - A), s mod p^m.  Hence every primitive v in Z^g with F(v) = 0 and v = lambda*P0 mod p^m
//      lies in the lattice  L(P0) = Z A + Z (A' - A) + p^(2m) Z^g.
//  (3) H(v) <= B implies |v|_2^2 <= g B^2.  FPEnum visits every primitive coefficient vector x of an
//      LLL-reduced basis of L(P0) with |x L|^2 <= g B^2, using only exact rational arithmetic (Fincke-Pohst
//      on the exact Cholesky form computed by GaussRed).  A primitive v has primitive x because L(P0) lies in
//      Z^g; so when x_2 = ... = x_n = 0 only x_1 = 1 is needed.
//  (4) The classes used partition the solutions mod p^n: a class is either enumerated or replaced by its p
//      subclasses one level deeper.  Splitting is driven by a size estimate and affects running time only.

forward FPEnum;

SearchState := recformat< F, J, g, B, L, Q, found, ntest >;

// exact:  x G x^t = sum_i q_ii (x_i + sum_{j>i} q_ij x_j)^2
function GaussRed(G)
    n := Nrows(G);
    Q := ChangeRing(G, Rationals());
    for i in [1..n] do
        for j in [i+1..n] do
            Q[j,i] := Q[i,j];
            Q[i,j] := Q[i,j] / Q[i,i];
        end for;
        for k in [i+1..n] do
            for l in [k..n] do
                Q[k,l] := Q[k,l] - Q[k,i] * Q[i,l];
            end for;
        end for;
    end for;
    return Q;
end function;

procedure TestVec(v, ~st)
    st`ntest := st`ntest + 1;
    if GCD(v) ne 1 or Max([Abs(a) : a in v]) gt st`B then return; end if;
    for f in st`F do
        if Evaluate(f, v) ne 0 then return; end if;
    end for;
    i := Min([j : j in [1..#v] | v[j] ne 0]);
    if v[i] lt 0 then v := [-a : a in v]; end if;
    Include(~st`found, v);
end procedure;

procedure FPEnum(i, x, T, ~st)
    n := #x;
    Q := st`Q;
    U := Rationals() ! 0;
    for j in [i+1..n] do U +:= Q[i,j] * x[j]; end for;
    S := T / Q[i,i];
    if i eq 1 and forall{a : a in x | a eq 0} then
        if S ge 1 then TestVec(Eltseq(st`L[1]), ~st); end if;
        return;
    end if;
    r := Isqrt(Floor(S)) + 1;
    for xi in [Ceiling(-U - r) .. Floor(-U + r)] do
        if (xi + U)^2 gt S then continue; end if;
        y := x;
        y[i] := xi;
        if i eq 1 then
            if GCD(y) eq 1 then
                TestVec(Eltseq(Vector(Integers(), y) * st`L), ~st);
            end if;
        else
            FPEnum(i-1, y, T - Q[i,i] * (xi + U)^2, ~st);
        end if;
    end for;
end procedure;

// all solutions of F = 0 in P^(g-1)(F_p), as <v, c> with v[c] = 1 the first nonzero coordinate
function PointsModP(st, p)
    g := st`g;
    Pp := ProjectiveSpace(GF(p), g-1);
    Xp := Scheme(Pp, [Evaluate(f, [Pp.i : i in [1..g]]) : f in st`F]);
    out := [];
    for pt in RationalPoints(Xp) do          // exhaustive over a finite field
        v := [Integers() ! a : a in Eltseq(pt)];
        c := Min([i : i in [1..g] | v[i] ne 0]);
        inv := InverseMod(v[c], p);
        v := [(a * inv) mod p : a in v];
        Jm := Matrix(GF(p), [[Evaluate(st`J[i][j], v) : j in [1..g]] : i in [1..#st`F]]);
        error if Rank(Jm) ne g-2,
            Sprintf("the solution %o mod %o is not a smooth point: choose another prime", v, p);
        Append(~out, <v, c>);
    end for;
    return out;
end function;

// P solves F = 0 mod pk and P[c] = 1.  The lifts mod pk*p are P + pk*(x0 + s*k) on the coordinates idx.
function LiftData(st, P, pk, p, c)
    g := st`g;
    Fv := [Evaluate(f, P) : f in st`F];
    error if exists{a : a in Fv | a mod pk ne 0},
        Sprintf("LiftData: %o is not a solution mod %o", P, pk);
    idx := [i : i in [1..g] | i ne c];
    Jm := Matrix(GF(p), [[Evaluate(st`J[i][j], P) : j in idx] : i in [1..#st`F]]);
    b := Vector(GF(p), [-(a div pk) : a in Fv]);
    ok, x0, K := IsConsistent(Transpose(Jm), b);          // x0 * Jm^t = b
    error if not ok,
        Sprintf("LiftData: %o mod %o has no lift mod %o (inconsistent system)", P, pk, pk * p);
    error if Dimension(K) ne 1,
        Sprintf("LiftData: kernel of dimension %o at %o mod %o, expected 1 (p = %o)", Dimension(K), P, pk, p);
    return [Integers() ! a : a in Eltseq(x0)], [Integers() ! a : a in Eltseq(Basis(K)[1])], idx;
end function;

function OneLift(st, P, pk, p, c, s)
    x0, k, idx := LiftData(st, P, pk, p, c);
    Q := P;
    for j in [1..#idx] do
        Q[idx[j]] +:= pk * ((x0[j] + s * k[j]) mod p);
    end for;
    return Q;
end function;

// sets st`L, st`Q for the class of P mod pk; returns an upper bound for the enumeration size
procedure ClassLattice(~st, P, pk, p, c, R2, ~est)
    g := st`g;
    A  := OneLift(st, P, pk, p, c, 0);
    A1 := OneLift(st, P, pk, p, c, 1);
    q := pk * p;
    p2 := pk^2;
    while q lt p2 do
        A  := OneLift(st, A,  q, p, c, 0);
        A1 := OneLift(st, A1, q, p, c, 0);
        q *:= p;
    end while;
    M := VerticalJoin(Matrix(Integers(), [A, [A1[i] - A[i] : i in [1..g]]]), p2 * IdentityMatrix(Integers(), g));
    H := HermiteForm(M);
    H := RowSubmatrix(H, 1, g);                           // rank g: the nonzero rows
    error if Rank(H) ne g, "ClassLattice: unexpected rank";
    st`L := LLL(H);
    // LLL is for efficiency only; check that st`L is a basis of the same lattice (index p^(m(2g-3)))
    error if Abs(Determinant(st`L)) ne Abs(Determinant(H)) or Abs(Determinant(H)) ne pk^(2*g-3),
        "ClassLattice: lattice basis check failed";
    st`Q := GaussRed(st`L * Transpose(st`L));
    est := 1;
    for i in [2..g] do est *:= 1 + 2 * (Isqrt(Floor(R2 / st`Q[i,i])) + 1); end for;
    if est le 3^(g-1) then
        est := 1;
    else
        est *:= 1 + 2 * (Isqrt(Floor(R2 / st`Q[1,1])) + 1);
    end if;
end procedure;

function CertifiedPointSearch(X, p, n, B : Threshold := 20000)
    g := Dimension(AmbientSpace(X)) + 1;
    R := PolynomialRing(Integers(), g);
    F := [];
    for f in DefiningPolynomials(X) do
        d := LCM([Denominator(a) : a in Coefficients(f)]);
        Append(~F, R ! (d * f));
    end for;
    st := rec< SearchState | F := F, J := [[Derivative(f, j) : j in [1..g]] : f in F], g := g, B := B,
                             found := {}, ntest := 0 >;
    R2 := g * B^2;
    pn := p^n;
    ncl := 0;
    maxdepth := n;
    for start in PointsModP(st, p) do
        c := start[2];
        stack := [* <start[1], p> *];
        while #stack gt 0 do
            P := stack[#stack][1];
            pk := stack[#stack][2];
            Prune(~stack);
            split := pk lt pn;
            if not split then
                est := 0;
                ClassLattice(~st, P, pk, p, c, R2, ~est);
                split := est gt Threshold;
            end if;
            if split then
                x0, k, idx := LiftData(st, P, pk, p, c);
                for s in [0..p-1] do
                    Q := P;
                    for j in [1..#idx] do
                        Q[idx[j]] +:= pk * ((x0[j] + s * k[j]) mod p);
                    end for;
                    Append(~stack, <Q, pk * p>);
                end for;
                continue;
            end if;
            ncl +:= 1;
            maxdepth := Max(maxdepth, Ilog(p, pk));
            FPEnum(g, [0 : i in [1..g]], Rationals() ! R2, ~st);
        end while;
    end for;
    return Sort(Setseq(st`found)), <ncl, st`ntest, maxdepth>;
end function;

// Example (from the repo root, after loading the committed models):
//   load "data/genus5_models.m";
//   pts, info := CertifiedPointSearch(models[157]`curve, 7, 6, 10^6);
//   #pts, models[157]`special_points;        // expect 9 9; lattice_search.gp gives classes 189917
