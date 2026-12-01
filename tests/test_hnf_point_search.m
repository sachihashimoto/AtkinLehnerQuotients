// tests/test_hnf_point_search.m
//
// point_search_X0Nstar(N, B : HNF := true) must return the curve, the points
// and the forms in the saturated-HNF basis, i.e. in the coordinates of the
// committed data/genus<g>_models.m.
//
// The three levels are chosen for the pivots of the Hermite form of the
// saturated lattice of star forms:
//     N = 157 (genus 5): all pivots 1, HNF basis = reduced echelon basis;
//     N = 645 (genus 5): pivots 1,1,1,1,2;
//     N = 530 (genus 7): pivots 1,1,1,1,1,1,2.
// At the last two the default (echelon) basis gives a different model from the
// committed one, which is how the point lists of a fresh search and of the
// committed model came to disagree.
//
// Every level is built fresh (UseCache := false), so nothing is written to
// data/starmodels/.  Slow: three all_diag_basis computations, one at genus 7.

load "tests/assertions.m";
results := NewResults();

load "src/AtkinLehner.m";

// The committed curves.  Each data file defines P and models at top level, so
// take what is needed from one before loading the next.
committed := AssociativeArray();
load "data/genus5_models.m";
committed[157] := models[157]`curve;
committed[645] := models[645]`curve;
load "data/genus7_models.m";
committed[530] := models[530]`curve;

// Same subscheme of P^(g-1), compared as ideals in the coordinate ring of D
// (the two curves live in different copies of projective space).
function SameCurve(C, D)
    R := CoordinateRing(AmbientSpace(D));
    g := Rank(R);
    if Rank(CoordinateRing(AmbientSpace(C))) ne g then return false; end if;
    I := ideal<R | [Evaluate(f, [R.i : i in [1..g]]) : f in DefiningPolynomials(C)]>;
    J := ideal<R | DefiningPolynomials(D)>;
    return I eq J;
end function;

// A rational point as a primitive integer vector, first nonzero entry positive.
function PrimitiveKey(pt)
    v := [Rationals() ! c : c in Eltseq(pt)];
    d := LCM([Denominator(c) : c in v]);
    w := [Integers() ! (d*c) : c in v];
    gg := GCD(w);
    w := [c div gg : c in w];
    if [c : c in w | c ne 0][1] lt 0 then w := [-c : c in w]; end if;
    return w;
end function;

// First nonzero q-expansion coefficient of each form, n >= 1.
function Pivots(fs)
    out := [];
    for f in fs do
        n := 1;
        while Coefficient(f, n) eq 0 do n +:= 1; end while;
        Append(~out, Rationals() ! Coefficient(f, n));
    end for;
    return out;
end function;

// Rational points of the committed models up to height 10^6, from the
// certified p-adic search (g5.jsonl, g7.jsonl); all have height at most 26.
EXPECTED_PTS := AssociativeArray();
EXPECTED_PTS[157] := { [0,1,0,1,0], [1,0,0,0,0], [1,0,1,-1,0], [1,0,1,0,0], [2,2,1,0,1],
                       [3,2,1,1,0], [4,2,1,1,1], [5,3,2,1,1], [20,13,8,5,2] };
EXPECTED_PTS[645] := { [0,0,1,0,1], [0,0,1,1,1], [0,2,0,1,1], [1,0,0,0,0], [1,0,0,1,0],
                       [2,2,2,1,1] };
EXPECTED_PTS[530] := { [0,0,1,0,-1,0,1], [1,0,0,0,0,0,0], [1,1,0,0,1,1,0], [1,1,1,0,1,0,1],
                       [1,2,1,0,0,1,1], [2,2,1,1,0,1,1], [3,1,2,0,1,1,2], [3,2,2,1,1,1,2],
                       [4,2,3,1,2,3,3], [11,8,7,4,3,2,2], [21,22,26,15,25,1,-4] };
EXPECTED_PIVOTS := AssociativeArray();
EXPECTED_PIVOTS[157] := [1,1,1,1,1];
EXPECTED_PIVOTS[645] := [1,1,1,1,2];
EXPECTED_PIVOTS[530] := [1,1,1,1,1,1,2];

for N in [157, 645, 530] do
    printf "\n=== N = %o ===\n", N;
    pts, X, fs, Sstar := point_search_X0Nstar(N, 1000 : UseCache := false, HNF := true);
    g := #fs;

    AssertEqual(~results, SameCurve(X, committed[N]), true,
        Sprintf("N=%o: HNF model equals the committed model", N));
    AssertEqual(~results, {PrimitiveKey(p) : p in pts}, EXPECTED_PTS[N],
        Sprintf("N=%o: rational points up to height 1000 in committed coordinates", N));

    // fs are in the HNF basis: integral, in Hermite form, with the expected pivots.
    ncols := 200;
    integral := forall{<i, n> : i in [1..g], n in [1..ncols] | IsIntegral(Coefficient(fs[i], n))};
    AssertEqual(~results, integral, true, Sprintf("N=%o: HNF forms are integral", N));
    if integral then
        M := Matrix(Integers(), [[Integers() ! Coefficient(fs[i], n) : n in [1..ncols]] : i in [1..g]]);
        AssertEqual(~results, HermiteForm(M) eq M, true,
            Sprintf("N=%o: coefficient matrix of the forms is in Hermite form", N));
    end if;
    AssertEqual(~results, Pivots(fs), [Rationals() | c : c in EXPECTED_PIVOTS[N]],
        Sprintf("N=%o: pivots of the HNF basis", N));

    // X and fs share coordinates: every equation of X vanishes on fs, certified
    // past the Sturm bound for its weight.
    vanish := true;
    for e in DefiningPolynomials(X) do
        ok := CertifyModularIdentity(Evaluate(e, fs), N, 2*Degree(e));
        vanish := vanish and ok;
    end for;
    AssertEqual(~results, vanish, true, Sprintf("N=%o: equations of the HNF model vanish on the HNF forms", N));

    // The Sstar slot holds the same forms at fixed precision.
    AssertEqual(~results, forall{i : i in [1..g] | IsWeaklyZero(Sstar[i] - fs[i])}, true,
        Sprintf("N=%o: the Sstar slot holds the HNF forms", N));

    // For information only: what the default basis gives.
    pts0, X0 := point_search_X0Nstar(N, 1000 : UseCache := false);
    printf "N=%o: default (echelon) model equals the committed model: %o\n", N, SameCurve(X0, committed[N]);
    printf "N=%o: default-basis points: %o\n", N, {PrimitiveKey(p) : p in pts0};
end for;

Report(~results, "test_hnf_point_search");
