// tests/test_cm_nonvanishing.m
//
// CertifyNonvanishingAtCM and CertifyNoCommonHyperplane (src/cm_certify.m) at
// N = 178, genus 3, where X_0(178)* is a plane quartic.
//
//   1. At each rational CM point x: a linear form through x is never certified
//      nonzero there, and a coordinate that is nonzero at x is.
//   2. For each of the five CM pairs on a special line through the exceptional
//      point: the exceptional point and the pair are never certified to lie on
//      no common line.  The line itself is recognised from floating point,
//      proved by the vanishing certificate and checked to pass through the
//      exceptional point exactly; then for every rational point r, whether
//      r and the pair are certified to lie on no common line must agree with
//      the exact value of the line at r.
//
// Runtime: about a minute.

load "src/AtkinLehner.m";
load "tests/assertions.m";
SetSeed(1);

results := NewResults();

N := 178;
X, fs := StarModelWithForms(N, 3000);
Cs := DeligneConstants(fs, N);
ell_pts := EllipticDiscsByOrder(N);
R := CoordinateRing(AmbientSpace(X));
rats := [Eltseq(p) : p in PointSearch(X, 1000 : Nonsingular := true)];
discs := Keys(RationalCMDiscs(N));

// The labels, proved independently by CertifyRationalCMPoints.
proved, unproved := CertifyRationalCMPoints(N, fs, rats, discs);
AssertEqual(~results, #unproved, 0, "N=178: every rational CM orbit is proved");
cusp := [Rationals() | Coefficient(f, 1) : f in fs];
labelled := {Integers() | j : j in proved[d], d in Keys(proved)} join
            {j : j in [1..#rats] | Rank(Matrix([rats[j], cusp])) eq 1};
others := [j : j in [1..#rats] | j notin labelled];
AssertEqual(~results, #others, 1, "N=178: exactly one point is neither cusp nor CM");
exc := rats[others[1]];

// 1. Single points.
for d in Keys(proved) do
    j := proved[d][1];
    a := rats[j];
    e := EllipticOrderOfDisc(d, ell_pts);
    form := CMOrbitForms(d, N)[1];
    K := KernelMatrix(Transpose(Matrix(Rationals(), 1, 3, a)));
    for r in [1..Nrows(K)] do
        L := &+[K[r][i]*R.i : i in [1..3]];
        AssertEqual(~results, CertifyNonvanishingAtCM(N, fs, Cs, L, form, e), false,
            Sprintf("N=178, D=%o (e=%o): a line through the point is not certified nonzero there", d, e));
    end for;
    i := [i : i in [1..3] | a[i] ne 0][1];
    AssertEqual(~results, CertifyNonvanishingAtCM(N, fs, Cs, R.i, form, e), true,
        Sprintf("N=178, D=%o (e=%o): coordinate %o is certified nonzero", d, e, i));
end for;

// 2. Pairs on special lines through the exceptional point.
CC := ComplexField(60);
for d in [-136, -180, -388, -292, -64] do
    forms := CMOrbitForms(d, N);
    pair := [];
    for form in forms do
        ok, v := CMPointDiscs(N, fs, Cs, form, 1);
        AssertEqual(~results, ok, true, Sprintf("N=178, D=%o: value discs for %o", d, form));
        Append(~pair, v);
    end for;
    AssertEqual(~results, CertifyNoCommonHyperplane([* exc *] cat [* v : v in pair *]), false,
        Sprintf("N=178, D=%o: the exceptional point and the pair are not certified off a common line", d));

    // The line through the exceptional point and the first point of the pair.
    x1 := [CC!v[1] + CC.1*v[2] : v in pair[1]];
    E := [CC!c : c in exc];
    cr := [E[2]*x1[3] - E[3]*x1[2], E[3]*x1[1] - E[1]*x1[3], E[1]*x1[2] - E[2]*x1[1]];
    k := [i : i in [1..3] | Abs(cr[i]) gt 10^-20][1];
    coeffs := [BestApproximation(Real(c/cr[k]), 10^12) : c in cr];
    L := &+[coeffs[i]*R.i : i in [1..3]];
    AssertEqual(~results, Evaluate(L, exc), 0, Sprintf("N=178, D=%o: the line passes through the exceptional point", d));
    AssertEqual(~results, CertifyPolynomialsVanishAtCM(N, fs, Cs, [L], forms, 2, 1), true,
        Sprintf("N=178, D=%o: the pair is proved to lie on the line %o", d, L));
    for r in rats do
        AssertEqual(~results, CertifyNoCommonHyperplane([* r *] cat [* v : v in pair *]), Evaluate(L, r) ne 0,
            Sprintf("N=178, D=%o: point %o and the pair certified off a common line iff off %o", d, r, L));
    end for;
end for;

Report(~results, "test_cm_nonvanishing");
