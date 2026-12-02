// tests/test_triple_cover_maps.m
//
// CertifyTripleCoverMap accepts the cached triple covers of one canonical and
// one hyperelliptic level, and rejects maps that are wrong in each of the ways
// it checks: the wrong normalization c, the map followed by negation on E (its
// pullback differential is -c*h), polynomials whose image is not on E, and the
// map followed by a translation of E (same pullback differential, but the cusp
// no longer goes to O).
//
// scripts/certify_triple_cover_maps.m runs the same check over every cached map.
//
// Runtime: about 15 seconds, most of it in the two translated maps.

load "src/triple_covers.m";
load "tests/assertions.m";
SetSeed(1);

// pi followed by P -> P + T on E, by the chord through pi(P) and T:
// lambda = A/B, x3 = lambda^2 + a1 lambda - a2 - x - x_T,
// y3 = -(lambda + a1) x3 - (y_T - lambda x_T) - a3, denominators cleared.
function TranslatedMap(pi, X, E, T)
    a1, a2, a3 := Explode(aInvariants(E));
    xT := T[1] / T[3];
    yT := T[2] / T[3];
    P1, P2, P3 := Explode(DefiningPolynomials(pi));
    A := P2 - yT*P3;
    B := P1 - xT*P3;
    X3 := A^2*P3 + a1*A*B*P3 - (a2 + xT)*B^2*P3 - P1*B^2;    // x3 = X3/(B^2 P3)
    Y3 := -(A + a1*B)*X3 - (yT*B - xT*A)*B^2*P3 - a3*B^3*P3;  // y3 = Y3/(B^3 P3)
    return map<X -> E | [X3*B, Y3, B^3*P3] : Check := false>;
end function;

results := NewResults();

for cover in [<246, "123b1">, <286, "143a1">] do
    M, lab := Explode(cover);
    X, fs := StarModelWithForms(M, 3000);
    okc, pi, E, c := LoadTripleCoverMap(M, lab, X);
    AssertEqual(~results, okc, true, Sprintf("M=%o %o: cached map loads", M, lab));

    ok := CertifyTripleCoverMap(pi, X, E, fs, M, c);
    AssertEqual(~results, ok, true, Sprintf("M=%o %o: cached map is proved", M, lab));

    ok := CertifyTripleCoverMap(pi, X, E, fs, M, 2*c);
    AssertEqual(~results, ok, false, Sprintf("M=%o %o: rejected with c replaced by 2c", M, lab));

    // [x : y : z] -> [x : -y - a1 x - a3 z : z] is negation on E.
    a1, _, a3 := Explode(aInvariants(E));
    P := DefiningPolynomials(pi);
    neg := map<X -> E | [P[1], -P[2] - a1*P[1] - a3*P[3], P[3]]>;
    ok := CertifyTripleCoverMap(neg, X, E, fs, M, c);
    AssertEqual(~results, ok, false, Sprintf("M=%o %o: rejected after negation on E", M, lab));

    // Same polynomials, read as a map to a different curve of a different
    // conductor: the image check must fail.  Check := false stops the
    // constructor from refusing the map before CertifyTripleCoverMap sees it.
    E2 := EllipticCurve("11a1");
    bad := map<X -> E2 | P : Check := false>;
    ok := CertifyTripleCoverMap(bad, X, E2, fs, M, c);
    AssertEqual(~results, ok, false, Sprintf("M=%o %o: rejected as a map to 11a1", M, lab));

    // Any rational point of E other than O; a small search finds one.  The
    // translated map sends the cusp to O + T = T, and only step 4 can see it.
    T := Representative({@ Q : Q in RationalPoints(E : Bound := 50) | Q ne E ! 0 @});
    shifted := TranslatedMap(pi, X, E, T);
    ok, reason := CertifyTripleCoverMap(shifted, X, E, fs, M, c);
    AssertEqual(~results, ok, false, Sprintf("M=%o %o: rejected after translation by %o", M, lab, T));
    AssertEqual(~results, Index(reason, Sprintf("maps the cusp to %o,", T)) gt 0, true,
        Sprintf("M=%o %o: the cusp check finds the cusp at %o", M, lab, T));
end for;

Report(~results, "test_triple_cover_maps");
