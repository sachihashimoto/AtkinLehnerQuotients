// tests/test_triple_cover_maps.m
//
// CertifyTripleCoverMap accepts the cached triple covers of one canonical and
// one hyperelliptic level, and rejects maps that are wrong in each of the ways
// it checks: the wrong normalization c, the map followed by negation on E (its
// pullback differential is -c*h), and polynomials whose image is not on E.
//
// scripts/certify_triple_cover_maps.m runs the same check over every cached map.
//
// Runtime: a few seconds.

load "src/triple_covers.m";
load "tests/assertions.m";
SetSeed(1);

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
end for;

Report(~results, "test_triple_cover_maps");
