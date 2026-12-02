// tests/test_certified_point_search.m
// CertifiedPointSearch against the points of height <= B found by brute force,
// on a plane quartic and a canonical genus 4 curve, at the default depth and
// with forced class splitting. Run with: tests/run.sh test_certified_point_search

load "scripts/certified_point_search.m";
load "tests/assertions.m";

results := NewResults();

// Primitive integer coordinates, first nonzero entry positive.
function normalised(P)
    w := [Integers()!a : a in Eltseq(P)];
    d := GCD(w);
    w := [a div d : a in w];
    i := [j : j in [1..#w] | w[j] ne 0][1];
    return w[i] lt 0 select [-a : a in w] else w;
end function;

// --- Arrange ---
P2<x,y,z> := ProjectiveSpace(Rationals(), 2);
X3 := Curve(P2, 150*x^4 - 115*x^3*y - 114*x^2*y^2 + 181*x*y^3 + 30*y^4
    + 45*x^3*z - 284*x^2*y*z + 163*x*y^2*z - 14*y^3*z - 197*x^2*z^2
    - 423*x*y*z^2 - 226*y^2*z^2 + 320*x*z^3 + 40*y*z^3 + 72*z^4);
pts3 := {[0,2,3], [1,-4,3], [1,-1,0], [1,0,-5], [1,6,3], [2,-6,3], [2,-1,-1],
         [2,5,-2], [3,2,4], [15,-17,2]};

P3<a,b,c,d> := ProjectiveSpace(Rationals(), 3);
X4 := Curve(P3, [
    585*a^2 - 1188*a*b + 327*b^2 + 1145*a*c + 419*b*c - 524*c^2 + 3304*a*d
        - 1344*b*d - 16*c*d + 2082*d^2,
    11*a^3 - 2*a^2*b + 9*a*b^2 - 2*b^3 + 3*a^2*c - 10*a*b*c - 7*b^2*c
        - 7*a*c^2 + 4*b*c^2 + 3*c^3 + 19*a^2*d - 17*a*b*d - 2*b^2*d - 4*a*c*d
        + 13*b*c*d - 2*c^2*d - 8*a*d^2 + 10*b*d^2 - 13*c*d^2 - 18*d^3]);
pts4 := {[0,3,3,1], [1,-4,-3,-3], [1,3,-2,2], [2,-4,1,-3], [2,-3,1,-2],
         [3,-2,3,-2], [3,-1,1,-4], [4,2,3,-3]};

// <curve, B, p, expected points, name>. At B = 17 the point [15,-17,2] has
// squared length 518 > B^2, so it is found only with the radius g*B^2.
cases := [* <X3, 25, 7, pts3, "genus 3">, <X3, 17, 7, pts3, "genus 3">,
            <X4, 10, 5, pts4, "genus 4"> *];

for t in cases do
    X, B, p, expected, name := Explode(t);
    // --- Act / Assert ---
    pts, _ := CertifiedPointSearch(X, p, 2, B);
    AssertEqual(~results, {normalised(P) : P in pts}, expected,
        Sprintf("%o, B = %o, p = %o, n = 2", name, B, p));
    pts, _ := CertifiedPointSearch(X, p, 1, B : Threshold := 3);
    AssertEqual(~results, {normalised(P) : P in pts}, expected,
        Sprintf("%o, B = %o, p = %o, n = 1, Threshold 3", name, B, p));
end for;

Report(~results, "test_certified_point_search");
