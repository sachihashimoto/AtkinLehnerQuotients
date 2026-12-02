// tests/test_deg2_cm_fibers.m
//
// Tests for src/cm_fiber_certify.m: for a degree-2 CM pair {P, P'} on
// X_0(N)*, the proof of either (a) pi(P) != pi(P'), or (b) {P, P'} lies in the
// exactly computed fiber of pi over a rational point, with the third point of
// that fiber classified.
//
// Pins, on the genus 2 cover X_0(286)* -> 143a1:
//   D = -39   case (b) over (4 : -7 : 1), third point (5/2 : -143/16 : 1),
//             proved exceptional (the row of the paper's fiber table)
//   D = -55   case (b) over O, third point the cusp
//   D = -68   case (a)
// on X_0(154)* -> 77a1:
//   D = -308  elliptic points of order 2: the enclosure agrees with the
//             separate numerics of src/cm_numerics.m, and case (a)
//   D = -55   base points of the cached representation of pi: case (b) over
//             (0 : 0 : 1) through Extend(pi), third point CM of disc -40
//   pi followed by negation on E is refused as a representation (a valid map,
//             but the wrong one), and D = -63 (Table 4) and D = -8008 stay (b)
// on the genus 3 cover X_0(246)* -> 123b1 one case (a); and on the genus 4
// cover X_0(570)* -> 57a1 the disc -276 points, a base point of order 2 of
// the cached representation: case (b) over O, third point the cusp, found
// without Extend(pi); and on X_0(219)* -> 219a1 the disc -96 points, a base
// point of order 2 not over O: case (a) through a representation constructed
// there.  For (b) at 286 the third point is checked independently: pi
// evaluated at it exactly is Q.
// Fails closed: with the series cut to 60 terms, or with the map marked
// unproved, the same discs are NOT PROVED.  The disc predicates are checked
// on hand-made discs.
//
// Runtime: about 45 s on an idle machine.

load "src/cm_fiber_certify.m";
load "tests/assertions.m";
SetSeed(1);

results := NewResults();

// ---------------------------------------------------------------------------
printf "\n=== 1. Disc predicates ===\n";
// ---------------------------------------------------------------------------
pt := func<v, r | [<c, 0/1, r> : c in v]>;
AssertEqual(~results, PlanePointsProvedDistinct(pt([1, 2, 3], 0), pt([2, 4, 6], 0), 64), false,
    "P^2: (1:2:3) and (2:4:6) are the same point");
AssertEqual(~results, PlanePointsProvedDistinct(pt([1, 2, 3], 0), pt([1, 2, 4], 0), 64), true,
    "P^2: (1:2:3) and (1:2:4) are proved different");
AssertEqual(~results, PlanePointsProvedDistinct(pt([1, 2, 3], 0), pt([1, 2, 4], 1), 64), false,
    "P^2: radius 1 does not separate (1:2:3) from (1:2:4)");
AssertEqual(~results, WeightedPointsProvedDistinct(pt([1, 1, 1], 0), pt([2, 8, 2], 0), 64), false,
    "P(1,3,1): (1:1:1) and (2:8:2) are the same point");
AssertEqual(~results, WeightedPointsProvedDistinct(pt([1, 1, 1], 0), pt([2, 4, 2], 0), 64), true,
    "P(1,3,1): (1:1:1) and (2:4:2) are proved different");
AssertEqual(~results, WeightedPointsProvedDistinct(pt([1, 1, 0], 0), pt([-1, -1, 0], 0), 64), false,
    "P(1,3,1): (1:1:0) and (-1:-1:0) are the same point");

// ---------------------------------------------------------------------------
printf "\n=== 2. X_0(286)* -> 143a1 ===\n";
// ---------------------------------------------------------------------------
lev := Deg2FiberLevelData(286, "143a1");
AssertEqual(~results, lev`map_ok, true, "N=286 143a1: map proved");
E := lev`E;
X := lev`X;

res, lev := CertifyDegree2CMFiber(lev, -39);
AssertEqual(~results, res`verdict, "b", "N=286 143a1 D=-39: case (b)");
if res`verdict eq "b" then
    AssertEqual(~results, res`Q, E ! [4, -7, 1], "N=286 143a1 D=-39: Q = (4 : -7 : 1)");
    AssertEqual(~results, X ! Eltseq(res`third), X ! [5/2, -143/16, 1],
        "N=286 143a1 D=-39: third point (5/2 : -143/16 : 1)");
    AssertEqual(~results, <res`third_label, res`third_proved>, <"exceptional", true>,
        "N=286 143a1 D=-39: third point proved exceptional");
    AssertEqual(~results, lev`pi(X ! Eltseq(res`third)), res`Q,
        "N=286 143a1 D=-39: pi(third point) = Q, evaluated exactly");
end if;

res, lev := CertifyDegree2CMFiber(lev, -55);
AssertEqual(~results, res`verdict, "b", "N=286 143a1 D=-55: case (b)");
if res`verdict eq "b" then
    AssertEqual(~results, res`Q, E ! 0, "N=286 143a1 D=-55: Q = O");
    AssertEqual(~results, <res`third_label, res`third_proved>, <"cusp", true>,
        "N=286 143a1 D=-55: third point proved to be the cusp");
end if;

res, lev := CertifyDegree2CMFiber(lev, -68);
AssertEqual(~results, res`verdict, "a", "N=286 143a1 D=-68: case (a)");

// Fails closed.  Cut to 60 terms, the series tail is far too large to
// separate or to certify anything.
short := lev;
short`fs := [f + O(Parent(f).1^60) : f in lev`fs];
for D in [-39, -68] do
    res := CertifyDegree2CMFiber(short, D);
    AssertEqual(~results, res`verdict, "NOT PROVED",
        Sprintf("N=286 143a1 D=%o: NOT PROVED with 60-term series", D));
end for;
unproved := lev;
unproved`map_ok := false;
unproved`map_reason := "marked unproved by the test";
res := CertifyDegree2CMFiber(unproved, -68);
AssertEqual(~results, res`verdict, "NOT PROVED", "N=286 143a1 D=-68: NOT PROVED when the map is not proved");

// ---------------------------------------------------------------------------
printf "\n=== 3. X_0(154)* -> 77a1: elliptic points and a base point ===\n";
// ---------------------------------------------------------------------------
lev := Deg2FiberLevelData(154, "77a1");
X := lev`X;
// The disc -308 points are elliptic of order 2, where the enclosure uses
// leading Taylor coefficients.  Compare its centre with the separate
// numerics of src/cm_numerics.m (L'Hopital in d/dq), affine (x, y).
CC := ComplexField(100);
forms := CMOrbitForms(-308, 154);
taus := CMTauReps(-308, 154, CC);
for k in [1..2] do
    e := CMStabilizerOrder(forms[k], 154);
    ok, enc := CMPointEnclosure(lev, forms[k], 128);
    cen := [CC!z[1] + CC.1*z[2] : z in enc];
    ev := EvaluateAtCM_hyperelliptic(lev`fs, taus[k], CC : ell_order := e);
    AssertEqual(~results, <e, ok, #ev, Abs(cen[1]/cen[3] - ev[1]) lt 10^-30 and
        Abs(cen[2]/cen[3]^3 - ev[2]) lt 10^-30>, <2, true, 2, true>,
        Sprintf("N=154 D=-308 orbit %o: elliptic enclosure agrees with EvaluateAtCM_hyperelliptic", k));
end for;
res, lev := CertifyDegree2CMFiber(lev, -308);
AssertEqual(~results, res`verdict, "a", "N=154 77a1 D=-308 (elliptic): case (a)");
// The disc -55 points are base points of the cached representation of pi,
// so the image comes from Extend(pi).
res, lev := CertifyDegree2CMFiber(lev, -55);
AssertEqual(~results, <res`verdict, lev`extended>, <"b", true>,
    "N=154 77a1 D=-55: case (b), through the representations of Extend(pi)");
if res`verdict eq "b" then
    AssertEqual(~results, res`Q, lev`E ! [0, 0, 1], "N=154 77a1 D=-55: Q = (0 : 0 : 1)");
    AssertEqual(~results, <res`third_label, res`third_proved>, <"CM disc -40", true>,
        "N=154 77a1 D=-55: third point proved CM of disc -40");
end if;

// A triple that is a valid map but the wrong one, pi followed by negation
// on E, made from each representation now held (those of Extend(pi)
// included), is refused, and the verdicts of the Table 4 row D = -63 and of
// D = -8008 are unchanged.
a1, _, a3 := Explode(aInvariants(lev`E));
nreps := #lev`reps;
accepted := [];
for i in [1..nreps] do
    G := lev`reps[i];
    _, ok := AddRepresentation(lev, [G[1], -G[2] - a1*G[1] - a3*G[3], G[3]], "negated");
    if ok then Append(~accepted, i); end if;
end for;
AssertEqual(~results, <nreps gt 1, accepted>, <true, []>,
    "N=154 77a1: pi followed by negation on E is refused as a representation");
res, lev := CertifyDegree2CMFiber(lev, -63);
AssertEqual(~results, <res`verdict, res`third_label, res`third_proved>, <"b", "exceptional", true>,
    "N=154 77a1 D=-63: case (b), third point proved exceptional");
res, lev := CertifyDegree2CMFiber(lev, -8008);
AssertEqual(~results, <res`verdict, res`third_label, res`third_proved>, <"b", "CM disc -112", true>,
    "N=154 77a1 D=-8008: case (b), third point proved CM of disc -112");

// ---------------------------------------------------------------------------
printf "\n=== 4. X_0(246)* -> 123b1, canonical model ===\n";
// ---------------------------------------------------------------------------
lev := Deg2FiberLevelData(246, "123b1");
AssertEqual(~results, lev`map_ok, true, "N=246 123b1: map proved");
res, lev := CertifyDegree2CMFiber(lev, -32);
AssertEqual(~results, res`verdict, "a", "N=246 123b1 D=-32: case (a)");

// ---------------------------------------------------------------------------
printf "\n=== 5. X_0(570)* -> 57a1: a base point of order 2 ===\n";
// ---------------------------------------------------------------------------
// The disc -276 points map to O, where the cached representation vanishes
// to order 2, so neither its values nor its first derivatives give the image.
lev := Deg2FiberLevelData(570, "57a1");
forms := CMOrbitForms(-276, 570);
AssertEqual(~results, BasePointImageDiscs(lev, lev`reps[1], forms[1], 128), false,
    "N=570 57a1 D=-276: first derivatives of the cached representation give no image (base point of order 2)");
res, lev := CertifyDegree2CMFiber(lev, -276);
AssertEqual(~results, <res`verdict, res`note, lev`extended>, <"b", "Q from a Taylor expansion at a base point", false>,
    "N=570 57a1 D=-276: case (b) from the base-point Taylor candidate, without Extend(pi)");
if res`verdict eq "b" then
    AssertEqual(~results, res`Q, lev`E ! 0, "N=570 57a1 D=-276: Q = O");
    AssertEqual(~results, <res`third_label, res`third_proved>, <"cusp", true>,
        "N=570 57a1 D=-276: third point proved to be the cusp");
end if;

// ---------------------------------------------------------------------------
printf "\n=== 6. X_0(219)* -> 219a1: a representation found at a base point ===\n";
// ---------------------------------------------------------------------------
// The disc -96 points are base points of order 2 of the cached
// representation and do not map to O, so the image comes from a
// representation constructed there and proved by ideal membership.
lev := Deg2FiberLevelData(219, "219a1");
res, lev := CertifyDegree2CMFiber(lev, -96);
AssertEqual(~results, <res`verdict, res`note>, <"a", "image from a representation found at a base point">,
    "N=219 219a1 D=-96: case (a) through the constructed representation");
AssertEqual(~results, #lev`reps, 2, "N=219 219a1 D=-96: one representation was added");
if #lev`reps eq 2 then
    // checked apart from the construction: the two representations agree on X
    F := lev`reps[1]; alt := lev`reps[2];
    I := Ideal(lev`X);
    AssertEqual(~results, forall{ij : ij in [[1, 2], [1, 3], [2, 3]] |
        F[ij[1]]*alt[ij[2]] - F[ij[2]]*alt[ij[1]] in I}, true,
        "N=219 219a1 D=-96: the added representation defines the same map");
end if;

Report(~results, "test_deg2_cm_fibers");
