// tests/test_rational_special_fibers.m
//
// Tests for the fibers of a triple cover pi : X_0(N)* -> E over the images of
// the rational special points (src/cm_fiber_certify.m): the rational CM points
// found and proved on the model, the exact fiber through each, and the
// classification of its other points.
//
// Pins, on the genus 2 cover X_0(154)* -> 154a1:
//   the special points: the cusp and one proved point per rational CM orbit,
//             all distinct
//   y = CM disc -28    fiber 2 y + (-1 : -56 : 3), the third point proved
//             exceptional (the row of the paper's fiber table with a rational
//             partner); pi of it, evaluated exactly, is pi(y)
//   y = cusp  fiber over O: y + a degree-2 place proved to be the disc -252
//             CM pair, which the degree-2 certificate finds too (case (b),
//             third point the cusp)
//   y = CM disc -84    fiber y + the CM points of discs -52 and -24
//   y = CM disc -1848  fiber y + a degree-2 place proved not special
// on the genus 3 cover X_0(318)* -> 318c1:
//   y = CM disc -15    a base point of the cached representation: pi(y) from
//             the function field, fiber 2 y + (8 : -2 : 1), proved exceptional
//   y = cusp  fiber over O: y + the CM points of discs -36 and -168
// and base points: on X_0(154)* -> 154a1 at the disc -40 point, and on the
// genus 3 cover X_0(185)* -> 185c2 at the disc -4 point, elliptic of order 2,
// pi(y) comes from the function field of X.
// Fails closed: with the map marked unproved, or with the series cut to 10
// terms, the fibers are NOT PROVED; a CM point that is not rational stops
// RationalSpecialPoints with an error naming the level and the disc.  The
// longer forms of LongForms agree with the cached ones.
//
// Runtime: about 45 s on an idle machine.

load "src/cm_fiber_certify.m";
load "tests/assertions.m";
SetSeed(1);

results := NewResults();

function SpecialIndex(lev, d)
    return [i : i in [1..#lev`special] | lev`special[i][1] eq d][1];
end function;

// The other places of a fiber as <degree, multiplicity, label, proved>.
function RestSummary(r)
    return [<t[1], t[2], t[4], t[5]> : t in r`rest];
end function;

// ---------------------------------------------------------------------------
printf "\n=== 1. X_0(154)* -> 154a1, genus 2 ===\n";
// ---------------------------------------------------------------------------
lev := SpecialFiberLevelData(154, "154a1");
X := lev`X; E := lev`E;
AssertEqual(~results, lev`map_ok, true, "N=154 154a1: map proved");
norbits := &+[#CMOrbitForms(d, 154) : d in Keys(RationalCMDiscs(154))];
AssertEqual(~results, <#lev`special, #{s[3] : s in lev`special}>, <1 + norbits, 1 + norbits>,
    "N=154: the cusp and one point per rational CM orbit, all distinct");
AssertEqual(~results, lev`special[1][3], lev`cusp, "N=154: the first special point is the cusp");

r, lev := CertifyRationalSpecialFiber(lev, SpecialIndex(lev, -28));
AssertEqual(~results, <r`proved, r`mult, RestSummary(r)>, <true, 2, [<1, 1, "exceptional", true>]>,
    "N=154 154a1 y=CM -28: fiber 2 y + x, x proved exceptional");
if #r`rest eq 1 then
    x := X ! Eltseq(r`rest[1][3]);
    AssertEqual(~results, x, X ! [-1, -56, 3], "N=154 154a1 y=CM -28: x = (-1 : -56 : 3)");
    AssertEqual(~results, lev`pi(x), r`Q, "N=154 154a1 y=CM -28: pi(x) = pi(y), evaluated exactly");
end if;

r, lev := CertifyRationalSpecialFiber(lev, 1);
AssertEqual(~results, <r`proved, r`Q, r`mult, RestSummary(r)>,
    <true, E ! 0, 1, [<2, 1, "CM pair disc -252", true>]>,
    "N=154 154a1 cusp: fiber over O is the cusp + the disc -252 CM pair");
d2, lev := CertifyDegree2CMFiber(lev, -252);
AssertEqual(~results, <d2`verdict, d2`Q, d2`third_label>, <"b", E ! 0, "cusp">,
    "N=154 154a1 D=-252: the degree-2 certificate puts the pair in the fiber over O with the cusp");

r, lev := CertifyRationalSpecialFiber(lev, SpecialIndex(lev, -84));
AssertEqual(~results, <r`proved, r`mult, Sort([t[3] : t in RestSummary(r)])>,
    <true, 1, ["CM disc -24", "CM disc -52"]>, "N=154 154a1 y=CM -84: fiber y + CM -52 + CM -24");

r, lev := CertifyRationalSpecialFiber(lev, SpecialIndex(lev, -1848));
AssertEqual(~results, <r`proved, RestSummary(r)>, <true, [<2, 1, "not special", true>]>,
    "N=154 154a1 y=CM -1848: fiber y + a degree-2 place proved not special");

// The disc -40 point is a base point of the cached representation; its
// image comes from the function field of X.
r, lev := CertifyRationalSpecialFiber(lev, SpecialIndex(lev, -40));
AssertEqual(~results, <r`proved, r`how, r`Q>, <true, "image from the function field at a base point", E ! [3, -3, 1]>,
    "N=154 154a1 y=CM -40: base point, pi(y) = (3 : -3 : 1) from the function field");

// Fails closed.
unproved := lev;
unproved`map_ok := false;
unproved`map_reason := "marked unproved by the test";
r := CertifyRationalSpecialFiber(unproved, 1);
AssertEqual(~results, r`proved, false, "N=154 154a1 cusp: NOT PROVED when the map is not proved");
// Cut to 10 terms, nothing can be separated or certified.  The enclosures
// kept from the full series are dropped too.
short := lev;
short`fs := [f + O(Parent(f).1^10) : f in lev`fs];
short`deg2_enc := AssociativeArray();
for d in [0, -28] do
    r := CertifyRationalSpecialFiber(short, SpecialIndex(short, d));
    AssertEqual(~results, r`proved, false, Sprintf("N=154 154a1 y=%o: NOT PROVED with 10-term series", d));
end for;
// A CM point that is not rational cannot be recognized as a point of the
// model: RationalSpecialPoints stops with an error naming the level and disc.
fake := lev;
fake`rat_cm := [<-28, CMOrbitForms(-252, 154)[1]>];
msg := "";
try
    _ := RationalSpecialPoints(fake);
catch err
    msg := err`Object;
end try;
AssertEqual(~results, Position(msg, "N = 154") gt 0 and Position(msg, "disc -28") gt 0, true,
    "N=154: a point that is not rational stops RationalSpecialPoints with an error naming N and the disc");

// The longer forms used when a rational CM point is not proved with the
// cached ones: rebuilt in memory, they extend the cached forms.
fl := LongForms(lev, 3100);
m := Minimum([AbsolutePrecision(f) : f in lev`fs]) - 1;
AssertEqual(~results, <[AbsolutePrecision(f) : f in fl],
    forall{i : i in [1..#fl] | forall{n : n in [0..m] | Coefficient(fl[i], n) eq Coefficient(lev`fs[i], n)}}>,
    <[3100, 3100], true>, "N=154: LongForms extends the cached forms to 3100 terms");

// ---------------------------------------------------------------------------
printf "\n=== 2. X_0(318)* -> 318c1, canonical model ===\n";
// ---------------------------------------------------------------------------
lev := SpecialFiberLevelData(318, "318c1");
X := lev`X;
r, lev := CertifyRationalSpecialFiber(lev, SpecialIndex(lev, -15));
AssertEqual(~results, <r`proved, r`how, r`mult, RestSummary(r)>,
    <true, "image from the function field at a base point", 2, [<1, 1, "exceptional", true>]>,
    "N=318 318c1 y=CM -15: base point, fiber 2 y + x, x proved exceptional");
if #r`rest eq 1 then
    AssertEqual(~results, X ! Eltseq(r`rest[1][3]), X ! [8, -2, 1], "N=318 318c1 y=CM -15: x = (8 : -2 : 1)");
end if;

r, lev := CertifyRationalSpecialFiber(lev, 1);
AssertEqual(~results, <r`proved, r`Q, r`mult, Sort([t[3] : t in RestSummary(r)])>,
    <true, lev`E ! 0, 1, ["CM disc -168", "CM disc -36"]>,
    "N=318 318c1 cusp: fiber over O is the cusp + CM -36 + CM -168");

// ---------------------------------------------------------------------------
printf "\n=== 3. X_0(185)* -> 185c2: an elliptic base point ===\n";
// ---------------------------------------------------------------------------
// The disc -4 point is elliptic of order 2 and a base point of the cached
// representation.
lev := SpecialFiberLevelData(185, "185c2");
i := SpecialIndex(lev, -4);
AssertEqual(~results, CMStabilizerOrder(lev`special[i][2], 185), 2, "N=185 D=-4: elliptic of order 2");
r, lev := CertifyRationalSpecialFiber(lev, i);
AssertEqual(~results, <r`proved, r`how, r`Q>,
    <true, "image from the function field at a base point", lev`E ! [11/4, -49/8, 1]>,
    "N=185 185c2 y=CM -4: pi(y) = (11/4 : -49/8 : 1) from the function field, fiber proved");

Report(~results, "test_rational_special_fibers");
