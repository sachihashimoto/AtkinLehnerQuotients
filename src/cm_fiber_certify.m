// src/cm_fiber_certify.m
//
// Proofs about the fibers of a triple cover pi : X_0(N)* -> E through the CM
// points of degree 2.  Let D be a discriminant whose CM points on X_0(N)* are
// exactly two points P, P', defined over a quadratic field and swapped by its
// nontrivial automorphism (conjugate points).  Then exactly one of these holds:
//   (a) pi(P) != pi(P').  Then pi(P) is not a rational point of E, so no
//       fiber over a rational point meets {P, P'}.
//   (b) pi(P) = pi(P') = Q in E(Q).  Then pi^*(Q) = P + P' + x for a rational
//       point x of X_0(N)*, the third point.
// For each such D this file proves one of the two, or says it could not.
// It also computes exactly the fiber pi^*(pi(y)) through each rational
// special point y (the cusp and the rational CM points) and classifies its
// other points; see "Fibers over the rational special points" below.
//
// Entry points:  Deg2FiberLevelData(N, Elabel)     everything one cover needs:
//                    the cached map (re-proved by CertifyTripleCoverMap),
//                    its polynomial representations, the forms and constants
//                CertifyDegree2CMFiber(lev, D)     the proof for one disc
//                CertifyDegree2CMFibers(N, Elabel) every degree-2 disc of N
//                Degree2CMDiscs(N)                 those discs
//                CMPointEnclosure(lev, form, bits) proved discs around the
//                    coordinates of a CM point on the model
//                ClassifyRationalPointExactly(lev, x)   cusp / CM / exceptional
//                AlternativeRepresentation(lev, form, bits)   a proved
//                    representation of pi that does not vanish at a CM point
//                Deg2FiberResultLine(r)            one log line for a result of
//                    CertifyDegree2CMFiber
//                SpecialFiberLevelData(N, Elabel)  Deg2FiberLevelData plus the
//                    rational special points, exact and proved
//                    (RationalSpecialPoints)
//                CertifyRationalSpecialFiber(lev, i)   the fiber through the
//                    i-th special point, every other point classified
//                CertifyRationalSpecialFibers(N, Elabel)   all of them
//                SpecialFiberResultLine(r)         one log line for a result of
//                    CertifyRationalSpecialFiber
//                ClassifiedTripleCovers()          the 49 covers [<N, Elabel>]
//                    of data/triple_cover_classification.txt
//
// Load this file directly; it loads src/triple_covers.m (and so
// src/AtkinLehner.m) itself.  Scripts: scripts/certify_deg2_cm_fibers.m and
// scripts/certify_rational_special_fibers.m.
//
// Words used below.  pi is given by a representation: three polynomials
// (F1 : F2 : F3) in the coordinates of X whose values at a point are the
// coordinates of its image.  A base point is a point where all three
// vanish; there another representation of the same map is needed.  A disc
// is a complex number known only up to a radius: a centre and a radius, both
// exact rationals, guaranteed to contain the true value, as in
// src/cm_certify.m.
//
// How (a) is proved.  The coordinates of X are the cached q-expansions of
// the forms f_1, ..., f_g.  That they satisfy the equations of X is proved by
// comparing enough coefficients (the Sturm bound, in StarModelWithForms).  So
// the CM point given by an exact quadratic form [A, B, C], with root tau, has
// coordinates (f_1(tau) : ... : f_g(tau)).  At an elliptic point (one fixed by
// a nontrivial element of the group) every form vanishes, and the coordinates
// are the first derivatives that do not vanish.  The series are summed in
// disc arithmetic, and the omitted tail is bounded using Deligne's bound on
// the coefficients of the forms, so the discs provably contain the
// coordinates.  Each representation of pi is evaluated on the discs; if some
// 2x2 determinant of (pi(P), pi(P')) is a disc that does not contain 0, the
// two images differ.  That also proves the representation is not 0 at either
// point, so a base point cannot fake a difference.
//
// Base points.  When the CM points are base points of the cached
// representation, a genus 2 model calls Magma's Extend(pi), which returns
// representations with no common zero (cheap in genus 2).  On a canonical
// model Extend can run for a very long time.  Instead the representation is
// proved to vanish at both points, and if its first derivatives along X do
// not all vanish they give the image, enclosed the same way.  At a base point
// of higher order, (b), which needs no representation at the point, is tried
// with a candidate Q from a floating-point Taylor expansion.  Then a
// representation that does not vanish there is found by q-expansion linear
// algebra (AlternativeRepresentation).  None exists when the image is O, but
// then the image is rational and (b) applies.  Every representation besides
// the cached one is proved to give the same map before it is used: the
// cross products F_i G_j - F_j G_i are shown to lie in the ideal of
// polynomials vanishing on X, an exact computation.
//
// How (b) is proved.  The image is recognized numerically as a rational point
// Q, the fiber pi^*(Q) is computed exactly (Pullback), and a degree-2 place
// (a conjugate pair of points) of that fiber is proved to be the disc-D CM
// points by PlaceIsProvedCM.  That proof, and the proof that a polynomial in
// the forms vanishes at a CM point (CertifyPolynomialsVanishAtCM), use the
// integrality argument of src/cm_certify.m: suitably scaled, the value at a
// CM point is an algebraic integer, so a proved bound below 1 forces it to
// be 0.
//
// The third point x of a (b) fiber is classified exactly: the cusp by
// comparison with the leading coefficients of the forms; a CM point by the
// certificates of src/cm_certify.m; and exceptional when it is not the cusp
// and, for every rational CM point of X_0(N)*, it is provably a different
// point: some 2x2 determinant of (x, that CM point) is a disc not containing
// 0 (on a genus 2 model, the analogous test for the weights (1, 3, 1)).
//
// Everything fails closed: a case that is neither proved (a) nor proved (b)
// is reported NOT PROVED with the reason, never as cleared.  So is a fiber
// over a special point with a point that is not classified, and a rational
// CM point that is not found on the model or not proved is an error.
//
// Fibers over the rational special points.  The CM point of a rational
// discriminant d is found by recognizing the centres of its enclosure as a
// rational point of X (floating point, so only a candidate) and proved to be
// the disc-d CM point by the certificates of src/cm_certify.m.  The cusp is
// exact (CuspOfModel).  The image pi(y) = Q is the value of a representation
// that does not vanish at y; or O at the cusp, which the map certificate
// proves; or, at a base point, the value at y of the coordinate functions of
// pi in the function field of X.  All three are exact, and y is also found in
// the exact fiber pi^*(Q).  A rational point z of the fiber is classified
// exactly: z equal to a proved special point has its label, and any other z
// must be proved exceptional by ClassifyRationalPointExactly.  A degree-2
// place is a CM pair proved by PlaceIsProvedCM, or not special: both of its
// points are proved different from every CM point of degree 2, by enclosures
// of its exact coordinates against those of the CM points.  The only special
// points of degree 2 are CM points, since the cusp is rational.
//
// The list of discriminants is Degree2Points (src/fields_of_definition.m),
// the rational CM discriminants come from RationalCMDiscs; their completeness
// rests on the class number tables of src/cm_orders.m.

load "src/triple_covers.m";

// ---------------------------------------------------------------------------
// Disc arithmetic helpers (discs <x, y, r> as in src/cm_certify.m)
// ---------------------------------------------------------------------------

function CBZero()
    return <0/1, 0/1, 0/1>;
end function;

function CBContainsZero(z, p)
    return CBAbsLower(z, p) le 0;
end function;

function CBSub(z, w)
    return <z[1] - w[1], z[2] - w[2], z[3] + w[3]>;
end function;

// Disc enclosing P(v_1, ..., v_n) over the discs vals, for P with integer
// coefficients.  Powers of each variable are formed once.
function PolyDiscValue(P, vals, p)
    n := #vals;
    pows := [];
    for i in [1..n] do
        row := [<1/1, 0/1, 0/1>];
        for k in [1..Degree(P, i)] do Append(~row, CBMul(row[k], vals[i], p)); end for;
        Append(~pows, row);
    end for;
    z := CBZero();
    cs := Coefficients(P); ms := Monomials(P);
    for t in [1..#cs] do
        ex := Exponents(ms[t]);
        w := <1/1, 0/1, 0/1>;
        for i in [1..n] do
            if ex[i] gt 0 then w := CBMul(w, pows[i][ex[i] + 1], p); end if;
        end for;
        z := CBAdd(z, CBScale(Integers()!cs[t], w));
    end for;
    return z;
end function;

// True when the two points of P^2 with coordinates in the discs u and v are
// proved different: some 2x2 minor is a disc not containing 0.  A nonzero
// minor also proves both vectors nonzero.
function PlanePointsProvedDistinct(u, v, p)
    for ij in [[1, 2], [1, 3], [2, 3]] do
        i, j := Explode(ij);
        m := CBSub(CBMul(u[i], v[j], p), CBMul(u[j], v[i], p));
        if not CBContainsZero(m, p) then return true; end if;
    end for;
    return false;
end function;

// The same in P^(g-1), all minors.
function ProjectivePointsProvedDistinct(u, v, p)
    for i in [1..#u] do
        for j in [i + 1..#u] do
            m := CBSub(CBMul(u[i], v[j], p), CBMul(u[j], v[i], p));
            if not CBContainsZero(m, p) then return true; end if;
        end for;
    end for;
    return false;
end function;

// The same in the weighted plane P(1, 3, 1) of a genus 2 model, where no point
// has X = Z = 0: two points (X : Y : Z) are equal exactly when X1 Z2 = X2 Z1
// and Y1 a(X2, Z2) = Y2 a(X1, Z1) for every cubic monomial a.
function WeightedPointsProvedDistinct(u, v, p)
    if not CBContainsZero(CBSub(CBMul(u[1], v[3], p), CBMul(v[1], u[3], p)), p) then
        return true;
    end if;
    for ab in [[3, 0], [2, 1], [1, 2], [0, 3]] do
        a, b := Explode(ab);
        mu := <1/1, 0/1, 0/1>; mv := <1/1, 0/1, 0/1>;
        for k in [1..a] do mu := CBMul(mu, u[1], p); mv := CBMul(mv, v[1], p); end for;
        for k in [1..b] do mu := CBMul(mu, u[3], p); mv := CBMul(mv, v[3], p); end for;
        if not CBContainsZero(CBSub(CBMul(u[2], mv, p), CBMul(v[2], mu, p)), p) then
            return true;
        end if;
    end for;
    return false;
end function;

// ---------------------------------------------------------------------------
// Level data
// ---------------------------------------------------------------------------

// The 49 covers [<N, Elabel>], read from the classification table: rows whose
// first field is the top level N and whose third field is the Cremona label
// of E.
function ClassifiedTripleCovers()
    rows := [];
    for line in Split(Read("data/triple_cover_classification.txt"), "\n") do
        toks := [t : t in Split(line, " ") | t ne ""];
        if #toks ge 8 and Regexp("^[0-9]+$", toks[1]) and Regexp("^[0-9]+[a-z]+[0-9]+$", toks[3]) then
            Append(~rows, <StringToInteger(toks[1]), toks[3]>);
        end if;
    end for;
    error if #rows ne 49, Sprintf("expected 49 covers in the classification, read %o", #rows);
    return rows;
end function;

Deg2FiberLevel := recformat<
    N, Elabel, X, E, pi, c, hyp,
    fs,          // the forms whose values are the coordinates of X
    Cs,          // their Deligne constants
    ell_pts,     // EllipticDiscsByOrder(N)
    reps,        // polynomial representations of pi, denominators cleared; the
                 // first is the cached one, every later one is proved equal to it
    rep_notes,   // for each entry of reps, how it was obtained ("" for the first)
    extended,    // whether reps already holds those of Extend(pi)
    cusp,        // the cusp, an exact point of X
    rat_cm,      // [<d, form>] for the rational CM points
    map_ok, map_reason,
    // filled by SpecialFiberLevelData, for the fibers over the rational
    // special points
    special,     // [<d, form, P>]: the cusp (d = 0) and the proved rational CM points
    special_note,  // how the CM points were proved, for the log
    deg2_discs,  // Degree2CMDiscs(N)
    deg2_enc,    // enclosures of the degree-2 CM points, keyed by <D, bits>
    pullbacks >; // the fibers computed so far, keyed by the image point

// Clear denominators across one representation (a common scalar, so the
// projective image is unchanged).  Values at rescaled coordinates give the
// same point of E only when the polynomials are homogeneous of one degree for
// the weights of the ambient space (1, 3, 1 on a genus 2 model), so a
// representation that is not is refused: ok = false.
function IntegralRepresentation(rep, hyp)
    wts := hyp select [1, 3, 1] else [1 : i in [1..Rank(Parent(rep[1]))]];
    degs := &join[{Integers() | &+[wts[i]*Exponents(m)[i] : i in [1..#wts]] : m in Monomials(F)} : F in rep];
    if #degs ne 1 then return false, _; end if;
    den := LCM(&cat[[Integers() | Denominator(c) : c in Coefficients(F)] : F in rep]);
    return true, [den*F : F in rep];
end function;

// The cusp of X: the leading coefficients of the forms on a canonical model.
// On a genus 2 model with x = f_1/f_2 and Valuation(f_i) = i, it is the
// weighted point (1 : -c2/c1^2 : 0), c_i the leading coefficient of f_i (see
// LabelAndAnalyze_hyperelliptic).  Returns false if the forms do not have the
// expected shape.
function CuspOfModel(X, fs, hyp)
    if hyp then
        if #fs ne 2 or Valuation(fs[1]) ne 1 or Valuation(fs[2]) ne 2 then
            return false, _;
        end if;
        c1 := Coefficient(fs[1], 1); c2 := Coefficient(fs[2], 2);
        return true, X ! [1, -c2/c1^2, 0];
    end if;
    v := Minimum([Valuation(f) : f in fs]);
    return true, X ! [Rationals() | Coefficient(f, v) : f in fs];
end function;

function Deg2FiberLevelData(N, Elabel)
    pi, X, E, fs, Sstar, c := BuildTripleCover(N, Elabel : allow_Ef := true);
    hyp := Type(X) eq CrvHyp;
    error if not (#Sstar gt 0 and Type(Sstar[1]) eq RngSerPowElt),
        Sprintf("Deg2FiberLevelData: no cached star forms for N = %o", N);
    map_ok, map_reason := CertifyTripleCoverMap(pi, X, E, Sstar, N, c);
    okc, cusp := CuspOfModel(X, Sstar, hyp);
    error if not okc, Sprintf("Deg2FiberLevelData: N = %o, forms not in the expected echelon shape", N);
    ell_pts := EllipticDiscsByOrder(N);
    okr, rep := IntegralRepresentation(DefiningPolynomials(pi), hyp);
    reps := okr select [rep] else [];
    rep_notes := okr select [""] else [];
    rat_cm := [];
    for d in Sort(Setseq(Keys(RationalCMDiscs(N)))) do
        for form in CMOrbitForms(d, N) do Append(~rat_cm, <d, form>); end for;
    end for;
    return rec< Deg2FiberLevel | N := N, Elabel := Elabel, X := X, E := E, pi := pi,
        c := c, hyp := hyp, fs := Sstar, Cs := DeligneConstants(Sstar, N),
        ell_pts := ell_pts, reps := reps, rep_notes := rep_notes,
        extended := false, cusp := cusp, rat_cm := rat_cm,
        map_ok := map_ok, map_reason := map_reason >;
end function;

// Adds the triple G to lev`reps, with the note saying where it came from,
// after proving that it gives the same map as the cached representation F:
// every F_i G_j - F_j G_i lies in the ideal of X.  Then wherever G does not
// vanish its value is pi of the point, so a wrong triple, even a valid map
// such as pi followed by negation on E, is refused.  Returns lev and whether
// G is in lev`reps.
function AddRepresentation(lev, G, note)
    if G in lev`reps then return lev, true; end if;
    F := lev`reps[1];
    I := Ideal(lev`X);
    for ij in [[1, 2], [1, 3], [2, 3]] do
        i, j := Explode(ij);
        if F[i]*G[j] - F[j]*G[i] notin I then return lev, false; end if;
    end for;
    Append(~lev`reps, G);
    Append(~lev`rep_notes, note);
    return lev, true;
end function;

// Returns lev with the representations of Extend(pi) added to lev`reps.
// Extend is called afresh rather than read from the map cache, which stores
// only one of its representations, and each one is proved by
// AddRepresentation.  A morphism from a smooth curve has, at each point, a
// representation that does not vanish there, so these cover every point.
function ExtendRepresentations(lev)
    if lev`extended then return lev; end if;
    for alt in AllDefiningPolynomials(Extend(lev`pi)) do
        okr, r := IntegralRepresentation(alt, lev`hyp);
        if okr then lev := AddRepresentation(lev, r, "image from Extend(pi)"); end if;
    end for;
    lev`extended := true;
    return lev;
end function;

// ---------------------------------------------------------------------------
// Proved enclosures of the coordinates of a CM point
// ---------------------------------------------------------------------------

// Discs around 12^k theta^k f_i(tau) for the cached forms f_i at the root tau
// of `form`, with the series tail aimed at 2^-bits (at most the cached terms
// are used) and included through the Deligne constants.  Ball precision is
// p = bits + 64.  Returns ok (false if the series is too short for a tail
// bound), the discs, and the tail factor.
function CMFormValueDiscs(lev, form, k, bits)
    fs := lev`fs;
    p := bits + 64;
    avail := Minimum([AbsolutePrecision(f) : f in fs]) - 1;
    RRf := RealField(30);
    logr := -Pi(RRf)*Sqrt(RRf!(4*form[1]*form[3] - form[2]^2))/form[1];
    m := Minimum(avail, Ceiling((bits*Log(RRf!2) + 30 + 8*(k + 1))/(-logr)));
    sums, tail := CMBasisValues(fs, form, k + 1, m, p);
    if tail lt 0 then return false, [], tail; end if;
    // The exact tail has a denominator of millions of bits (a power r^(m+1));
    // an upper bound on a 2^(-2p) grid keeps the products cheap.
    s := 2^(2*p);
    tail := Ceiling(tail*s)/s;
    return true, [<sums[i][1], sums[i][2], sums[i][3] + lev`Cs[i]*tail> : i in [1..#fs]], tail;
end function;

// The k for which 2^-k brings the largest centre of the discs near 1.
function RescaleExponent(coords)
    big := Maximum([Maximum(Abs(z[1]), Abs(z[2])) : z in coords]);
    if big eq 0 then return false, 0; end if;
    if big lt 1 then return true, -Ilog2(Floor(1/big) + 1); end if;
    return true, Ilog2(Floor(big) + 1);
end function;

// Discs around the coordinates of the CM point given by `form` on the model.
// e is the exact stabilizer order (CMStabilizerOrder), so at an elliptic point
// the values are the leading Taylor coefficients 12^(e-1) theta^(e-1) f(tau),
// which give the point because every form vanishes to order e-1 there.
// Canonical model: one disc per coordinate.  Genus 2 model: (X : Y : Z) =
// (f : W : h) with W the leading coefficient of h theta(f) - f theta(h), as in
// CertifyHyperellipticCMPoints.  The point is rescaled by a power of 2 so its
// largest coordinate is near 1 (projective, weighted on genus 2).
// Returns ok, discs, p (the ball precision used), tail.
function CMPointEnclosure(lev, form, bits)
    e := CMStabilizerOrder(form, lev`N);
    p := bits + 64;
    if not lev`hyp then
        ok, coords, tail := CMFormValueDiscs(lev, form, e - 1, bits);
        if not ok then return false, [], p, tail; end if;
    else
        vk := AssociativeArray();
        tail := 0;
        for k in [e - 1..2*e - 1] do
            ok, v, t := CMFormValueDiscs(lev, form, k, bits);
            if not ok then return false, [], p, t; end if;
            vk[k] := v; tail := Maximum(tail, t);
        end for;
        w := CBZero();
        for i in [e - 1..2*e - 1] do
            j := 3*e - 2 - i;
            if j eq i then continue; end if;
            cf := Factorial(e - 1)^3*(j - i)/(Factorial(i)*Factorial(j));
            w := CBAdd(w, CBScale(cf, CBMul(vk[i][2], vk[j][1], p)));
        end for;
        coords := [vk[e - 1][1], CBScale(1/12, w), vk[e - 1][2]];
    end if;
    okk, k := RescaleExponent(coords);
    if not okk then return false, [], p, tail; end if;
    if lev`hyp then
        coords := [CBScale(2^-k, coords[1]), CBScale(2^(-3*k), coords[2]), CBScale(2^-k, coords[3])];
    else
        coords := [CBScale(2^-k, z) : z in coords];
    end if;
    return true, coords, p, tail;
end function;

// The image of pi at a non-elliptic CM point of a canonical model at which
// every polynomial of the representation rep vanishes (the caller proves that
// with CertifyPolynomialsVanishAtCM).  Near the point tau is a local
// coordinate on X, and G_i(tau) = rep[i](f(tau)) vanishes at tau_0, so pi(P),
// the limit of (G_1 : G_2 : G_3), is the vector of first derivatives
//     sum_j (d rep[i] / d x_j)(f(tau_0)) * theta f_j(tau_0)
// as soon as that vector is not 0.  Returns ok and discs around 12 times that
// vector (rescaled by a power of 2); ok is false at an elliptic point or when
// no derivative disc excludes 0.
function BasePointImageDiscs(lev, rep, form, bits)
    if lev`hyp or CMStabilizerOrder(form, lev`N) ne 1 then return false, _; end if;
    p := bits + 64;
    ok, v := CMFormValueDiscs(lev, form, 0, bits);
    if not ok then return false, _; end if;
    ok, w := CMFormValueDiscs(lev, form, 1, bits);
    if not ok then return false, _; end if;
    okk, k := RescaleExponent(v);
    if not okk then return false, _; end if;
    v := [CBScale(2^-k, z) : z in v];
    w := [CBScale(2^-k, z) : z in w];
    img := [];
    for F in rep do
        z := CBZero();
        for j in [1..#v] do
            dF := Derivative(F, j);
            if dF ne 0 then z := CBAdd(z, CBMul(PolyDiscValue(dF, v, p), w[j], p)); end if;
        end for;
        Append(~img, z);
    end for;
    if forall{z : z in img | CBContainsZero(z, p)} then return false, _; end if;
    return true, img;
end function;

// A further representation of pi on a canonical model, one that does not
// vanish at the CM point given by `form`.  With (F1 : F2 : F3) the cached
// representation, x o pi = F1/F3 and y o pi = F2/F3; q-expansion linear
// algebra gives forms A, B of degree d with A = (x o pi) B, and a choice with
// B proved nonzero at the point (disc enclosure) is kept, likewise C, D for
// y o pi.  A F3 - B F1 and C F3 - D F2 are then checked to lie in the ideal of
// X, which makes [A D : C B : B D] a representation of pi, and B D is nonzero
// at the point.  Such B exists for d large enough unless the point is a pole
// of x o pi, that is, unless its image is O.  Returns ok and the
// representation.
function AlternativeRepresentation(lev, form, bits : maxdeg := 5, nterms := 800)
    if lev`hyp then return false, _; end if;
    ok, coords, p := CMPointEnclosure(lev, form, bits);
    if not ok then return false, _; end if;
    X := lev`X;
    R := CoordinateRing(AmbientSpace(X));
    F := lev`reps[1];
    L<q> := LaurentSeriesRing(Rationals());
    prec := Minimum(nterms, Minimum([AbsolutePrecision(f) : f in lev`fs]));
    fsL := [L ! (f + O(Parent(f).1^prec)) : f in lev`fs];
    Fv := [Evaluate(Fi, fsL) : Fi in F];
    targets := [Fv[1]/Fv[3], Fv[2]/Fv[3]];
    I := Ideal(X);
    found := [* *];
    for t in [1, 2] do
        tgt := targets[t];
        got := false;
        for d in [1..maxdeg] do
            mons := Setseq(MonomialsOfDegree(R, d));
            mser := [Evaluate(m, fsL) : m in mons];
            cols := mser cat [-tgt*m : m in mser];
            minv := Minimum([Valuation(c) : c in cols]);
            maxv := Minimum([AbsolutePrecision(c) : c in cols]) - 1;
            if maxv - minv + 1 lt #cols + 25 then break; end if;
            mat := Matrix(Rationals(), [[Coefficient(c, j) : j in [minv..maxv]] : c in cols]);
            ker := KernelMatrix(mat);
            n := #mons;
            cands := [Eltseq(ker[i]) : i in [1..Nrows(ker)]];
            if Nrows(ker) gt 1 then
                Append(~cands, Eltseq(&+[(i + 1)*ker[i] : i in [1..Nrows(ker)]]));
            end if;
            for v in cands do
                Bpol := &+[v[n + j]*mons[j] : j in [1..n]];
                if Bpol eq 0 then continue; end if;
                okb, Bi := IntegralRepresentation([Bpol], false);
                if CBContainsZero(PolyDiscValue(Bi[1], coords, p), p) then continue; end if;
                Apol := &+[v[j]*mons[j] : j in [1..n]];
                if Apol*F[3] - Bpol*F[t] notin I then continue; end if;
                Append(~found, <Apol, Bpol>);
                got := true;
                break;
            end for;
            if got then break; end if;
        end for;
        if not got then return false, _; end if;
    end for;
    A, B := Explode(found[1]);
    C, Dp := Explode(found[2]);
    okr, rep := IntegralRepresentation([A*Dp, C*B, B*Dp], false);
    if not okr then return false, _; end if;
    return true, rep;
end function;

// Sanity check that the enclosure is consistent with the model: every
// defining equation of X, evaluated on the discs, gives a disc containing 0.
// It cannot prove anything, but it catches a wrong coordinate formula.
function EnclosureOnModel(lev, coords, p)
    for F in DefiningPolynomials(lev`X) do
        Fi := F*LCM([Integers() | Denominator(c) : c in Coefficients(F)]);
        if not CBContainsZero(PolyDiscValue(Fi, coords, p), p) then return false; end if;
    end for;
    return true;
end function;

// Discs for pi at the enclosed point under each representation that is
// proved not to vanish there, in the order of lev`reps, as pairs
// <discs, note> with the note of lev`rep_notes.
function ImageDiscs(lev, coords, p)
    out := [];
    for i in [1..#lev`reps] do
        u := [PolyDiscValue(F, coords, p) : F in lev`reps[i]];
        if exists{z : z in u | not CBContainsZero(z, p)} then
            Append(~out, <u, lev`rep_notes[i]>);
        end if;
    end for;
    return out;
end function;

// ---------------------------------------------------------------------------
// Classifying a rational point exactly
// ---------------------------------------------------------------------------

function PointsProvedDistinct(lev, u, v, p)
    return lev`hyp select WeightedPointsProvedDistinct(u, v, p)
                     else ProjectivePointsProvedDistinct(u, v, p);
end function;

// Status of the rational point x of X: "cusp", "CM disc d" or "exceptional",
// and whether that status is proved.  CM labels are proved by the
// certificates of src/cm_certify.m; "exceptional" means x is not the cusp
// (exact) and is proved different from every rational CM point (enclosures).
function ClassifyRationalPointExactly(lev, x)
    X := lev`X;
    if X ! Eltseq(x) eq lev`cusp then return "cusp", true; end if;
    co := [Rationals() | c : c in Eltseq(x)];
    unsep := [];
    for t in lev`rat_cm do
        d, form := Explode(t);
        sep := false;
        for bits in [64, 160] do
            ok, coords, p := CMPointEnclosure(lev, form, bits);
            if not ok then continue; end if;
            xd := [<c, 0/1, 0/1> : c in co];
            if PointsProvedDistinct(lev, xd, coords, p) then sep := true; break; end if;
        end for;
        if not sep then Append(~unsep, t); end if;
    end for;
    if #unsep eq 0 then return "exceptional", true; end if;
    for t in unsep do
        d, form := Explode(t);
        e := CMStabilizerOrder(form, lev`N);
        pf := lev`hyp select CertifyHyperellipticCMPoint(lev`N, lev`fs, lev`Cs, co, form, e)
                        else CertifyRationalCMPoint(lev`N, lev`fs, lev`Cs, co, form, e);
        if pf then return Sprintf("CM disc %o", d), true; end if;
    end for;
    return Sprintf("unresolved (not separated from CM discs %o)", [t[1] : t in unsep]), false;
end function;

// ---------------------------------------------------------------------------
// One discriminant
// ---------------------------------------------------------------------------

Deg2FiberResult := recformat< N, Elabel, D, verdict, reason, Q, third, third_label,
    third_proved, bits, note >;

// The exact part of case (b): given a candidate Q in E(Q), pull Q back
// exactly and prove that a degree-2 place of the fiber is the pair of disc-D
// CM points.  Returns ok, the third point, and a reason when ok is false.
function CaseBFromQ(lev, D, Q)
    try
        PB := Pullback(lev`pi, Divisor(Q));
    catch err
        return false, _, Sprintf("pullback of %o failed", Q);
    end try;
    plcs, mults := Support(PB);
    cm_place := 0;
    for i in [1..#plcs] do
        if Degree(plcs[i]) eq 2 and mults[i] eq 1 and
           PlaceIsProvedCM(plcs[i], lev`X, lev`fs, lev`Cs, lev`N, D, lev`ell_pts) then
            cm_place := i; break;
        end if;
    end for;
    if cm_place eq 0 then
        return false, _, Sprintf("no degree-2 place of the fiber over %o proved to be the disc-%o CM points", Q, D);
    end if;
    // pi^*(Q) has degree 3, so the rest is one rational point of multiplicity 1
    rest := [i : i in [1..#plcs] | i ne cm_place];
    if #rest ne 1 or Degree(plcs[rest[1]]) ne 1 or mults[rest[1]] ne 1 then
        return false, _, Sprintf("fiber over %o has an unexpected shape", Q);
    end if;
    return true, RepresentativePoint(plcs[rest[1]]), "";
end function;

// Case (b) from complex values vals of the image of one of the CM points:
// recognize them as a rational point Q (numerically, so Q is only a
// candidate), then CaseBFromQ.  Returns ok, Q, the third point, and a reason.
function CaseBFiber(lev, D, vals)
    okq, Q := RationalizeImage(lev`E, vals);
    if not okq then return false, _, _, "image not recognized as a rational point"; end if;
    ok, x, why := CaseBFromQ(lev, D, Q);
    if not ok then return false, _, _, why; end if;
    return true, Q, x, "";
end function;

function DiscCentres(u, p)
    CC := ComplexField(Maximum(60, p div 3));
    return [CC!z[1] + CC.1*z[2] : z in u];
end function;

// Numerical value of pi at a CM point that is a base point of the
// representation rep (of any order): with u = 2 pi i (tau - tau_0), the
// polynomials G_i = rep[i](f(tau)) are expanded in u from the Taylor series
// of the forms, and the first order at which some coefficient is not
// negligible gives (G_1 : G_2 : G_3) in the limit.  Floating point only: the
// result is a candidate for CaseBFiber, never part of a proof.
function BasePointNumericImage(lev, rep, form : K := 6, prec := 100)
    CC := ComplexField(prec);
    A, B, C := Explode(form);
    tau := (-B + Sqrt(CC!(B^2 - 4*A*C)))/(2*A);
    if Imaginary(tau) lt 0 then tau := ComplexConjugate(tau); end if;
    q0 := Exp(2*Pi(CC)*CC.1*tau);
    PS<u> := PowerSeriesRing(CC, K + 1);
    fser := [];
    for f in lev`fs do
        derivs := [CC!0 : r in [0..K]];
        qn := CC!1;
        for n in [1..AbsolutePrecision(f) - 1] do
            qn *:= q0;
            a := Coefficient(f, n);
            if a eq 0 then continue; end if;
            for r in [0..K] do derivs[r + 1] +:= n^r*a*qn; end for;
        end for;
        Append(~fser, derivs);
    end for;
    big := Maximum([Abs(d[1]) : d in fser]);
    if big eq 0 then return false, _; end if;
    fser := [&+[(d[r + 1]/big)*u^r/Factorial(r) : r in [0..K]] + O(u^(K + 1)) : d in fser];
    G := [Evaluate(F, fser) : F in rep];
    for k in [0..K] do
        vec := [Coefficient(g, k) : g in G];
        if Maximum([Abs(c) : c in vec]) gt 10^-15 then return true, vec; end if;
    end for;
    return false, _;
end function;

// Proves (a) or (b) for the disc-D CM points of X_0(N)*.  Returns the result
// and the level data, which may have gained the representations of
// Extend(pi) on the way.
//
// (a) is tried on enclosures aimed at 2^-64, 2^-128 and 2^-256.  Images that
// are not separated at the first accuracy are usually equal, so (b) is tried
// there, and once more at the last accuracy if it has not succeeded.
//
// When no representation is proved nonzero at the CM points, they are base
// points of the representations at hand.  On a genus 2 model pi is then
// extended (cheap there).  On a canonical model, where Extend can take very
// long, the representation is proved to vanish at both points
// (CertifyPolynomialsVanishAtCM) and the image is read off its first
// derivatives (BasePointImageDiscs).  At a base point of higher order (b) is
// tried with the candidate Q from BasePointNumericImage (the only way when
// the image is O), then a representation that does not vanish there is
// constructed and proved (AlternativeRepresentation).
function CertifyDegree2CMFiber(lev, D)
    N := lev`N;
    res := rec< Deg2FiberResult | N := N, Elabel := lev`Elabel, D := D,
        verdict := "NOT PROVED", reason := "", third := "", third_label := "",
        third_proved := false, bits := 0, note := "" >;
    if not lev`map_ok then
        res`reason := "the triple-cover map is not proved: " cat lev`map_reason;
        return res, lev;
    end if;
    deg := DegreeOfFieldOfDefinitionOfCMPoint(N, D);
    forms := CMOrbitForms(D, N);
    if deg ne 2 or #forms ne 2 then
        res`reason := Sprintf("expected two conjugate CM points of degree 2, got %o point(s) of degree %o", #forms, deg);
        return res, lev;
    end if;

    reasons := [];
    vanishing := 0;     // index in lev`reps of a representation proved to vanish at both points
    tried_base := false;
    bitlist := [64, 128, 256];
    for bi in [1..#bitlist] do
        bits := bitlist[bi];
        encs := [];
        p := 0;
        for form in forms do
            ok, coords, p := CMPointEnclosure(lev, form, bits);
            if not ok then break; end if;
            Append(~encs, coords);
        end for;
        if #encs lt 2 then
            Append(~reasons, "series too short for the tail bound");
            break;
        end if;
        if not forall{c : c in encs | EnclosureOnModel(lev, c, p)} then
            res`reason := "enclosure of a CM point is inconsistent with the model";
            return res, lev;
        end if;
        ims := [ImageDiscs(lev, c, p) : c in encs];
        if exists{im : im in ims | #im eq 0} then
            if lev`hyp and not lev`extended then
                lev := ExtendRepresentations(lev);
                ims := [ImageDiscs(lev, c, p) : c in encs];
            elif not lev`hyp then
                if vanishing eq 0 then
                    e := CMStabilizerOrder(forms[1], N);
                    for i in [1..#lev`reps] do
                        if CertifyPolynomialsVanishAtCM(N, lev`fs, lev`Cs, lev`reps[i], forms, 2, e) then
                            vanishing := i; break;
                        end if;
                    end for;
                    if vanishing eq 0 then vanishing := -1; end if;
                end if;
                if vanishing gt 0 then
                    for k in [1..2] do
                        if #ims[k] gt 0 then continue; end if;
                        okd, img := BasePointImageDiscs(lev, lev`reps[vanishing], forms[k], bits);
                        if okd then ims[k] := [<img, "image from first derivatives at a base point">]; end if;
                    end for;
                end if;
            end if;
        end if;
        // A base point of higher order on a canonical model.  If the image is
        // O no representation avoids the point, but (b) needs none: try the
        // floating-point Taylor value as a candidate Q first, then construct a
        // representation that does not vanish there.
        if exists{im : im in ims | #im eq 0} and not lev`hyp and not tried_base then
            tried_base := true;
            okn, vals := BasePointNumericImage(lev, lev`reps[1], forms[1]);
            if okn then
                okb, Q, x, why := CaseBFiber(lev, D, vals);
                if okb then
                    res`verdict := "b"; res`bits := bits;
                    res`note := "Q from a Taylor expansion at a base point";
                    res`Q := Q; res`third := x;
                    res`third_label, res`third_proved := ClassifyRationalPointExactly(lev, x);
                    return res, lev;
                end if;
                Append(~reasons, "(b) from the base-point Taylor expansion: " cat why);
            else
                Append(~reasons, "no base-point Taylor value");
            end if;
            okalt, alt := AlternativeRepresentation(lev, forms[1], bits);
            if okalt then
                lev, okalt := AddRepresentation(lev, alt, "image from a representation found at a base point");
            end if;
            if okalt then
                for k in [1..2] do
                    if #ims[k] gt 0 then continue; end if;
                    u := [PolyDiscValue(Fi, encs[k], p) : Fi in alt];
                    if exists{z : z in u | not CBContainsZero(z, p)} then
                        ims[k] := [<u, "image from a representation found at a base point">];
                    end if;
                end for;
            else
                Append(~reasons, "no representation found that avoids the base point");
            end if;
        end if;
        if exists{im : im in ims | #im eq 0} then
            Append(~reasons, Sprintf("no representation of pi proved nonzero at a CM point at %o bits", bits));
            continue;
        end if;
        for u in ims[1] do
            for v in ims[2] do
                if PlanePointsProvedDistinct(u[1], v[1], p) then
                    res`verdict := "a"; res`bits := bits;
                    res`note := Join(Setseq({t : t in [u[2], v[2]] | t ne ""}), ", ");
                    return res, lev;
                end if;
            end for;
        end for;
        Append(~reasons, Sprintf("images not separated at %o bits", bits));
        if bi eq 1 or bi eq #bitlist then
            okb, Q, x, why := CaseBFiber(lev, D, DiscCentres(ims[1][1][1], p));
            if okb then
                res`verdict := "b"; res`bits := bits; res`note := ims[1][1][2];
                res`Q := Q; res`third := x;
                res`third_label, res`third_proved := ClassifyRationalPointExactly(lev, x);
                return res, lev;
            end if;
            Append(~reasons, Sprintf("(b) at %o bits: %o", bits, why));
        end if;
    end for;
    res`reason := Join(reasons, "; ");
    return res, lev;
end function;

// The discriminants whose CM points on X_0(N)* have degree 2, by |D|.
function Degree2CMDiscs(N)
    return Sort(Setseq(Keys(Degree2Points(N : compute_fields := false))),
        func<a, b | Abs(a) - Abs(b)>);
end function;

// Every degree-2 disc of X_0(N)* for the cover X_0(N)* -> Elabel.  Returns
// the list of results and the level data.
function CertifyDegree2CMFibers(N, Elabel : lev := false)
    if Type(lev) eq BoolElt then lev := Deg2FiberLevelData(N, Elabel); end if;
    out := [];
    for D in Degree2CMDiscs(N) do
        res, lev := CertifyDegree2CMFiber(lev, D);
        Append(~out, res);
    end for;
    return out, lev;
end function;

// One log line for a result.
function Deg2FiberResultLine(r)
    head := Sprintf("N = %-4o E = %-7o D = %-7o", r`N, r`Elabel, r`D);
    bp := r`note eq "" select "" else "; " cat r`note;
    if r`verdict eq "a" then
        return head cat Sprintf("proved (a): pi(P) != pi(P'), so pi(P) is not rational  [%o bits%o]", r`bits, bp);
    elif r`verdict eq "b" then
        return head cat Sprintf("proved (b): pi(P) = pi(P') = %o; fiber = CM pair + %o  [%o%o%o]",
            r`Q, r`third, r`third_label, r`third_proved select ", proved" else ", NOT PROVED", bp);
    end if;
    return head cat "NOT PROVED: " cat r`reason;
end function;

// ---------------------------------------------------------------------------
// Fibers over the rational special points
// ---------------------------------------------------------------------------

// A rational within tol of the real number t, with denominator at most some
// hb for which 2 tol hb^2 < 1, so that no other such rational is that close;
// or false.
function NearbyRational(t, tol)
    hb := 10;
    while 2*tol*hb^2 lt 1 do
        r := BestApproximation(t, hb);
        if Abs(t - r) le tol then return true, r; end if;
        hb *:= 10;
    end while;
    return false, _;
end function;

// The rational point of X whose coordinates the discs coords (from
// CMPointEnclosure at the given bits) enclose, recognized from the centres of
// the coordinate ratios.  Floating point, so the point is only a candidate.
// Each ratio a/b of discs with radii r_a, r_b is read to within 2^-(bits/2),
// or four times the bound (r_a + |a| r_b / |b|)/|b| on the error of the ratio
// of the centres when that is larger: when the cached terms are few for the
// point the discs are wide.  Canonical model: ratios to the
// largest coordinate.  Genus 2 model: (X/Z : Y/Z^3 : 1), or
// (1 : Y/X^3 : Z/X) when |Z| < |X|.
function RationalPointFromDiscs(lev, coords, bits, p)
    cube := func<z | CBMul(CBMul(z, z, p), z, p)>;
    if lev`hyp then
        X, Y, Z := Explode(coords);
        if CBAbsUpper(Z, p) ge CBAbsUpper(X, p) then
            pairs := [<X, Z>, <Y, cube(Z)>, <Z, Z>];
        else
            pairs := [<X, X>, <Y, cube(X)>, <Z, X>];
        end if;
    else
        _, j := Maximum([CBAbsUpper(z, p) : z in coords]);
        pairs := [<z, coords[j]> : z in coords];
    end if;
    CC := ComplexField(Maximum(60, p div 3));
    pt := [Rationals() | ];
    for ab in pairs do
        a, b := Explode(ab);
        lb := CBAbsLower(b, p);
        if lb eq 0 then return false, _; end if;
        err := (a[3] + CBAbsUpper(a, p)*b[3]/lb)/lb;
        tol := Maximum(2^(-(bits div 2)), 4*err);
        r := (CC!a[1] + CC.1*a[2])/(CC!b[1] + CC.1*b[2]);
        if Abs(Imaginary(r)) gt tol then return false, _; end if;
        ok, q := NearbyRational(Real(r), tol);
        if not ok then return false, _; end if;
        Append(~pt, q);
    end for;
    ok, P := IsCoercible(lev`X, pt);
    if not ok then return false, _; end if;
    return true, P;
end function;

// The forms lev`fs to prec terms, built in memory: the cache entry is not
// rewritten (see StarModelWithForms).  Fresh star forms are put in the basis
// of lev`fs by solving on the cached coefficients, which is exact since a
// cusp form is determined by its coefficients up to the Sturm bound.
function LongForms(lev, prec)
    N := lev`N;
    if lev`hyp then
        _, _, Sstar := XZeroNstarWithForms_hyperelliptic(N, 30);
        fresh := BoostFsPrec_hyperelliptic(Sstar, prec);
    else
        _, _, Sstar := XZeroNstarWithForms(N, 30);
        fresh := BoostFsPrec(Sstar, prec);
    end if;
    error if #fresh ne #lev`fs, Sprintf("LongForms: N = %o, no %o-term forms", N, prec);
    m := Minimum([AbsolutePrecision(f) : f in lev`fs]) - 1;
    A := Matrix(Rationals(), [[Coefficient(f, n) : n in [1..m]] : f in fresh]);
    B := Matrix(Rationals(), [[Coefficient(f, n) : n in [1..m]] : f in lev`fs]);
    ok, T := IsConsistent(A, B);
    error if not ok, Sprintf("LongForms: N = %o, the cached forms are not in the span of fresh star forms", N);
    return [&+[T[i, j]*fresh[j] : j in [1..#fresh]] : i in [1..#lev`fs]];
end function;

// Terms of the in-memory rebuild used when a rational CM point is not proved
// with the cached forms: an elliptic point of order e is certified at weight
// 2e, and the constant N^(k/2) then needs a tail of roughly N^(-e sigma_0(N)).
SPECIAL_LONG_PREC := 10000;

function ProveRationalCMPointWith(lev, fs, Cs, P, form)
    co := [Rationals() | c : c in Eltseq(P)];
    e := CMStabilizerOrder(form, lev`N);
    return lev`hyp select CertifyHyperellipticCMPoint(lev`N, fs, Cs, co, form, e)
                     else CertifyRationalCMPoint(lev`N, fs, Cs, co, form, e);
end function;

// The rational special points of X_0(N)*, as tuples <d, form, P>: the cusp
// (d = 0, empty form), then for each rational CM disc d and each of its orbits
// (lev`rat_cm) the exact point P of X, recognized from an enclosure and proved
// to be that CM point by src/cm_certify.m.  A point not proved with the cached
// forms is tried once more with SPECIAL_LONG_PREC terms.  Errors, naming N
// and d, when a point is not found or not proved.  Also returns a note for
// the log naming the discs proved with the longer forms.
function RationalSpecialPoints(lev)
    N := lev`N;
    out := [<0, [Integers() | ], lev`cusp>];
    long := [];
    fs_long := [];
    for t in lev`rat_cm do
        d, form := Explode(t);
        found := false;
        for bits in [128, 256, 512] do
            ok, coords, p := CMPointEnclosure(lev, form, bits);
            if not ok then continue; end if;
            found, P := RationalPointFromDiscs(lev, coords, bits, p);
            if found then break; end if;
        end for;
        error if not found, Sprintf("RationalSpecialPoints: N = %o, the rational CM point of disc %o (form %o) was not recognized as a rational point of the model",
            N, d, form);
        proved := ProveRationalCMPointWith(lev, lev`fs, lev`Cs, P, form);
        if not proved then
            if #fs_long eq 0 then
                fs_long := LongForms(lev, SPECIAL_LONG_PREC);
                Cs_long := DeligneConstants(fs_long, N);
            end if;
            proved := ProveRationalCMPointWith(lev, fs_long, Cs_long, P, form);
            if proved then Append(~long, d); end if;
        end if;
        error if not proved, Sprintf("RationalSpecialPoints: N = %o, the rational CM point of disc %o (form %o) is not proved to be %o",
            N, d, form, P);
        error if exists{s : s in out | s[3] eq P},
            Sprintf("RationalSpecialPoints: N = %o, the CM point of disc %o is the same point %o as another special point", N, d, P);
        Append(~out, <d, form, P>);
    end for;
    note := #long eq 0 select "" else Sprintf("discs %o proved with %o-term forms built in memory", long, SPECIAL_LONG_PREC);
    return out, note;
end function;

// Deg2FiberLevelData, with the rational special points found and proved and
// the degree-2 CM discs listed, for the fibers below.
function SpecialFiberLevelData(N, Elabel)
    lev := Deg2FiberLevelData(N, Elabel);
    lev`special, lev`special_note := RationalSpecialPoints(lev);
    lev`deg2_discs := Degree2CMDiscs(N);
    lev`deg2_enc := AssociativeArray();
    lev`pullbacks := AssociativeArray();
    return lev;
end function;

// Discs around the two complex points of a degree-2 place of X.  Its
// coordinates lie in Q(r), r a root of the monic t^2 + a t + b, and the two
// roots (-a +- sqrt(a^2 - 4b))/2 are enclosed exactly.
function QuadraticPlaceDiscs(plc, p)
    co := Eltseq(RepresentativePoint(plc));
    K := Universe(co);
    error if Type(K) in {FldRat, RngInt} or Degree(K) ne 2, "QuadraticPlaceDiscs: not a degree-2 place";
    f := DefiningPolynomial(K);
    f := f/LeadingCoefficient(f);
    a := Rationals()!Coefficient(f, 1); b := Rationals()!Coefficient(f, 0);
    dsc := a^2 - 4*b;
    lo, up := SqrtBounds(Abs(dsc), p);
    s := dsc gt 0 select <(lo + up)/4, 0/1, (up - lo)/4> else <0/1, (lo + up)/4, (up - lo)/4>;
    out := [];
    for sg in [1, -1] do
        r := CBAdd(<-a/2, 0/1, 0/1>, CBScale(sg, s));
        Append(~out, [CBAdd(<Eltseq(c)[1], 0/1, 0/1>, CBMul(<Eltseq(c)[2], 0/1, 0/1>, r, p)) : c in co]);
    end for;
    return out;
end function;

// Enclosures of the CM points of the degree-2 disc D at the given bits, one
// per orbit, kept in lev`deg2_enc.  Returns lev and the enclosures, with
// false in place of one whose series is too short.
function Deg2CMEnclosures(lev, D, bits)
    key := <D, bits>;
    if not IsDefined(lev`deg2_enc, key) then
        encs := [* *];
        for form in CMOrbitForms(D, lev`N) do
            ok, coords := CMPointEnclosure(lev, form, bits);
            Append(~encs, ok select coords else false);
        end for;
        lev`deg2_enc[key] := encs;
    end if;
    return lev, lev`deg2_enc[key];
end function;

// Status of a degree-2 place of X: "CM pair disc D" when PlaceIsProvedCM
// proves it, "not special" when both of its points are proved different from
// every CM point of degree 2, and unproved otherwise.  A special point of
// degree 2 is a CM point (the cusp is rational) of a disc in Degree2CMDiscs.
// Returns the label, whether it is proved, and lev.
function QuadraticPlaceLabel(lev, plc)
    unsep := lev`deg2_discs;
    for bits in [64, 160] do
        p := bits + 64;
        pts := QuadraticPlaceDiscs(plc, p);
        left := [];
        for D in unsep do
            lev, encs := Deg2CMEnclosures(lev, D, bits);
            if exists{c : c in encs | Type(c) eq BoolElt} or
               exists{1 : u in pts, c in encs | not PointsProvedDistinct(lev, u, c, p)} then
                Append(~left, D);
            end if;
        end for;
        unsep := left;
        if #unsep eq 0 then return "not special", true, lev; end if;
    end for;
    for D in unsep do
        if PlaceIsProvedCM(plc, lev`X, lev`fs, lev`Cs, lev`N, D, lev`ell_pts) then
            return Sprintf("CM pair disc %o", D), true, lev;
        end if;
    end for;
    return Sprintf("unresolved (not separated from the CM points of discs %o)", unsep), false, lev;
end function;

// Status of a rational point z of a fiber.  When z is one of the proved
// special points it has that label, exactly.  Otherwise
// ClassifyRationalPointExactly must prove it exceptional; it is also run on
// a special z, and a proved label that disagrees leaves z unproved.
function RationalFiberPointLabel(lev, z)
    lab, pf := ClassifyRationalPointExactly(lev, z);
    zz := lev`X ! Eltseq(z);
    exact := "";
    for s in lev`special do
        if zz eq s[3] then exact := s[1] eq 0 select "cusp" else Sprintf("CM disc %o", s[1]); break; end if;
    end for;
    if exact ne "" then
        if pf and lab ne exact then
            return Sprintf("%o by ClassifyRationalPointExactly, but %o exactly", lab, exact), false;
        end if;
        return exact, true;
    end if;
    if pf and lab ne "exceptional" then
        return Sprintf("%o by ClassifyRationalPointExactly, but none of the special points", lab), false;
    end if;
    return lab, pf;
end function;

// pi(P) for the special point s = <d, form, P>: the value of a
// representation that does not vanish at P; else O at the cusp, which the map
// certificate proves; else the values at the place of P of the functions
// x o pi and y o pi of the function field of X (exact; O when x o pi has a
// pole there).  The caller also finds P in the exact fiber over Q.  Returns
// ok, Q and a note.
function ImageOfSpecialPoint(lev, s)
    d := s[1]; P := s[3];
    co := Eltseq(P);
    for i in [1..#lev`reps] do
        v := [Evaluate(F, co) : F in lev`reps[i]];
        if exists{c : c in v | c ne 0} then return true, lev`E ! v, lev`rep_notes[i]; end if;
    end for;
    if d eq 0 then return true, lev`E ! 0, "pi(cusp) = O by the map certificate"; end if;
    note := "image from the function field at a base point";
    try
        FF := FunctionField(lev`X);
        F := lev`reps[1];
        pl := Place(P);
        vx := Evaluate(FF!(F[1]/F[3]), pl);
        if Type(vx) eq Infty then return true, lev`E ! 0, note; end if;
        return true, lev`E ! [vx, Evaluate(FF!(F[2]/F[3]), pl), 1], note;
    catch err
        return false, _, "no representation of pi is nonzero at the point, and its function field value failed";
    end try;
end function;

SpecialFiberResult := recformat< N, Elabel, d, y, Q, how, mult, rest, proved, reason >;
// rest: [* <degree, multiplicity, point, label, proved> *] for the places of
// the fiber other than y; point is the representative point of the place.

// The fiber of pi through the i-th special point y of lev`special: pi(y) = Q,
// the exact fiber pi^*(Q), y found in it with its multiplicity, and every
// other place classified (RationalFiberPointLabel, QuadraticPlaceLabel).
// Returns the result and lev.
function CertifyRationalSpecialFiber(lev, i)
    d, form, P := Explode(lev`special[i]);
    res := rec< SpecialFiberResult | N := lev`N, Elabel := lev`Elabel, d := d, y := P,
        how := "", mult := 0, rest := [* *], proved := false, reason := "" >;
    if not lev`map_ok then
        res`reason := "the triple-cover map is not proved: " cat lev`map_reason;
        return res, lev;
    end if;
    okq, Q, how := ImageOfSpecialPoint(lev, lev`special[i]);
    if not okq then res`reason := how; return res, lev; end if;
    res`Q := Q; res`how := how;
    key := Sprint(Q);
    if not IsDefined(lev`pullbacks, key) then
        try
            lev`pullbacks[key] := Pullback(lev`pi, Divisor(Q));
        catch err
            res`reason := Sprintf("pullback of %o failed", Q);
            return res, lev;
        end try;
    end if;
    plcs, mults := Support(lev`pullbacks[key]);
    if &+[Degree(plcs[k])*mults[k] : k in [1..#plcs]] ne 3 then
        res`reason := Sprintf("the fiber over %o does not have degree 3", Q);
        return res, lev;
    end if;
    self := [k : k in [1..#plcs] | Degree(plcs[k]) eq 1 and lev`X ! Eltseq(RepresentativePoint(plcs[k])) eq P];
    if #self ne 1 then
        res`reason := Sprintf("the point is not in the fiber over %o", Q);
        return res, lev;
    end if;
    res`mult := mults[self[1]];
    for k in [1..#plcs] do
        if k eq self[1] then continue; end if;
        z := RepresentativePoint(plcs[k]);
        if Degree(plcs[k]) eq 1 then
            lab, pf := RationalFiberPointLabel(lev, z);
        else
            lab, pf, lev := QuadraticPlaceLabel(lev, plcs[k]);
        end if;
        Append(~res`rest, <Degree(plcs[k]), mults[k], z, lab, pf>);
    end for;
    res`proved := forall{t : t in res`rest | t[5]};
    if not res`proved then res`reason := "a point of the fiber is not classified"; end if;
    return res, lev;
end function;

// Every rational special point of X_0(N)* for the cover X_0(N)* -> Elabel.
// Returns the results and the level data.
function CertifyRationalSpecialFibers(N, Elabel : lev := false)
    if Type(lev) eq BoolElt then lev := SpecialFiberLevelData(N, Elabel); end if;
    out := [];
    for i in [1..#lev`special] do
        res, lev := CertifyRationalSpecialFiber(lev, i);
        Append(~out, res);
    end for;
    return out, lev;
end function;

function SpecialPointName(d)
    return d eq 0 select "cusp" else Sprintf("CM disc %o", d);
end function;

// A point of a degree-2 place, written over Q(r) with r^2 = d squarefree.
// Normalized so the last nonzero coordinate is 1, and of the two conjugate
// points the one whose first irrational coordinate has a positive r-part, so
// the text does not depend on the generator Magma picked for the field.
function QuadraticPlaceString(z)
    co := Eltseq(z);
    K := Universe(co);
    disc := Discriminant(DefiningPolynomial(K));
    m := Numerator(disc)*Denominator(disc);
    d := Sign(m)*SquarefreeFactorization(Abs(m));
    L<r> := QuadraticField(d);
    ok, iso := IsIsomorphic(K, L);
    assert ok;
    v := [iso(c) : c in co];
    k := Max([i : i in [1..#v] | v[i] ne 0]);
    v := [c/v[k] : c in v];
    i := Min([i : i in [1..#v] | Eltseq(v[i])[2] ne 0]);
    if Eltseq(v[i])[2] lt 0 then v := [Conjugate(c) : c in v]; end if;
    return Sprintf("(%o) with r^2 = %o", Join([Sprint(c) : c in v], " : "), d);
end function;

// The fiber of a result as a divisor, with y written as ysym and each other
// place followed by its label.  A degree-2 place is printed as one of its
// points, by QuadraticPlaceString.
function SpecialFiberDivisor(r, ysym)
    parts := [r`mult eq 1 select ysym else Sprintf("%o %o", r`mult, ysym)];
    for t in r`rest do
        deg, m, z, lab, pf := Explode(t);
        if deg eq 1 then
            pt := Sprint(z);
        else
            pt := "degree-2 place " cat QuadraticPlaceString(z);
        end if;
        Append(~parts, Sprintf("%o%o [%o%o]", m eq 1 select "" else Sprintf("%o ", m), pt, lab,
            pf select "" else ", NOT PROVED"));
    end for;
    return Join(parts, " + ");
end function;

// One log line for a result.
function SpecialFiberResultLine(r)
    head := Sprintf("N = %-4o E = %-7o y = %-14o %-22o ", r`N, r`Elabel, SpecialPointName(r`d), Sprint(r`y));
    if r`mult eq 0 then return head cat "NOT PROVED: " cat r`reason; end if;
    how := r`how eq "" select "" else Sprintf("  [%o]", r`how);
    return head cat Sprintf("%o: pi(y) = %o; fiber = %o%o",
        r`proved select "proved" else "NOT PROVED", r`Q, SpecialFiberDivisor(r, "y"), how);
end function;
