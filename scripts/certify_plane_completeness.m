// scripts/certify_plane_completeness.m
//
// Run directly: magma -b scripts/certify_plane_completeness.m
//               magma -b levels:=178,183 scripts/certify_plane_completeness.m
// With all levels (the default) it also writes the planes as a LaTeX table to
// data/plane_completeness_table.tex; with levels:= it only prints them.
//
// Proves, at each of the 14 levels of genus 3 and 4 with an exceptional point P,
// the complete list of special planes through P: rational hyperplanes H with
//     H.X = P + D,   P of multiplicity 1,   D supported on special points
// (the cusp and CM points of any degree).  This is the completeness claim of the
// supplementary plane table; the planes found are printed with their divisors.
//
// Why the search is complete.  D has degree 2g-3 and is a sum of Galois orbits of
// special points, each of degree at most 2g-3.  Every CM point of degree d on
// X_0(N)* has discriminant of class number at most d 2^omega(N), so the orbits
// are listed from data/cm_class_numbers.m (complete up to class number 48, see
// scripts/cm_small_class_numbers.m); each discriminant gives one Galois orbit,
// which is checked.  The sets S = {P} u supp(D) are enumerated as sets of orbits
// of total degree at most 2g-3.  For each S:
//   - if the points of S provably have rank g, no hyperplane contains S;
//   - if they provably have rank g-1, at most one hyperplane contains S; it is
//     found numerically, proved to contain S (exact arithmetic for rational
//     points, the vanishing certificate for CM orbits), and classified exactly;
//     every larger S lies in the same hyperplane, so S is not extended;
//   - otherwise S spans at most a line.  In genus 3 that cannot happen (two
//     distinct points span a line, which is a hyperplane).  In genus 4 a line
//     meets the canonical curve, which lies on a cubic surface, in at most 3
//     points, so S is {P, Q} or {P, Q1, Q2} with Q rational (an exact line), or
//     {P, a conjugate pair}, which cannot be all of supp(D) because 2g-3 = 5 is
//     odd.  For an exact line every plane through it is H_t, and if supp(H_t.X)
//     lies in S then t is the image of a point of S under the projection from
//     the line, so those finitely many planes are classified.  S is extended.
// A plane is classified from the exact components of H n X: P must have
// multiplicity 1, rational components are compared exactly with the special
// points, and a component of degree d >= 2 is identified with a CM orbit of
// degree d by the vanishing certificate, or shown to contain none of them by the
// nonvanishing certificate.  Anything not settled either way is reported as
// UNRESOLVED and the script exits with status 1.
//
// Reads the cache and never writes it.  Uses LONG_PREC-term forms, rebuilt in
// memory, so that elliptic points of high order can be certified.

load "src/AtkinLehner.m";
load "data/cm_class_numbers.m";   // CM_DISCS_BY_H
SetQuitOnError(true);

ALL_LEVELS := [178, 183, 246, 290, 310, 318, 329, 430, 455, 510, 137, 311, 370, 399];
LEVELS := assigned levels select [StringToInteger(x) : x in Split(levels, ",")] else ALL_LEVELS;
TEX_FILE := "data/plane_completeness_table.tex";
LONG_PREC := 10000;
PREC := 256;   // bits for the discs

// ---------------------------------------------------------------------------
// Orbits.  An orbit is a record of its discriminant (0 for the cusp, 1 for a
// rational point that is not special), degree, elliptic order, forms and the
// coordinate rows of its points: exact for rational points, discs otherwise.
// ---------------------------------------------------------------------------
OrbitRec := recformat< disc, deg, e, forms, rows >;

function RationalRow(v)
    return [Rationals() | c : c in v];
end function;

// The rational special points: the cusp and one point per rational CM orbit,
// each proved; P is the one found point left over.
function RationalOrbits(N, X, fs, Cs, rats)
    cusp := [Rationals() | Coefficient(f, 1) : f in fs];
    ci := [j : j in [1..#rats] | Rank(Matrix([rats[j], cusp])) eq 1];
    error if #ci ne 1, Sprintf("N = %o: the cusp is found %o times", N, #ci);
    orbs := [rec< OrbitRec | disc := 0, deg := 1, e := 1, forms := [], rows := [* rats[ci[1]] *] >];
    used := {ci[1]};
    ell_pts := EllipticDiscsByOrder(N);
    for d in Sort(Setseq(Keys(RationalCMDiscs(N)))) do
        for form in CMOrbitForms(d, N) do
            e := EllipticOrderOfDisc(d, ell_pts);
            hit := 0;
            for j in [j : j in [1..#rats] | j notin used] do
                if CertifyRationalCMPoint(N, fs, Cs, rats[j], form, e) then hit := j; break; end if;
            end for;
            error if hit eq 0, Sprintf("N = %o: rational CM point of disc %o not proved", N, d);
            Include(~used, hit);
            Append(~orbs, rec< OrbitRec | disc := d, deg := 1, e := e, forms := [form], rows := [* rats[hit] *] >);
        end for;
    end for;
    left := [j : j in [1..#rats] | j notin used];
    error if #left ne 1, Sprintf("N = %o: %o non-special points found, expected 1", N, #left);
    return orbs, rats[left[1]];
end function;

// Every CM orbit of degree 2..dmax, from the class number list.
function HigherOrbits(N, fs, Cs, dmax)
    hmax := dmax*2^#PrimeDivisors(N);
    error if hmax gt Max(Keys(CM_DISCS_BY_H)),
        Sprintf("N = %o: needs class numbers up to %o, the list stops at %o", N, hmax, Max(Keys(CM_DISCS_BY_H)));
    orbs := [];
    for h in [1..hmax] do
        for a in CM_DISCS_BY_H[h] do
            d := -a;
            // CM points of discriminant d exist on X_0(N) only if no p | N is inert.
            if exists{p : p in PrimeDivisors(N) | KroneckerSymbol(d, p) eq -1} then continue; end if;
            deg := DegreeOfFieldOfDefinitionOfCMPoint(N, d);
            if deg lt 2 or deg gt dmax then continue; end if;
            forms := CMOrbitForms(d, N);
            error if #forms ne deg,
                Sprintf("N = %o, D = %o: %o points but field degree %o; not one Galois orbit", N, d, #forms, deg);
            es := {CMStabilizerOrder(f, N) : f in forms};
            error if #es ne 1, Sprintf("N = %o, D = %o: conjugate points with different stabilizers %o", N, d, es);
            e := Rep(es);
            rows := [* *];
            for f in forms do
                ok, v := CMPointDiscs(N, fs, Cs, f, e : Prec := PREC);
                error if not ok, Sprintf("N = %o, D = %o: series too short for the point %o", N, d, f);
                Append(~rows, v);
            end for;
            Append(~orbs, rec< OrbitRec | disc := d, deg := deg, e := e, forms := forms, rows := rows >);
        end for;
    end for;
    return orbs;
end function;

// ---------------------------------------------------------------------------
// Hyperplanes.
// ---------------------------------------------------------------------------

// Does the rational hyperplane L contain the orbit?  Exact for rational
// points, the vanishing certificate otherwise.
function ContainsOrbit(N, fs, Cs, L, O)
    if O`deg eq 1 and Type(O`rows[1][1]) ne Tup then
        return Evaluate(L, O`rows[1]) eq 0;
    end if;
    return CertifyPolynomialsVanishAtCM(N, fs, Cs, [L], O`forms, O`deg, O`e);
end function;

// A linear form with coprime integer coefficients, first nonzero one positive,
// so that one plane has one equation.
function NormalizedPlane(R, coeffs)
    den := LCM([Denominator(c) : c in coeffs]);
    v := [Integers() | den*c : c in coeffs];
    v := [x div GCD(v) : x in v];
    if v[[i : i in [1..#v] | v[i] ne 0][1]] lt 0 then v := [-x : x in v]; end if;
    return &+[v[i]*R.i : i in [1..#v]];
end function;

// The hyperplane through g-1 of the rows (indices idx), from its cofactors in
// disc arithmetic, recognised as a rational linear form; 0 if recognition fails.
function HyperplaneThrough(R, rows, idx)
    g := Rank(R);
    discs := PointRowsAsDiscs(rows);
    M := [discs[i] : i in idx];
    cof := [];
    for j in [1..g] do
        minor := [[r[k] : k in [1..g] | k ne j] : r in M];
        c := DiscDeterminant(minor, PREC);
        Append(~cof, IsOdd(j) select c else CBScale(-1, c));
    end for;
    CC := ComplexField(60);
    v := [CC!c[1] + CC.1*c[2] : c in cof];
    k := [i : i in [1..g] | Abs(v[i]) eq Max([Abs(x) : x in v])][1];
    coeffs := [];
    for x in v do
        y := x/v[k];
        // The discs are accurate to about 2^-48; a wrong guess fails the proof.
        if Abs(Imaginary(y)) gt 10^-8 then return R!0; end if;
        Append(~coeffs, BestApproximation(Real(y), 10^7));
    end for;
    return NormalizedPlane(R, coeffs);
end function;

// Classify the rational hyperplane L exactly: "special" (with its divisor as a
// sequence of <disc, multiplicity>, the cusp as 0), "tangent" (multiplicity of P
// above 1), "not special", or "unresolved".
function ClassifyPlane(N, X, fs, Cs, P, orbits, L)
    Z := Scheme(AmbientSpace(X), DefiningEquations(X) cat [L]);
    D := [];
    pmult := 0;
    for comp in IrreducibleComponents(Z) do
        red := ReducedSubscheme(comp);
        dpt := Degree(red);
        mult := Degree(comp) div dpt;
        if dpt eq 1 then
            q := Eltseq(RationalPoints(red)[1]);
            if Rank(Matrix([RationalRow(q), RationalRow(P)])) eq 1 then pmult := mult; continue; end if;
            hits := [O : O in orbits | O`deg eq 1 and Rank(Matrix([RationalRow(q), RationalRow(O`rows[1])])) eq 1];
            if #hits eq 0 then return "not special", []; end if;
            Append(~D, <hits[1]`disc, mult>);
            continue;
        end if;
        polys := DefiningPolynomials(red);
        found := 0;
        for O in [O : O in orbits | O`deg eq dpt] do
            vals := O`rows[1];
            if exists{f : f in polys | CBAbsLower(PolyDisc(f, vals, PREC), PREC) gt 0} then
                continue;   // proved: this orbit is not on the component
            end if;
            if CertifyPolynomialsVanishAtCM(N, fs, Cs, polys, O`forms, O`deg, O`e) then
                found := O`disc; break;
            end if;
            return "unresolved", [<O`disc, dpt>];
        end for;
        if found eq 0 then return "not special", []; end if;
        Append(~D, <found, mult>);
    end for;
    error if pmult eq 0, Sprintf("N = %o: the plane %o does not pass through P", N, L);
    if pmult gt 1 then return "tangent", []; end if;
    return "special", Sort(D);
end function;

// ---------------------------------------------------------------------------
// The search.
// ---------------------------------------------------------------------------
procedure Visit(N, X, fs, Cs, P, orbits, chosen, budget, start, ~planes, ~unresolved, ~stats)
    R := CoordinateRing(AmbientSpace(X));
    g := Rank(R);
    if #chosen gt 0 then
        rows := [* RationalRow(P) *];
        for i in chosen do for r in orbits[i]`rows do Append(~rows, r); end for; end for;
        stats["nodes"] +:= 1;
        if CertifyNoCommonHyperplane(rows : Prec := PREC) then
            stats["rank g"] +:= 1;
            return;
        end if;
        ok, idx := CertifyRankAtLeast(rows, g - 1 : Prec := PREC);
        if ok then
            L := HyperplaneThrough(R, rows, idx);
            if L ne 0 and Evaluate(L, P) eq 0 and
               forall{i : i in chosen | ContainsOrbit(N, fs, Cs, L, orbits[i])} then
                stats["planes"] +:= 1;
                status, D := ClassifyPlane(N, X, fs, Cs, P, orbits, L);
                if status eq "special" then
                    planes[Sprint(L)] := <L, D>;
                elif status eq "unresolved" then
                    Append(~unresolved, Sprintf("plane %o: component %o", L, D));
                end if;
                return;
            end if;
            Append(~unresolved, Sprintf("S = discs %o: rank g-1 proved, rank g not, no hyperplane found",
                [orbits[i]`disc : i in chosen]));
            return;
        end if;
        // At most a line.  In genus 3 this cannot happen.
        rat := forall{i : i in chosen | orbits[i]`deg eq 1};
        if g eq 3 then
            Append(~unresolved, Sprintf("S = discs %o: rank 2 not proved in genus 3", [orbits[i]`disc : i in chosen]));
            return;
        end if;
        if rat then
            stats["pencils"] +:= 1;
            M := Matrix(Rationals(), [RationalRow(r) : r in rows]);
            error if Rank(M) ne 2, Sprintf("N = %o: rational S of rank %o", N, Rank(M));
            K := KernelMatrix(Transpose(M));
            L1 := &+[K[1][i]*R.i : i in [1..g]];
            L2 := &+[K[2][i]*R.i : i in [1..g]];
            P1 := ProjectiveSpace(Rationals(), 1);
            pr := Extend(map< X -> P1 | [L1, L2] >);
            for r in rows do
                t := Eltseq(pr(X!Eltseq(r)));
                lin := t[2]*L1 - t[1]*L2;
                L := NormalizedPlane(R, [MonomialCoefficient(lin, R.i) : i in [1..g]]);
                status, D := ClassifyPlane(N, X, fs, Cs, P, orbits, L);
                if status eq "special" then
                    planes[Sprint(L)] := <L, D>;
                elif status eq "unresolved" then
                    Append(~unresolved, Sprintf("pencil plane %o: component %o", L, D));
                end if;
            end for;
        elif not (#chosen eq 1 and orbits[chosen[1]]`deg eq 2) then
            Append(~unresolved, Sprintf("S = discs %o: rank 3 not proved in genus 4", [orbits[i]`disc : i in chosen]));
            return;
        end if;
    end if;
    for i in [start..#orbits] do
        if orbits[i]`deg le budget then
            Visit(N, X, fs, Cs, P, orbits, chosen cat [i], budget - orbits[i]`deg, i + 1,
                  ~planes, ~unresolved, ~stats);
        end if;
    end for;
end procedure;

// "$-136$, $-72$, cusp ($\times 2$)": largest |D| first, the cusp (disc 0) last.
function DivisorTeX(D)
    D := Sort(Setseq(Set(D)), func<a, b | Abs(b[1]) - Abs(a[1])>);
    parts := [];
    for t in D do
        s := t[1] eq 0 select "cusp" else Sprintf("$%o$", t[1]);
        if t[2] gt 1 then s cat:= Sprintf(" ($\\times %o$)", t[2]); end if;
        Append(~parts, s);
    end for;
    return Join(parts, ", ");
end function;

nfail := 0;
total := 0;
tex_rows := [];
for N in LEVELS do
    t0 := Cputime();
    X, fs := XZeroNstarWithForms(N, LONG_PREC);
    g := #fs;
    Cs := DeligneConstants(fs, N);
    rats := [RationalRow(Eltseq(p)) : p in PointSearch(X, 1000 : Nonsingular := true)];
    rorbs, P := RationalOrbits(N, X, fs, Cs, rats);
    horbs := HigherOrbits(N, fs, Cs, 2*g - 3);
    orbits := rorbs cat horbs;
    printf "\n=== N = %o (genus %o): P = %o; %o rational special points, %o CM orbits of degree 2..%o ===\n",
        N, g, P, #rorbs, #horbs, 2*g - 3;
    planes := AssociativeArray();
    unresolved := [];
    stats := AssociativeArray();
    for k in ["nodes", "rank g", "planes", "pencils"] do stats[k] := 0; end for;
    Visit(N, X, fs, Cs, P, orbits, [], 2*g - 3, 1, ~planes, ~unresolved, ~stats);
    for k in Keys(planes) do
        printf "  special plane %o: divisor <disc, mult> %o\n", planes[k][1], planes[k][2];
    end for;
    for u in unresolved do printf "  UNRESOLVED %o\n", u; end for;
    texs := Sort([DivisorTeX(planes[k][2]) : k in Keys(planes)]);
    for i in [1..#texs] do
        Append(~tex_rows, i eq 1 select Sprintf("$%o$ & $%o$ & %o \\\\", N, g, texs[i])
                                 else Sprintf("      &     & %o \\\\", texs[i]));
    end for;
    printf "  %o special planes; %o sets visited, %o ruled out by rank, %o planes classified, %o pencils  (%.1o s)\n",
        #planes, stats["nodes"], stats["rank g"], stats["planes"], stats["pencils"], Cputime(t0);
    total +:= #planes;
    nfail +:= #unresolved;
end for;
printf "\n%o special planes over %o levels; %o unresolved\n", total, #LEVELS, nfail;
tex := Join(["\\begin{tabular}{ccl}", "\\toprule",
             "$N$ & $g$ & Special divisor $H \\cdot X - P$ \\\\", "\\midrule"]
            cat tex_rows cat ["\\bottomrule", "\\end{tabular}"], "\n");
SetColumns(0);
printf "\n%o\n", tex;
if nfail eq 0 and LEVELS eq ALL_LEVELS then
    Write(TEX_FILE, "% Generated by scripts/certify_plane_completeness.m.\n\n" cat tex : Overwrite := true);
    printf "Wrote %o\n", TEX_FILE;
end if;
if nfail gt 0 then exit 1; end if;
quit;
