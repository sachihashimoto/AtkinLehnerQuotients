// scripts/count_elliptic_cover_explanations.m
//
// Run from the repo root (about 14 min, 822 s):
//     magma -b scripts/count_elliptic_cover_explanations.m
// The 21 genus 2 levels with no data/starmodels/starforms_<N>.m entry get
// one written on the first run (StarModelWithForms); that run is the 822 s.
// Search bounds (naive height): B2:= for genus 2 (default 10000), B:= for
// genus 3 and 4 (default 1000):
//     magma -b B2:=10000 B:=1000 scripts/count_elliptic_cover_explanations.m
// Saved output: data/certificates/elliptic_cover_counts.log.
//
// Counts which exceptional rational points of X_0(N)* (N squarefree, genus 2,
// 3 and 4) are explained by an elliptic cover, and prints, per genus, each
// exceptional point with its explanation and the totals.  Genus 5 and up has
// no known exceptional point, so it is not searched here.
//
// Definition (paper, Definition 2.10).  A rational point x is explained by a
// cover pi: X_0(N)* -> E of degree 2 or 3 onto an elliptic curve when
// pi^*(pi(x)) = x + D as divisors, with D effective and every point of D a
// cusp or a CM point.  So x must not be a ramification point of pi, and D
// may not contain x or any other non-special point.
//
// Degree 2.  A degree-2 cover is the quotient by an involution s defined
// over Q, and the fiber through x is x + s(x).  So x is explained exactly
// when some involution s with X_0(N)*/s of genus 1 sends x to a different,
// special rational point.
//   * Genus 2: AutomorphismGroup gives all of Aut_Q, and every involution
//     other than the hyperelliptic one is tested.
//   * Genus 3 and 4: the model is canonical, so every automorphism is linear.
//     For each special rational point P, SwapInvolutions finds every linear
//     map preserving the curve that swaps P and x; the involutions among them
//     are kept.  This is complete: an explaining s is one of them for P = s(x).
//   The genus of the quotient comes from CurveQuotient.
//
// Degree 3.  Every degree-3 cover of a squarefree X_0(N)* onto an elliptic
// curve is listed in data/triple_cover_classification.txt.  For each cover
// whose top level has an exceptional point, ExceptionalFiberRows
// (src/triple_covers.m) pulls back the fiber through x exactly and reports
// special_fiber, the divisor test above.  Its quadratic points are tested
// against every discriminant whose CM points have degree 2 on X_0(M)*
// (discover := true).  The covers are loaded from the cached maps
// data/starmodels/map_<M>_<label>.m.
//
// Proved or not.  A level's labels (cusp, CM discriminant, exceptional) are
// proved in exact arithmetic (src/cm_certify.m) when its line says "labels
// proved".  When they do not prove with the cached forms, the forms are
// rebuilt in memory to LONG_PREC terms and the proof is tried again; levels
// that stay unproved are listed in the summary, with or without exceptional
// points.  The automorphism and the fiber computations are exact, so a
// degree-2 explanation is proved when the labels are.  A triple-cover
// explanation is proved when the labels are and every point of D was proved
// special (special_fiber_proved).  The totals count proved and unproved
// explanations separately.
//
// Entry points: none (batch script, ends in quit).  Helpers defined here:
// LabelLevel, LongerForms, IdealInDegree, SwapInvolutions, QuotientGenus.
// Dependencies: src/triple_covers.m (which loads src/AtkinLehner.m),
// scripts/cm_terms_overrides.m, data/triple_cover_classification.txt.

load "src/triple_covers.m";
load "scripts/cm_terms_overrides.m";
SetSeed(1);

bound2 := assigned B2 select StringToInteger(B2) else 10000;
bound34 := assigned B select StringToInteger(B) else 1000;
t_start := Realtime();

// Labels the rational points rats of X_0(N)*.  Returns the indices of the
// exceptional points, the index -> discriminant map (0 for the cusp), whether
// all labels are proved, and LabelAndAnalyze's failure reason ("" if none).
// On a canonical model the proof is ProveRationalCMLabels plus IsCuspExactly:
// once every rational CM orbit is proved to be a different labelled point and
// the cusp is matched exactly, the unlabelled points are neither.
function LabelLevel(N, X, fs, rats)
    discs := Keys(RationalCMDiscs(N));
    if Type(X) eq CrvHyp then
        exc, _, _, fail, idx_to_disc, proved := LabelAndAnalyze_hyperelliptic(N, X, fs, rats, discs);
        return exc, idx_to_disc, proved, fail;
    end if;
    exc, _, _, fail, idx_to_disc := LabelAndAnalyze(N, X, fs, rats, discs :
        prove := false, analyze := false);
    if fail ne "" then return exc, idx_to_disc, false, fail; end if;
    disc_to_idx := AssociativeArray();
    for j in Sort(Setseq(Keys(idx_to_disc))) do
        D := idx_to_disc[j];
        if D eq 0 then continue; end if;
        disc_to_idx[D] := (IsDefined(disc_to_idx, D) select disc_to_idx[D] else []) cat [j];
    end for;
    proved_idxs, unproved := ProveRationalCMLabels(N, fs, rats, disc_to_idx, EllipticDiscsByOrder(N));
    cm_idxs := {j : j in Keys(idx_to_disc) | idx_to_disc[j] ne 0};
    cusps := [j : j in Keys(idx_to_disc) | idx_to_disc[j] eq 0];
    proved := #unproved eq 0 and proved_idxs eq cm_idxs and #cusps eq 1
        and IsCuspExactly(X, fs, rats[cusps[1]]);
    return exc, idx_to_disc, proved, fail;
end function;

// Terms of the in-memory rebuild used when the labels do not prove with the
// cached forms: an elliptic point of order e is certified at weight 2e, which
// needs a long tail (e.g. the order 6 point at N = 273).
LONG_PREC := 10000;

// The forms fs of X_0(N)*, extended to LONG_PREC terms.  A fresh build gives
// another basis of the same space of forms; the change of basis to fs is
// solved from the coefficients and checked on every term fs has.  Rebuilt in
// memory only: rewriting starforms_<N>.m would invalidate the map_<N>_*.m
// files built against it.
function LongerForms(N, fs)
    if IsHyperellipticX0Nstar(N) then
        _, fresh := XZeroNstarWithForms_hyperelliptic(N, LONG_PREC);
    else
        _, fresh := XZeroNstarWithForms(N, LONG_PREC);
    end if;
    K := Minimum([AbsolutePrecision(f) : f in fs]) - 1;
    Mf := Matrix(Rationals(), [[Coefficient(f, k) : k in [1..K]] : f in fresh]);
    Mc := Matrix(Rationals(), [[Coefficient(f, k) : k in [1..K]] : f in fs]);
    ok, A := IsConsistent(Mf, Mc);
    error if not ok or A*Mf ne Mc,
        Sprintf("N = %o: the %o-term forms do not span the cached forms", N, LONG_PREC);
    return [&+[A[i][j]*fresh[j] : j in [1..#fresh]] : i in [1..#fs]];
end function;

// The degree-d part of the ideal of X, as the monomials of degree d and a
// basis of the linear forms on their coefficients that vanish on it.  It is
// spanned by all monomial multiples of the generators, not only by the
// generators of degree exactly d.
function IdealInDegree(gens, d)
    R := Universe(gens);
    mons := MonomialsOfDegree(R, d);
    span := [R | ];
    for g in [g : g in gens | TotalDegree(g) le d] do
        span cat:= [m * g : m in MonomialsOfDegree(R, d - TotalDegree(g))];
    end for;
    M := Matrix(Rationals(), #span, #mons,
        [[MonomialCoefficient(f, mons[i]) : i in [1..#mons]] : f in span]);
    return <mons, [Eltseq(b) : b in Basis(Kernel(Transpose(M)))]>;
end function;

// Every T in PGL_n(Q) that maps the canonical model X to itself and swaps the
// rational points p and q, normalized so its first nonzero entry is 1.  The
// automorphism group is finite, so each chart (one entry of T set to 1) gives
// a zero-dimensional system; the extra variable w forces det T to be nonzero.
function SwapInvolutions(X, p, q)
    gens := DefiningPolynomials(X);
    R := Universe(gens);
    n := Rank(R);
    ann := AssociativeArray();
    for d in {TotalDegree(g) : g in gens} do ann[d] := IdealInDegree(gens, d); end for;
    found := [];
    for k in [1..n^2] do
        S := PolynomialRing(Rationals(), n^2);
        vars := [S.i : i in [1..n^2 - 1]];
        T := Matrix(S, n, n, vars[1..k-1] cat [S!1] cat vars[k..n^2-1]);
        RS := PolynomialRing(S, n);
        phi := hom<R -> RS | [&+[T[i][j]*RS.j : j in [1..n]] : i in [1..n]]>;
        eqns := [S | ];
        for g in gens do
            mons, Ls := Explode(ann[TotalDegree(g)]);
            cv := [MonomialCoefficient(phi(g), RS!m) : m in mons];
            eqns cat:= [&+[L[j]*cv[j] : j in [1..#mons]] : L in Ls];
        end for;
        for pr in [<p, q>, <q, p>] do
            a := Eltseq(pr[1]); b := Eltseq(pr[2]);
            Ta := [&+[T[i][j]*a[j] : j in [1..n]] : i in [1..n]];
            eqns cat:= [Ta[i]*b[j] - Ta[j]*b[i] : i, j in [1..n] | i lt j];
        end for;
        Append(~eqns, S.(n^2)*Determinant(T) - 1);
        Z := Scheme(AffineSpace(S), [e : e in eqns | e ne 0]);
        if IsEmpty(Z) then continue; end if;
        error if Dimension(Z) gt 0,
            Sprintf("SwapInvolutions: chart %o is positive dimensional, so Aut is not finite on this model", k);
        for z in RationalPoints(Z) do
            v := Eltseq(z);
            Tz := Matrix(Rationals(), n, n, v[1..k-1] cat [1] cat v[k..n^2-1]);
            Tz := Tz / [c : c in Eltseq(Tz) | c ne 0][1];
            if Tz notin found then Append(~found, Tz); end if;
        end for;
    end for;
    return [T : T in found | IsScalar(T^2)];
end function;

// Genus of X/<s> for an involution s of X.
function QuotientGenus(X, s)
    return Genus(CurveQuotient(AutomorphismGroup(X, [s])));
end function;

function Label(idx_to_disc, j)
    if not IsDefined(idx_to_disc, j) then return "exceptional"; end if;
    return idx_to_disc[j] eq 0 select "cusp" else Sprintf("CM %o", idx_to_disc[j]);
end function;

// The degree-3 covers, from the committed classification: table rows begin
// with the top level N, and the third column is the target curve E^C_f as a
// Cremona label.
covers := [];
for line in Split(Read("data/triple_cover_classification.txt"), "\n") do
    tok := [t : t in Split(line, " ") | t ne ""];
    if #tok ge 4 and Regexp("^[0-9]+$", tok[1]) and Regexp("^[0-9]+[a-z]+[0-9]+$", tok[3]) then
        Append(~covers, <StringToInteger(tok[1]), tok[3]>);
    end if;
end for;
// The table lists 49 covers; only those with top level of genus 2 to 4 are used.
error if #covers ne 49,
    Sprintf("read %o covers from data/triple_cover_classification.txt, expected the 49 it lists", #covers);

// One record per exceptional point: <genus, N, point, labels proved,
// degree-2 explanations, degree-3 explanations>.  A degree-2 explanation is a
// string; a degree-3 one is <string, special_fiber_proved>.
records := [* *];
// Every level whose labels stay unproved, with or without exceptional points.
unproved_levels := [[], [], [], []];

for g in [2, 3, 4] do
    bound := g eq 2 select bound2 else bound34;
    levels := [p[1] : p in SquarefreeStarQuotientsOfGenusExactly(g)];
    printf "\n==================== genus %o: %o levels, height bound %o ====================\n",
        g, #levels, bound;
    for N in levels do
        ep := IsDefined(cm_terms_override, N) select cm_terms_override[N] else 3000;
        rats, X, fs := point_search_X0Nstar(N, bound : eval_prec := ep);
        error if Genus(X) ne g,
            Sprintf("N = %o: the model has genus %o, expected %o", N, Genus(X), g);
        exc, idx_to_disc, proved, fail := LabelLevel(N, X, fs, rats);
        if fail ne "" then
            printf "N = %o: labelling failed (%o); retrying with 8000 terms\n", N, fail;
            rats, X, fs := point_search_X0Nstar(N, bound : eval_prec := 8000);
            exc, idx_to_disc, proved, fail := LabelLevel(N, X, fs, rats);
        end if;
        error if fail ne "",
            Sprintf("N = %o: labelling failed at 8000 terms: %o", N, fail);
        if not proved then
            printf "N = %o: labels not proved with %o terms; retrying with %o\n", N, ep, LONG_PREC;
            exc2, idx_to_disc2, proved, fail2 := LabelLevel(N, X, LongerForms(N, fs), rats);
            error if fail2 ne "" or exc2 ne exc
                or {<j, idx_to_disc2[j]> : j in Keys(idx_to_disc2)} ne {<j, idx_to_disc[j]> : j in Keys(idx_to_disc)},
                Sprintf("N = %o: the labels at %o terms differ from those at %o terms", N, LONG_PREC, ep);
        end if;
        if not proved then Append(~unproved_levels[g], N); end if;
        special, _ := count_special_points_X0Nstar(N);
        error if #rats - #exc ne special,
            Sprintf("N = %o: %o points labelled special, but the class numbers give %o rational special points",
                N, #rats - #exc, special);
        printf "N = %o: %o rational points, %o exceptional, labels %o\n",
            N, #rats, #exc, proved select "proved" else "NOT proved";
        if #exc eq 0 then continue; end if;

        // degree 2
        deg2 := [[] : j in exc];
        if g eq 2 then
            A, m := AutomorphismGroup(X);
            hyp := HyperellipticInvolution(X);
            invs := [m(a) : a in A | Order(a) eq 2 and m(a) ne hyp];
            biell := [s : s in invs | QuotientGenus(X, s) eq 1];
            printf "  Aut_Q = %o, %o involution(s) with genus 1 quotient\n", GroupName(A), #biell;
            for t in [1..#exc] do
                x := rats[exc[t]];
                for s in biell do
                    k := Index(rats, s(x));
                    error if k eq 0,
                        Sprintf("N = %o: an involution sends %o to %o, which the search did not find", N, x, s(x));
                    if k ne exc[t] and IsDefined(idx_to_disc, k) then
                        Append(~deg2[t], Sprintf("swaps with %o %o", rats[k], Label(idx_to_disc, k)));
                    end if;
                end for;
            end for;
        else
            error if IsHyperellipticX0Nstar(N),
                Sprintf("N = %o: hyperelliptic genus %o level with an exceptional point; SwapInvolutions needs a canonical model", N, g);
            R := CoordinateRing(Ambient(X));
            for t in [1..#exc] do
                x := rats[exc[t]];
                for k in Sort(Setseq(Keys(idx_to_disc))) do
                    for T in SwapInvolutions(X, rats[k], x) do
                        img := [&+[T[i][j]*R.j : j in [1..Rank(R)]] : i in [1..Rank(R)]];
                        s := iso<X -> X | img, img : Check := true>;
                        gq := QuotientGenus(X, s);
                        printf "  involution swapping %o and %o (%o): quotient genus %o\n",
                            x, rats[k], Label(idx_to_disc, k), gq;
                        if gq eq 1 then
                            Append(~deg2[t], Sprintf("swaps with %o %o", rats[k], Label(idx_to_disc, k)));
                        end if;
                    end for;
                end for;
            end for;
        end if;

        // degree 3
        deg3 := [[] : j in exc];
        for cv in [cv : cv in covers | cv[1] eq N] do
            printf "\n  ---- triple cover X_0(%o)* -> %o ----\n", N, cv[2];
            rows := ExceptionalFiberRows(N, cv[2] : B := bound, cm_terms := ep, cache_prec := ep,
                discover := true);
            for t in [1..#exc] do
                x := Sprint(rats[exc[t]]);
                hit := [r : r in rows | r[5] eq x];
                error if #hit ne 1,
                    Sprintf("N = %o, cover to %o: %o fiber rows for the exceptional point %o, expected 1",
                        N, cv[2], #hit, x);
                r := hit[1];
                printf "  %o: fiber x + %o; special_fiber %o\n", x, r[6], r[11];
                if r[11] then
                    Append(~deg3[t], <Sprintf("%o: %o%o", cv[2], r[6], r[12] select " (proved)" else " (not proved)"), r[12]>);
                end if;
            end for;
            error if #rows ne #exc,
                Sprintf("N = %o, cover to %o: %o fiber rows, but %o exceptional points", N, cv[2], #rows, #exc);
        end for;

        for t in [1..#exc] do
            Append(~records, <g, N, Sprint(rats[exc[t]]), proved, deg2[t], deg3[t]>);
        end for;
    end for;
end for;

printf "\n\n==================== exceptional points and their elliptic covers ====================\n";
printf "(degree 2: a bielliptic involution swaps the point with a special point;\n";
printf " degree 3: the fiber of the triple cover is x + D with D special)\n";
grand := 0; grand_expl := 0; grand_proved := 0; grand_unproved_levels := 0;
for g in [2, 3, 4] do
    recs := [* *];
    for r in records do
        if r[1] eq g then Append(~recs, r); end if;
    end for;
    printf "\n---- genus %o ----\n", g;
    n2 := 0; n3 := 0; n3p := 0; n3only := 0; nproved := 0;
    for r in recs do
        e2 := #r[5] gt 0; e3 := #r[6] gt 0;
        e3p := exists{s : s in r[6] | s[2]};
        n2 +:= e2 select 1 else 0;
        n3 +:= e3 select 1 else 0;
        n3p +:= e3p select 1 else 0;
        n3only +:= (e3 and not e2) select 1 else 0;
        // the automorphism and the fiber are exact, so a degree-2 explanation
        // rests only on the labels
        nproved +:= (r[4] and (e2 or e3p)) select 1 else 0;
        verdict := e2 and e3 select "explained, degree 2 and 3"
            else e2 select "explained, degree 2"
            else e3 select "explained, degree 3" else "not explained";
        printf "N = %-4o %-24o %-28o labels %o\n", r[2], r[3], verdict,
            r[4] select "proved" else "NOT proved";
        for s in r[5] do printf "      degree 2: %o\n", s; end for;
        for s in r[6] do printf "      degree 3: %o\n", s[1]; end for;
    end for;
    printf "genus %o: %o exceptional points; bielliptic involution: %o; triple cover: %o (proved %o), of which not bielliptic: %o; explained: %o (proved %o, not proved %o); not explained: %o\n",
        g, #recs, n2, n3, n3p, n3only, n2 + n3only, nproved, n2 + n3only - nproved, #recs - n2 - n3only;
    printf "genus %o: levels with unproved labels: %o %o\n", g, #unproved_levels[g], unproved_levels[g];
    grand +:= #recs; grand_expl +:= n2 + n3only; grand_proved +:= nproved;
    grand_unproved_levels +:= #unproved_levels[g];
end for;
printf "\nTOTAL: %o exceptional points, %o explained by an elliptic cover of degree 2 or 3 (proved %o, not proved %o); %o level(s) with unproved labels\n",
    grand, grand_expl, grand_proved, grand_expl - grand_proved, grand_unproved_levels;
printf "(B2 = %o, B = %o; %o s)\n", bound2, bound34, Realtime(t_start);
quit;
