// scripts/verify_classification.m
//
// Magma cross-check of the two finite facts used in the proof of the
// triple-cover classification (paper, Proposition "triple cover classification"):
//
//  (1) the obstruction c is nonzero only for 65a1, 185c1, 265a1, 481a1;
//  (2) no triple cover is hidden behind an isogeny.  For each triple (N, d, f) put
//        D = delta_f                        (d  = N, target T = E^C_f)
//        D = deg(phi_d)/2^omega(d) * F      (d != N, target T = E_f; this is deg(pi_f'))
//      with F = prod_{l | N/d} (l + 1 + a_l).  If D = 3m with m > 1, a hidden cover needs
//      a curve E' in the isogeny class with an isogeny mu : E' -> T of degree m, and
//        T = E_f   : mu^* omega_T = +- omega_E'   (Manin constant 1), so
//                    area(E') = m * area(T)       [areas of Neron lattices]
//        T = E^C_f : only  area(E') / area(T)  in  { m / u^2 : u | m }  is known.
//      The script reports every triple for which such an area ratio occurs.
//
// Expected output: 677 triples, 327 with 3 | D and D > 3, 0 flagged, and c != 0
// at 65a1, 185c1, 265a1, 481a1, each with |C| = 2.  The levels are those of
// TripleCoverCandidateLevels, which applies the branch bound at the smallest
// prime not dividing N only; scripts/isogeny_height_check.py applies it at every
// such prime and so checks fewer triples.
//
// Entry point: the script itself.  Depends on src/triple_covers.m (which loads
// src/AtkinLehner.m, hence classify_covers.m and star_degree.m).
// Run from the repo root:   magma -b scripts/verify_classification.m
// Runtime: about 18 minutes.

load "src/triple_covers.m";      // loads src/AtkinLehner.m (classify_covers.m, star_degree.m)

function NeronArea(E)
    P := Periods(MinimalModel(E) : Precision := 40);
    return Abs(Imaginary(ComplexConjugate(P[1]) * P[2]));
end function;

levels  := TripleCoverCandidateLevels();
classes := AssociativeArray();
nCof    := AssociativeArray();
cne := [];  flagged := [];  ntot := 0;  ndiv := 0;

for N in levels do
    for d in Divisors(N) do
        if d lt 11 then continue; end if;
        if not IsDefined(classes, d) then classes[d] := TotallyPlusOptimalCurves(d); end if;
        for E in classes[d] do
            lab := CremonaReference(E);
            if not IsDefined(nCof, lab) then
                // c takes values in E_f(Q)[2], so c = 0 when the torsion has odd order
                nCof[lab] := IsOdd(#TorsionSubgroup(E)) select 1 else ALTranslations(E);
                if nCof[lab] gt 1 then
                    Append(~cne, <lab, nCof[lab]>);
                    printf "c != 0 at %o, |C| = %o\n", lab, nCof[lab];
                end if;
            end if;
            nC := nCof[lab];
            F  := &*[Integers() | l + 1 + TraceOfFrobenius(E, l) : l in PrimeDivisors(N div d)];
            D  := ExactModularDegree(E) * F / 2^#PrimeDivisors(d);
            if d eq N then D *:= nC; end if;
            error if Denominator(D) ne 1,
                Sprintf("non-integral degree %o at N = %o, %o", D, N, lab);
            D := Integers() ! D;
            ntot +:= 1;
            if D mod 3 ne 0 or D le 3 then continue; end if;
            ndiv +:= 1;
            m := D div 3;
            if d eq N and nC gt 1 then
                T := StarTargetCurve(E);
                bad := [m / u^2 : u in Divisors(m)];
            else
                T := E;
                bad := [m];
            end if;
            // T itself is left out: its only degree-m self-isogeny is [k] with
            // k^2 = m, and pi_f cannot factor through [k] while |C| < m, the
            // condition checked here.
            error if d eq N and IsSquare(m) and nC ge m,
                Sprintf("N = %o, %o: |C| = %o >= m = %o, so T cannot be left out of the area check",
                    N, lab, nC, m);
            a0 := NeronArea(T);
            ratios := [NeronArea(Fc) / a0 : Fc in IsogenousCurves(E) | not IsIsomorphic(Fc, T)];
            if exists{<r, b> : r in ratios, b in bad | Abs(r - b) lt 10^-10} then
                Append(~flagged, <N, d, lab, D, ratios>);
                printf "FLAGGED: N = %o, %o, D = %o, area ratios %o\n", N, lab, D, ratios;
            end if;
        end for;
    end for;
end for;

printf "\n%o triples; %o with 3 | D and D > 3; %o flagged\n", ntot, ndiv, #flagged;
printf "c != 0 at: %o   (expected 65a1, 185c1, 265a1, 481a1, each with |C| = 2)\n", cne;
quit;
