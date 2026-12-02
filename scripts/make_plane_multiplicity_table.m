// scripts/make_plane_multiplicity_table.m
//
// Builds the paper's genus-3 and genus-4 exceptional-point tables and the
// supplementary table of ALL special planes through each exceptional point in
// genus 3 and 4 (CM-confirmed planes, and planes whose section is all
// rational; see SpecialPlanes), and emits all three as LaTeX. Every
// collinearity cell records the intersection multiplicity of each special
// point with the plane, read from the plane's divisor (LabelAndAnalyze's
// field 14, see PlaneDivisor in src/labeling.m).
//
// Why this exists: the Collinearity column of the two exceptional-point tables
// records one witnessing plane per level.  The planes that are algebraic matches depend on the eval_prec.
// At the default 3000, N = 178 reported "10 planes (4 with algebraic CM match)"; 
// at 7000 the same 10 planes gave 5 confirmed
// matches (the plane 2*z[2] - z[3]=0  containing the cusp and unconfirmed CM points
// now has a confirmed CM point at higher precision). 
// The geometry does not change, only the confidence in the CM identification of the
// degree-2 components: at lower precision we are not able to select between -32 and -64.
//  This script re-runs every level at 7000 and reports the full set.
//
// Run from the main folder of the repository:
//     magma scripts/make_plane_multiplicity_table.m
// or inside a session:
//     load "scripts/make_plane_multiplicity_table.m";
//
// Output: a progress line per level, then three LaTeX tables on stdout, then
// a self-check against the paper's tables.  A problem found while building
// the tables (an unexpected divisor, a missing published plane) is printed
// where it occurs and fails the self-check, which ends the run with an error
// once everything is printed.
//
// Runtime: a fresh build at eval_prec 7000 with confirm_deg2 for all 14
// levels takes about 10 minutes (measured: 583 s wall, 371 MB peak).  Each
// level takes 10-100 s and prints as it completes, so a partial run is still
// usable.

load "src/AtkinLehner.m";

EVAL_PREC     := 7000;
MAX_CLASS_NUM := 8;   // see the warning in tests/test_exceptional_tables.m
                      // before raising this
CUSP          := 0;   // sentinel from src/labeling.m

GENUS := AssociativeArray();
for N in [178, 183, 246, 290, 310, 318, 329, 430, 455, 510] do GENUS[N] := 3; end for;
for N in [137, 311, 370, 399]                                do GENUS[N] := 4; end for;
LEVELS := [178, 183, 246, 290, 310, 318, 329, 430, 455, 510, 137, 311, 370, 399];

// The Automorphism column of the genus-3 and genus-4 tables.
// scripts/check_automorphisms.m verifies these values.
AUTOMORPHISM := AssociativeArray();
for N in [178, 183, 246, 290, 318, 430, 455, 510, 370] do AUTOMORPHISM[N] := true; end for;
for N in [310, 329, 137, 311, 399]                     do AUTOMORPHISM[N] := false; end for;

// The plane recorded in the paper's tables, for marking in the output.
PUBLISHED := AssociativeArray();
PUBLISHED[178] := {Integers()| -388, -40};
PUBLISHED[183] := {Integers()| -483, -75};
PUBLISHED[246] := {Integers()| -264, -168};
PUBLISHED[290] := {Integers()| -64, -24};
PUBLISHED[310] := {Integers()| -55, CUSP};
PUBLISHED[318] := {Integers()| -852, -372};
PUBLISHED[329] := {Integers()| -52, -35};
PUBLISHED[430] := {Integers()| -220, -120};
PUBLISHED[455] := {Integers()| -819, -195};
PUBLISHED[510] := {Integers()| -480, CUSP};
PUBLISHED[137] := {Integers()| -32, -11, -4, CUSP};
PUBLISHED[311] := {Integers()| -232, -123, -19};
PUBLISHED[370] := {Integers()| -340, -260, -16, CUSP};
PUBLISHED[399] := {Integers()| -1995, -483, -147, -84};

// ---------------------------------------------------------------------------
// The special points of a plane's divisor as LaTeX, cusp rendered as the word.
// Sorted most negative first, cusp last, so the rows read like the paper's.
// A point meeting the plane with multiplicity m > 1 gets a "(x m)" suffix.
// The plane's own exceptional point rats[exc_idx] is left out: SpecialPlanes
// checks that it meets the plane once, transversally.  Another exceptional
// point on the plane shows as "exc", an unlabelled point as "?".
// ---------------------------------------------------------------------------
function MultTeX(m)
    return m gt 1 select Sprintf(" ($\\times %o$)", m) else "";
end function;

function DivisorToTeX(divisor, exc_idx)
    cm   := Sort([e : e in divisor | e[1] eq "cm"], func<a, b | a[2] - b[2]>);
    cusp := [e : e in divisor | e[1] eq "cusp"];
    exc  := [e : e in divisor | e[1] eq "exc" and e[2] ne exc_idx];
    unl  := [e : e in divisor | e[1] eq "unlabelled"];
    parts := [Sprintf("$%o$%o", e[2], MultTeX(e[4])) : e in cm]
         cat [Sprintf("cusp%o", MultTeX(e[4])) : e in cusp]
         cat [Sprintf("exc%o", MultTeX(e[4])) : e in exc]
         cat [Sprintf("?%o", MultTeX(e[4])) : e in unl];
    return Join(parts, ", ");
end function;

// ---------------------------------------------------------------------------
// The special planes of one level.  Fields of a plane tuple, from the header
// of LabelAndAnalyze: 1 the exceptional point's index, 3 the component
// degrees, 4 the confirmed discriminant set, 5 the "matched" flag, 7 and 8
// the discs that built a Search 2 plane and the confirmed ones among them,
// 14 the divisor.
//
// A plane is kept in two cases:
//   (a) it is CM-certified, by the rule of LabelAndAnalyze's all_cm_confirmed:
//       a Search 1 plane (field 7 empty) is matched, a Search 2 plane has a
//       confirmed constructing disc;
//   (b) every point of its divisor is rational and labelled.  Such a plane
//       has no conjugate pair to match, so (a) does not hold, but its section
//       is the exceptional point plus rational special points, possibly with
//       multiplicity.  N = 246 (-84, -72, cusp) and N = 318 (-228, -15, cusp)
//       are of this type.
// The sixth entry of each returned tuple says whether the plane is kept only
// by (b).  Problems come back as messages rather than errors, so one bad
// level does not cost the tables.
// ---------------------------------------------------------------------------
function SpecialPlanes(N)
    out := [* *];
    problems := [];
    fresh := check_exceptional_example(N : eval_prec := EVAL_PREC, UseCache := false);
    if #fresh eq 0 then
        return out, [Sprintf("N = %o: no exceptional point found", N)];
    end if;
    res := analyze_exceptional(fresh : max_class_num := MAX_CLASS_NUM,
                                       confirm_deg2 := true, divisors := true);
    if res[1][5] ne "" then
        Append(~problems, Sprintf("N = %o: labelling failed: %o", N, res[1][5]));
    end if;
    for p in res[1][3] do
        dv := p[14];
        cm_certified := (#p[7] eq 0 and p[5]) or #p[8] gt 0;
        all_rational := #dv gt 0 and forall{e : e in dv | e[3] eq 1 and e[1] ne "unlabelled"};
        if not (cm_certified or all_rational) then continue; end if;
        labelled := {Integers()| e[2] : e in dv | e[1] in {"cm", "cusp"}};
        own := [e : e in dv | e[1] eq "exc" and e[2] eq p[1]];
        if #dv eq 0 then
            Append(~problems, Sprintf("N = %o: plane %o has no divisor (field 14 is empty unless analyze_exceptional is called with divisors := true)",
                                      N, p[2]));
        elif labelled ne p[4] then
            Append(~problems, Sprintf("N = %o: plane %o has confirmed discs %o but its divisor %o labels %o; " cat
                                      "any PlaneDivisor warning above gives the cause",
                                      N, p[2], p[4], dv, labelled));
        end if;
        if #dv gt 0 and (#own ne 1 or own[1][4] ne 1) then
            Append(~problems, Sprintf("N = %o: plane %o does not meet the exceptional point rats[%o] " cat
                                      "exactly once with multiplicity 1: %o", N, p[2], p[1], dv));
        end if;
        // discs, comp degrees, inconclusive, divisor, exc_idx, kept only by (b)
        Append(~out, <p[4], p[3], p[6], dv, p[1], all_rational and not cm_certified>);
    end for;
    return out, problems;
end function;

// ---------------------------------------------------------------------------
rows := [* *];
problems := [];
for N in LEVELS do
    printf "=== N = %o (genus %o) ===\n", N, GENUS[N];
    t0 := Cputime();
    cp, level_problems := SpecialPlanes(N);
    printf "  %o special plane(s)  (%o s)\n", #cp, Cputime(t0);
    for msg in level_problems do printf "  PROBLEM: %o\n", msg; end for;
    problems cat:= level_problems;
    for e in cp do
        tag := (e[1] eq PUBLISHED[N]) select "  <- published row" else "";
        if e[6] then tag cat:= "  <- all points rational"; end if;
        printf "    %o   comps = %o%o\n", e[1], e[2], tag;
        printf "      divisor <kind, label, degree, multiplicity>: %o\n", e[4];
        if exists{x : x in e[4] | x[1] eq "unlabelled"} then
            printf "      WARNING: unlabelled point(s) on this plane, shown as ? in the table\n";
        end if;
        if #e[3] gt 0 then
            printf "      still inconclusive at prec %o: %o\n", EVAL_PREC, e[3];
        end if;
    end for;
    Append(~rows, <N, GENUS[N], cp>);
end for;

// ---------------------------------------------------------------------------
// The genus-3 and genus-4 tables: one row per level, the published plane.
// ---------------------------------------------------------------------------
function FactorizationTeX(N)
    return Join([Sprint(f[1]) : f in Factorization(N)], " \\cdot ");
end function;

printf "\n\n%%%% ---- LaTeX, paste into the paper ----\n\n";
for g in [3, 4] do
    printf "\\begin{table}[ht]\n\\centering\n";
    if g eq 4 then printf "\\small\n"; end if;
    colspec := (g eq 3) select "ccll" else "clll";
    printf "\\begin{tabular}{%o}\n\\toprule\n", colspec;
    printf "\\textbf{Level} & \\textbf{Factorization} & \\textbf{Collinearity} & \\textbf{Automorphism} \\\\\n";
    printf "\\midrule\n";
    all_transversal := true;
    for r in rows do
        N, gN, cp := Explode(r);
        if gN ne g then continue; end if;
        pub := [e : e in cp | e[1] eq PUBLISHED[N]];
        if #pub eq 1 then
            if exists{x : x in pub[1][4] | x[4] gt 1} then all_transversal := false; end if;
            cell := DivisorToTeX(pub[1][4], pub[1][5]);
        else
            // A LaTeX comment, so the output stays pasteable.
            msg := Sprintf("N = %o: the published plane %o occurs %o times among the special planes; its cell is left empty",
                           N, PUBLISHED[N], #pub);
            printf "%%%% PROBLEM: %o\n", msg;
            Append(~problems, msg);
            cell := "";
        end if;
        aut := AUTOMORPHISM[N] select "yes" else "no";
        printf "$%o$ & $%o$ & %o & %o \\\\\n", N, FactorizationTeX(N), cell, aut;
    end for;
    printf "\\bottomrule\n\\end{tabular}\n";
    printf "\\caption{Exceptional points for genus $%o$.  The Collinearity column records the\n", g;
    printf "CM discriminants involved in a collinearity relation with the exceptional point;\n";
    if g eq 3 then
        printf "several levels admit more than one, see Table~\\ref{tab:all_planes}.\n";
    else
        printf "see Table~\\ref{tab:all_planes} for the full list.\n";
    end if;
    if all_transversal then
        printf "All points meet the plane with multiplicity $1$.}\n";
    else
        printf "A point marked $(\\times m)$ meets the plane with multiplicity $m$; all other\n";
        printf "points, including the exceptional point, meet it with multiplicity $1$.}\n";
    end if;
    printf "\\label{tab:exceptional_points_genus_%o}\n\\end{table}\n\n", g;
end for;

// ---------------------------------------------------------------------------
// Right-pad to a fixed width, so the emitted .tex source lines up by column.
// ---------------------------------------------------------------------------
function Pad(s, w)
    t := s;
    while #t lt w do t cat:= " "; end while;
    return t;
end function;

// ---------------------------------------------------------------------------
// Flatten to one printable line per plane.  A line carries the level and genus
// only when it opens that level's block; continuation lines leave both blank.
// starts records the line index opening each block, so the table can be split
// into two halves without cutting a level in two.
// ---------------------------------------------------------------------------
lines  := [];
starts := [];
for r in rows do
    N, g, cp := Explode(r);
    Append(~starts, #lines + 1);
    for i in [1..#cp] do
        e    := cp[i];
        star := (e[1] eq PUBLISHED[N]) select "$^{\\dagger}$" else "";
        cell := Sprintf("%o%o", DivisorToTeX(e[4], e[5]), star);
        if i eq 1 then
            Append(~lines, <Sprintf("$%o$", N), Sprintf("$%o$", g), cell>);
        else
            Append(~lines, <"", "", cell>);
        end if;
    end for;
end for;

// The block boundary closest to halving the table; ties go to the later one,
// filling the left half first.
half  := Ceiling(#lines / 2);
split := 1;
for s in starts do
    if Abs(s - 1 - half) le Abs(split - 1 - half) then split := s; end if;
end for;
left  := [lines[i] : i in [1 .. split - 1]];
right := [lines[i] : i in [split .. #lines]];
blank := <"", "", "">;

// Both halves print against one set of rules, so they end flush by
// construction.  That rules out \addlinespace between levels: a gap belongs to
// a whole row, and the level boundaries of the two halves do not coincide.
printf "\\begin{table}[ht]\n\\centering\n\\small\n";
printf "\\setlength{\\tabcolsep}{5pt}\n";
printf "\\begin{tabular}{ccl@{\\hspace{2.5em}}ccl}\n\\toprule\n";
printf "$N$ & $g$ & Collinearity & $N$ & $g$ & Collinearity \\\\\n";
printf "\\midrule\n";
for i in [1 .. Max(#left, #right)] do
    L := (i le #left)  select left[i]  else blank;
    R := (i le #right) select right[i] else blank;
    printf "%o & %o & %o & %o & %o & %o \\\\\n",
           Pad(L[1], 5), Pad(L[2], 3), Pad(L[3], 26),
           Pad(R[1], 5), Pad(R[2], 3), R[3];
end for;
printf "\\bottomrule\n\\end{tabular}\n";
printf "\\caption{Every special hyperplane through an exceptional\n";
printf "point of $X_0^*(N)$ in genus $3$ and $4$, computed at\n";
printf "$\\texttt{eval\\_prec} = %o$.  Each collinearity is listed by the CM\n", EVAL_PREC;
printf "discriminants (and the cusp, where it occurs) of the special divisor\n";
printf "cut out; a point marked $(\\times m)$ meets the plane with multiplicity\n";
printf "$m$, and every other point with multiplicity $1$.  A dagger marks the plane recorded in\n";
printf "Tables~\\ref{tab:exceptional_points_genus_3}\n";
printf "and~\\ref{tab:exceptional_points_genus_4}.}\n";
printf "\\label{tab:all_planes}\n\\end{table}\n";


// ---------------------------------------------------------------------------
// Self-check.  Expected number of special planes per level, the two planes
// with all points rational, and the three tangent planes at N = 137.
// Printed after the LaTeX so that a failure does not cost the tables.
// ---------------------------------------------------------------------------
EXPECTED_COUNT := AssociativeArray();
for t in [<178,5>, <183,2>, <246,4>, <290,3>, <310,3>, <318,3>, <329,2>, <430,3>,
          <455,2>, <510,1>, <137,5>, <311,1>, <370,1>, <399,1>] do
    EXPECTED_COUNT[t[1]] := t[2];
end for;
EXPECTED_RATIONAL := [ <246, {Integers()| -84, -72, CUSP}>, <318, {Integers()| -228, -15, CUSP}> ];
// <discs of the plane, disc of the point of multiplicity 2>, all at N = 137
EXPECTED_DOUBLE := [ <{Integers()| -427, -19, -4}, -4>, <{Integers()| -72, -7, -4}, -7>,
                     <{Integers()| -112, -8, CUSP}, CUSP> ];

procedure Check(~nfail, ok, msg)
    if ok then
        printf "  [ok] %o\n", msg;
    else
        printf "  [FAIL] %o\n", msg;
        nfail +:= 1;
    end if;
end procedure;

printf "\n%%%% ---- self-check ----\n";
nfail := 0;
nplanes := 0;
nmulti := 0;
for r in rows do
    N, g, cp := Explode(r);
    nplanes +:= #cp;
    if #cp gt 1 then nmulti +:= 1; end if;
    Check(~nfail, #cp eq EXPECTED_COUNT[N],
        Sprintf("N = %o: %o special plane(s), expected %o", N, #cp, EXPECTED_COUNT[N]));
    for e in cp do
        // labelled points (disc, 0 for the cusp) of multiplicity > 1
        doubled := {Integers()| x[2] : x in e[4] | x[1] in {"cm", "cusp"} and x[4] gt 1};
        want := {Integers()|};
        if N eq 137 then
            for t in EXPECTED_DOUBLE do
                if t[1] eq e[1] then Include(~want, t[2]); end if;
            end for;
        end if;
        Check(~nfail, doubled eq want,
            Sprintf("N = %o, plane %o: points of multiplicity > 1 are %o, expected %o", N, e[1], doubled, want));
        Check(~nfail, not exists{x : x in e[4] | x[1] eq "unlabelled"},
            Sprintf("N = %o, plane %o: no unlabelled point", N, e[1]));
        Check(~nfail, forall{x : x in e[4] | x[4] le 2},
            Sprintf("N = %o, plane %o: no multiplicity above 2", N, e[1]));
    end for;
end for;
for t in EXPECTED_RATIONAL do
    found := false;
    for r in rows do
        if r[1] ne t[1] then continue; end if;
        for e in r[3] do
            if e[1] eq t[2] and e[6] then found := true; end if;
        end for;
    end for;
    Check(~nfail, found, Sprintf("N = %o: the all-rational plane %o is in the list", t[1], t[2]));
end for;
Check(~nfail, nplanes eq 36, Sprintf("%o special planes in total, expected 36", nplanes));
Check(~nfail, nmulti eq 10, Sprintf("%o levels carry more than one plane, expected 10", nmulti));
Check(~nfail, #problems eq 0, Sprintf("%o problem(s) while building the tables: %o", #problems, problems));
if nfail eq 0 then
    printf "plane table self-check: PASS\n";
end if;
error if nfail gt 0,
    Sprintf("plane table self-check: FAIL (%o); see the [FAIL] lines above", nfail);
