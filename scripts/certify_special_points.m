// scripts/certify_special_points.m
//
// Run directly: magma -b scripts/certify_special_points.m   (no options)
//
// Determine which rational points found by the certified height-10^6 search on
// the genus 3 to 7 models are special, with proof.  With the completeness of
// that search this gives the paper's height-bound proposition (genus 5, 6, 7:
// every point is special) and, in genus 3 and 4, that the exceptional points of
// height at most 10^6 are exactly the ones listed.
//
// Input: data/certificates/pointsearch_g<g>_B1e6.jsonl, one JSON object per
// level written by scripts/batch.py (the lattice search of lattice_search.gp,
// complete up to height B), and the committed models data/genus<g>_models.m.
// The search output is checked before it is used: each genus file must list
// every level of the models file exactly once, each at B = 10^6, with as many
// points as its npts field (an error otherwise); and at each level the points
// must be distinct points of the model (FAIL otherwise).
//
// For each level:
//   1. Rebuild the saturated-HNF basis of the star forms from the cached
//      q-expansions (as certify_committed_models.m does) and prove each model
//      equation by the Sturm bound, so the point coordinates and the forms
//      refer to the same embedding.
//   2. The cusp is (a_1(f_1) : ... : a_1(f_g)), exactly.
//   3. Every other found point is proved to be the image of one of the
//      rational CM orbits (CertifyRationalCMPoint, src/cm_certify.m).  If the
//      cached 3000 terms are too few for some orbit (elliptic points of high
//      order need a long series), the forms are rebuilt in memory to
//      LONG_PREC terms and the remaining orbits are tried again.
// The special points of X_0(N)*(Q) are the cusp and one point per rational CM
// orbit, so once each orbit is matched to a distinct found point, the found
// points left over are exactly the non-special ones.  A level is OK when every
// orbit is matched; the leftover (exceptional) points are printed.
//
// Reads the cache and never writes it; a level without a starforms_<N>.m entry
// is reported as SKIP.  Exits with status 1 unless every level is OK: a skipped
// level is not proved, so the run is then not a certificate.
//
// `load` needs a literal filename, so the five genus files are loaded by name.

load "src/AtkinLehner.m";
load "src/hnf_canonical.m";   // after AtkinLehner.m, which declares what it uses
SetQuitOnError(true);

// The height bound the search must have used at every level.
SEARCH_BOUND := 10^6;

// The integer value of "key" in a one-line JSON object.
function JsonInt(line, key)
    k := Index(line, "\"" cat key cat "\": ");
    error if k eq 0, Sprintf("no \"%o\" field in the search record %o", key, line);
    i := k + #key + 4;
    j := i;
    while Index("-0123456789", line[j]) gt 0 do j +:= 1; end while;
    return StringToInteger(line[i..j - 1]);
end function;

// [<N, special, [points]>] from a jsonl file; lines that are not JSON objects
// (the PARI start-up banner) are skipped.
function ReadSearchResults(path)
    out := [];
    for line in Split(Read(path), "\n") do
        if #line eq 0 or line[1] ne "{" then continue; end if;
        error if Index(line, "\"error\"") gt 0, Sprintf("search failed: %o", line);
        N := JsonInt(line, "N");
        error if JsonInt(line, "B") ne SEARCH_BOUND,
            Sprintf("N = %o: searched to height %o in %o, not %o", N, JsonInt(line, "B"), path, SEARCH_BOUND);
        i := Index(line, "\"pts\": ") + 7;
        j := Index(line, "]], ");
        pts := eval line[i..j + 1];
        error if #pts ne JsonInt(line, "npts"),
            Sprintf("N = %o: %o points listed in %o, but npts = %o", N, #pts, path, JsonInt(line, "npts"));
        Append(~out, <N, JsonInt(line, "special"), pts>);
    end for;
    return out;
end function;

// The saturated-HNF forms from a list of q-expansions bas, after proving that
// they satisfy every equation of the committed model C (Sturm bound), so that
// point coordinates on C and values of the forms refer to the same embedding.
function HNFFormsForModel(N, C, bas)
    g := #bas;
    V := StarHNFTransformFromBas(bas, g);
    fs := [&+[V[i,j]*bas[j] : j in [1..g]] : i in [1..g]];
    for e in DefiningPolynomials(C) do
        okm, B := CertifyModularIdentity(Evaluate(e, fs), N, 2*Degree(e));
        if not okm then
            return false, Sprintf("model equation of degree %o fails past Sturm bound %o", Degree(e), B);
        end if;
    end for;
    return true, fs;
end function;

// For each CM orbit <disc, orbit index> in `orbits`, prove that one of the points
// rats[j], j in todo, is its image.  hint (disc -> indices, from the
// floating-point matcher) only orders the candidates; every remaining point is
// tried, so a level does not depend on the matcher converging.
// Returns the proved indices and the orbits left without a proof.
function ProveOrbits(N, fs, rats, todo, orbits, hint)
    Cs := DeligneConstants(fs, N);
    ell_pts := EllipticDiscsByOrder(N);
    proved := {Integers()|};
    left := [];
    for o in orbits do
        d, oid := Explode(o);
        form := CMOrbitForms(d, N)[oid];
        e := EllipticOrderOfDisc(d, ell_pts);
        first := IsDefined(hint, d) select [j : j in hint[d] | j in todo] else [];
        hit := 0;
        for j in first cat [j : j in todo | j notin first] do
            if j in proved then continue; end if;
            if CertifyRationalCMPoint(N, fs, Cs, rats[j], form, e) then hit := j; break; end if;
        end for;
        if hit eq 0 then Append(~left, o); else Include(~proved, hit); end if;
    end for;
    return proved, left;
end function;

// Terms of the in-memory rebuild used when the cached forms are too short: an
// elliptic point of order e is certified at weight 2e, and the constant
// N^(k/2) then needs a tail of roughly N^(-e*sigma_0(N)).
LONG_PREC := 10000;

function CertifyLevel(N, C, special, pts)
    // A point that is not on C, or a point listed twice, would otherwise be
    // left unmatched and reported as exceptional.
    n := Dimension(AmbientSpace(C)) + 1;
    rats := [[Rationals() | a : a in v] : v in pts];
    for j in [1..#rats] do
        if #rats[j] ne n or &and[a eq 0 : a in rats[j]] then
            return "FAIL", Sprintf("%o is not a point of P^%o", pts[j], n - 1);
        end if;
        if exists{e : e in DefiningPolynomials(C) | Evaluate(e, rats[j]) ne 0} then
            return "FAIL", Sprintf("%o is not on the model", pts[j]);
        end if;
    end for;
    if exists(dup){<i, j> : i, j in [1..#rats] | i lt j and Rank(Matrix([rats[i], rats[j]])) eq 1} then
        return "FAIL", Sprintf("%o and %o are the same point", pts[dup[1]], pts[dup[2]]);
    end if;

    ok, _, fs_full := LoadStarForms(N);
    if not ok then return "SKIP", "no starforms cache entry"; end if;
    ok, fs := HNFFormsForModel(N, C, fs_full);
    if not ok then return "FAIL", fs; end if;
    if #pts lt special then
        return "FAIL", Sprintf("%o points found, fewer than the %o special points", #pts, special);
    end if;

    cusp := [Rationals() | Coefficient(f, 1) : f in fs];
    cusp_idx := [j : j in [1..#rats] | Rank(Matrix([rats[j], cusp])) eq 1];
    if #cusp_idx ne 1 then
        return "FAIL", Sprintf("the cusp %o is found %o times", cusp, #cusp_idx);
    end if;
    todo := [j : j in [1..#rats] | j ne cusp_idx[1]];

    discs := Sort(Setseq(Keys(RationalCMDiscs(N))));
    orbits := [<d, oid> : oid in [1..#CMOrbitForms(d, N)], d in discs];
    if #orbits ne special - 1 then
        return "FAIL", Sprintf("%o rational CM orbits, but %o special points expected", #orbits, special);
    end if;
    ell_pts, disc_ell_pts := EllipticDiscsByOrder(N);
    try
        CC := ComplexField(200);
        _, _, hint := MatchRationalCMPoints(N, fs, [[CC!c : c in r] : r in rats], rats, CC,
                                            10^-15, Set(discs), ell_pts, disc_ell_pts);
    catch err
        hint := AssociativeArray();
    end try;

    proved, left := ProveOrbits(N, fs, rats, todo, orbits, hint);
    note := "";
    if #left gt 0 then
        // Rebuilt in memory only: rewriting starforms_<N>.m would invalidate
        // any map_<N>_*.m built against it.
        X2, fs_long := XZeroNstarWithForms(N, LONG_PREC);
        ok, fs2 := HNFFormsForModel(N, C, fs_long);
        if not ok then return "FAIL", Sprintf("%o-term forms: %o", LONG_PREC, fs2); end if;
        proved2, left := ProveOrbits(N, fs2, rats, [j : j in todo | j notin proved], left, hint);
        proved join:= proved2;
        note := Sprintf("; %o at %o terms", #proved2, LONG_PREC);
    end if;
    if #left gt 0 then
        return "FAIL", Sprintf("CM orbits without a proof %o; unmatched points %o",
            left, [pts[j] : j in todo | j notin proved]);
    end if;
    exc := [pts[j] : j in todo | j notin proved];
    return "OK", Sprintf("%o points: the cusp, %o proved CM points%o (discs %o), %o exceptional%o",
        #pts, #proved, note, discs, #exc, #exc eq 0 select "" else Sprintf(" %o", exc));
end function;

counts := AssociativeArray();
for s in ["OK", "FAIL", "SKIP"] do counts[s] := 0; end for;

procedure RunGenus(g, models, path, ~counts)
    printf "\n===== genus %o (%o) =====\n", g, path;
    records := ReadSearchResults(path);
    levels := [r[1] : r in records];
    error if #levels ne #Set(levels),
        Sprintf("%o lists levels %o more than once", path,
            {N : N in levels | #[M : M in levels | M eq N] gt 1});
    error if Set(levels) ne Keys(models),
        Sprintf("%o does not search every genus %o level: levels %o are missing, levels %o are extra",
            path, g, Keys(models) diff Set(levels), Set(levels) diff Keys(models));
    for r in records do
        N, special, pts := Explode(r);
        t0 := Cputime();
        status, msg := CertifyLevel(N, models[N]`curve, special, pts);
        counts[status] +:= 1;
        printf "%-4o  N = %-4o %o  (%.1o s)\n", status, N, msg, Cputime(t0);
    end for;
end procedure;

load "data/genus3_models.m";
RunGenus(3, models, "data/certificates/pointsearch_g3_B1e6.jsonl", ~counts);
load "data/genus4_models.m";
RunGenus(4, models, "data/certificates/pointsearch_g4_B1e6.jsonl", ~counts);
load "data/genus5_models.m";
RunGenus(5, models, "data/certificates/pointsearch_g5_B1e6.jsonl", ~counts);
load "data/genus6_models.m";
RunGenus(6, models, "data/certificates/pointsearch_g6_B1e6.jsonl", ~counts);
load "data/genus7_models.m";
RunGenus(7, models, "data/certificates/pointsearch_g7_B1e6.jsonl", ~counts);

total := counts["OK"] + counts["FAIL"] + counts["SKIP"];
complete := counts["OK"] eq total;
printf "\n%o levels: %o proved, %o failed, %o skipped%o\n",
    total, counts["OK"], counts["FAIL"], counts["SKIP"],
    complete select "" else "; INCOMPLETE, not every level is proved";
if not complete then
    exit 1;
end if;
quit;
