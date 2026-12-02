// scripts/certify_triple_cover_maps.m
//
// Run directly: magma -b scripts/certify_triple_cover_maps.m   (no options)
//
// Prove that every cached triple-cover map data/starmodels/map_<M>_<label>.m is
// the degree-3 cover X_0(M)* -> E with pullback differential c*h that sends the
// cusp to O, using CertifyTripleCoverMap (src/triple_covers.m).  The map search
// fits q-expansions, and loading a cached map only checks its target label, so
// this is the check behind every fiber computed from a cached map.
//
// Reads the cache and never writes it: a level whose starforms_<M>.m is missing
// is reported as SKIP rather than rebuilt.  A map file that does not load (for
// example one built against a different starforms_<M>.m, whose polynomials
// then do not land on E) is reported as FAIL.  Prints one OK, FAIL or SKIP
// line per map, and exits with status 1 unless every map is OK: a skipped map
// is not proved.

load "src/triple_covers.m";
SetQuitOnError(true);

// Only finished cache files: WriteCacheFileAtomic stages each write in a
// map_<M>_<label>.m.tmp<n> file, and mapext_*.m files hold extended maps.
files := [f : f in Split(Pipe("ls " cat STAR_CACHE_DIR, ""), "\n")
             | Regexp("^map_[0-9]+_[0-9]+[a-z]+[0-9]+[.]m$", f)];
error if #files eq 0, Sprintf("no map_<M>_<label>.m files in %o", STAR_CACHE_DIR);
counts := AssociativeArray();
for s in ["OK", "FAIL", "SKIP"] do counts[s] := 0; end for;

for fname in files do
    parts := Split(fname[5..#fname - 2], "_");   // "map_<M>_<label>.m"
    M := StringToInteger(parts[1]);
    lab := parts[2];
    t0 := Cputime();
    ok_forms := LoadStarForms(M);
    if not ok_forms then
        status, msg := "SKIP", "no starforms cache entry";
    else
        X, fs := StarModelWithForms(M, 3000);
        // The map constructor checks that the polynomials land on E and raises
        // otherwise; under SetQuitOnError that would end the run unreported.
        try
            okc, pi, E, c := LoadTripleCoverMap(M, lab, X);
            load_error := "";
        catch err
            okc := false;
            load_error := StrJoin(Split(err`Object, "\n"), " ");
        end try;
        if not okc then
            status := "FAIL";
            msg := load_error ne "" select Sprintf("cache file does not load: %o", load_error)
                                    else "cache file unreadable or its curve is not " cat lab;
        else
            ok, reason := CertifyTripleCoverMap(pi, X, E, fs, M, c);
            status := ok select "OK" else "FAIL";
            msg := ok select Sprintf("c = %o, Sturm bound %o", c, ModularSturmBound(M, 2))
                         else reason;
        end if;
    end if;
    counts[status] +:= 1;
    printf "%-4o  M = %-4o %-7o  %o  (%.1o s)\n", status, M, lab, msg, Cputime(t0);
end for;

complete := counts["OK"] eq #files;
printf "\n%o maps: %o proved, %o failed, %o skipped%o\n",
    #files, counts["OK"], counts["FAIL"], counts["SKIP"],
    complete select "" else "; INCOMPLETE, not every map is proved";
if not complete then
    exit 1;
end if;
quit;
