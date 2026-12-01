// scripts/certify_triple_cover_maps.m
//
// Run directly: magma -b scripts/certify_triple_cover_maps.m   (no options)
//
// Prove that every cached triple-cover map data/starmodels/map_<M>_<label>.m is
// the degree-3 cover X_0(M)* -> E with pullback differential c*h, using
// CertifyTripleCoverMap (src/triple_covers.m).  The map search fits
// q-expansions, and loading a cached map only checks its target label, so this
// is the check behind every fiber computed from a cached map.
//
// Reads the cache and never writes it: a level whose starforms_<M>.m is missing
// is reported as SKIP rather than rebuilt.  Prints one OK, FAIL or SKIP line per
// map and exits with status 1 if any map fails.

load "src/triple_covers.m";
SetQuitOnError(true);

files := [f : f in Split(Pipe("ls " cat STAR_CACHE_DIR, ""), "\n")
             | #f gt 4 and f[1..4] eq "map_"];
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
        okc, pi, E, c := LoadTripleCoverMap(M, lab, X);
        if not okc then
            status, msg := "FAIL", "cache file unreadable or its curve is not " cat lab;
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

printf "\n%o maps: %o proved, %o failed, %o skipped\n",
    #files, counts["OK"], counts["FAIL"], counts["SKIP"];
if counts["FAIL"] gt 0 then
    exit 1;
end if;
quit;
