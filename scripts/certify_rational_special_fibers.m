// scripts/certify_rational_special_fibers.m
//
// For every triple cover pi : X_0(N)* -> E of data/triple_cover_classification.txt
// and every rational special point y of X_0(N)* (the cusp and each rational
// CM point), compute the fiber pi^*(pi(y)) exactly and classify its other
// points with src/cm_fiber_certify.m: a rational point is the cusp, a proved
// CM point or exceptional; a degree-2 place is a proved CM pair or not
// special.  The rational CM points are found on the model and proved first;
// a level where one is not proved stops the run with an error.
//
//   magma -b scripts/certify_rational_special_fibers.m                  all 49 covers
//   magma -b levels:=285,318 scripts/certify_rational_special_fibers.m  only these N
//
// A full run writes, for each cover, the map certificate, its proved special
// points and one line per fiber, then every exceptional point found and a
// closing SUMMARY line, to data/certificates/rational_special_fibers.log
// (log:= names another file; a run restricted by levels:= writes no file
// unless log:= is given).  Progress with timings goes to the terminal.  Exits
// with status 1 if any fiber is NOT PROVED or any map is not proved.

load "src/cm_fiber_certify.m";
SetQuitOnError(true);
SetColumns(0);   // Write would otherwise wrap the long lines of the log

rows := ClassifiedTripleCovers();
if not assigned levels then levels := ""; end if;
if not assigned log then log := ""; end if;
full := levels eq "";
if not full then
    keep := [StringToInteger(t) : t in Split(levels, ",")];
    missing := [N : N in keep | not exists{r : r in rows | r[1] eq N}];
    error if #missing gt 0, Sprintf("levels %o have no cover in the classification", missing);
    rows := [r : r in rows | r[1] in keep];
end if;
logfile := log ne "" select log else (full select "data/certificates/rational_special_fibers.log" else "");

v1, v2, v3 := GetVersion();
lines := [Sprintf("Fibers of the triple covers over the rational special points; Magma V%o.%o-%o", v1, v2, v3)];
procedure Emit(~lines, s)
    print s;
    Append(~lines, s);
end procedure;

counts := AssociativeArray();
for k in ["fibers", "proved", "NOT PROVED", "map unproved", "special", "cusp", "CM", "exceptional",
          "CM pair", "not special"] do
    counts[k] := 0;
end for;
// exceptional points: "N/E point" -> <the fiber, written out, and the special
// points whose fiber holds it>
exc := AssociativeArray();
exc_keys := [];
t_all := Cputime();
for r in rows do
    N, lab := Explode(r);
    t0 := Cputime();
    lev := SpecialFiberLevelData(N, lab);
    Emit(~lines, Sprintf("N = %-4o E = %-7o map: %o", N, lab,
        lev`map_ok select Sprintf("proved (c = %o, Sturm bound %o)", lev`c, ModularSturmBound(N, 2))
                   else "NOT PROVED: " cat lev`map_reason));
    if not lev`map_ok then counts["map unproved"] +:= 1; end if;
    Emit(~lines, Sprintf("N = %-4o E = %-7o special points: %o; CM points proved%o", N, lab,
        Join([Sprintf("%o %o", SpecialPointName(s[1]), s[3]) : s in lev`special], ", "),
        lev`special_note eq "" select "" else " (" cat lev`special_note cat ")"));
    counts["special"] +:= #lev`special;
    for i in [1..#lev`special] do
        t1 := Cputime();
        x, lev := CertifyRationalSpecialFiber(lev, i);
        Emit(~lines, SpecialFiberResultLine(x));
        printf "    (%.1o s)\n", Cputime(t1);
        counts["fibers"] +:= 1;
        counts[x`proved select "proved" else "NOT PROVED"] +:= 1;
        for t in x`rest do
            deg, m, z, zlab, pf := Explode(t);
            if not pf then continue; end if;
            if deg eq 2 then
                counts[zlab eq "not special" select "not special" else "CM pair"] +:= 1;
            elif zlab eq "exceptional" then
                counts["exceptional"] +:= 1;
                key := Sprintf("%o/%o %o", N, lab, z);
                if not IsDefined(exc, key) then
                    exc[key] := <Sprintf("pi(x) = %o; fiber = %o", x`Q,
                        SpecialFiberDivisor(x, Sprintf("%o [%o]", x`y, SpecialPointName(x`d)))),
                        [SpecialPointName(x`d)]>;
                    Append(~exc_keys, key);
                else
                    e := exc[key];
                    Append(~e[2], SpecialPointName(x`d));
                    exc[key] := e;
                end if;
            else
                counts[zlab eq "cusp" select "cusp" else "CM"] +:= 1;
            end if;
        end for;
    end for;
    printf "[N = %o -> %o: %o special points in %.1o s]\n", N, lab, #lev`special, Cputime(t0);
end for;

for key in exc_keys do
    Emit(~lines, Sprintf("EXCEPTIONAL %o, in the fiber through %o: %o", key, Join(exc[key][2], " and "), exc[key][1]));
end for;
Emit(~lines, Sprintf("SUMMARY: %o fibers over the %o rational special points of %o covers: %o proved, %o NOT PROVED; "
    cat "other rational points: %o cusp, %o CM, %o exceptional; degree-2 places: %o CM pairs, %o not special; "
    cat "%o distinct exceptional points %o; maps not proved: %o",
    counts["fibers"], counts["special"], #rows, counts["proved"], counts["NOT PROVED"],
    counts["cusp"], counts["CM"], counts["exceptional"], counts["CM pair"], counts["not special"],
    #exc_keys, exc_keys, counts["map unproved"]));
printf "total time %.1o s\n", Cputime(t_all);

if logfile ne "" then
    Write(logfile, Join(lines, "\n") cat "\n" : Overwrite := true);
    printf "log written to %o\n", logfile;
end if;
if counts["NOT PROVED"] gt 0 or counts["map unproved"] gt 0 then
    exit 1;
end if;
quit;
