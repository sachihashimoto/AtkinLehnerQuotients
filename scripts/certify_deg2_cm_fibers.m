// scripts/certify_deg2_cm_fibers.m
//
// For every triple cover pi : X_0(N)* -> E of data/triple_cover_classification.txt
// and every discriminant D whose CM points on X_0(N)* are a conjugate pair
// {P, P'} of degree 2, prove one of
//   (a) pi(P) != pi(P'), so the image is not rational and its fiber holds no
//       rational point, or
//   (b) pi(P) = pi(P') = Q in E(Q), with the fiber pi^*(Q) = P + P' + x
//       computed exactly and its third point x classified (cusp, CM disc d,
//       or exceptional), with src/cm_fiber_certify.m.  Anything else is
//       reported NOT PROVED with the reason.
//
//   magma -b scripts/certify_deg2_cm_fibers.m                 all 49 covers
//   magma -b levels:=286,154 scripts/certify_deg2_cm_fibers.m only these N
//
// A full run writes one line per (N, E, D), the map certificate of each cover
// and a closing SUMMARY line to data/certificates/deg2_cm_fibers.log (log:=
// names another file; a run restricted by levels:= writes no file unless log:=
// is given).  Progress with timings goes to the terminal.  Exits with status 1
// if any case is NOT PROVED or any third point is not classified.

load "src/cm_fiber_certify.m";
SetQuitOnError(true);

// The covers, read from the classification table: rows whose first field is
// the top level N and whose third field is the Cremona label of E.
rows := [];
for line in Split(Read("data/triple_cover_classification.txt"), "\n") do
    toks := [t : t in Split(line, " ") | t ne ""];
    if #toks ge 8 and Regexp("^[0-9]+$", toks[1]) and Regexp("^[0-9]+[a-z]+[0-9]+$", toks[3]) then
        Append(~rows, <StringToInteger(toks[1]), toks[3]>);
    end if;
end for;
error if #rows ne 49, Sprintf("expected 49 covers in the classification, read %o", #rows);

if not assigned levels then levels := ""; end if;
if not assigned log then log := ""; end if;
full := levels eq "";
if not full then
    keep := [StringToInteger(t) : t in Split(levels, ",")];
    missing := [N : N in keep | not exists{r : r in rows | r[1] eq N}];
    error if #missing gt 0, Sprintf("levels %o have no cover in the classification", missing);
    rows := [r : r in rows | r[1] in keep];
end if;
logfile := log ne "" select log else (full select "data/certificates/deg2_cm_fibers.log" else "");

v1, v2, v3 := GetVersion();
lines := [Sprintf("Degree-2 CM fibers of the triple covers; Magma V%o.%o-%o", v1, v2, v3)];
procedure Emit(~lines, s)
    print s;
    Append(~lines, s);
end procedure;

counts := AssociativeArray();
for k in ["a", "b", "NOT PROVED", "b exceptional", "third unproved", "map unproved"] do counts[k] := 0; end for;
exceptional_b := [];
t_all := Cputime();
for r in rows do
    N, lab := Explode(r);
    t0 := Cputime();
    lev := Deg2FiberLevelData(N, lab);
    Emit(~lines, Sprintf("N = %-4o E = %-7o map: %o", N, lab,
        lev`map_ok select Sprintf("proved (c = %o, Sturm bound %o)", lev`c, ModularSturmBound(N, 2))
                   else "NOT PROVED: " cat lev`map_reason));
    if not lev`map_ok then counts["map unproved"] +:= 1; end if;
    discs := Degree2CMDiscs(N);
    for D in discs do
        t1 := Cputime();
        x, lev := CertifyDegree2CMFiber(lev, D);
        Emit(~lines, Deg2FiberResultLine(x));
        printf "    (%.1o s)\n", Cputime(t1);
        counts[x`verdict] +:= 1;
        if x`verdict eq "b" then
            if not x`third_proved then counts["third unproved"] +:= 1; end if;
            if x`third_label eq "exceptional" then
                counts["b exceptional"] +:= 1;
                Append(~exceptional_b, Sprintf("%o/%o D=%o", N, lab, x`D));
            end if;
        end if;
    end for;
    printf "[N = %o -> %o: %o discs in %.1o s]\n", N, lab, #discs, Cputime(t0);
end for;

total := counts["a"] + counts["b"] + counts["NOT PROVED"];
Emit(~lines, Sprintf("SUMMARY: %o cases (N, E, D) on %o covers: %o proved (a), %o proved (b), %o NOT PROVED; "
    cat "(b) with an exceptional third point: %o %o; (b) third points not classified: %o; maps not proved: %o",
    total, #rows, counts["a"], counts["b"], counts["NOT PROVED"],
    counts["b exceptional"], exceptional_b, counts["third unproved"], counts["map unproved"]));
printf "total time %.1o s\n", Cputime(t_all);

if logfile ne "" then
    Write(logfile, Join(lines, "\n") cat "\n" : Overwrite := true);
    printf "log written to %o\n", logfile;
end if;
if counts["NOT PROVED"] gt 0 or counts["third unproved"] gt 0 or counts["map unproved"] gt 0 then
    exit 1;
end if;
quit;
