// scripts/make_point_count_table.m
//
// Regenerates data/x0star_point_counts.txt: for every squarefree level N with
// X_0(N)* of genus 5 to 20, the genus, the level, the number of rational cusps
// and CM points, and the rational CM discriminants with the number of points
// at each. This is the data behind the paper's by-genus distribution figure
// (scripts/plot_point_distribution.py).
//
// Run from the repository root (about 2.5 minutes):
//   magma -b scripts/make_point_count_table.m
//   magma -b out:=outputs/x0star_point_counts.txt scripts/make_point_count_table.m
// The second form writes elsewhere, for diffing against the committed file.
// The file is written only after every level is done, and any error quits
// Magma before that (SetQuitOnError), so a run that fails leaves it as it was.
//
// Each line is:  <genus> <N> <points> <disc>:<count> ...
SetQuitOnError(true);   // a batch run otherwise continues past an error
load "src/AtkinLehner.m";
SetColumns(0);   // Write would otherwise wrap the long lines
OUT := assigned out select out else "data/x0star_point_counts.txt";
lines := [];
for g in [5..20] do
    for pair in SquarefreeStarQuotientsOfGenusExactly(g) do
        N := pair[1];
        total, cm_pts := count_special_points_X0Nstar(N);
        line := Sprintf("%o %o %o", g, N, total);
        for d in Reverse(Sort(Setseq(Keys(cm_pts)))) do
            line cat:= Sprintf(" %o:%o", d, cm_pts[d]);
        end for;
        Append(~lines, line);
    end for;
end for;
error if #lines eq 0, "no levels of genus 5 to 20 were found";
Write(OUT, Join(lines, "\n") : Overwrite := true);   // Write ends the file with a newline
printf "%o: %o levels\n", OUT, #lines;
exit;
