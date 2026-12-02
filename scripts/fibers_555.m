// scripts/fibers_555.m
//
// Fibre analysis for the triple cover with d != N and c != 0:
//     pi_f' : X_0(555)* -> 185c1 = E_f      (d = 185, |C| = 2, a_3(f) = -2, genus 5).
// allow_Ef := true is required: the target is E_f, not E^C_f = 185c2.
// BuildTripleCover checks the degree formula first (delta_f = 3, factor (3, 2),
// |C| = 2, so deg pi_f' = 3 * 2 / 2 = 3).
//
// Entry point: the script itself.  Depends on src/triple_covers.m.
// Run from the repo root:   magma -b scripts/fibers_555.m
// Runtime: about 16 minutes.  Output: 7 rational points, all cusp or CM, none
// exceptional; a saved run is data/certificates/fibers_555.log.

load "src/triple_covers.m";

pi, X, E, fs, Sstar, c := BuildTripleCover(555, "185c1" : allow_Ef := true);
printf "X_0(555)* = %o\nE = %o (%o), c = %o\n", X, aInvariants(E), CremonaReference(E), c;

rows := SweepCMFibers(pi, X, E, fs, Sstar, 555);     // cusp fibre, rational-point fibres, degree-2 CM discs
ram  := RamifiedFibers(pi, X, E, fs, Sstar, 555);    // fibres 2P + R through rational ramification points

printf "\n%o sweep rows, %o ramified-fibre rows\n", #rows, #ram;
rows; ram;
quit;
