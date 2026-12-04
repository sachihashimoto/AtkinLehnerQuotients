# Certificates

Saved transcripts of the runs that prove the paper's CM identifications, triple
covers and point-search results. "Proved" lines come from exact-arithmetic
certificates (`src/cm_certify.m`, `CertifyTripleCoverMap` in
`src/triple_covers.m`); "confirmed" lines are numerical only. See "Confirmed
vs. proved" in `CLAUDE.md`.
Commands are run from the repository root.

The five transcripts `special_points.log`, `triple_cover_maps.log`,
`exceptional_table.log`, `plane_table.log` and `elliptic_cover_counts.log` were
made with Magma V2.30-1 on 2026-12-02, from the repository root, on this
branch with #30 merged, so the certificates use the constant N^(k/2) of the
paper's appendix. The first four ran on commit c573c4d and the last on
a929d76, which differs from c573c4d only in
`scripts/count_elliptic_cover_explanations.m`.

`deg2_cm_fibers.log` and `rational_special_fibers.log` were made with Magma
V2.30-1 on 2026-12-03, from the repository root, on a58a0a3 (this branch merged
with main). The two ran in parallel and took 726 s and 828 s. They give the
same results as the earlier runs with Magma V2.29-4 on this branch before the
merge. `rational_special_fibers.log` was then made again with V2.30-1 on
2026-12-04, once degree-2 places were printed in a fixed form: one of the two
conjugate points, over Q(r) with r^2 = d squarefree, scaled so its last
nonzero coordinate is 1, and the conjugate whose first irrational coordinate
has a positive r-part. Two runs in parallel took 763 s each and gave the same
file byte for byte. Against the 2026-12-03 log, 282 lines are unchanged and
the other 215 differ only in how their 216 degree-2 places are written; each
names the same place.

| File | Command | What it proves |
| --- | --- | --- |
| `special_points.log` | `magma -b scripts/certify_special_points.m` | At all 166 squarefree levels of genus 3 to 7, which points found by the height-10^6 search are special. Every found point is the cusp or a proved CM point, except one exceptional point at each of the 14 levels 178, 183, 246, 290, 310, 318, 329, 430, 455, 510 (genus 3) and 137, 311, 370, 399 (genus 4). With the completeness of the search: in genus 5 to 7 every rational point of height at most 10^6 is special, and in genus 3 and 4 these 14 are the only exceptional points of height at most 10^6. |
| `pointsearch_g<g>_B1e6.jsonl` | `scripts/batch.py <models file> 1000000 <p^n target> <processes>`, for example `python3 scripts/batch.py data/genus5_models.m 1000000 100000 8` | The input of the line above: for each level, every rational point of height at most 10^6 on the committed model (`scripts/run_search.py` and `scripts/lattice_search.gp`; the completeness argument is in the header of `lattice_search.gp` and in the paper's appendix). One JSON object per level. The committed genus 3, 4, 6 and 7 files also hold PARI's stack-size lines, which `certify_special_points.m` skips; the search now silences them. |
| `triple_cover_maps.log` | `magma -b scripts/certify_triple_cover_maps.m` | Every cached map `data/starmodels/map_<M>_<label>.m` (49 maps) lands on its curve, has degree 3, has pullback differential `c*h` through the Sturm bound, and sends the cusp to O. The pullback differential fixes a map up to a translation of E and the image of the cusp fixes the translation, so this fixes the fibers used in `exceptional_table.log`. |
| `deg2_cm_fibers.log` | `magma -b scripts/certify_deg2_cm_fibers.m` | For each of the 49 covers pi : X_0(N)* -> E of the classification and each of the 753 pairs (cover, D) with D a discriminant whose CM points on X_0(N)* are a conjugate pair {P, P'} (`Degree2Points`): either (a) pi(P) != pi(P'), so pi(P) is not rational, by disc enclosures of the CM points and a nonzero minor of their images (606 cases), or (b) the pair lies in the exactly computed fiber pi^*(Q) over a rational point Q, proved by `PlaceIsProvedCM`, with the third point classified exactly (147 cases: 116 CM, 27 cusp, 4 exceptional). The four exceptional third points are the degree-2 rows of the triple-cover fiber table: 154/77a1 D = -63, 285/57a1 D = -219, 286/143a1 D = -39 and 286/286c1 D = -220 (286c1 is LMFDB 286.b1). Every map is re-proved first (`CertifyTripleCoverMap`). Nothing is left unproved. |
| `rational_special_fibers.log` | `magma -b scripts/certify_rational_special_fibers.m` | For each of the 49 covers pi : X_0(N)* -> E of the classification and each rational special point y of X_0(N)* (the cusp and one point per rational CM orbit, 389 pairs (cover, y)): the exact point y on the model, for a CM point proved to be that CM point; the exact fiber pi^*(pi(y)); and every other point of the fiber classified. Rational points: 36 cusp, 252 proved CM, 8 exceptional. Degree-2 places: 143 CM pairs proved by `PlaceIsProvedCM` and 72 not special. The 8 exceptional entries are 7 points, the rows of the triple-cover fiber table with rational partners: 154/154a1 (-1 : -56 : 3) and 285/285b1 (3 : -12 : 1) (genus 2), 246/123b1 (1/4 : 1/2 : 1), 310/155c1 (6 : -2 : 1), 318/318c1 (8 : -2 : 1) and 430/430a1 (3/4 : 1/2 : 1), each with a CM point of multiplicity 2, and 399/57a1 (5 : -3/2 : 1 : 0) with the CM points of discs -75 and -483 (reached from both). Every map is re-proved first (`CertifyTripleCoverMap`). Nothing is left unproved. |
| `exceptional_table.log` | `magma -b scripts/make_exceptional_table.m` | For the 11 covers of the triple-cover fiber table: the CM labels on each top curve, and that the CM partners in each exceptional point's fiber are CM of the stated discriminants ("CM partners proved for discs ... of ..."). |
| `plane_table.log` | `magma -b scripts/make_plane_multiplicity_table.m` | At the 14 levels with an exceptional point: every CM label and the cusp label, that the exceptional point is neither cusp nor CM, and that it lies on a plane through a proved CM pair. Made with the script before #35, so it does not yet list the two planes at N = 246 and 318 whose sections are all rational. |
| `elliptic_cover_counts.log` | `magma -b scripts/count_elliptic_cover_explanations.m` | Of the 65 exceptional points found on the squarefree X_0(N)\* of genus 2 to 4 (51, 10 and 4; height bound 10^4 in genus 2 and 10^3 in genus 3 and 4), 28 are explained by an elliptic cover of degree 2 or 3 in the sense of Definition 2.10 (`pi^*(pi(x)) = x + D`, D effective and special). Genus 2: 11 by a bielliptic involution (N = 106, 122, 129, 158, 166, 215) and 6 more by a triple cover (N = 154, 285, 286), 17 in all. Genus 3: 9 of 10, all but N = 329. Genus 4: 2 of 4, N = 370 (bielliptic) and 399 (triple cover). The labels of all 106 levels are proved (N = 219, 273 and 370 after an in-memory rebuild to 10000 terms), in every triple-cover fiber that explains a point, each partner is proved to be the cusp or CM, and so all 28 explanations are proved (fibers that explain nothing, such as those with a non-CM quadratic pair, are listed in the log with special_fiber false). |
| `fibers_555.log` | `magma -b scripts/fibers_555.m` (about 16 min) | The fibres of the triple cover pi_f' : X_0(555)\* -> 185c1 = E_f (d = 185, \|C\| = 2). The point search (height up to 10^5) finds 7 rational points on X_0(555)\*: the cusp and CM points of discriminants -11, -75, -120, -195, -435, -555, all proved ("Proved:" line). No exceptional point; the cusp fibre, the rational-point fibres, the degree-2 CM discriminants and the ramified fibres give only cusp and CM partners. |
| `period_certificates.csv`, `period_certificates.log` | `python3 scripts/star_period_certificates.py ECDATA_DIR > period_certificates.csv 2> period_certificates.log`, the last step of `sh scripts/run_all.sh` | The period-map certificates of `star_period_certificates.py` (its header gives the argument): one row per triple (N, d, f) with d != N and 3 \| deg(pi_f'). 216 rows are `SURJECTIVE`, with the two cusps r1, r2 whose period vectors have determinant +-1; the other 31 have deg(pi_f') = 3 (`DEGREE3`, no certificate needed); none is `INDEX`. The log holds the counts. |
| `genus_and_tables_check.txt` | `python3 scripts/genus_and_tables_check.py > genus_and_tables_check.txt`, the first step of `sh scripts/run_all.sh` | Counting checks independent of the Magma code. The number of squarefree X_0(N)\* of each genus 0 to 16, by Riemann-Hurwitz (205 of genus 2 to 7, 99 of genus 5 to 7). For 34 special hyperplanes at the 14 levels with an exceptional point, the degrees of their CM points (Proposition `prop:degreeexact`) sum with multiplicity to 2g - 3; the paper's plane table has 71, so this covers about half. The CM points of the triple-cover fiber table have the degree their fiber type requires. The only levels of genus 2 to 16 with no rational CM point are 923 and 1007. |
| `isogeny_height_check.csv`, `isogeny_height_check.log` | `python3 scripts/isogeny_height_check.py ECDATA_DIR > isogeny_height_check.csv 2> isogeny_height_check.log`, a step of `sh scripts/run_all.sh` | The finite check behind the Faltings-height step of the triple-cover classification (its header gives the argument): of the 668 triples (N, d, f) allowed by Lemma `lem:supersingularbd`, the 325 with 3 \| D, one row each. A triple cover could hide behind an isogeny of degree m > 1 only if the isogeny class has a curve E with h(E) = h(T) - (1/2) log m (for T = E_f; the header gives the condition for T = E_f^C). 221 rows have a trivial isogeny class and 88 no isogeny of degree m. In the other 16 (`CHECK_HEIGHT`) the curves of degree m have h(E) = h(T) + (1/2) log m, the wrong sign. The log holds the counts and, for d = N, delta_f = 1, 3, 15, 57 at the four levels where c != 0 (65, 185, 265, 481). Class labels are Cremona's. |
| `c_obstruction_check.txt` | `python3 scripts/c_obstruction_check.py ECDATA_DIR > c_obstruction_check.txt`, a step of `sh scripts/run_all.sh` | Where the obstruction c of Lemma `lem: obstruction` is nonzero: over the 202 levels d (the largest 4830) that divide an N allowed by Lemma `lem:supersingularbd`, c != 0 exactly for the Cremona classes 65a, 185c, 265a and 481a, each with \|C\| = 2. |

Notes.

- `certify_special_points.m` first proves that the cached forms, put in the
  saturated-HNF basis, satisfy the equations of the committed model (Sturm
  bound), so the coordinates in the `.jsonl` files and the values of the forms
  refer to the same embedding.
- `certify_special_points.m` also checks its input: each `.jsonl` file lists
  every level of its models file exactly once, at B = 10^6, with `npts`
  points, and the points at each level are distinct points of the model.
- Under N^(k/2), a rational elliptic point of order 4 or 6 is certified at
  weight 8 or 12 and needs roughly N^(-e sigma_0(N)) of tail, which takes about
  10^4 q-expansion terms; the cache holds 3000. At the ten levels 219, 237, 273,
  291, 309, 327, 370, 410, 442 and 530 the script rebuilds the forms to 10000
  terms in memory for that one orbit; the transcript says so.
- `exceptional_table.log` loads the triple-cover maps from the cache rather than
  rebuilding them; `triple_cover_maps.log` is the check that those maps are the
  right ones.
- Not covered here: that the list of special planes in `plane_table.log` is
  complete (no other plane through the exceptional point cuts out only special
  points).
- `fibers_555.log` and the period certificates are not covered by the
  paragraph at the top. `fibers_555.log` comes from
  commit 3040fdc, run on 2026-12-01; the script differs from that commit only
  in comments, so it prints the same output. Its line "M = 555, d = 185: E^C_f = 185c1 ...
  expected degree 6" is printed by `BuildTripleCover` before it divides by
  |C|: 6 is deg(pi_f) = delta_f F, and the cover checked is pi_f' onto
  E_f = 185c1, of degree 6 / |C| = 3, as the cusp fibre of degrees [1, 1, 1]
  shows.
- `count_elliptic_cover_explanations.m` writes
  `data/starmodels/starforms_<N>.m` for the 21 genus 2 levels without one; these
  are not committed. The run took 525 s.
- `elliptic_cover_counts.log` loads the triple covers from the cached maps
  `data/starmodels/map_<M>_<label>.m` and does not check them;
  `triple_cover_maps.log` does.
- At N = 219, 273 and 370 the labels of `elliptic_cover_counts.log` do not
  prove with the 3000 cached terms, for the reason in the note on elliptic
  points above. The script rebuilds the forms to 10000 terms in memory, and
  the labels then prove (log: "retrying with 10000", then "labels proved").
- `genus_and_tables_check.txt`, `isogeny_height_check.csv`,
  `isogeny_height_check.log` and `c_obstruction_check.txt` were made on
  2026-12-04 from main at 8c98fc0, with Python 3.14.6, cypari 2.5.7 (PARI
  2.15.4) and commit `6fedd3a` of JohnCremona/ecdata, as `run_all.sh` fetches
  it. They took 9, 16 and 16 s. They match runs of 2026-11-30 with the scripts
  before a2f623e, except that PARI's stack-size message is now silenced, a csv
  column is renamed, and for 265a and 481a the isogeny degrees are listed in
  another order.
- `scripts/check_saturation.py` (with `scripts/starforms.py`) is a further
  check of the committed models, independent of Magma: it builds the star forms
  from newforms in PARI, saturates and puts them in Hermite form, and checks
  that the committed equations vanish on them, for example
  `python3 scripts/check_saturation.py data/genus7_models.m 530`. It uses 400
  terms, enough for the levels in its header. No run is saved here; the
  proof is the Sturm-bound check in `certify_special_points.m`.
- `period_certificates.csv` is the run's stdout with PARI's stack-size message
  removed from the top; the script silences that message, so a rerun prints
  the same format. `run_all.sh` fetches commit `6fedd3a` of
  JohnCremona/ecdata, and a rerun with it reproduces the committed csv byte
  for byte. Rerunning needs python3 with cypari and network access.
- `deg2_cm_fibers.log` rests on the completeness of the degree-2 and rational
  CM discriminant lists (`Degree2Points`, `RationalCMDiscs`, from the class
  number tables of `src/cm_orders.m`). The candidate image Q in case (b) is
  found in floating point; the fiber over Q and the CM place in it are exact.
  Where the CM points are base points of the cached representation of pi the
  line says how the image was obtained: `Extend(pi)` (genus 2), first
  derivatives after proving the representation vanishes there, a representation
  constructed at the point, or, when the image is O, a floating-point candidate
  Q confirmed by the exact fiber. Every representation other than the cached one
  is proved to give the same map (its cross products with the cached one lie in
  the ideal of X) before it is used; the extend cache `mapext_*.m` is not read.
- `rational_special_fibers.log` rests on the same completeness of
  `RationalCMDiscs` and `Degree2Points`. A rational CM point is read off its
  disc enclosure in floating point and then proved by `CertifyRationalCMPoint`
  (`CertifyHyperellipticCMPoint` in genus 2); at N = 291 the disc -3 point
  needs forms rebuilt in memory to 10000 terms, and the line of special points
  says so. The image pi(y) is exact: the value of a representation that does
  not vanish at y, O at the cusp (part of the map certificate), or, at a base
  point, the value at y of the coordinate functions of pi in the function field
  of X (80 lines say "image from the function field at a base point"); y is
  also found in the exact fiber. "Not special" means both points of the
  degree-2 place are proved different from every CM point of degree 2 by disc
  enclosures. The 143 CM pairs are exactly the (b) cases of
  `deg2_cm_fibers.log` with a special third point, with the same cover, disc,
  image and third point.
