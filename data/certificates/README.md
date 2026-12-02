# Certificates

Saved transcripts of runs whose results the paper cites. "Proved" lines come
from exact-arithmetic certificates (`src/cm_certify.m`); "confirmed" lines are
numerical only. See "Confirmed vs. proved" in `CLAUDE.md`.
Commands are run from the repository root.

| File | Command | What it shows |
| --- | --- | --- |
| `elliptic_cover_counts.log` | `magma -b scripts/count_elliptic_cover_explanations.m` | Of the 65 exceptional points found on the squarefree X_0(N)\* of genus 2 to 4 (51, 10 and 4; height bound 10^4 in genus 2 and 10^3 in genus 3 and 4), 28 are explained by an elliptic cover of degree 2 or 3 in the sense of Definition 2.10 (`pi^*(pi(x)) = x + D`, D effective and special). Genus 2: 11 by a bielliptic involution (N = 106, 122, 129, 158, 166, 215) and 6 more by a triple cover (N = 154, 285, 286), 17 in all. Genus 3: 9 of 10, all but N = 329. Genus 4: 2 of 4, N = 370 (bielliptic) and 399 (triple cover). The labels of all 106 levels are proved (N = 273 after an in-memory rebuild to 10000 terms), in every triple-cover fiber that explains a point, each partner is proved to be the cusp or CM, and so all 28 explanations are proved (fibers that explain nothing, such as those with a non-CM quadratic pair, are listed in the log with special_fiber false). |
| `fibers_555.log` | `magma -b scripts/fibers_555.m` (about 16 min) | The fibres of the triple cover pi_f' : X_0(555)\* -> 185c1 = E_f (d = 185, \|C\| = 2). The point search (height up to 10^5) finds 7 rational points on X_0(555)\*: the cusp and CM points of discriminants -11, -75, -120, -195, -435, -555, all proved ("Proved:" line). No exceptional point; the cusp fibre, the rational-point fibres, the degree-2 CM discriminants and the ramified fibres give only cusp and CM partners. |
| `period_certificates.csv`, `period_certificates.log` | `python3 scripts/star_period_certificates.py ECDATA_DIR > period_certificates.csv 2> period_certificates.log`, the last step of `sh scripts/run_all.sh` | The period-map certificates of `star_period_certificates.py` (its header gives the argument): one row per triple (N, d, f) with d != N and 3 \| deg(pi_f'). 216 rows are `SURJECTIVE`, with the two cusps r1, r2 whose period vectors have determinant +-1; the other 31 have deg(pi_f') = 3 (`DEGREE3`, no certificate needed); none is `INDEX`. The log holds the counts. |

Notes.

- `elliptic_cover_counts.log` was made with Magma V2.29-4 on 2026-12-01, from
  the repository root, on commit 0dfc89b with the script and the
  `ExceptionalFiberRows` changes that add it applied. That run also wrote
  `data/starmodels/starforms_<N>.m` for the 21 genus 2 levels without one;
  the run took 822 s.
- The triple covers are loaded from the cached maps
  `data/starmodels/map_<M>_<label>.m`; this log does not check those maps.
- At N = 273 (genus 4, no exceptional point) the certificate for the disc -3
  point, an elliptic point of order 6, does not go through with the 3000
  cached terms. The script rebuilds the forms to 10000 terms in memory, and
  the labels then prove (log: "retrying with 10000", then "labels proved").
- `fibers_555.log` comes from commit 3040fdc, run on 2026-12-01; the script
  on this branch differs from that commit only in comments, so it prints the
  same output. Its line "M = 555, d = 185: E^C_f = 185c1 ... expected degree
  6" is printed by `BuildTripleCover` before it divides by |C|: 6 is
  deg(pi_f) = delta_f F, and the cover checked is pi_f' onto E_f = 185c1, of
  degree 6 / |C| = 3, as the cusp fibre of degrees [1, 1, 1] shows.
- `period_certificates.csv` is the run's stdout with PARI's stack-size message
  removed from the top; the script silences that message, so a rerun prints
  the same format. `run_all.sh` fetches commit `6fedd3a` of
  JohnCremona/ecdata, and a rerun with it reproduces the committed csv byte
  for byte. Rerunning needs python3 with cypari and network access.
