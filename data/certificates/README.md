# Certificates

Saved transcripts of runs whose results the paper cites. "Proved" lines come
from exact-arithmetic certificates (`src/cm_certify.m`); "confirmed" lines are
numerical only. See "Confirmed vs. proved" in `CLAUDE.md`.

| File | Command | What it proves |
| --- | --- | --- |
| `elliptic_cover_counts.log` | `magma -b scripts/count_elliptic_cover_explanations.m` | Of the 65 exceptional points found on the squarefree X_0(N)\* of genus 2 to 4 (51, 10 and 4; height bound 10^4 in genus 2 and 10^3 in genus 3 and 4), 28 are explained by an elliptic cover of degree 2 or 3 in the sense of Definition 2.10 (`pi^*(pi(x)) = x + D`, D effective and special). Genus 2: 11 by a bielliptic involution (N = 106, 122, 129, 158, 166, 215) and 6 more by a triple cover (N = 154, 285, 286), 17 in all. Genus 3: 9 of 10, all but N = 329. Genus 4: 2 of 4, N = 370 (bielliptic) and 399 (triple cover). The labels of all 106 levels are proved (N = 273 after an in-memory rebuild to 10000 terms), in every triple-cover fiber that explains a point, each partner is proved to be the cusp or CM, and so all 28 explanations are proved (fibers that explain nothing, such as those with a non-CM quadratic pair, are listed in the log with special_fiber false). |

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
