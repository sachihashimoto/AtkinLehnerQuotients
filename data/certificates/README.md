# Certificates

Saved outputs of runs that check results used in the paper. Commands are run
from the repository root.

| File | Command | What it shows |
| --- | --- | --- |
| `fibers_555.log` | `magma -b scripts/fibers_555.m` (about 16 min) | The fibres of the triple cover pi_f' : X_0(555)\* -> 185c1 = E_f (d = 185, \|C\| = 2). The point search (height up to 10^5) finds 7 rational points on X_0(555)\*: the cusp and CM points of discriminants -11, -75, -120, -195, -435, -555, all proved ("Proved:" line). No exceptional point; the cusp fibre, the rational-point fibres, the degree-2 CM discriminants and the ramified fibres give only cusp and CM partners. |
| `period_certificates.csv`, `period_certificates.log` | `python3 scripts/star_period_certificates.py ECDATA_DIR > period_certificates.csv 2> period_certificates.log`, the last step of `sh scripts/run_all.sh` | The period-map certificates of `star_period_certificates.py` (its header gives the argument): one row per triple (N, d, f) with d != N and 3 \| deg(pi_f'). 216 rows are `SURJECTIVE`, with the two cusps r1, r2 whose period vectors have determinant +-1; the other 31 have deg(pi_f') = 3 (`DEGREE3`, no certificate needed); none is `INDEX`. The log holds the counts. |

Notes.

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
