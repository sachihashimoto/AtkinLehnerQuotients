#!/bin/sh
# scripts/run_all.sh
#
# Reruns the four Python/PARI checks: genus counts and table degrees
# (genus_and_tables_check.py), hidden covers behind isogenies
# (isogeny_height_check.py), where the obstruction c is nonzero
# (c_obstruction_check.py), and the period-map certificates
# (star_period_certificates.py).  About 15 minutes; the last one takes most of it.
#
# Run from the repo root:   sh scripts/run_all.sh
# Needs python3 with cypari, and network access: Cremona's tables are fetched
# from a fixed commit of JohnCremona/ecdata, so reruns see the same data.
# Everything it writes, the tables included, goes to the git-ignored
# outputs/revision/.  A saved period-certificate run is in data/certificates/.
set -e
if [ ! -f src/AtkinLehner.m ]; then
  echo "run_all.sh: run from the repository root (src/AtkinLehner.m not found)" >&2
  exit 2
fi
if ! python3 -c "import cypari" 2>/dev/null; then
  echo "run_all.sh: python3 cannot import cypari; install it in the Python environment you use for this (for example: pip install cypari), then rerun" >&2
  exit 2
fi
ECDATA_COMMIT=6fedd3ab463a70e52061ebc0b04832ad19fd2e01
OUT=outputs/revision
mkdir -p "$OUT/ecdata"
for f in aplist degphi allcurves; do
  curl -fsSL -o "$OUT/ecdata/$f.00000-09999" \
    "https://raw.githubusercontent.com/JohnCremona/ecdata/$ECDATA_COMMIT/$f/$f.00000-09999"
done
python3 scripts/genus_and_tables_check.py               > "$OUT/genus_and_tables_check.txt"
python3 scripts/isogeny_height_check.py "$OUT/ecdata"     > "$OUT/isogeny_height_check.csv" 2> "$OUT/isogeny_height_check.log"
python3 scripts/c_obstruction_check.py "$OUT/ecdata"      > "$OUT/c_obstruction_check.txt"
python3 scripts/star_period_certificates.py "$OUT/ecdata" > "$OUT/period_certificates.csv"  2> "$OUT/period_certificates.log"
tail -n 5 "$OUT/genus_and_tables_check.txt"
cat "$OUT/isogeny_height_check.log" "$OUT/c_obstruction_check.txt" "$OUT/period_certificates.log"
# grep exits 1 when nothing matches, which set -e would treat as a failure.
echo "rows needing a height comparison (CHECK_HEIGHT):"
grep CHECK_HEIGHT "$OUT/isogeny_height_check.csv" || echo "  none"
echo "certified surjective: $(grep -c SURJECTIVE "$OUT/period_certificates.csv" || true)"
echo "rows not certified surjective (header, DEGREE3 and any INDEX rows):"
grep -v SURJECTIVE "$OUT/period_certificates.csv" || echo "  none"
