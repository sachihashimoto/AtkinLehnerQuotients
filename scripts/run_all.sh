#!/bin/sh
# Reruns every check. About 15 minutes in total; the last script takes most of it.
set -e
pip install cypari
mkdir -p ecdata
for f in aplist degphi allcurves; do
  curl -L -o ecdata/$f.00000-09999 https://raw.githubusercontent.com/JohnCremona/ecdata/master/$f/$f.00000-09999
done
python3 genus_and_tables_check.py                    > genus_and_tables_check.txt
python3 isogeny_height_check.py ecdata               > isogeny_height_check.csv 2> isogeny_height_check.log
python3 c_obstruction_check.py ecdata                > c_obstruction_check.txt
python3 star_period_certificates.py ecdata           > period_certificates.csv  2> period_certificates.log
tail -n 5 genus_and_tables_check.txt; cat isogeny_height_check.log c_obstruction_check.txt period_certificates.log
grep CHECK_HEIGHT isogeny_height_check.csv
grep -c SURJECTIVE period_certificates.csv; grep -v SURJECTIVE period_certificates.csv
