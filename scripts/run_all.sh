#!/bin/sh
# Reruns every check. About 15 minutes in total; the last script takes most of it.
# Run from scripts/; the downloaded tables and the results go to the git-ignored outputs/.
set -e
OUT=../outputs/revision
mkdir -p $OUT/ecdata
pip install cypari
for f in aplist degphi allcurves; do
  curl -L -o $OUT/ecdata/$f.00000-09999 https://raw.githubusercontent.com/JohnCremona/ecdata/master/$f/$f.00000-09999
done
python3 genus_and_tables_check.py                    > $OUT/genus_and_tables_check.txt
python3 isogeny_height_check.py $OUT/ecdata          > $OUT/isogeny_height_check.csv 2> $OUT/isogeny_height_check.log
python3 c_obstruction_check.py $OUT/ecdata           > $OUT/c_obstruction_check.txt
python3 star_period_certificates.py $OUT/ecdata      > $OUT/period_certificates.csv  2> $OUT/period_certificates.log
tail -n 5 $OUT/genus_and_tables_check.txt; cat $OUT/isogeny_height_check.log $OUT/c_obstruction_check.txt $OUT/period_certificates.log
grep CHECK_HEIGHT $OUT/isogeny_height_check.csv
grep -c SURJECTIVE $OUT/period_certificates.csv; grep -v SURJECTIVE $OUT/period_certificates.csv
