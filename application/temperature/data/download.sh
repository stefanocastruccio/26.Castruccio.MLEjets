#!/usr/bin/env bash
# Download GHCN-Daily (NOAA NCEI, public domain) metadata and by-year files used by the temperature application.
# Usage: bash download.sh   (from any directory; writes into data/raw/, which is not committed)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
RAW="$HERE/raw"; mkdir -p "$RAW"; cd "$RAW"
BASE=https://www.ncei.noaa.gov/pub/data/ghcn/daily
for f in ghcnd-stations.txt ghcnd-inventory.txt ghcnd-version.txt readme-by_year.txt readme-by_station.txt; do
  curl -sS -o "$f" "$BASE/$f"
done
for y in $(seq 2014 2024); do
  [ -s "$y.csv.gz" ] || curl -sS -o "$y.csv.gz" "$BASE/by_year/$y.csv.gz"
done
date -u +"downloaded %Y-%m-%dT%H:%MZ" > download_stamp.txt
cat ghcnd-version.txt >> download_stamp.txt
sha256sum ghcnd-stations.txt 20*.csv.gz >> download_stamp.txt
