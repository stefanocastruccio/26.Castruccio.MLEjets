# Data: GHCN-Daily

- Source: Global Historical Climatology Network - Daily (GHCN-Daily), NOAA National Centers for Environmental Information,
  https://www.ncei.noaa.gov/pub/data/ghcn/daily/ . Public domain (US Government work). Reference: Menne, M. J., Durre, I., Vose, R. S.,
  Gleason, B. E. and Houston, T. G. (2012), An overview of the Global Historical Climatology Network-Daily database, J. Atmos.
  Oceanic Technol. 29, 897-910; dataset doi:10.7289/V5D21VHZ.
- Files: `ghcnd-stations.txt`, `ghcnd-inventory.txt`, `by_year/2014.csv.gz` ... `by_year/2024.csv.gz` (about 1.9 GB). Version and
  download time, and SHA-256 of the files, are written to `raw/download_stamp.txt` (pilot download: 10 Dec 2026, GHCN-Daily
  3.35-upd-2026120918). GHCN-Daily is updated daily, including past values, so a later download can differ slightly; the
  stamp records the version used.
- Get them with `bash download.sh` (about 1 min). `raw/` is not committed (`.gitignore`).
- Processing (`code/data.py`): extraction of TMAX/TMIN of US stations in a broad box (cached in `raw/cache/`), morning observers
  (observation hour 06-08), Q-flag blank, harmonic station climatology 2014-2023, 2024 anomalies, Lambert azimuthal equal-area
  projection (sphere, R = 6371 km, centre 93.15 W 41.0 N), domain and QC as in `../DESIGN.md` A1. The fields used: ID, DATE,
  ELEMENT, DATA VALUE (tenths of degrees C), Q-FLAG, OBS-TIME.
