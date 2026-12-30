#!/bin/bash
# Univa Grid Engine job (Notre Dame CRC) for the stage-2 temperature run (DESIGN.md Part D): all 366 days of 2024,
# real data and 4 simulations per day, resumable from checkpoints in data/raw/run_plains/.
# Submit from application/temperature/:   qsub crc/run_plains.sh
#$ -N mle_temp_plains
#$ -q long
#$ -pe smp 24
#$ -cwd
#$ -j y
#$ -o crc/run_plains.$JOB_ID.log
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
[ -s data/raw/2024.csv.gz ] || bash data/download.sh
cd code
python3 run2.py main "${NSLOTS:-24}"
python3 summarise2.py
