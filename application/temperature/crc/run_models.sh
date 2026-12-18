#!/bin/bash
# Univa Grid Engine job (Notre Dame CRC): model check (code/models.py), all 366 days of 2024, resumable from
# checkpoints in data/raw/run_models/.   Submit from application/temperature/:   qsub crc/run_models.sh
#$ -N mle_temp_models
#$ -q long
#$ -pe smp 24
#$ -cwd
#$ -j y
#$ -o crc/run_models.$JOB_ID.log
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
[ -s data/raw/2024.csv.gz ] || bash data/download.sh
cd code
python3 models.py main "${NSLOTS:-24}"
cd ../data/raw && tar czf ../../out/run_models.tgz run_models
