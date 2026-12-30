#!/bin/bash
# Univa Grid Engine job (Notre Dame CRC): closed-form vs ML without measurement error (code/nonugget.py), all 366 days of 2024.
# Needs the stage-2 checkpoints data/raw/run_plains/<date>_real.pkl. Resumable.  Submit from application/temperature/:
#   qsub crc/run_nonugget.sh
#$ -N mle_temp_nonugget
#$ -q long
#$ -pe smp 24
#$ -cwd
#$ -j y
#$ -o crc/run_nonugget.$JOB_ID.log
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd code
python3 nonugget.py main "${NSLOTS:-24}"
python3 nonugget.py summary
cd ../data/raw && tar czf ../../out/run_nonugget.tgz run_nonugget
