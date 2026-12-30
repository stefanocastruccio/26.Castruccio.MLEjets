# Reproducibility

All commands are run from the folder named in each section. Runtimes are approximate.

## Software

| Component | Version | Used by |
|---|---|---|
| Python | 3 (tested with 3.13) | `checks/`, `application/temperature/`, `paper/tools/`, `lean/scripts/` |
| numpy | tested with 2.5.3 | all Python code |
| scipy | tested with 1.18.1 | all Python code (linear algebra, special functions, optimisation, spatial distances) |
| matplotlib | tested with 3.11.2 | figures |
| pandas | tested with 3.0.5 | `application/temperature/code/` |
| PyYAML | tested with 6.0.3 | `paper/tools/build_supplements.py` (status table) |
| TeX | TeX Live 2023 (pdfTeX 1.40.25, BibTeX 0.99d), `pdfinfo` from poppler-utils | `paper/build.sh` |
| Lean | 4, toolchain `leanprover/lean4:v4.37.1` (`lean/lean-toolchain`) | `lean/` |
| Mathlib | v4.37.1 (pinned in `lean/lake-manifest.json`) | `lean/` |
| curl, sha256sum, bash | any recent version | `application/temperature/data/download.sh` |

The Python code uses only the standard library and the packages above. Other modules imported by the scripts (`common`,
`data`, `run2`, `design_info`, `nugget_info`) are files in the same folder, so run each script from its own folder.

## The paper

```
cd paper
sh build.sh          # regenerates supp_core/ and the status table, then main.pdf, supplement.pdf, supplement_full.pdf
bash make_arxiv.sh   # optional, after build.sh: the arXiv version in arxiv/
```

`build.sh` runs `tools/build_supplements.py` (which writes the journal supplement sources `supp_core/` from `supp/` and the
status table from `../status/results.yaml`), then pdflatex and BibTeX on the three documents, and prints the number of errors,
undefined references and pages of each. It takes about a minute. The three documents cross-reference each other with the `xr`
package, so all three are built together. Figures (`paper/figures/`) and tables (`paper/tables/`) are produced by the scripts
below and are included, so the paper builds without rerunning them.

## Numerical checks and simulations (`checks/`)

Each folder holds the scripts and their raw outputs in `out/`; most folders have a README with the setting and the findings.
Seeds are fixed in the scripts.

| Folder | What it checks | Command(s) | Output | Runtime |
|---|---|---|---|---|
| `onestep/` | one-step estimator with unknown smoothness, d = 2 (simulation study of the supplement) | `python3 onestep_d2.py 16,24,32,40 300`, then `python3 make_figure.py` | `out/onestep_d2_m*.txt`; `paper/figures/onestep_d2.pdf`, `paper/tables/onestep_d2.tex` | hours at m = 40 (exact simulation and likelihood on m x m grids) |
| `jointmle/` | maximum likelihood with the range estimated, d = 2 | `python3 jointmle_d2.py 16,24,32,40 200`, then `python3 make_table.py` | `out/jointmle_d2_m*.txt`; `paper/tables/jointmle_d2.tex` | as above |
| `irregular/` | maximum likelihood against the quadrature estimator on irregular designs, d = 1 | `python3 mle_vs_quad.py 1000 4`, then `python3 make_outputs.py`; `python3 matern_d4_thresholds.py` | `out/sim_*.txt`, `out/summary.txt`; `paper/figures/irregular_mle_vs_quad.pdf`, `paper/tables/irregular_mle_vs_quad.tex` | about 8 min on 4 processes (`out/runtime.txt`) |
| `design/` | exact Fisher information under grids, jittered grids and random designs; Christoffel bound; pattern constants | `python3 design_info.py d1`, `python3 design_info.py d2`, and the other scripts in the folder | `out/*.txt` | minutes |
| `general/` | unknown smoothness, REML and misspecification beyond the jet, d = 1 | `python3 info_smoothness.py; python3 misspec.py` | `out/info_smoothness.txt`, `out/misspec.txt` | a few minutes |
| `nugget/` | information with measurement error on grids and other designs | `python3 nugget_info.py` (and the other scripts) | `out/nugget_*.txt` | minutes |
| `known/` | exact grid information against the folded Whittle information, d = 1, 2 | `python3 info_d1.py`, `python3 info_d2.py` | printed | minutes |
| `unknown/` | constants with unknown smoothness | `python3 info_beta_d1.py 0.5`, `python3 rho0_d1.py`, `python3 whittle_log.py`, `python3 gamma_tb_d4.py` | `out/*.txt` | minutes each |
| `nuisance/` | jet scores against a change of nuisance, d = 1 | `python3 a3_nuisance_d1.py` | `out/a3_nuisance_d1.txt` | minutes |
| `globalmle/` | band condition for the global maximum likelihood estimator with unknown smoothness | `python3 annulus_check.py` | `out/annulus.txt` | minutes |

## Application to daily temperature (`application/temperature/`)

`DESIGN.md` records the design (written after a likelihood-free exploration and before any likelihood fit), the pilot and the
results. Units are km and degrees C.

1. **Data.** `bash data/download.sh` downloads the GHCN-Daily metadata and the by-year files 2014-2024 from NOAA NCEI (public
   domain; about 1.9 GB, about a minute) into `data/raw/`, and writes the download time, the GHCN-Daily version and SHA-256
   checksums to `data/raw/download_stamp.txt`. The paper used version 3.35-upd-2026120918, downloaded on 10 December 2026.
   GHCN-Daily is updated daily, including past values, so a later download can differ slightly. The raw data are not included.
   `data/README.md` describes the processing (`code/data.py`: morning observers, quality control, station climatology,
   anomalies, projection).
2. **Main run** (maximum likelihood and the two spectral moment estimators on nested designs, real days and simulations on the
   real station layouts, all 366 days of 2024): from `code/`, `python3 run2.py pilot` (fixes the smoothness and the
   reference range from 30 pilot days, `out/plains_fixed.json`), then `python3 run2.py main 24` and `python3 summarise2.py`.
   The job script `crc/run_plains.sh` (Univa Grid Engine) runs these steps; the full year took about 77 min of wall time on
   24 cores (`crc/run_plains.*.log`), about 14 h of CPU time. Checkpoints go to `data/raw/run_plains/` and a rerun resumes.
   Outputs: `out/plains_summary.log`, `out/plains_real.csv.gz`, `out/plains_sim.csv.gz` (per-replicate tables, included).
3. **Figure of the paper.** `python3 figure_paper.py` (from `code/`) writes `paper/figures/temperature_plains.pdf` from the
   included per-replicate tables, in under a minute, without the raw data.
4. **Model check** (Matérn mixtures, and with the smoothness free the Matérn and generalised Cauchy models):
   `python3 models.py main 24`, then `python3 summarise_models.py` (job script `crc/run_models.sh`; 45 min to 2.5 h of wall
   time on 24 cores). Output `out/run_models.tgz` (included).
5. **Spectral moment estimator against maximum likelihood without measurement error**: `python3 nonugget.py main 24`, then
   `python3 nonugget.py summary` (job script `crc/run_nonugget.sh`; needs the checkpoints of step 2). Output
   `out/run_nonugget.tgz` (included).

The files `out/pilot_*`, `out/explore*` and `code/{explore,explore2,pilot,pilot_nu,summarise}.py` belong to the exploration
and pilot stages described in `DESIGN.md`.

## Lean proofs (`lean/`)

Install Lean through `elan` (https://github.com/leanprover/elan); the toolchain in `lean-toolchain` is selected
automatically. Then

```
cd lean
lake exe cache get                  # downloads the compiled Mathlib for the pinned commit (a few minutes)
lake build                          # builds the formalisation
lake env lean AxiomsCheck.lean      # library-wide check: no sorry, no added axiom
lake env lean EmptyStructCheck.lean # lists types with a constructor without fields
python3 scripts/verify_table.py     # per-result check and side-by-side table (VERIFICATION_TABLE.md)
```

`lake build` compiles about 2,700 modules of this project on top of the downloaded Mathlib: one to two hours on 4 cores with
16 GB of memory. It needs about 30 GB of disk, of which about 12 GB are temporary files that can be deleted afterwards
(`find .lake/build -name '*.setup.json' -delete`).
The checks take about a minute. `AxiomsCheck.lean` prints one line,
`axiom check: N declarations, all depend only on propext, Classical.choice, Quot.sound`, and fails with an error if any
declaration depends on `sorryAx` or on an axiom added by the project. `scripts/verify_table.py` reads
`verification_map.csv` (one line per result of the paper), writes and runs `VerifyTable.lean` (`#print axioms` for every
Lean theorem cited for a result), checks that every such theorem exists and depends only on `propext`,
`Classical.choice` and `Quot.sound`, and writes `VERIFICATION_TABLE.md`. It exits with an error otherwise.

The same steps run on every push in the GitHub Actions workflow `.github/workflows/lean.yml`.

**Optional independent re-check of the proof terms.** The Lean toolchain ships a kernel replay tool, `leanchecker`
(formerly `lean4checker`), which reloads compiled `.olean` files and re-checks their declarations with the Lean kernel,
independently of the elaborator that produced them. After `lake build`, from `lean/`:

```
lake env leanchecker MLEJets.Bridge.P3GridBPaperH            # re-checks the declarations of one module
lake env leanchecker --fresh MLEJets.Bridge.P3GridBPaperH    # the module and everything it imports, Mathlib included
```

Any module name of `GaussianLean`, `AsymptoticStats` or `MLEJets` can be given. With `--fresh` the replay is long and
memory-hungry. This step is not part of the workflow.
