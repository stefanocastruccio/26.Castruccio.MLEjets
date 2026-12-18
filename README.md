# Efficient estimation for Gaussian fields under infill asymptotics: a unified theory

[![Lean](https://github.com/stefanocastruccio/26.Castruccio.MLEjets/actions/workflows/lean.yml/badge.svg)](https://github.com/stefanocastruccio/26.Castruccio.MLEjets/actions/workflows/lean.yml)

Stefano Castruccio

- Paper: https://arxiv.org/abs/2612.19977
- Companion paper (identifiability and closed-form estimation of the parameters determined by the d-jet): https://arxiv.org/abs/2612.10006

This repository contains the paper, its supplements, the code of all simulations and numerical checks, the code and derived
data of the application to daily temperature, and the Lean formalisation of the results.

## Summary

Infill (fixed-domain) asymptotics assumes that a random field is observed ever more densely in a fixed region. Results on
maximum likelihood under infill asymptotics have accumulated over more than four decades, one model at a time. Building on a
high-frequency expansion of the spectral density (its d-jet), the paper develops one theory for stationary Gaussian fields: maximum
likelihood is asymptotically efficient, even though some covariance parameters cannot be estimated consistently and those that
can converge at different rates. Four theorems give the rates and asymptotic variances, with and without measurement
error, on regular grids and on any design; on grids the variances can be computed explicitly. The theory also covers one-step, REML and Bayesian estimators, nuisance parameters,
unknown smoothness, an unknown mean and misspecification beyond the jet, and a large part of the earlier results follow as
corollaries. An application to daily maximum temperature (GHCN-Daily) compares maximum likelihood with a spectral moment
estimator.

## Layout

| Folder | Content |
|---|---|
| `paper/` | LaTeX sources and PDFs: `main.pdf` (main text), `supplement.pdf` (journal supplement, statements and proof outlines), `supplement_full.pdf` (complete supplement with all proofs and numerical tables); `arxiv/` is the arXiv build (one document) |
| `status/results.yaml` | status of every result of the main text: where it is proved and what it depends on (it generates the status table of the complete supplement) |
| `checks/` | Python code and raw outputs of the simulations and numerical checks (one folder per study, each with a README) |
| `application/temperature/` | the temperature application: download script, analysis code, cluster job scripts and logs, derived outputs used for the figures and tables (`DESIGN.md` records the design, written before the fits, and the results) |
| `lean/` | the Lean 4 formalisation; `lean/VERIFICATION.md` explains in plain terms what is verified, and `lean/VERIFICATION_TABLE.md` lists every result of the paper next to its Lean theorem |

## Reproducing

See `REPRODUCIBILITY.md` for software versions and exact commands: rebuilding the paper, rerunning the numerical checks and the
temperature application, and rebuilding and checking the Lean proofs. `lean/VERIFICATION.md` describes the extent of the formal
verification: of the 136 results of the paper and its supplement, 70 are fully verified from the paper's assumptions and
66 are formalised with their argument checked from explicitly named intermediate results. `lean/VERIFICATION_TABLE.md` is
the side-by-side list, regenerated and checked on every push by the workflow `.github/workflows/lean.yml`.

## Use of AI

The paper was prepared with the assistance of an AI system (Claude, developed by Anthropic) under the author's direction, as
stated in the paper. The proofs were verified with the Lean proof assistant; the extent of the verification is documented in
`lean/VERIFICATION.md`.

## Licence

No licence file has been added yet.

## Licence

The code, the Lean formalisation and the scripts are released under the MIT licence (`LICENSE`). The text and figures of the
paper and its supplements (`paper/`) are released under the Creative Commons Attribution 4.0 International licence
(`LICENSE-CC-BY-4.0.md`). The GHCN-Daily data are in the public domain and are not redistributed here; `application/temperature/data/`
contains the script that downloads them.

