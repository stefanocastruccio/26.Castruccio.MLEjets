# Maximum likelihood against the quadrature estimator on irregular designs (d = 1)

How much does maximum likelihood gain over the closed-form quadrature (tapered quadratic) estimator of the leading coefficient
when the observations are not on a grid? The quadrature estimator and its theory come from an unreleased working note on
irregular designs that accompanies Castruccio (2026, arXiv:2612.10006) (Theorem "Coupling", Corollaries "i.i.d. designs" and "Stratified designs").
The taper, designs and coefficients are copied from that note's verification code (`common.py`, `designs1d.py`).

## Setting

* Field: Matérn, ν = 1/2 and ν = 3/2 (β = ν + 1/2) known, inverse range α0 = 4, φ = σ²α^{2ν} = 1, on [0,1]. Target: τ = log φ (truth 0).
  Exact Gaussian simulation by Cholesky factorization. This is the paper's convention (α0 = 4, wrong range α_b = 6; Section 7 and
  `checks/design/mle_iid_check.py`).
* Designs (n = 100, 200, 400, 800, 1600; a new design for every replicate): `grid` (t_j = (j+1/2)/n), `jit05` (jittered grid, τ = 1/2),
  `strat` (stratified, τ = 1, one uniform point per cell), `iid` (i.i.d. uniform).
* Estimators (output columns, in this order):
  * `mle_true`, `mle_b`: maximum likelihood with the range fixed at the truth α0 or at the wrong value α_b = 6. With the range fixed it is
    closed form, τ̂ = log(Y'Σ_b⁻¹Y / n), where Σ_b is the covariance at range α_b and φ = 1.
  * `q_a`: the quadrature estimator (J = 0) μ̂ = mean_k |X_k|²/B_k and τ̂ = log μ̂. Here X_k = n⁻¹ Σ_t χ(t) e^{-ikt} Y(t) (weights 1/n, no
    prewhitening), B_k = ∫ b0 |χ̂(ω−k)|² dω is the continuous regressor of the basis b0 = Matérn(ν, α_b) spectral density with φ = 1, and the
    band is k = 2πj with 2 ≤ j ≤ max(3, ⌊n^a/4⌋), that is N = (π/2)h^{-a}, h = 1/n (the note's convention). a = 0.95 a_thr, where a_thr is the
    note's threshold: a_iid = 1/(2β+1/2) (0.4 for ν = 1/2, 0.222 for ν = 3/2) and a_strat = min{3/(2β+5/2), (1+s)/(2β+1/2)}, s = min(2β−1, 2)
    (0.667 and 0.462). The jittered grid has no proved threshold, so we use a_strat for it (its leakage is of stratified type, note Table 1).
    For the grid the full band is allowed (Theorem 5 of the paper) with the aliased regressors, which are the exact design regressors
    B_k = Q_k(b0). So for the grid a = 1 and `q_a` = `q_full` = `q_full_ex`.
  * `q_full`: the same estimator (plug-in, continuous B_k) on the full band 2 ≤ j ≤ n/4. This shows the leakage bias.
  * `q_full_ex`: the full band with the exact design regressors B_k = Q_k(b0) = C_k^H K_b C_k (the note's Proposition "Exact model").
  * `os_a`, `os_full`, `os_full_ex`: one Fisher-scoring step in τ from the three quadrature estimators, on the likelihood with the range
    fixed at α_b: τ1 = τ0 − 1 + exp(τ̂_ML,b − τ0). A step in the φ parametrization would return the range-fixed MLE exactly, from any start,
    because with ν known and the range fixed the model is a scale family. The step in τ is therefore the only nontrivial one. Its error is
    τ1 − τ̂_ML = e^δ − 1 − δ ≈ δ²/2, with δ = τ0 − τ̂_ML, so it is efficient only when the pilot error is o(n^{-1/4}).
* Theory for the ratio: SD(q_a) ≈ (κ_χ/#K)^{1/2} with κ_χ = ∫χ⁴/(∫χ²)² = 2.022 for this taper, so SD(q_a)/SD(ML) ≈ (κ_χ n / (2 #K))^{1/2},
  which is about (2κ_χ)^{1/2} n^{(1−a)/2} when #K ≈ n^a/4 (column "pred." of the table).

## Running

```
cd checks/irregular
python3 mle_vs_quad.py 1000 4          # reps per cell, processes [, n list such as 100,200]; writes out/sim_nu{nu}_{design}_n{n}.txt
python3 make_outputs.py                # out/summary.txt, paper/tables/irregular_mle_vs_quad.tex, paper/figures/irregular_mle_vs_quad.pdf
```

Seeds depend only on (ν, design, n, chunk), so the results can be reproduced. The full run (2 × 4 × 5 cells × 1000 replicates) took 457 s of wall
time on 4 cores (`out/runtime.txt`). In 586 of the 4000 replicates with ν = 3/2 and i.i.d. points (498 of them at n = 1600), the Cholesky factorization
failed because some points nearly coincide. In those replicates a nugget of relative size 1e-12 (increased tenfold until the factorization
succeeds) is added to BOTH the simulated and the fitted covariance. The count is recorded in the header of each output file
(`cholesky_jitter_used`).

## Results (out/summary.txt; 1000 replicates per cell)

SD(q_a)/SD(mle_b) at n = 1600 (predicted value in parentheses):

| ν | grid (full band) | jittered τ = 1/2 | stratified | i.i.d. |
|---|---|---|---|---|
| 1/2 | 1.98 (2.01) | 7.87 (8.04), a = 0.633, #K = 25 | 8.12 (8.04), a = 0.633, #K = 25 | 20.3 (23.2), a = 0.380, #K = 3 |
| 3/2 | 2.09 (2.01) | 20.2 (18.0), a = 0.438, #K = 5 | 20.4 (18.0), a = 0.438, #K = 5 | 25.6 (28.4), a = 0.211, #K = 2 |

* **Maximum likelihood.** It is at the bound (2/n)^{1/2} on every design: SD/bound = 0.97–1.04 for n ≥ 400, both with the range at the truth and at the
  wrong value. The wrong range adds a bias of at most 0.006 in absolute value at n = 1600. The bias is larger at small n for ν = 3/2,
  up to 0.52 SD at n = 100, and it decreases with n, as in the paper's d = 2 study. The design does not matter.
* **The grid.** The quadrature estimator loses a constant factor of about 2 = (2κ_χ)^{1/2}, from the taper and the band j ≤ n/4, and one scoring
  step recovers efficiency (SD 0.0355 against 0.0354 at n = 1600).
* **Allowed shrinking band.** The quadrature estimator is close to unbiased for ν = 1/2. Its SD follows (κ_χ/#K)^{1/2} closely, and the ratio
  grows with n. The log-log slopes over n = 400–1600 are 0.17 (jittered) and 0.22 (stratified), against the theoretical (1−a)/2 = 0.18. For i.i.d. points
  the slope is 0.32, against 0.31. With so few frequencies (#K = 3 to 25) the slope follows the integer steps of #K rather than n^a.
  For ν = 3/2 the allowed band contains only j = 2,...,6, so the estimator has an SD of order 1 and a bias of +0.41 to +0.49 that does not
  decrease with n. This bias does not come from leakage. It comes from the wrong range of the basis at the lowest frequencies: on the
  grid, E|X_k|²/B_k = 1.93, 2.62, 1.73, 2.26, 1.40 for j = 2,...,6 with α_b = 6, and exactly 1 with α_b = α0. Only a growing band averages it out.
* **Full band.** The plug-in estimator is biased by +1.6 (jittered), +2.7 (stratified) and +4.7 (i.i.d.) in τ at n = 1600 for ν = 1/2, and by
  +13 to +16 for ν = 3/2, and the bias grows with n (the leakage bias). With the exact design regressors most of the bias disappears (+0.05 to
  +0.12 for ν = 1/2), but the SD does not decrease with n (0.38, 0.45, 0.64 at n = 1600 for ν = 1/2, and about 1.1 for ν = 3/2). This agrees
  with the note's finding that the leakage acts as a random effect shared by all frequencies.
* **One step.** One step in τ from the allowed-band estimator is not efficient on irregular designs. At n = 1600, for ν = 1/2, its SD is 2.1 (jittered)
  and 2.0 (stratified) times that of ML, and 34 times for i.i.d. points. For ν = 3/2 the factor is 12 to 35. Its SD is erratic in n: it
  is driven by the replicates with a large pilot error δ, since the error of the step is e^δ − 1 − δ. On the grid the step is efficient.
  Efficiency requires a pilot error of o(n^{-1/4}), that is a > 1/2. The allowed exponent exceeds 1/2 only for stratified and jittered designs
  with ν = 1/2 (a = 0.633), and that is where the step improves with n.

## Matérn thresholds in d = 4 (`matern_d4_thresholds.py`)

Computes the band thresholds a_iid = d/(2β+d/2) and a_strat = min{(d+2)/(2β+2+d/2), (d+s)/(2β+d/2)}, s = min(2β−d, 2), of
Proposition `prop:quad` (supplement, Section `sec:quad`) for Matérn in d = 4 (β = ν + 2), their inverses, the closed forms
(ν+3)/2 and (ν+4)/3, and the cutoff ν = (√13−3)/2 ≈ 0.303 below which a_strat is given by its second term.
Run `python3 matern_d4_thresholds.py`; output in `out/matern_d4_thresholds.txt`.
