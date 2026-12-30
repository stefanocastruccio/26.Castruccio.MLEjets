# Information under general sampling designs

`design_info.py` computes the exact Fisher information, ½ tr(Σ⁻¹Σ_aΣ⁻¹Σ_b), on D = [0,1]^d for three designs:
a regular grid, a jittered grid (one uniform point per cell) and i.i.d. uniform points (4 draws in d=1, 3 in d=2).
The model is f = μ0(1+|ω|²)^(-β) + μ1(1+|ω|²)^(-β-γ/2) at μ0 = 1, μ1 = 0, so the score of μ1 has order γ.
`I11` is the information for μ1, and `I11_eff = I11 - I10²/I00` is the information after the leading coefficient τ = log μ0.
Results are in `out/design_d1.txt` (β = 1) and `out/design_d2.txt` (β = 3/2). Run with `python3 design_info.py d1` or `d2`.

Findings:

* **Leading coefficient.** I00 = n/2 exactly for every design, since its score symbol is constant.
* **Boundary coefficient (γ = d/2).** The information grows at the same rate in log n for all three designs; the designs differ
  by an O(1) constant that does not change with n.
  - d = 1: per doubling of n, I11 increases by 0.1106–0.1139 for the grid and the jittered grid, and by 0.108–0.120 for i.i.d. points
    (whose values vary with the random draws), against the predicted log 2/(2π) = 0.1103. The i.i.d. design is about 0.07
    below the grid, and 0.05 above it in I11_eff, at every n.
  - d = 2: the i.i.d. design is 0.017–0.021 below the grid at every n (0.007–0.012 above it in I11_eff). The common slope is still
    above its asymptotic value 1/(8π), because the excess of the exact information over the Whittle information is still growing
    at these sizes (see the remark on finite samples in the main text).
* **Intermediate coefficient (0 < γ < d/2).** Every design has the rate n^(1-2γ/d) (I11 grows by √2 per doubling for γ = 1/4 in d = 1,
  and by about 2 per quadrupling for γ = 1/2 in d = 2). The constant depends on the design, and the ratio to the grid is stable in n:
  - d = 1: I11 for the i.i.d. design is 0.88–0.89 times the grid value, but I11_eff is 1.27–1.30 times the grid value.
  - d = 2: I11 is 0.89–0.90 times the grid value, and I11_eff is 1.14–1.16 times.

  Random points are therefore more informative than the grid for this coefficient once τ is estimated, by 27–30% in d = 1 and 14–16% in
  d = 2. A likely reason is that aliasing flattens the folded score near the grid's sampling frequency, which makes it more collinear with
  the score of τ.

## Christoffel density check

`christoffel_check.py` checks the lemma on the Christoffel function of the domain in an unreleased working note on designs (Theorem 1(b) there) in d = 1 with n = 400: the density k_T f of the spectral
measure of the design is bounded by |D|/(2π) = 0.159 at high frequencies for every design (`out/christoffel_d1.txt`). It is 0.162 at
|ω| ≥ 10 and 0.158–0.153 at |ω| ≥ 100 for all three designs; at ω = 0 it is 3/(2π), the value given by the best linear unbiased estimator
of the mean. Random points place part of the mass n at frequencies beyond the computed window, where the score symbols are small.

## Maximum likelihood under random designs

`mle_iid_check.py` checks Theorem 5 of the paper in d = 2: Matérn with ν = 1/2, α = 4, n i.i.d. uniform points (a new design for each of
300 replicates), maximum likelihood of log φ with the inverse range fixed at the wrong value 6. The standard deviation is 1.02–1.05 times
(2/n)^(1/2) for n = 256, 576, 1024, 2048 (`out/mle_iid_d2.txt`); the wrong range gives a finite-sample bias of 0.3–0.5 standard deviations
that decreases slowly, as on the grid.

## Periodic designs and random designs as limits

`periodic.py` (parts 1–3; outputs `out/periodic_1.txt`, `out/periodic_2.txt`, `out/periodic_3.txt`):
1. exact information against the multivariate Whittle information J^per for periodic patterns (grid, two-point, four random offsets).
   J^per is computed by Gauss–Legendre quadrature on panels refined near ω = 0; an earlier version used a uniform frequency grid, which was
   inaccurate by up to 15%. J^per is below the exact value by a nearly constant 0.34 (raw) and 0.23–0.26 (efficient) at n = 1000 and 2000;
2. the two-point patterns {0, 2δ} at n = 20000: the grid (δ = 0.5) maximizes the raw information among the δ computed (0.524 n^(1/2); the h → 0
   constant 0.526 is 0.93 of the design-free bound 0.564), while close pairs (δ = 0.05) give 43% more efficient information (0.097 against 0.068);
3. the mean of J^per over random patterns with p points per cell, p = 8–64, is 14.4–14.8 (raw) and 2.57–2.87 (efficient) at n = 1000, against
   14.87 and 2.87 for i.i.d. uniform points; the differences are of the size of the periodic second-order offset (weak evidence).

## Constants of periodic patterns and random designs

`pattern_constant.py` computes the h → 0 constants κ of the periodic-design information (Proposition S-gdpattern of the supplement):
grid 0.5255 / 0.0692 (raw / efficient), two points δ = 0.05: 0.4422 / 0.0983, and random patterns with p = 8, 16, 32, 64 points per cell
(12 draws each): raw 0.471, 0.471, 0.466, 0.465 and efficient 0.089, 0.088, 0.090, 0.089 (`out/pattern_constant.txt`). For i.i.d. uniform
points, n^(-1/2) I11 is 0.478, 0.470, 0.467 and n^(-1/2) I11_eff is 0.0898, 0.0907, 0.0912 at n = 250, 1000, 4000: consistent with the
conjecture that the random-design constant is the large-period limit of the random-pattern constants.
