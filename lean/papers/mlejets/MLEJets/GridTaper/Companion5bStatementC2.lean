import MLEJets.GridTaper.Companion5bStatement
/-!
# Companion Theorem 5(b) with the paper's `ω`-regularity (`Thm5b'`)

The formal hypotheses of `Thm5b` (`GridModelPaper` = `AssC` + `AssAB`, and `AssD`) transcribe the `ω`-regularity of
the companion paper only through `iteratedFDeriv` bounds. Such bounds do not force differentiability
(`iteratedFDeriv` of a non-differentiable function is `0`), and `AssC.e_cont` only asks `e_i` to be continuous.
The paper assumes genuine regularity (companion paper `main_aos_flat.tex`):

* Assumption 3 (`ass:C`, l. 287–293): "There are even functions `e_0,…,e_J ∈ C²(S^{d-1})` … such that for `|ω| ≥ 1`,
  `|a| ≤ 2`, `|∂^a_ω{b_j(ω) - ∑_i T_ji e_i(ω/|ω|)|ω|^{-2β-γ_i}}| ≤ C|ω|^{-2β-γ_{J+1}-|a|}`."
  So `e_i ∈ C²` and the derivatives `∂^a_ω b_j`, `|a| ≤ 2`, exist on `|ω| ≥ 1` (the jet terms being `C²` off `0`).
* Assumption 2 (`ass:B`, l. 168–180): "the coefficients `c_j(θ,·)` are twice continuously differentiable functions on the
  unit sphere" and "(B2) `|∂^a_ω R_θ(ω)| ≤ C|ω|^{-2β-γ_{J+1}-|a|}` for `1 ≤ |a| ≤ 2`": the derivatives `∂^a_ω f`, `|a| ≤ 2`,
  exist on `|ω| ≥ 1`.
* Assumption 4 (`ass:D`, l. 487–499): for each `β' ∈ 𝓑` the basis satisfies Assumption 3, and
  "`|∂^a_ω ∂^r_β b_j(ω)| ≤ C|ω|^{-2β-γ_j-|a|}(1+log|ω|)^r` for `|ω| ≥ 1`, `|a| ≤ 2`": the derivatives `∂^a_ω ∂^r_β b_j`,
  `|a| ≤ 2`, `r ≤ 3`, exist on `|ω| ≥ 1`.

`RegC2` records exactly this regularity, in the reading "`∂^a_ω`, `|a| ≤ 2`, exist (and are continuous)", i.e. `C²`
on the open region `{|ω| > 1}` (on the closed region `|ω| ≥ 1` the paper's bounds are one-sided at the boundary; the
open region is the weaker requirement). `e_i ∈ C²(S^{d-1})` is transcribed as `ell_C2` is in `AssD`: `C²` of the
`0`-homogeneous extension off the origin. No bound is added: the bounds are those already in `AssC`, `AssAB`, `AssD`,
which with `RegC2` are bounds on genuine derivatives.

`Thm5b'` is `Thm5b` under the additional hypothesis `RegC2`; the old `Thm5b` is unchanged, and `Thm5b → Thm5b'`
(`thm5b'_of_thm5b`).
-/

open Set GaussianLean

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- **The `ω`-regularity of Assumptions 2–4 of the companion paper** (the part not expressed by the bounds of
`AssC`, `AssAB`, `AssD`), for the basis family `bβ β' j = b_j(·; β')` with direction functions `eβ β' i = e_i(·; β')`
on `𝓑 = (lo, hi)`, and the true density `f`. -/
structure RegC2 (bβ eβ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ) (lo hi : ℝ) : Prop where
  /-- Assumption 3 (for each `β' ∈ 𝓑`, by Assumption 4): `e_i(·; β') ∈ C²(S^{d-1})` -/
  e_C2 : ∀ β' ∈ Ioo lo hi, ∀ i, ContDiffOn ℝ 2 (dirExt (eβ β' i)) {ω | ω ≠ 0}
  /-- Assumption 3: `∂^a_ω b_j(·; β')`, `|a| ≤ 2`, exist for `|ω| > 1` -/
  b_C2 : ∀ β' ∈ Ioo lo hi, ∀ j, ContDiffOn ℝ 2 (bβ β' j) {ω | 1 < ‖ω‖}
  /-- Assumption 2 (`c_j ∈ C²(S^{d-1})` and (B2)): `∂^a_ω f`, `|a| ≤ 2`, exist for `|ω| > 1` -/
  f_C2 : ContDiffOn ℝ 2 f {ω | 1 < ‖ω‖}
  /-- Assumption 4: `∂^a_ω ∂^r_β b_j(·; β')`, `|a| ≤ 2`, `r ≤ 3`, exist for `|ω| > 1` -/
  dbeta_C2 : ∀ β' ∈ Ioo lo hi, ∀ r ≤ 3, ∀ j,
    ContDiffOn ℝ 2 (fun ω => iteratedDeriv r (fun β'' => bβ β'' j ω) β') {ω | 1 < ‖ω‖}

/-- **Companion Theorem 5(b) with the paper's regularity**: `Thm5b` under the additional hypothesis `RegC2`
(the `ω`-regularity of Assumptions 2–4 that the bounds of `GridModelPaper` and `AssD` do not force). -/
def Thm5b' (D : GridDesign d J) (bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR lo hi : ℝ) : Prop :=
  RegC2 bβ eβ f lo hi → Thm5b D bβ eβ ℓ f μ β γ γR lo hi

/-- `Thm5b'` is implied by `Thm5b` (it only adds a hypothesis). -/
theorem thm5b'_of_thm5b {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (h : Thm5b D bβ eβ ℓ f μ β γ γR lo hi) : Thm5b' D bβ eβ ℓ f μ β γ γR lo hi := fun _ => h

end Microergodic.C5b
