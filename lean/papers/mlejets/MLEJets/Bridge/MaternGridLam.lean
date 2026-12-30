import MLEJets.Bridge.P3GridLam
import MLEJets.Bridge.MaternGridWitness

/-!
# The Matérn grid model: the local asymptotic minimax bound for every estimator (`thm:grid`, `cor:matern`)

`paper/sections/part1.tex`, `thm:grid` / `cor:matern`(a), known `ν`, `d ≤ 3`: "the bound … is attained", "no estimator
does better". `matern_grid_b` / `matern_onestep` give the attainment (MLE and one-step `⇒ N(0,1)` in the local scale
`Δₙ = (2h^d/|D̄|)^{1/2}` under every true range `α ∈ H`); this file gives the lower bound for **every** estimator.

* **`MaternParams.matern_grid_lam`**: for every true range `α ∈ H`, `LamMinimaxAt` at `α` for the Gaussian experiment
  of the grid data (`P3CovData.covData.toExper`, laws `N(0, Σ_h(ϑ₀+Δₙu, α))`), `Γₙ(α) → 1`, and along the whole
  sequence, for every a.e.-measurable estimator `Tₙ` of the local parameter `Δₙ⁻¹(ϑ̂-ϑ₀)` (a function of the grid
  data) and every bowl-shaped l.s.c. loss, `∫ℓ dN(0,1) ≤ sup_{I finite} liminf_n max_{h∈I} E_{ϑ₀+Δₙh,α} ℓ(Tₙ-h)`;
  in particular the worst-case local MSE is asymptotically at least `1`.
* **`matern_grid_lam_witness`**: all its hypotheses discharged on `gridParams d` (`[0,1]^d`, `h = 1/(n+1)`), at the
  true range `α₀ = 2` and at every `α ∈ H = [1,3]`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open GaussianLean.Skeleton.LK AsymptoticStats MaternGrid
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace MaternGrid.MaternParams

variable (P : MaternParams d)

/-- **`thm:grid` / `cor:matern`(a), lower bound, on the Matérn grid model (`1 ≤ d ≤ 3`, known `ν`)**: for every
range `α ∈ H`, the local asymptotic minimax bound for every estimator at `(ϑ₀, α)`, `Γₙ(α) → 1`, and the bound along
the whole sequence (every bowl-shaped l.s.c. loss; squared error of `Δₙ⁻¹(ϑ̂-ϑ₀)` at least `1`). -/
theorem matern_grid_lam (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) {α : P3Vec 1} (hα : α ∈ P.model.H) :
    let M' := P.model.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let X := M'.toFoldCov.toCovData.covData.toExper
    LamMinimaxAt X α ∧ Tendsto (fun n => X.Γ n α) atTop (𝓝 1) ∧
    ∀ (T : ∀ n, EuclideanSpace ℝ (Fin (M'.toFoldCov.toCovData.N n)) → Fin 1 → ℝ),
      (∀ n, AEMeasurable (T n) (X.P n 0 α)) →
      (∀ ℓ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(ProbabilityTheory.multivariateGaussian 0 1) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin 1)),
            liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (WithLp.toLp 2 (T n ω) - h) ∂(X.P n h.ofLp α)) atTop) ∧
      ENNReal.ofReal 1 ≤
        ⨆ I : Finset (EuclideanSpace ℝ (Fin 1)),
          liminf (fun n => I.sup fun h => ∫⁻ ω, ENNReal.ofReal ((T n ω 0 - h.ofLp 0) ^ 2) ∂(X.P n h.ofLp α))
            atTop := by
  intro M' X
  have hcD := cD_pos hDd0
  have h0 := P.mem0
  obtain ⟨hL, hΓ⟩ := P3FoldModelABH.grid_lamMinimax_nuis_H P.model one_pos hN (trivAtoms 1 1 P.N) P.assBC2H hd
    hDm hDd hDd0 hDf hgrid
    P.Aω_nonneg (fun η => P.hasFDeriv_ω _ (P.ne_H_mem h0) η) (fun η => P.norm_fω_le _ (P.abs_H_mem h0) η)
    (fun η => P.evenH _ h0 η) (fun a η => P.evenH _ h0 η)
    (g' := fun _ => P.fω (P.ϑ0, P.η0)) (fun a η _ => P.hasFDeriv_ω _ (P.ne_H_mem h0) η)
    (fun a η _ => by
      show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
      rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fω_le _ (P.abs_H_mem h0) η)
    hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl 0 (P.hC2 hcD) Matrix.PosDef.one (P.assHi hd3)
    (fH := fun e => P.fω (P.ϑ0, e))
    (fun e he ω => P.hasFDeriv_ω _ (P.ne_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω)
    (fun e he ω => P.norm_fω_le _ (P.abs_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω) hα
  have hP : ∀ n u, IsProbabilityMeasure (X.P n u α) := fun n u =>
    (CovData.isCovExper_toExper _).isProbabilityMeasure_all n u α
  refine ⟨hL, hΓ, fun T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hL.whole hP hΓ Matrix.PosDef.one T hT
  refine ⟨fun ℓ hℓ hlsc => by simpa only [inv_one] using h1 ℓ hℓ hlsc, ?_⟩
  have h := h2 (fun _ => 1)
  simpa [dotProduct] using h

end MaternGrid.MaternParams

/-- **The Matérn grid lower bound on the witness** (`gridParams d`, `D = [0,1]^d`, `h = 1/(n+1)`, `1 ≤ d ≤ 3`): every
hypothesis of `matern_grid_lam` holds, at every range `α ∈ H = [1,3]` (in particular at the true `α₀ = 2`). -/
theorem matern_grid_lam_witness (hd : 1 ≤ d) (hd3 : d ≤ 3) {α : P3Vec 1} (hα : α ∈ (gridParams d).model.H) :
    let P := gridParams d
    let M' := P.model.toAB.withJNorm ((volume (closure (cubeD d))).toReal / (2 * π) ^ d)
    let X := M'.toFoldCov.toCovData.covData.toExper
    LamMinimaxAt X α ∧ Tendsto (fun n => X.Γ n α) atTop (𝓝 1) ∧
    ∀ (T : ∀ n, EuclideanSpace ℝ (Fin (M'.toFoldCov.toCovData.N n)) → Fin 1 → ℝ),
      (∀ n, AEMeasurable (T n) (X.P n 0 α)) →
      (∀ ℓ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(ProbabilityTheory.multivariateGaussian 0 1) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin 1)),
            liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (WithLp.toLp 2 (T n ω) - h) ∂(X.P n h.ofLp α)) atTop) ∧
      ENNReal.ofReal 1 ≤
        ⨆ I : Finset (EuclideanSpace ℝ (Fin 1)),
          liminf (fun n => I.sup fun h => ∫⁻ ω, ENNReal.ofReal ((T n ω 0 - h.ofLp 0) ^ 2) ∂(X.P n h.ofLp α))
            atTop := by
  obtain ⟨hN, hDm, hDd, hDd0, hDf, hgrid, -, -, -, -, hh0, -⟩ := gridWitness_hyps (d := d)
  exact (gridParams d).matern_grid_lam hd hd3 hN hDm hDd hDd0 hDf hgrid hh0 hα

/-- The true range of the witness is in `H` (so `matern_grid_lam_witness` applies at the truth). -/
lemma gridParams_η0_mem : (gridParams d).model.η0 ∈ (gridParams d).model.H := (gridParams d).model.η0_mem

end MLEJets.Bridge
