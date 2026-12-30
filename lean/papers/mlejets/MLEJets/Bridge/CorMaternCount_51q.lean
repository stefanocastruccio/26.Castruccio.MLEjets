import MLEJets.Bridge.P3MaternGrid

/-!
# `cor:matern`(a): `n h^d → |D̄|` on the grid, hence the bound `2/n`

Paper: `sections/part1.tex` l.72 ("With `ν` known, the bound for `log φ` is `2/n`"); l.40 (`n ≍ h^{-d}`).
The Lean bound is `J_h⁻¹ = 2h^d/|D̄|` (`Jmat_eq_paper`, `matern_grid_lam`). Here the identification with `2/n`:

* **`P3FoldModelAB.Γn_tau_eq`** (general): if the jet coordinate `0` is a log-scale (`∂_0 f = f` at `(ϑ₀,η₀)`), the
  normalised Fisher information of the grid model at the truth is `Γₙ,₀₀ = Δₙ,₀²·Nₙ/2` exactly (`I_ττ = n/2`).
* **`MaternParams.grid_count_tendsto`**: on the Matérn grid model, `Nₙ h_n^d/|D̄| → 1` (from `Γₙ → 1` and
  `Δₙ² = 2h^d/|D̄|`): the number of grid points satisfies `n h^d → |D̄|`.
* **`MaternParams.bound_two_div_n`**: `J_h⁻¹ · n/2 → 1`, i.e. the bound `2h^d/|D̄|` of `matern_grid_lam` is `2/n`
  to first order.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

theorem P3FoldModelAB.Γn_tau_eq (M : P3FoldModelAB q r d) (hq : 0 < q)
    (htau : M.dθ (M.ϑ0, M.η0) ⟨0, hq⟩ = M.fθ (M.ϑ0, M.η0)) (A : P3Atoms q r M.toFoldCov.toCovData.N) (n : ℕ) :
    (M.toFoldCov.toCovData.toModel A).Γn n M.η0 ⟨0, hq⟩ ⟨0, hq⟩ = M.Δ n ⟨0, hq⟩ ^ 2 * M.N n / 2 := by
  set a : Fin q := ⟨0, hq⟩
  have hS : M.toFoldCov.toCovData.dSig n M.η0 a = M.toFoldCov.toCovData.Sig n 0 M.η0 := by
    show M.toFoldCov.dSig n M.η0 a = M.toFoldCov.Sig n 0 M.η0
    unfold P3FoldCov.dSig P3FoldCov.Sig
    congr 2
    show M.dF n M.η0 a = M.F n 0 M.η0
    unfold P3FoldModelAB.dF P3FoldModelAB.F
    rw [M.ptS_zero_eta0]
    have hηs : M.ηs M.η0 = M.η0 := by unfold P3FoldModelAB.ηs; rw [ite_eq_left M.mem0]
    rw [hηs, htau]
  rw [P3CovData.Γn_toModel M.toFoldCov.toCovData A n M.η0]
  simp only [Matrix.of_apply]
  rw [hS]
  have hpd := M.toFoldCov.toCovData.Sig_pd n 0 M.η0
  have hu : IsUnit (M.toFoldCov.toCovData.Sig n 0 M.η0).det := hpd.isUnit.map Matrix.detMonoidHom
  have hinv : (M.toFoldCov.toCovData.Sig n 0 M.η0)⁻¹ * M.toFoldCov.toCovData.Sig n 0 M.η0 = 1 := Matrix.nonsing_inv_mul _ hu
  have e : (M.toFoldCov.toCovData.Sig n 0 M.η0)⁻¹ * (M.toFoldCov.toCovData.Δ n a • M.toFoldCov.toCovData.Sig n 0 M.η0) * (M.toFoldCov.toCovData.Sig n 0 M.η0)⁻¹ * (M.toFoldCov.toCovData.Δ n a • M.toFoldCov.toCovData.Sig n 0 M.η0) =
      (M.toFoldCov.toCovData.Δ n a ^ 2) • (1 : Matrix (Fin (M.toFoldCov.toCovData.N n)) (Fin (M.toFoldCov.toCovData.N n)) ℝ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hinv, Matrix.one_mul, hinv, pow_two]
  rw [e, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rfl

end MLEJets.Bridge

namespace MLEJets.Bridge.MaternGrid.MaternParams

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ} (P : MaternParams d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
/-- **`n h^d → |D̄|` on the Matérn grid** (`1 ≤ d ≤ 3`; the statement is about the grid `D ∩ hℤ^d` only, obtained
from `Γₙ → 1` for the log-scale coordinate, whose normalised information is exactly `Δₙ²Nₙ/2`). -/
theorem grid_count_tendsto (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    Tendsto (fun n => (P.N n : ℝ) * P.h n ^ d / (volume (closure Dd)).toReal) atTop (𝓝 1) := by
  have hcD := cD_pos hDd0
  have h0 := P.mem0
  have h := P3FoldModelABH.onestep_ingredients_nuis_H P.model one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf hgrid
    P.Aω_nonneg (fun η => P.hasFDeriv_ω _ (P.ne_H_mem h0) η) (fun η => P.norm_fω_le _ (P.abs_H_mem h0) η)
    (fun η => P.evenH _ h0 η) (fun a η => P.evenH _ h0 η)
    (g' := fun _ => P.fω (P.ϑ0, P.η0)) (fun a η _ => P.hasFDeriv_ω _ (P.ne_H_mem h0) η)
    (fun a η _ => by
      show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
      rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fω_le _ (P.abs_H_mem h0) η)
    hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs (P.hC2 hcD) Matrix.PosDef.one (P.assHi hd3)
    (fH := fun e => P.fω (P.ϑ0, e))
    (fun e he ω => P.hasFDeriv_ω _ (P.ne_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω)
    (fun e he ω => P.norm_fω_le _ (P.abs_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω) P.model.η0_mem
  obtain ⟨-, -, -, hΓ, -⟩ := h
  have hent := ((continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).tendsto _).comp hΓ
  simp only [Function.comp_def, id, Matrix.one_apply_eq] at hent
  refine hent.congr fun n => ?_
  set M' := P.model.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
  have e1 := P3FoldModelAB.Γn_tau_eq M' one_pos rfl
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) n
  refine e1.trans ?_
  have hJ := P.Jmat_pos hcD n 0 0
  have hΔ : M'.Δ n ⟨0, one_pos⟩ = (P.model.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n 0 0) ^
      (-(1 : ℝ) / 2) := by
    show P.model.toAB.normD _ n 0 = _
    unfold P3FoldModelAB.normD; rw [ite_eq_left hJ]
  rw [hΔ, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le, P.Jmat_eq_paper]
  have hhn := P.hh n
  have hV : 0 < (volume (closure Dd)).toReal / (2 * P.h n ^ d) := by positivity
  rw [show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  show ((volume (closure Dd)).toReal / (2 * P.h n ^ d))⁻¹ * (P.N n : ℝ) / 2 = _
  field_simp

/-- **The bound is `2/n` to first order**: `J_h⁻¹ / (2/n) = n h^d/|D̄| → 1` (`J_h = |D̄|/(2h^d)`,
`Jmat_eq_paper`). -/
theorem bound_two_div_n (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    Tendsto (fun n => (P.model.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n 0 0)⁻¹ /
      (2 / (P.N n : ℝ))) atTop (𝓝 1) := by
  refine (P.grid_count_tendsto hd hd3 hN A hDm hDd hDd0 hDf hgrid hh0 nobs).congr fun n => ?_
  rw [P.Jmat_eq_paper]
  have := P.hh n
  have := hN n
  field_simp

end MLEJets.Bridge.MaternGrid.MaternParams
