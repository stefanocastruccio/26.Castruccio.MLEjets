import MLEJets.Bridge.P3MaternRangeSharp
import MLEJets.Bridge.P3MaternInfoSAll

/-!
# `cor:matern`(c), `d ≥ 5`, known smoothness: the Gram limit `Γ` and the one-step estimator

Paper: `paper/sections/part1.tex`, `cor:matern`(c): for `d ≥ 5` all parameters are jet terms and `Γ` is the
normalised Gram matrix of explicit functions on `[-π,π)^d`. For the range-as-jet model (`RangeParams`, coordinates
`(log(C_νφ), α²)`), the score symbols are `s_τ = 1` and `s_a` of `thm:gammaS` (`sym0_one_eq_sSymb`), so `J_h` is the
`(τ, a)` block of `Jh` and `Δ_hJ_hΔ_h` tends to the `(τ, a)` block of `gramLim d β` (`gammaS_b_d5_full`), which is
positive definite (a principal block of a positive definite matrix).

* `sym0_eq_sSymb`, `Jmat_eq_Jh`: `J_h` is the `(τ,a)` block of `Jh`;
* `Jmat_diag_pos`: `J_{h,aa} > 0` for every `h`;
* **`hC2_d5`**: `Δ_hJ_hΔ_h → Γ₂ = (gramLim d β)_{(τ,a)}`;
* **`range_onestep_d5`**: the one-step estimator is efficient, `⇒ N(0, Γ₂⁻¹)`.

All class 1.
-/

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats MLEJets.Partials19b

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

/-- The `(τ, a)` block of the Gram limit. -/
noncomputable def gram2 (d : ℕ) (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (gramLim d β).submatrix Fin.castSucc Fin.castSucc

lemma pw_gt : (d : ℝ) < 2 * P.pw := by unfold pw; have := P.ν_pos; linarith

lemma sym0_eq_sSymb (n : ℕ) (a : Fin 2) (ω : Fin d → ℝ) :
    P.model.sym0 n a ω = sSymb (P.ϑ0.ofLp 1) P.pw (P.h n) ω (Fin.castSucc a) := by
  fin_cases a
  · simp [P.sym0_zero, sSymb]
  · exact P.sym0_one_eq_sSymb n ω

lemma Jmat_eq_Jh {V : ℝ} (n : ℕ) (a b : Fin 2) :
    P.model.Jmat (V / (2 * π) ^ d) n a b = Jh d V (P.ϑ0.ofLp 1) P.pw (P.h n) (Fin.castSucc a) (Fin.castSucc b) := by
  simp only [P3FoldModelAB.Jmat, Jh, Matrix.of_apply]
  rw [show P.model.h n = P.h n from rfl, MaternInfoS.gridCube_zero_eq_cellH]
  simp_rw [P.sym0_eq_sSymb]
  ring

lemma Jmat_diag_pos {cD : ℝ} (hcD : 0 < cD) (n : ℕ) (a : Fin 2) : 0 < P.model.Jmat cD n a a := by
  fin_cases a
  · show 0 < P.model.Jmat cD n 0 0
    rw [P.Jmat00]; have := P.hh n; have := pi_pos; positivity
  · show 0 < cD / 2 * ∫ ω in gridCube (d := d) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω
    refine mul_pos (by positivity) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun ω => mul_self_nonneg _)
      (P.sym1_sq_integrableOn n)]
    have hs : gridCube (d := d) (P.h n) 0 ⊆
        Function.support (fun ω => P.model.sym0 n 1 ω * P.model.sym0 n 1 ω) ∩ gridCube (d := d) (P.h n) 0 :=
      fun ω hω => ⟨by
        rw [Function.mem_support, P.sym0_one_eq_sSymb]
        exact mul_self_ne_zero.2 (MaternInfoS.sSymb_one_ne P.t0_pos P.pw_gt (P.hh n) ω), hω⟩
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    have hp := pi_pos; have := P.hh n
    unfold gridCube
    rw [Real.volume_Icc_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
    have : 0 < (1 - 0) * π / P.h n := by positivity
    linarith

/-- **`hC2` in `d ≥ 5`**: `Δ_hJ_hΔ_h → gram2 d p`, the `(τ, a)` block of `gramLim d p`. -/
theorem hC2_d5 (hd5 : 5 ≤ d) {V : ℝ} (hV : 0 < V) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => P3norm ((P.model.withJNorm (V / (2 * π) ^ d)).Δ n) (P.model.Jmat (V / (2 * π) ^ d) n))
      atTop (𝓝 (gram2 d P.pw)) := by
  have hcD : 0 < V / (2 * π) ^ d := by have := pi_pos; positivity
  have hG := (gammaS_b_d5_full (τ₀ := 0) hd5 hV P.pw_gt P.t0_pos).2.2.2.2.2
  have hT : Tendsto P.h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall P.hh⟩
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  refine (hG.limit P.h P.hh hT (Fin.castSucc a) (Fin.castSucc b)).congr fun n => ?_
  rw [P3norm_apply]
  show _ = P.model.normD _ n a * _ * P.model.normD _ n b
  have ha := P.Jmat_diag_pos hcD n a
  have hb := P.Jmat_diag_pos hcD n b
  unfold P3FoldModelAB.normD
  rw [ite_eq_left ha, ite_eq_left hb, MaternInfoS.rpow_neg_half_eq ha.le, MaternInfoS.rpow_neg_half_eq hb.le,
    P.Jmat_eq_Jh, P.Jmat_eq_Jh, P.Jmat_eq_Jh]

lemma gram2_posDef (hd5 : 5 ≤ d) : (gram2 d P.pw).PosDef :=
  (gammaS_b_d5_full (Dv := 1) (τ₀ := 0) hd5 one_pos P.pw_gt P.t0_pos).2.2.2.2.2.posDef.submatrix
    (Fin.castSucc_injective 2)

/-- **`cor:matern`(c), `d ≥ 5`, known `ν`, one-step part**: on the Matérn grid model with `(log(C_νφ), α²)` as jet
coordinates, from a pilot `O_P(1)` (the spectral moment estimator, an input as in the paper), the one-step estimator
satisfies the efficient expansion and `⇒ N(0, Γ₂⁻¹)`, with `Γ₂` the `(τ, a)` block of the normalised Gram matrix
`gramLim d β` of explicit functions on `[-π,π]^d`. Every hypothesis on `f` (A–C) is derived. -/
theorem range_onestep_d5 (hd5 : 5 ≤ d) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    ∀ (ut : ℕ → Pm.Ω → P3Vec 2) (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      P3OP (Pm.QM Pm.η0) ut →
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (gram2 d P.pw)⁻¹)) := by
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  exact P3FoldModelAB.P3_thm_onestep_noNuis_paper P.model (by norm_num) hN A P.assBC2 (by omega)
    hDm hDd hDd0 hDf hgrid P.Aω_nonneg P.hfω P.hfω' P.hfe P.hde P.hgω P.hgω' hh0 (P.hγd (by omega)) (P.hC1 hcD)
    rfl nobs P.Θ'_convex (P.hC2_d5 hd5 hDd0 hh0) (P.gram2_posDef hd5)

end RangeParams

end MLEJets.Bridge.MaternRange
