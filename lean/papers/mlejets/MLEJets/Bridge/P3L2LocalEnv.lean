import MLEJets.Bridge.P3L2LocalPaper
import MLEJets.Bridge.ComposePart3Env
import MLEJets.Bridge.ConcreteP3Atoms
import MLEJets.Bridge.P3InfoABClosed
/-!
# Part 3: the envelope system `GridEnvSys` of the folded model from the paper's assumptions

For `M : P3FoldModelAB` (Assumptions A–B), with the score symbols at the truth
`s_a = (∂_af_{θ₀})_h / f_{θ₀,h}` (`P3FoldModelAB.sym0`), the Whittle diagonal `J_{h,aa} = (c_D/2)∫_{C_h}s_a²`
(`P3FoldModelAB.Jmat`) and the paper's norming `Δ_h = diag(J_h)^{-1/2}`:

* `P3FoldModelAB.gridEnvSys_paper`: (e1)–(e4) for `(m_{γ_a}, Δ_{h,aa})` with growth exponent `∑_b γ_b`, from
  `d ≥ 1`, `hₙ → 0`, `γ_a ≤ d/2` (Assumption B) and the first part of Assumption C (`∫_{C_h}m_{γ_a}² ≤ CJ_{h,aa}`)
  (`pc_env`, `tendsto_integral_mEnv_sq`; the source of `lem:pc-env`);
* `P3FoldModelAB.pcLocal_paper_C1`, `hypPcLocal_paper_C1`: `pcLocal_paper`, `hypPcLocal_paper` with `GridEnvSys`
  replaced by these paper assumptions.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

variable {M}

/-- The first part of Assumption C forces `J_{h,aa} > 0` (for `c_D > 0`). -/
lemma Jmat_pos_of_C1 {cD : ℝ} (hcD : 0 < cD)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.Jmat cD n a a)
    (n : ℕ) (a : Fin q) : 0 < M.Jmat cD n a a := by
  obtain ⟨C, hC⟩ := hC1
  have hI : 0 < ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (integrableOn_gridCube ((continuous_mEnv _ _).pow 2) _ _)]
    have hsupp : Function.support (fun ω => mEnv (d := d) (M.h n) (M.γ a) ω ^ 2) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (pow_pos (mEnv_pos _ _ ω) 2).ne'
    rw [hsupp, Set.univ_inter, pos_iff_ne_zero]
    intro h0
    have hr : (0 : ℝ) ≤ (1 - 0) * π / M.h n := div_nonneg (by simp [pi_pos.le]) (M.hh n).le
    have hv := volume_gridCube (d := d) hr
    rw [h0, ENNReal.toReal_zero] at hv
    have : 0 < (2 * ((1 - 0) * π / M.h n)) ^ d :=
      pow_pos (mul_pos two_pos (div_pos (by simp [pi_pos]) (M.hh n))) _
    linarith
  have hJ0 : 0 ≤ M.Jmat cD n a a := by
    show 0 ≤ cD / 2 * _
    exact mul_nonneg (by positivity) (setIntegral_nonneg (gridCube_measurable _ _)
      fun ω _ => mul_self_nonneg _)
  rcases hJ0.lt_or_eq with h | h
  · exact h
  · have := hC n a; rw [← h, mul_zero] at this; linarith

/-- **`lem:pc-env` for the folded model**: with the paper's norming `Δ_h = diag(J_h)^{-1/2}`, Assumption B's
`γ_a ≤ d/2`, the grid regime `hₙ → 0` and the first part of Assumption C, `(m_{γ_a}, Δ_{h,aa})` is an envelope
system (growth exponent `∑_b γ_b`). -/
theorem gridEnvSys_paper (hd : 1 ≤ d) (h0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d) {cD : ℝ}
    (hΔ : ∀ n a, M.Δ n a = (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2))
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.Jmat cD n a a) :
    ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a)
      (∑ b, M.γ b) := by
  intro a
  obtain ⟨C, hC⟩ := hC1
  refine pc_env hd (M.hAB.γ_nonneg a)
    (Finset.single_le_sum (fun b _ => M.hAB.γ_nonneg b) (Finset.mem_univ a)) M.hh M.hh1
    (fun n => M.Δ_pos n a) (C := C) (fun n => ?_)
    (tendsto_integral_mEnv_sq hd (M.hAB.γ_nonneg a) (hγd a) M.hh M.hh1 h0)
  have hJ : 0 < M.Jmat cD n a a := P3CovData.rpow_neg_half_pos (by rw [← hΔ]; exact M.Δ_pos n a)
  rw [hΔ]
  have : ((M.Jmat cD n a a) ^ (-(1:ℝ)/2)) ^ 2 = (M.Jmat cD n a a)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hJ.le]; norm_num; exact rpow_neg_one _
  rw [this, inv_mul_le_iff₀ hJ, mul_comm]
  exact hC n a

/-- **`lem:pc-local` (known smoothness), `L²` route, paper assumptions**: `pcLocal_paper` with the envelope
system derived (`gridEnvSys_paper`) from `d ≥ 1`, `hₙ → 0`, `γ_a ≤ d/2`, the norming `Δ_h = diag(J_h)^{-1/2}` and
the first part of Assumption C. -/
theorem pcLocal_paper_C1 (A : P3Atoms q r M.toFoldCov.toCovData.N) (hB : M.AssBC2) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hd : 1 ≤ d) (h0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d) {cD : ℝ}
    (hΔ : ∀ n a, M.Δ n a = (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2))
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.Jmat cD n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hΓn : Tendsto (fun n => (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).Γn n M.η0) atTop (𝓝 Γ)) :
    (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).Local nobs ∧
    (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).HypF5 ∧
    (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)).baseB M.η0 :=
  pcLocal_paper A hB hDd hDd0 hgrid hAω hfω hfω' (gridEnvSys_paper hd h0 hγd hΔ hC1) hnoise nobs hΓ hΓn

/-- **`HypPcLocal`** on the concrete model, for every grid structure, from the paper's assumptions only. -/
theorem hypPcLocal_paper_C1 (A : P3Atoms q r M.toFoldCov.toCovData.N) (hB : M.AssBC2) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hd : 1 ≤ d) (h0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d) {cD : ℝ}
    (hΔ : ∀ n a, M.Δ n a = (M.Jmat cD n a a) ^ (-(1 : ℝ) / 2))
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.Jmat cD n a a)
    (hnoise : M.noise = none)
    (G : P3Grid (M.toFoldCov.toCovData.toModel
      (A.withL2Local (M.l2RepN (max M.CbAB 1)) d M.toFoldCov.toCovData.SigU)))
    (nobs : ℕ → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) : G.HypPcLocal nobs Γ :=
  hypPcLocal_paper A hB hDd hDd0 hgrid hAω hfω hfω' (gridEnvSys_paper hd h0 hγd hΔ hC1) hnoise G nobs Γ

/-- With the model's norming replaced by the paper's `Δ_h = diag(J_h)^{-1/2}` (`withJNorm`, `c_D > 0`), the
first part of Assumption C gives the norming identity used by `gridEnvSys_paper`. -/
lemma withJNorm_Δ {cD : ℝ} (hcD : 0 < cD)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤ C * M.Jmat cD n a a)
    (n : ℕ) (a : Fin q) : (M.withJNorm cD).Δ n a = ((M.withJNorm cD).Jmat cD n a a) ^ (-(1 : ℝ) / 2) := by
  show M.normD cD n a = _
  unfold normD; rw [ite_eq_left (Jmat_pos_of_C1 hcD hC1 n a)]; rfl

/-- **`lem:pc-local` (known smoothness), `L²` route, from the paper's assumptions only**: for the folded model with
the paper's norming `Δ_h = diag(J_h)^{-1/2}` (`M' = M.withJNorm c_D`, `c_D = |D|/(2π)^d`), Assumptions A–B
(`M`, `AssBC2`, (B2) at `θ₀`), `γ_a ≤ d/2`, `hₙ → 0`, the design (`hgrid`), the first part of Assumption C, no noise
coordinate, and the lemma's proviso `Γₙ → Γ ≻ 0` give `Local ∧ (F5) ∧ (B) at η₀` with atoms on `M'.l2RepN`. -/
theorem pcLocal_paper_J (A : P3Atoms q r M.N) (hB : M.AssBC2) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hd : 1 ≤ d) (h0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    Tendsto (fun n => (M'.toFoldCov.toCovData.toModel
      (A.withL2Local (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)).Γn n M'.η0) atTop (𝓝 Γ) →
    (M'.toFoldCov.toCovData.toModel
      (A.withL2Local (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)).Local nobs ∧
    (M'.toFoldCov.toCovData.toModel
      (A.withL2Local (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)).HypF5 ∧
    (M'.toFoldCov.toCovData.toModel
      (A.withL2Local (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)).baseB M'.η0 := by
  intro M' hΓn
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  exact pcLocal_paper_C1 (M := M') A hB hDd hDd0 hgrid hAω hfω hfω' hd h0 hγd (withJNorm_Δ hcD hC1) hC1
    hnoise nobs hΓ hΓn

end P3FoldModelAB

end MLEJets.Bridge
