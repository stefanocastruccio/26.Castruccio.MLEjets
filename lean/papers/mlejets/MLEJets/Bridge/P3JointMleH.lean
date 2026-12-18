import MLEJets.Bridge.P3RegL2NJHg
import MLEJets.Bridge.P3JointMlePaper

/-!
# `thm:jointmle` with Assumptions A–B only on `U × H` (the model of `P3AssNJHg`)

The chain `P3JointMleL2` → `P3JointMleFieldE` → `P3FieldEquivD18` → `P3JointMleFieldB7` → `P3JointMlePaper`, restated
with `P3AssNJHg` (Assumption (H)(i) for a density `g` on `U × H'` that agrees with the model on `U × H`) in place of
`P3AssNJH`, and the nuisance region `NRegionH U H` (atoms `l2AtomsH U H`). The steps that differentiate in `η`
use `g` (`P3AssNJHg`, `P3RegL2NJHg`); everything else reads the model on `U × H` only. Proofs as in those files,
with the `_G`/`_HG`/`_JHg` leaf results; `int H ≠ ∅` is now also used for the measurability of the `η`-derivative
fields (`P3RegL2NJHg`).

* `mem_Θc_of_calUΘ_G`, `hypE_l2AtomsH_HG`, `hypF2_l2AtomsH_HG`, `contig_l2AtomsH_HG`, `l2RepN_etaC1_JHg_full`;
* `abs_fieldDens_div_sub_one_le_G`, `fieldEquiv_of_NJHg` (D18 by the mean value inequality on `[η₀,η] ⊆ H` for `g`);
* `p3_fieldModel_asymEquicont_G`, `P3_thm_jointmle_field_equicont_sup_G`, **`P3_thm_jointmle_paper_G`**.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLogLik fieldLogLik field_lk_i_sub field_lk_ii_mixing quadScore quadScoreCov)
open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Skeleton.LK
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator ENNReal InnerProductSpace
open ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- A point of `𝒰ₙ` (at `η₀`) and `η ∈ H` give a point of `Θ'` in the centred coordinates (Assumption (H)(ii)). -/
lemma mem_Θc_of_calUΘ_G (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) {n : ℕ} {u : P3Vec q} (hu : u ∈ M.calUΘ n)
    {η : P3Vec r} (hη : η ∈ H) : (p3Loc M.θc (M.Δ n) u.ofLp, η) ∈ M.Θc := by
  have h0 : WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u.ofLp) ∈ M.Uθ := by
    show (WithLp.toLp 2 (p3Loc M.θc (M.Δ n) u.ofLp), M.η0) ∈ M.Θ'
    rw [← M.pt_toLp, WithLp.toLp_ofLp]; exact hu
  exact hJ.AB _ h0 η hη

/-- **(E) on `𝒰ₙ × H`** for the model with atoms `l2AtomsH`. -/
theorem hypE_l2AtomsH_HG (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (A : P3Atoms q r M.N) :
    (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H Cs A)).HypE M.calUΘ H :=
  Eventually.of_forall fun _ _ hu η hη =>
    l2RepN_ept (M := M) hB hCs (hJ.AB _ hJ.ϑ0_mem η hη) (mem_Θc_of_calUΘ_G hJ hu hη)

/-- **(F2) on `H`** for the model with atoms `l2AtomsH`: `|∂_{u_a}r_{u,η}| ≤ C_sΔ_{aa}m_{γ_a} ≤ C_sΔ_{aa}` by (E)
at `(u,η)`, and `Δₙ → 0`. -/
theorem hypF2_l2AtomsH_HG (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (A : P3Atoms q r M.N)
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ M.calUΘ n)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) :
    (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H Cs A)).HypF2 H := by
  intro T a ε hε
  have hC1 : 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos hC1
  filter_upwards [hball T, hΔ a (ε / Cs) (div_pos hε hCs0)] with n hb hn u hu η hη
  have hu' : u ∈ M.calUΘ n := hb (by simpa using hu)
  have hE := l2RepN_ept (M := M) hB hCs (hJ.AB _ hJ.ϑ0_mem η hη) (mem_Θc_of_calUΘ_G hJ hu' hη)
  show ‖l2Mat ((M.l2RepN Cs).ν n) ((M.l2RepN Cs).φ n) ((M.l2RepN Cs).dr n a u.ofLp η)‖ ≤ ε
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 := (WithLp.measurable_ofLp _ _).comp measurable_fst
  have hdm : AEStronglyMeasurable ((M.l2RepN Cs).dr n a u.ofLp η) ((M.l2RepN Cs).ν n) := by
    have e : (M.l2RepN Cs).dr n a u.ofLp η = fun x : E × Fin 2 => M.Δ n a * foldSum (M.h n)
        (M.dθ (M.ptS n (WithLp.toLp 2 u.ofLp) η) a) (WithLp.ofLp x.1) / M.Zc n (WithLp.ofLp x.1) := by
      funext x; exact DrC_single n u.ofLp η x a
    rw [e]
    exact (((measurable_foldSum (M.dθ_meas _ (M.ptS_mem n _ _) a) _).comp hof).const_mul _ |>.div
      ((measurable_foldSum (M.fθ_meas _ M.mem0) _).comp hof)).aestronglyMeasurable
  refine norm_l2Mat_le ((M.l2RepN Cs).ortho n) ⟨hdm, ae_of_all _ fun x => ?_⟩ hε.le
  have h1 := (hE x).2.2.1 a
  have hM : (M.l2RepN Cs).M n a x = Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) := rfl
  have hm1 := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg a) (WithLp.ofLp x.1)
  have hm0 := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp x.1)
  have hΔ0 := (M.Δ_pos n a).le
  calc |(M.l2RepN Cs).dr n a u.ofLp η x| ≤ (M.l2RepN Cs).M n a x := h1
    _ = Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) := hM
    _ ≤ Cs * (ε / Cs) := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hΔ0 hm1).trans hn) hCs0.le
    _ = ε := by field_simp

/-- **Contiguity of the laws of the data at `(ϑ₀,η)` and `(ϑ₀,η₀)`, `η ∈ H`** (`thm:lk-main`(c3) in the form used by
`P3_expand_of_cov_HS`): whitened by `Σₙ(0,η₀) = WWᵀ`, `Σₙ(0,η) = W(1 + E_{0,η})Wᵀ` with the spectrum of
`1 + E_{0,η}` in `[c,C]` ((F1), Assumption A) and `‖E_{0,η}‖²_HS ≤ C'` (Step 2 of `thm:lk-main`(d): (F5), (N) on
`𝒰ₙ × H`, `H` convex bounded); then `mutContig_multivariateGaussian_one_add_of_eigen` and the linear image. -/
theorem contig_l2AtomsH_HG (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hH : Convex ℝ H) (Cs : ℝ)
    (A : P3Atoms q r M.N)
    (h5 : (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H Cs A)).HypF5)
    (hN : (M.toFoldCov.toCovData.toModel (M.l2AtomsH M.Uθ H Cs A)).HypN M.calUΘ H)
    {η : P3Vec r} (hη : η ∈ H) :
    P3Contig (fun n => (multivariateGaussian 0 (M.toFoldCov.toCovData.toCovData.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (M.toFoldCov.toCovData.toCovData.Sig n 0
        M.toFoldCov.toCovData.toCovData.η₀)).map WithLp.ofLp) := by
  let R := M.l2RepN Cs
  obtain ⟨w, C₀, d', h5R, hw, hreg, hb, hN1⟩ :=
    l2RepN_nuis_JHg hJ Cs (A.withL2Spec R) M.toFoldCov.toCovData.SigU M.calUΘ H h5 hN
  obtain ⟨D, hD⟩ := (hJ.H_compact.isBounded.sub (Bornology.isBounded_singleton (x := M.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - R.η₀‖ ≤ D := fun e he => by
    have := hD (Set.sub_mem_sub he (Set.mem_singleton M.η0))
    show ‖e - M.η0‖ ≤ D
    simpa using this
  obtain ⟨Cd, hCd⟩ := R.trace_sq_sub_le hH hJ.η0_memH hDη h5R hw hreg hb hN1
  have h0mem : ∀ n, (0 : Fin q → ℝ) ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M.calUΘ n} := fun n => by
    show M.pt n (WithLp.toLp 2 0) M.η0 ∈ M.Θ'
    have : (WithLp.toLp 2 (0 : Fin q → ℝ) : P3Vec q) = 0 := rfl
    rw [this, M.pt_zero]; exact M.mem0
  have htr : ∀ᶠ n in atTop, (R.Eη n 0 η * R.Eη n 0 η).trace ≤ Cd := hCd.mono fun n hn => by
    have := hn 0 (h0mem n) η hη
    have e0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    rwa [e0, sub_zero] at this
  obtain ⟨c, C, hc, hcC, hr⟩ := M.l2RepN_range_all (q := q) (r := r) Cs
  obtain ⟨hspec, -⟩ := R.specOn_of_range (𝒰 := fun _ => Set.univ) (H := {η}) hcC
    (fun n u e => M.l2RepN_r_meas Cs n u e) (Eventually.of_forall fun n u _ e _ => hr n u e)
  have heig : ∀ᶠ n in atTop, ∀ i,
      c ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i ∧
        1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i ≤ C :=
    hspec.mono fun n hn => hn 0 trivial η rfl
  have hmc := AsymptoticStats.mutContig_multivariateGaussian_one_add_of_eigen (fun n => R.Eη n 0 η)
    (fun n => l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)) hc heig htr
  have hW := l2RepN_whitens (M := M) Cs
  let Sg : ∀ n, P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ := fun n e => M.toFoldCov.toCovData.SigU n 0 e
  have hinv : ∀ n, M.sqrtW n * (M.sqrtW n)⁻¹ = 1 := fun n => Matrix.mul_nonsing_inv _ (hW n).1
  have hinvT : ∀ n, ((M.sqrtW n)⁻¹)ᵀ * (M.sqrtW n)ᵀ = 1 := fun n => by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  have hSη : ∀ n, M.sqrtW n * (1 + R.Eη n 0 η) * (M.sqrtW n)ᵀ = Sg n η := fun n => by
    rw [← (hW n).2.2 0 η]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ _ (M.sqrtW n)ᵀ, hinvT, Matrix.mul_one]
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (hW n).1
  have hS0 : ∀ n, M.sqrtW n * 1 * (M.sqrtW n)ᵀ = Sg n M.η0 := fun n => by
    rw [Matrix.mul_one]; exact (hW n).2.1
  have hpsd : ∀ n, (1 + R.Eη n 0 η).PosSemidef := fun n => by
    rw [← (hW n).2.2 0 η]
    have h0 : (Sg n η).PosSemidef := (M.toFoldCov.toCovData.Sig_pd n _ η).posSemidef
    have := h0.mul_mul_conjTranspose_same (M.sqrtW n)⁻¹
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  set g : ∀ n, EuclideanSpace ℝ (Fin (M.N n)) → (Fin (M.N n) → ℝ) :=
    fun n => WithLp.ofLp ∘ (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.sqrtW n)) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (PiLp.continuous_ofLp 2 _).measurable.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.sqrtW n)).continuous.measurable
  have emap : ∀ n (S : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ), S.PosSemidef →
      (multivariateGaussian 0 S).map (g n) = (multivariateGaussian 0 (M.sqrtW n * S * (M.sqrtW n)ᵀ)).map WithLp.ofLp :=
    fun n S hS => by
      rw [hg, ← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (M.sqrtW n)).continuous.measurable, map_multivariateGaussian S (M.sqrtW n) hS]
  have h1 := p3Contig_map hmc.2 hgm
  have e1 : (fun n => (multivariateGaussian 0 (1 + R.Eη n 0 η)).map (g n)) =
      fun n => (multivariateGaussian 0 (Sg n η)).map WithLp.ofLp :=
    funext fun n => by rw [emap n _ (hpsd n), hSη]
  have e0 : (fun n => (multivariateGaussian 0 (1 : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)).map (g n)) =
      fun n => (multivariateGaussian 0 (Sg n M.η0)).map WithLp.ofLp :=
    funext fun n => by rw [emap n _ Matrix.PosSemidef.one, hS0]
  rw [e1, e0] at h1
  exact h1

/-- **`P3EtaC1` for the folded model with the `L²(C_h)` representation** (as `l2RepN_lk_d_JH_full`, from
`P3AssNJH`: first `η`-derivatives only). -/
theorem l2RepN_etaC1_JHg_full (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ)
    (hHv : Convex ℝ H) (hHi : (interior H).Nonempty) (hB : M.AssBC2) {Cs : ℝ}
    (hCs : max M.CbAB 1 ≤ Cs) (hCsN : M.KN CN ≤ Cs) (hL : (M.l2RepN Cs).LocalM) (A : P3Atoms q r M.N)
    (nobs : ℕ → ℝ) :
    P3EtaC1 (M.toFoldCov.toCovData.toModel (M.l2AtomsH U H Cs A)) nobs M.toFoldCov.toCovData.toCovData :=
  p3EtaC1_of_l2 (l2RepN_repMatchesL2H hL (A.withL2Spec (M.l2RepN Cs)) U H nobs)
    (l2RepN_allMatchesL2Hg hJ hHv hHi Cs A) (l2RepN_regMatchesL2Hg hJ hHv hHi hB hCs hCsN (A.withL2Spec (M.l2RepN Cs)))

/-- **The relative difference of the spectral densities**: for `η ∈ H` (convex),
`|f_{ϑ₀,η}/f_{ϑ₀,η₀} - 1| ≤ (C_N C/c)‖η - η₀‖ (1+|ω|)^{-γ'}` (mean value inequality on `[η₀,η] ⊆ H`). -/
lemma abs_fieldDens_div_sub_one_le_G (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) {η : P3Vec r}
    (hη : η ∈ H) (ω : E) :
    |M.fieldDens η ω / M.fieldDens M.η0 ω - 1| ≤
      CN * M.C / M.c * ‖η - M.η0‖ * (1 + ‖ω‖) ^ (-γ') := by
  have hmem : ∀ e ∈ H, (M.ϑ0, e) ∈ M.Θ' := fun e he => hJ.AB _ hJ.ϑ0_mem e he
  have hp : 0 < (1 + ‖ω‖) ^ (-M.s) := Real.rpow_pos_of_pos (by positivity) _
  have hw : 0 ≤ (1 + ‖ω‖) ^ (-γ') := (Real.rpow_pos_of_pos (by positivity) _).le
  have hc := M.hAB.c_pos
  have h0pos : 0 < M.fieldDens M.η0 ω :=
    lt_of_lt_of_le (mul_pos hc hp) (fieldDens_lo (hmem _ hJ.η0_memH) ω)
  set F : P3Vec r → ℝ := fun e => g (M.ϑ0, e) (WithLp.ofLp ω)
  have hderiv : ∀ e ∈ H, HasFDerivWithinAt F (dηfJ (M.ϑ0, e) (WithLp.ofLp ω)) H e := fun e he =>
    (hJ.hasDeriv_fJ _ hJ.ϑ0_mem e (hJ.H_sub he) (WithLp.ofLp ω)).hasFDerivWithinAt
  have hbd : ∀ e ∈ H, ‖dηfJ (M.ϑ0, e) (WithLp.ofLp ω)‖ ≤ CN * (1 + ‖ω‖) ^ (-γ') * (M.C * (1 + ‖ω‖) ^ (-M.s)) :=
    fun e he => by
      have h1 := hJ.bd_fJ _ hJ.ϑ0_mem e (hJ.H_sub he) (WithLp.ofLp ω)
      simp only [WithLp.toLp_ofLp] at h1
      rw [hJ.agree_f _ hJ.ϑ0_mem e he] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hJ.CN_nonneg hw))
      rw [← fieldDens_of_mem (hmem e he)]; exact fieldDens_hi (hmem e he) ω
  have hmv := hHv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hJ.η0_memH hη
  rw [Real.norm_eq_abs] at hmv
  have hF : ∀ e ∈ H, F e = M.fieldDens e ω := fun e he => by
    show g (M.ϑ0, e) _ = _
    rw [hJ.agree_f _ hJ.ϑ0_mem e he]; exact (fieldDens_of_mem (hmem e he) ω).symm
  rw [hF η hη, hF _ hJ.η0_memH] at hmv
  rw [div_sub_one h0pos.ne', abs_div, abs_of_pos h0pos, div_le_iff₀ h0pos]
  refine hmv.trans ?_
  have hlo := fieldDens_lo (hmem _ hJ.η0_memH) ω
  have hK : 0 ≤ CN * M.C / M.c * ‖η - M.η0‖ * (1 + ‖ω‖) ^ (-γ') := by
    have hC : 0 ≤ M.C := by
      have := (fieldDens_hi (hmem _ hJ.η0_memH) ω)
      exact nonneg_of_mul_nonneg_left (h0pos.le.trans this) hp
    have := hJ.CN_nonneg
    positivity
  calc CN * (1 + ‖ω‖) ^ (-γ') * (M.C * (1 + ‖ω‖) ^ (-M.s)) * ‖η - M.η0‖
      = CN * M.C / M.c * ‖η - M.η0‖ * (1 + ‖ω‖) ^ (-γ') * (M.c * (1 + ‖ω‖) ^ (-M.s)) := by
        field_simp
    _ ≤ CN * M.C / M.c * ‖η - M.η0‖ * (1 + ‖ω‖) ^ (-γ') * M.fieldDens M.η0 ω :=
        mul_le_mul_of_nonneg_left hlo hK

/-- **D18 (`FieldEquiv`) for the folded model**: under Assumption (H) with `H` convex and `D` bounded, the laws of
the field on `D` at `(ϑ₀,η)` and `(ϑ₀,η₀)` are equivalent for every `η ∈ H`. -/
theorem fieldEquiv_of_NJHg (hJ : P3AssNJHg M U H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) :
    ∀ η ∈ H, AsymptoticStats.FieldEquiv (M.fieldMeas M.η0) Dd (gaussianField (M.fieldMeas η)) := by
  intro η hη
  have hmem : ∀ e ∈ H, (M.ϑ0, e) ∈ M.Θ' := fun e he => hJ.AB _ hJ.ϑ0_mem e he
  have hs : 0 ≤ M.s := (Nat.cast_nonneg d).trans M.hAB.s_gt.le
  set K := CN * M.C / M.c * ‖η - M.η0‖
  have hint : Integrable (fun ω : E => K ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) := by
    refine (integrable_one_add_norm ?_).const_mul _
    rw [finrank_euclideanSpace_fin]; exact hJ.γ'_gt
  have hL2 : ∫⁻ ω, ENNReal.ofReal ((M.fieldDens η ω / M.fieldDens M.η0 ω - 1) ^ 2) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) hint.lintegral_lt_top
    have h1 := abs_fieldDens_div_sub_one_le_G hJ hHv hη ω
    have hw : ((1 + ‖ω‖) ^ (-γ')) ^ 2 = (1 + ‖ω‖) ^ (-(2 * γ')) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    calc (M.fieldDens η ω / M.fieldDens M.η0 ω - 1) ^ 2
        = |M.fieldDens η ω / M.fieldDens M.η0 ω - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (K * (1 + ‖ω‖) ^ (-γ')) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = K ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := by rw [mul_pow, hw]
  haveI := isFiniteMeasure_spectralMeasure volume (M.integrable_fieldDens M.η0)
  haveI := isFiniteMeasure_spectralMeasure volume (M.integrable_fieldDens η)
  obtain ⟨h1, h2⟩ := fieldLaw_trim_equiv_of_powerLaw (V := E) (M.measurable_fieldDens M.η0)
    (M.integrable_fieldDens M.η0) (M.measurable_fieldDens η) (M.integrable_fieldDens η) M.hAB.c_pos M.hAB.c_pos hs
    (fieldDens_lo (hmem _ hJ.η0_memH)) (fieldDens_hi (hmem _ hJ.η0_memH)) (fieldDens_lo (hmem _ hη))
    (fieldDens_hi (hmem _ hη)) hL2 hDd (U := Dd)
  exact ⟨trim_ac_congr (sigmaU_eq_fieldSigma Dd) _ _ h1, trim_ac_congr (sigmaU_eq_fieldSigma Dd) _ _ h2⟩

/-- **Asymptotic equicontinuity of `η ↦ Lₙ(0,η)` on `H` for the field realization** (E20, as derived inside
`P3_thm_jointmle_field_E`). -/
theorem p3_fieldModel_asymEquicont_G (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) (hHi : (interior H).Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
    AsymptoticStats.AsymEquicontInProb (Ω := fun _ => PF.Ω) (fun _ => PF.QM PF.η0) (fun n η ω => PF.L n 0 η ω) H := by
  intro M' PF
  set P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H A) hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJHg M' M'.Uθ H H' γ' CN g gd dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H A).withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  -- (F1) on `𝒰ₙ × H`
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H A) _ d _ _ H
  -- (F2) on `H`
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_HG (M := M') hJ' hB hCs A hP.calU_ball hΔs
  -- (E) on `𝒰ₙ × H`
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_HG (M := M') hJ' hB hCs A
  -- (N) on `𝒰ₙ × H`
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem_G hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  -- (B) at every `η ∈ H`
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H A).withL2Spec (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))))
      (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  -- (d) on the `L²` route
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JHg_full (M := M') hJ' hHv hHi hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  -- transfer to the field realization
  have hcF := P3CovData.isCovModel_toModelOn M'.fieldRealization (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hAllF : PF.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).2 hAll
  have tr : ∀ {calU U : ℕ → Set (P3Vec q)} {H₀ H₁ : Set (P3Vec r)}, PF.AllHyp nobs calU U H₀ H₁ →
      P.AllHyp nobs calU U H₀ H₁ := fun h => (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).1 h
  -- E20: asymptotic equicontinuity of `η ↦ Lₙ(0,η)` on `H` (first `η`-derivatives, Morrey)
  have hetaF : P3EtaC1 PF nobs hcF.cov := fun _ _ _ _ h hi =>
    l2RepN_etaC1_JHg_full hJ' hHv hHi hB hCs hCsN hLM A nobs _ _ _ _ (tr h) hi
  have hEq := p3_asymEquicont_L_of_etaC1 hcF.covLik hcF.likPath hetaF hAllF hHi
  exact hEq

/-- `P3_thm_jointmle_field_equicont` with the near-maximality of `Lc` at `η̂` added to (b) (same proof, through
`p3LkField_iv_of_inputs_equicont_sup`). -/
theorem P3_thm_jointmle_field_equicont_sup_G (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) (hHi : (interior H).Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (Lc : P3Vec r → PF.Ω → ℝ), P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc →
    FieldRegular Lc H →
    AsymptoticStats.AsymEquicontInProb (Ω := fun _ => PF.Ω) (fun _ => PF.QM PF.η0) (fun n η ω => PF.L n 0 η ω) H →
    (∀ η ∈ H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (gaussianField (M'.fieldMeas η))) →
    ∀ (uh : ℕ → PF.Ω → P3Vec q) (eh : ℕ → PF.Ω → P3Vec r), PF.IsMax PF.L (M'.boxU lo hi) H1 uh eh →
      -- (a): expansion and asymptotic normality
      PF.Expand uh PF.η0 ∧ ((∀ n, AEMeasurable (uh n) (PF.QM PF.η0)) →
        TendstoInDistribution uh atTop id (fun _ => PF.QM PF.η0) (multivariateGaussian 0 Γ⁻¹)) ∧
      -- (a): independence from the field on `D`, in the sense of `thm:lk-field`(ii)
      (∀ (u : ℕ → P3Vec q), (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : PF.Ω → ℝ),
        p3FieldMeas PF (fun ω => ω) Dd V → (∃ B, ∀ ω, |V ω| ≤ B) →
        Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (PF.Z n PF.η0 ω)) * V ω ∂(PF.QM PF.η0)) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (PF.Γn n PF.η0) (u n))) * ∫ ω, (V ω : ℂ) ∂(PF.QM PF.η0)) atTop (𝓝 0)) ∧
      -- (b)
      (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      (∀ δ > 0, Tendsto (fun n => PF.QM PF.η0 {ω | eh n ω ∉ H1 ∨ ∃ η ∈ H1, Lc (eh n ω) ω + δ ≤ Lc η ω})
        atTop (𝓝 0)) ∧
      TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  intro M' PF Lc hver hreg hEq hequiv uh eh hmax
  set P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H A) hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJHg M' M'.Uθ H H' γ' CN g gd dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H A).withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  -- (F1) on `𝒰ₙ × H`
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H A) _ d _ _ H
  -- (F2) on `H`
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_HG (M := M') hJ' hB hCs A hP.calU_ball hΔs
  -- (E) on `𝒰ₙ × H`
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_HG (M := M') hJ' hB hCs A
  -- (N) on `𝒰ₙ × H`
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem_G hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  -- (B) at every `η ∈ H`
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H A).withL2Spec (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))))
      (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  -- (d) on the `L²` route
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JHg_full (M := M') hJ' hHv hHi hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  -- transfer to the field realization
  have hcF := P3CovData.isCovModel_toModelOn M'.fieldRealization (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hAllF : PF.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).2 hAll
  have tr : ∀ {calU U : ℕ → Set (P3Vec q)} {H₀ H₁ : Set (P3Vec r)}, PF.AllHyp nobs calU U H₀ H₁ →
      P.AllHyp nobs calU U H₀ H₁ := fun h => (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).1 h
  have hsupF : P3LkSupMatWithin PF nobs hcF.cov := fun _ _ _ _ h => hsup _ _ _ _ (tr h)
  have hklF : P3LkKLMat PF nobs hcF.cov := fun _ _ _ _ h => hkl _ _ _ _ (tr h)
  have htailF : P3LkTailHS PF nobs hcF.cov := fun _ _ _ _ h => htail _ _ _ _ (tr h)
  have hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 hcF.cov.η₀)).map WithLp.ofLp) := fun η hη =>
    contig_l2AtomsH_HG (M := M') hJ' hHv _ A h5 hNh (hH1 hη)
  have hmaxF := PF.isAsMax_of_max hmax
  have hexp := P3_expand_of_cov_HS nobs hcF.covLik hcF.likPath hAllF hcontig hsupF hklF htailF uh eh hmaxF
  -- the matrix conditions and the CLT on the field realization
  have h0 := p3PaperHyp0L2_paper (M := M') (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A) hB hDd hDd0
    hgrid' hB2.Aω_nonneg hfω hfω' hES
  have h0F := P3CovData.paperHyp0L2_toModelOn M'.fieldRealization _ h0
  have hg := p3GaussCond0_of_repMat hcF.toP3IsCovAt h0F
  have hΓnF : Tendsto (fun n => PF.Γn n PF.η0) atTop (𝓝 Γ) := hΓn
  have hcltF := PF.clt_of_LAN (hcF.toP3IsCovAt.lan hg) hΓnF
  -- the field
  have hF := M'.isFieldModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hD : FieldDesignDense Dd (fun n => M'.toFoldCov.x n) := fieldDesignDense_grid (M := M') hN hDint hh0 hgrid
  have hequiv' : ∀ η ∈ H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (p3FieldLaw PF (fun ω => ω) η) :=
    fun η hη => by rw [p3FieldLaw_fieldModel]; exact hequiv η hη
  refine ⟨hexp, fun hm => PF.asN_of_expand hexp hcltF hΓnF hΓ hm, ?_, ?_⟩
  · exact p3LkField_ii_seq_of_gc hF hcF.toP3IsCovAt hg (fun n => hD.subset n)
  · exact p3LkField_iv_of_inputs_equicont_sup hcF.covLik hcF.likPath hAllF hcontig hsupF hklF htailF hF hD hver hEq hreg
      hequiv' hmaxF

/-- **`thm:jointmle` (paper statement)**. Under the hypotheses of `P3_thm_jointmle_field_full` (Assumption (J) via
`P3AssNJH` with Assumptions A–D, `H₁ ⊆ H` closed nonempty, `D` bounded with `D ⊆ closure(int D)`, `int H ≠ ∅`), there
is a version `L` of the field log-likelihood on `D` with measurable marginals and continuous paths on `H`, its argmax
set `M` on `H₁` is nonempty and compact, and every maximiser `(uh, eh)` over `Uₙ × H₁` satisfies (a) and (b). -/
theorem P3_thm_jointmle_paper_G (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) (hHi : (interior H).Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∃ Lc : P3Vec r → PF.Ω → ℝ, P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc ∧ FieldRegular Lc H ∧
    -- `M = {η ∈ H₁ : L(η) = sup_{H₁} L}` is nonempty and compact for every realization
    (∀ ω, {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}.Nonempty ∧
      IsCompact {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) ∧
    ∀ (uh : ℕ → PF.Ω → P3Vec q) (eh : ℕ → PF.Ω → P3Vec r), PF.IsMax PF.L (M'.boxU lo hi) H1 uh eh →
      -- (a): expansion and asymptotic normality
      PF.Expand uh PF.η0 ∧ ((∀ n, AEMeasurable (uh n) (PF.QM PF.η0)) →
        TendstoInDistribution uh atTop id (fun _ => PF.QM PF.η0) (multivariateGaussian 0 Γ⁻¹)) ∧
      -- (a): independence from the field on `D`, in the sense of `thm:lk-field`(ii)
      (∀ (u : ℕ → P3Vec q), (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : PF.Ω → ℝ),
        p3FieldMeas PF (fun ω => ω) Dd V → (∃ B, ∀ ω, |V ω| ≤ B) →
        Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (PF.Z n PF.η0 ω)) * V ω ∂(PF.QM PF.η0)) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (PF.Γn n PF.η0) (u n))) * ∫ ω, (V ω : ℂ) ∂(PF.QM PF.η0)) atTop (𝓝 0)) ∧
      -- (b): `sup_H |Lₙ - L| → 0` in probability
      (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      -- (b): `L(η̂) ≥ sup_{H₁} L - o_P(1)`
      (∀ δ > 0, Tendsto (fun n => PF.QM PF.η0
        {ω | Lc (eh n ω) ω + δ ≤ sSup ((fun η => Lc η ω) '' H1)}) atTop (𝓝 0)) ∧
      -- (b): `dist(η̂, M) → 0` in probability
      TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 ∧
      -- (b): an almost surely unique maximiser `η̂_∞` gives `η̂ → η̂_∞` in probability
      (∀ einf : PF.Ω → P3Vec r, (∀ᵐ ω ∂(PF.QM PF.η0), {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω} = {einf ω}) →
        TendstoInMeasure (PF.QM PF.η0) eh atTop einf) := by
  intro M' PF
  have hEq := p3_fieldModel_asymEquicont_G hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv hH1 hH1c hH1n hDint hHi
  have hJ' : P3AssNJHg M' M'.Uθ H H' γ' CN g gd dηfJ dηdJ := { hJ with }
  have hequiv := fieldEquiv_of_NJHg hJ' hHv hDd
  have hF := M'.isFieldModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hD : FieldDesignDense Dd (fun n => M'.toFoldCov.x n) := fieldDesignDense_grid (M := M') hN hDint hh0 hgrid
  set Lraw : P3Vec r → PF.Ω → ℝ := fun η ω =>
    AsymptoticStats.fieldLogLik (M'.fieldMeas M'.η0) Dd (p3FieldLaw PF (fun ω => ω) η) ω with hLraw
  have hverRaw : P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lraw := fun η => EventuallyEq.rfl
  have hpt : ∀ η ∈ H, TendstoInMeasure (PF.QM PF.η0) (fun n => PF.L n 0 η) atTop (Lraw η) := fun η hη => by
    have h := p3LkField_i_of_field hF hD hverRaw η (by rw [p3FieldLaw_fieldModel]; exact hequiv η hη)
    rw [tendstoInMeasure_iff_dist] at h ⊢
    intro ε hε
    refine (h ε hε).congr fun n => ?_
    congr 1; ext ω; simp [Real.dist_eq]; exact Iff.rfl
  have hmeas : ∀ η ∈ H, Measurable (Lraw η) := fun η _ => AsymptoticStats.measurable_fieldLogLik _ _ _
  obtain ⟨Lc, hae, hm, hc⟩ := hEq.exists_continuous_version hpt hmeas
  have hver : P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc := fun η => (hae η).trans (hverRaw η)
  have hK1 : IsCompact H1 := hJ.H_compact.of_isClosed_subset hH1c hH1
  have hc1 : ∀ ω, ContinuousOn (fun η => Lc η ω) H1 := fun ω => (hc ω).mono hH1
  refine ⟨Lc, hver, ⟨hm, hc⟩, fun ω => ⟨AsymptoticStats.argmaxSet_nonempty hK1 hH1n (hc1 ω),
    AsymptoticStats.isCompact_argmaxSet hK1 hH1c (hc1 ω)⟩, fun uh eh hmax => ?_⟩
  obtain ⟨ha1, ha2, ha3, hb1, hb2, hb3⟩ := P3_thm_jointmle_field_equicont_sup_G hq hN A hB hd hconv hDm hDd hDd0 hDf
    hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv hH1 hH1c hH1n hDint hHi Lc hver ⟨hm, hc⟩ hEq
    hequiv uh eh hmax
  refine ⟨ha1, ha2, ha3, hb1, AsymptoticStats.nearMaxSup_of_nearMax hK1 hc1 hb2, hb3, fun einf huniq => ?_⟩
  refine AsymptoticStats.tendstoInMeasure_of_argmaxSet_eq_singleton (L := Lc) (H₁ := H1) huniq fun ε hε => ?_
  rw [tendstoInMeasure_iff_norm] at hb3
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg,
    AsymptoticStats.argmaxSet] using hb3 ε hε

end P3FoldModelAB

end MLEJets.Bridge
