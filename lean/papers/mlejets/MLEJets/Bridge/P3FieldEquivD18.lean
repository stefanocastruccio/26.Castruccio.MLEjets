import MLEJets.Bridge.P3JointMleFieldE
import GaussianLean.KarhunenLoeve.SpectralEquiv

/-!
# Input D18 of `thm:jointmle`: equivalence of the laws of the field on `D`

(paper: `supp/part3.tex`, proof of `thm:indep` l.627-629 and proof of `thm:jointmle`; `supp/tool_lik.tex`
`thm:lk-field`, l.430-432: spectral Feldman–Hájek theorem, Skorokhod–Yadrenko 1973 Thm 4.)

For the folded model under Assumption (H) (`P3AssNJH`) with `H` convex and `D` bounded, for every `η ∈ H` the laws
of the field on `D` at `(ϑ₀,η)` and `(ϑ₀,η₀)` are equivalent (`fieldEquiv_of_NJH`). Route (as in the paper):
integrating `|∂_η f| ≤ C_N w_{γ'} f` along the segment `[η₀, η] ⊆ H` and using the two-sided power-law bounds of
Assumption A at `(ϑ₀,e)`, `e ∈ H`, gives `|f_η/f_{η₀} - 1| ≤ C w_{γ'}`, square integrable since `2γ' > d`; then
`GaussianLean.fieldLaw_trim_equiv_of_powerLaw`.

`P3_thm_jointmle_field_ED`: `thm:jointmle` (a), (b) on the field realization with D18 discharged; the remaining
named input is B7 (`P3FieldVersion`, `FieldRegular`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open ProbabilityTheory

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d} {U : Set (P3Vec q)} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

lemma fieldDens_of_mem {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') (ω : E) :
    M.fieldDens η ω = M.fθ (M.ϑ0, η) (WithLp.ofLp ω) := by
  unfold fieldDens ηs; rw [ite_eq_left hη]

lemma fieldDens_lo {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') (ω : E) :
    M.c * (1 + ‖ω‖) ^ (-M.s) ≤ M.fieldDens η ω := by
  rw [fieldDens_of_mem hη]; simpa using M.hAB.lo _ hη (WithLp.ofLp ω)

lemma fieldDens_hi {η : P3Vec r} (hη : (M.ϑ0, η) ∈ M.Θ') (ω : E) :
    M.fieldDens η ω ≤ M.C * (1 + ‖ω‖) ^ (-M.s) := by
  rw [fieldDens_of_mem hη]; simpa using M.hAB.hi _ hη (WithLp.ofLp ω)

/-- **The relative difference of the spectral densities**: for `η ∈ H` (convex),
`|f_{ϑ₀,η}/f_{ϑ₀,η₀} - 1| ≤ (C_N C/c)‖η - η₀‖ (1+|ω|)^{-γ'}` (mean value inequality on `[η₀,η] ⊆ H`). -/
lemma abs_fieldDens_div_sub_one_le (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ H) {η : P3Vec r}
    (hη : η ∈ H) (ω : E) :
    |M.fieldDens η ω / M.fieldDens M.η0 ω - 1| ≤
      CN * M.C / M.c * ‖η - M.η0‖ * (1 + ‖ω‖) ^ (-γ') := by
  have hmem : ∀ e ∈ H, (M.ϑ0, e) ∈ M.Θ' := fun e he => hJ.AB _ hJ.ϑ0_mem e he
  have hp : 0 < (1 + ‖ω‖) ^ (-M.s) := Real.rpow_pos_of_pos (by positivity) _
  have hw : 0 ≤ (1 + ‖ω‖) ^ (-γ') := (Real.rpow_pos_of_pos (by positivity) _).le
  have hc := M.hAB.c_pos
  have h0pos : 0 < M.fieldDens M.η0 ω :=
    lt_of_lt_of_le (mul_pos hc hp) (fieldDens_lo (hmem _ hJ.η0_memH) ω)
  set F : P3Vec r → ℝ := fun e => M.fθ (M.ϑ0, e) (WithLp.ofLp ω)
  have hderiv : ∀ e ∈ H, HasFDerivWithinAt F (dηfJ (M.ϑ0, e) (WithLp.ofLp ω)) H e := fun e he =>
    (hJ.hasDeriv_fJ _ hJ.ϑ0_mem e (hJ.H_sub he) (WithLp.ofLp ω)).hasFDerivWithinAt
  have hbd : ∀ e ∈ H, ‖dηfJ (M.ϑ0, e) (WithLp.ofLp ω)‖ ≤ CN * (1 + ‖ω‖) ^ (-γ') * (M.C * (1 + ‖ω‖) ^ (-M.s)) :=
    fun e he => by
      have h1 := hJ.bd_fJ _ hJ.ϑ0_mem e (hJ.H_sub he) (WithLp.ofLp ω)
      simp only [WithLp.toLp_ofLp] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hJ.CN_nonneg hw))
      rw [← fieldDens_of_mem (hmem e he)]; exact fieldDens_hi (hmem e he) ω
  have hmv := hHv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hJ.η0_memH hη
  rw [Real.norm_eq_abs] at hmv
  have hF : ∀ e ∈ H, F e = M.fieldDens e ω := fun e he => (fieldDens_of_mem (hmem e he) ω).symm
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
theorem fieldEquiv_of_NJH (hJ : P3AssNJH M U H H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ H) {Dd : Set E}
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
    have h1 := abs_fieldDens_div_sub_one_le hJ hHv hη ω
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

/-- **`thm:jointmle` (known smoothness, `L²` route) on the field realization, with E20 and D18 discharged.**
Hypotheses of `P3_thm_jointmle_field_E`; the equivalence of the field laws on `D` for `η ∈ H` (D18) is now derived
(`fieldEquiv_of_NJH`: Assumption (H), `H` convex, `D` bounded). The remaining named input is B7 (`Lc`, a version of
the field log-likelihood with continuous paths on `H`: `P3FieldVersion`, `FieldRegular`). -/
theorem P3_thm_jointmle_field_ED (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) (hHi : (interior H).Nonempty) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (Lc : P3Vec r → PF.Ω → ℝ), P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc →
    FieldRegular Lc H →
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
      TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  intro M' PF Lc hver hreg uh eh hmax
  have hJ' : P3AssNJH M' M'.Uθ H H' γ' CN dηfJ dηdJ := { hJ with }
  exact P3_thm_jointmle_field_E hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD hJ hHv hH1 hH1c hH1n hDint hHi Lc hver hreg (fieldEquiv_of_NJH hJ' hHv hDd) uh eh hmax

end P3FoldModelAB

end MLEJets.Bridge
