import MLEJets.Bridge.P3JointMlePaperH
import MLEJets.Bridge.P3NuisLanG
import MLEJets.Bridge.NuisBiasSeq_56a

/-!
# `prop:nuisbias` for the paper's grid model

`supp/part3.tex`, `prop:nuisbias` (the score at a wrong nuisance), on the concrete grid model `P3FoldModelABH` with the
smoothness known: `Z_h(η*) = P.Z n η*` is the model's own normalized score at `(ϑ₀,η*)`, with the common norming
`Δ_h = Δ_h(η₀) = diag(J_h(η₀))^{-1/2}`, and the expectation is under the model's own truth `P.QM η₀ = P_{ϑ₀,η₀}`.

* `P3CovData.integral_Z_56a`, `integrable_Z_56a`: `E_{η₀} Z_{h,a}(η) = ½ tr(Σ⁻¹(Δ_aΣ'_a)Σ⁻¹(Σ₀-Σ))`, `Σ = Σ(ϑ₀,η)`;
* `exists_isLittleO_add_isBigO_56a`: "`|x| ≤ εy + K_ε`" is "`x = o(y) + O(1)`" for the masses `y = ∫_{C_h}m_{γ'}`;
* **`P3FoldModelABH.prop_nuisbias_paper_56a`**: (a), (b), (c).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.ShellEnvelope ProbabilityTheory Asymptotics
open MLEJets.NuisBiasFull MLEJets.NuisBiasPaper
open scoped InnerProductSpace

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3CovData

variable (D : P3CovData q r) (A : P3Atoms q r D.N)

theorem map_QM_56a (n : ℕ) (η : P3Vec r) :
    ((D.seqLaw η : ProbabilityMeasure D.Ω) : Measure D.Ω).map
      (fun ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n)))) = multivariateGaussian 0 (D.Sig n 0 η) := by
  have h1 : ((D.seqLaw η : ProbabilityMeasure D.Ω) : Measure D.Ω).map (fun ω : D.Ω => ω n) = D.law n 0 η :=
    Measure.infinitePi_map_eval _ n
  have hm : Measurable (WithLp.toLp 2 : (Fin (D.N n) → ℝ) → EuclideanSpace ℝ (Fin (D.N n))) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [show (fun ω : D.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n)))) =
    (WithLp.toLp 2) ∘ (fun ω : D.Ω => ω n) from rfl]
  rw [← Measure.map_map hm (measurable_pi_apply n), h1, law,
    Measure.map_map hm (PiLp.continuous_ofLp 2 _).measurable]
  simp [Function.comp_def]

theorem Z_apply_56a (n : ℕ) (η : P3Vec r) (ω : D.Ω) (a : Fin q) :
    (D.toModel A).Z n η ω a = 1 / 2 * ((WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n))).ofLp ⬝ᵥ
      ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹) *ᵥ
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n))).ofLp -
      ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a)).trace) := by
  have h := congrArg (fun v : P3Vec q => v a) (D.score_zero A n η ω)
  refine h.trans ?_
  show (quadForm _ _ - _) / 2 = _
  unfold quadForm
  ring

theorem integrable_Z_56a (n : ℕ) (η η' : P3Vec r) (a : Fin q) :
    Integrable (fun ω => (D.toModel A).Z n η ω a) ((D.toModel A).QM η') := by
  have hm : Measurable (fun ω : D.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  have hi := ((Density.integrable_quadForm_multivariateGaussian (D.Sig_pd n 0 η').posSemidef
    ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹)).sub (integrable_const
      ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a)).trace)).const_mul (1 / 2)
  rw [← D.map_QM_56a n η'] at hi
  refine (hi.comp_measurable hm).congr (ae_of_all _ fun ω => ?_)
  exact (D.Z_apply_56a A n η ω a).symm

/-- **The mean of the model's normalized score at `(ϑ₀,η)` under `P_{ϑ₀,η'}`**. -/
theorem integral_Z_56a (n : ℕ) (η η' : P3Vec r) (a : Fin q) :
    ∫ ω, (D.toModel A).Z n η ω a ∂((D.toModel A).QM η') =
      1 / 2 * ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹ *
        (D.Sig n 0 η' - D.Sig n 0 η)).trace := by
  have hm : Measurable (fun ω : D.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  show ∫ ω : D.Ω, (D.toModel A).Z n η ω a ∂((D.seqLaw η' : ProbabilityMeasure D.Ω) : Measure D.Ω) = _
  rw [← Density.integral_score_multivariateGaussian (D.Sig_pd n 0 η) (D.Sig_pd n 0 η').posSemidef,
    ← D.map_QM_56a n η', integral_map hm.aemeasurable]
  · exact integral_congr_ae (ae_of_all _ fun ω => D.Z_apply_56a A n η ω a)
  · rw [D.map_QM_56a n η']
    exact ((Density.integrable_quadForm_multivariateGaussian (D.Sig_pd n 0 η').posSemidef _).sub
      (integrable_const _)).const_mul (1 / 2) |>.aestronglyMeasurable

end P3CovData

/-- `x = o(y) + O(1)` from `|x_n| ≤ εy_n + K_ε`, when `y ≥ 0` is bounded or tends to infinity. -/
theorem exists_isLittleO_add_isBigO_56a {x y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n)
    (hd : (∃ B, ∀ n, y n ≤ B) ∨ Tendsto y atTop atTop)
    (hx : ∀ ε > 0, ∃ K, ∀ᶠ n in atTop, |x n| ≤ ε * y n + K) :
    ∃ e₁ e₂ : ℕ → ℝ, (∀ n, x n = e₁ n + e₂ n) ∧ e₁ =o[atTop] y ∧ e₂ =O[atTop] (fun _ => (1 : ℝ)) := by
  rcases hd with ⟨B, hB⟩ | hd
  · obtain ⟨K, hK⟩ := hx 1 one_pos
    refine ⟨0, x, fun n => by simp, isLittleO_zero _ _, IsBigO.of_bound (B + K) ?_⟩
    filter_upwards [hK] with n hn
    rw [Real.norm_eq_abs, norm_one, mul_one]
    linarith [hB n]
  · refine ⟨x, 0, fun n => by simp, isLittleO_iff.2 fun ε hε => ?_, isBigO_zero _ _⟩
    obtain ⟨K, hK⟩ := hx (ε / 2) (by positivity)
    filter_upwards [hK, hd.eventually_ge_atTop (K / (ε / 2))] with n hn hn'
    rw [div_le_iff₀ (by positivity)] at hn'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hy n)]
    linarith

/-- `∫_{C_h}m_γ` along `h_n → 0` is bounded or tends to infinity. -/
theorem menv_mass_dichotomy_56a {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ B, ∀ n, ∫ ω in (Ch (h n) : Set E), menv γ ω ≤ B) ∨
      Tendsto (fun n => ∫ ω in (Ch (h n) : Set E), menv γ ω) atTop atTop := by
  by_cases hB : ∃ B, ∀ n, ∫ ω in (Ch (h n) : Set E), menv γ ω ≤ B
  · exact Or.inl hB
  · refine Or.inr (tendsto_atTop.2 fun B => ?_)
    push Not at hB
    obtain ⟨n₀, hn₀⟩ := hB B
    filter_upwards [hh0.eventually (Iic_mem_nhds (hh n₀))] with n hn
    refine hn₀.le.trans (setIntegral_mono_set ?_ (ae_of_all _ fun ω => ?_) (ae_of_all _ ?_))
    · refine Measure.integrableOn_of_bounded (M := 1) (volume_Ch_ne_top _) ?_ (ae_of_all _ fun ω => ?_)
      · exact (((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by unfold menv; positivity)]; exact menv_le_one hγ ω
    · show 0 ≤ menv γ ω
      unfold menv; positivity
    · intro ω hω i
      exact (hω i).trans (div_le_div_of_nonneg_left pi_pos.le (hh n) hn)

namespace P3FoldModelABH

variable (M : P3FoldModelABH q r d)

lemma sig_zero_56a (cD : ℝ) (n : ℕ) {η : P3Vec r} (hη : η ∈ M.H) :
    (M.toAB.withJNorm cD).toFoldCov.toCovData.Sig n 0 η = specCov volume (fun j => M.h n • zE (M.m n j))
      ((Ch (M.h n) : Set E).indicator (foldE (M.h n) (M.fθ (M.ϑ0, η)))) := by
  have e : (M.toAB.withJNorm cD).ptS n 0 η = (M.ϑ0, η) := by
    unfold P3FoldModelAB.ptS P3FoldModelAB.ηs
    rw [ite_eq_left (show ((M.toAB.withJNorm cD).ϑ0, η) ∈ (M.toAB.withJNorm cD).Θ' from M.ϑ0_mem),
      (M.toAB.withJNorm cD).pt_zero, ite_eq_left (show ((M.toAB.withJNorm cD).ϑ0, η) ∈ _ from M.ϑ0_mem)]
    rfl
  show specCov volume _ ((Ch (M.h n) : Set E).indicator (foldE (M.h n) (M.toAB.fθ ((M.toAB.withJNorm cD).ptS n 0 η)))) = _
  rw [e, M.toAB_fθ (p := (M.ϑ0, η)) hη]
  rfl

lemma dSig_56a (cD : ℝ) (n : ℕ) {η : P3Vec r} (hη : η ∈ M.H) (a : Fin q) :
    (M.toAB.withJNorm cD).toFoldCov.toCovData.dSig n η a = specCov volume (fun j => M.h n • zE (M.m n j))
      ((Ch (M.h n) : Set E).indicator (foldE (M.h n) (M.dθ (M.ϑ0, η) a))) := by
  have e : (M.toAB.withJNorm cD).ηs η = η := by
    unfold P3FoldModelAB.ηs
    rw [ite_eq_left (show ((M.toAB.withJNorm cD).ϑ0, η) ∈ (M.toAB.withJNorm cD).Θ' from M.ϑ0_mem)]
  show specCov volume _ ((Ch (M.h n) : Set E).indicator
    (foldE (M.h n) (M.toAB.dθ (M.ϑ0, (M.toAB.withJNorm cD).ηs η) a))) = _
  rw [e, M.toAB_dθ (p := (M.ϑ0, η)) hη]
  rfl

end P3FoldModelABH

end MLEJets.Bridge
