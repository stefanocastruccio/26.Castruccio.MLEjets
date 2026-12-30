import MLEJets.Bridge.NuisModel_56b
import MLEJets.Bridge.ConvSubseq_56n
import MLEJets.Bridge.ConcreteMean

/-!
# The full convolution theorem on an experiment

`LocalMinimaxConv` (hence `LamAt`, `Adapt_56b`) states the convolution theorem only for regular estimators `Tₙ` for which
`(Tₙ, Zₙ)` converges jointly. With Prokhorov (`conv_of_subseq`) this restriction goes:
**every regular estimator with limit law `L` has `L = N(0,Γ⁻¹) ∗ M`**, `M` a probability measure.

* `conv_core_56b`: one general theorem on local experiments (`Q ≪ P`, LAN, `Z ⇒ N(0,Γ)`);
* `score_clt_sub_56b`: the CLT for the score at `(ϑ₀,η)` along a subsequence on which `Γₙ → Γ`;
* **`exper_conv_56b`**: on an `Exper`: from LAN and attainment at `(ϑ₀,η)`, along every subsequence with `Γₙ → Γ ≻ 0`,
  in any norming `ρₙΔₙ`, `ρₙ → 1`;
* `ConvSub_56b` (along every subsequence, model norming; `thm:lk-main`(a)), `ConvFull_56b` (norming `ρₙΔₙ`, limit `Γ`,
  every `η ∈ H`; `cor:adaptive`(a));
* **`lk_main_conv_56b`**: `thm:lk-main`(a), and (c4) "(a) holds at `(ϑ₀,η)`", every `η ∈ H`;
* **`P1ScoreFamily.model_conv_56b`, `model_convFull_56b`**: the Part 1 model (`thm:genlan`, `thm:main1`, `thm:gdlan`,
  `thm:gdperiodic`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Shared56b

open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge GaussianLean
open GaussianLean.Skeleton.LK MLEJets.GdperR53y
open AsymptoticStats (IsRegularEst)
open scoped ENNReal InnerProductSpace

/-- `ConvP` passes to subsequences. -/
theorem convP_sub_56b {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (h : AsymptoticStats.ConvP P X) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    AsymptoticStats.ConvP (Ω := fun k => Ω (φ k)) (fun k => P (φ k)) (fun k => X (φ k)) := fun ε hε =>
  (h ε hε).comp hφ.tendsto_atTop

/-- **The convolution theorem for every regular estimator** (Hájek), no joint convergence assumed: local experiments
`Qₙʰ ≪ Pₙ` with log-likelihood ratios `Λₙʰ = ⟨h,Zₙ⟩ - ½hᵀΓh + o_P(1)` and `Zₙ ⇒ N(0,Γ)`. -/
theorem conv_core_56b {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)}
    [∀ h n, IsProbabilityMeasure (Q h n)] (hQ0 : ∀ n, Q 0 n = P n) {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)}
    {Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hQP : ∀ h n, Q h n ≪ P n) (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, AsymptoticStats.ConvP P (fun n ω => Λ h n ω - (⟪h, Z n ω⟫_ℝ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hZ : TendstoInDistribution Z atTop id P (multivariateGaussian 0 Γ))
    (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (L : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure L]
    (hreg : IsRegularEst Q T L) :
    ∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧ L = multivariateGaussian 0 Γ⁻¹ ∗ M :=
  conv_of_subseq hQ0 hZ.forall_aemeasurable (AsymptoticStats.bddP_norm_of_tendstoInDistribution hZ)
    (fun φ hφ => AsymptoticStats.localMinimaxConv hΓ (fun h k => hQP h (φ k)) (fun h k => hΛ h (φ k))
      (fun h => convP_sub_56b (hLAN h) hφ)
      ⟨fun k => hZ.forall_aemeasurable (φ k), hZ.aemeasurable_limit, hZ.tendsto.comp hφ.tendsto_atTop⟩) T L hreg

section Seq

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}

/-- **`ρₙ ⊙ Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}` along a subsequence `φ` on which `Γₙ → Γ`.** -/
theorem score_clt_sub_56b (E : Exper Ω q N) (η : N) (hP : ∀ n v, IsProbabilityMeasure (E.P n v η))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) {ρ : ℕ → Fin q → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hρ : ∀ a, Tendsto (fun n => ρ (φ n) a) atTop (𝓝 1))
    (hΓn : Tendsto (fun n => E.Γ (φ n) E.η₀) atTop (𝓝 Γ)) (hΓη : Tendsto (fun n => E.Γ (φ n) η) atTop (𝓝 Γ))
    (hZm : ∀ n, Measurable (E.Z n η)) (hatt : ∀ T : ∀ n, Ω n → Fin q → ℝ, ExpandsUnder E T η η → AttainsAt E T η) :
    letI : ∀ n, IsProbabilityMeasure (E.P (φ n) 0 η) := fun n => hP (φ n) 0
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ (φ n) a * E.Z (φ n) η ω a)) atTop id
      (fun n => E.P (φ n) 0 η) (multivariateGaussian 0 Γ) := by
  have : ∀ n, IsProbabilityMeasure (E.P (φ n) 0 η) := fun n => hP (φ n) 0
  set T₀ : ∀ n, Ω n → Fin q → ℝ := fun n ω => (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n η ω
  have hT₀m : ∀ n, Measurable (T₀ n) := fun n =>
    measurable_pi_iff.2 fun a => by
      simp only [T₀, Matrix.mulVec, dotProduct]
      exact Finset.measurable_fun_sum _ fun b _ => ((measurable_pi_iff.1 (hZm n) b).const_mul _)
  have hT₀ : ExpandsUnder E T₀ η η := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n => Eq.symm ?_
    have : {ω | ε ≤ |‖T₀ n ω - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n η ω‖|} = ∅ := by
      ext ω; simp [T₀, hε]
    rw [this, measure_empty]
  have h0 := hatt T₀ hT₀ (fun n v => hP n v) (fun n => (hT₀m n).aemeasurable) φ Γ hφ hΓη hΓ 0
  simp only [sub_zero] at h0
  -- multiply by `diag(ρₙ)Γₙ → Γ`
  have hA : Tendsto (fun n => diagonal (ρ (φ n)) * E.Γ (φ n) E.η₀) atTop (𝓝 Γ) := by
    have h1 : Tendsto (fun n => diagonal (ρ (φ n))) atTop (𝓝 (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      rw [← Matrix.diagonal_one]
      exact (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 hρ)
    have := h1.mul hΓn
    rwa [one_mul] at this
  have hD : TendstoInDistribution
      (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ (φ n)) * E.Γ (φ n) E.η₀) (WithLp.toLp 2 (T₀ (φ n) ω))) atTop
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (id ω)) (fun n => E.P (φ n) 0 η) (multivariateGaussian 0 Γ⁻¹) :=
    AsymptoticStats.TendstoInDistribution.matrix_mulVec_of_tendsto h0 hA
  -- the limit law
  have hlaw : (multivariateGaussian 0 Γ⁻¹).map (fun ω : EuclideanSpace ℝ (Fin q) =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (id ω)) = multivariateGaussian 0 Γ := by
    have h := GaussianLean.map_multivariateGaussian Γ⁻¹ Γ hΓ.inv.posSemidef
    have hΓt : Γᵀ = Γ := by
      have := hΓ.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [hΓt, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hΓ.det_pos.ne'), one_mul] at h
    exact h
  have hD2 : TendstoInDistribution
      (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ (φ n)) * E.Γ (φ n) E.η₀) (WithLp.toLp 2 (T₀ (φ n) ω))) atTop
      id (fun n => E.P (φ n) 0 η) (multivariateGaussian 0 Γ) := by
    refine ⟨hD.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert hD.tendsto using 2
    apply Subtype.ext
    show (multivariateGaussian 0 Γ).map id = (multivariateGaussian 0 Γ⁻¹).map _
    rw [Measure.map_id, hlaw]
  have hev : ∀ᶠ n in atTop, IsUnit (E.Γ (φ n) E.η₀).det := by
    have : Tendsto (fun n => (E.Γ (φ n) E.η₀).det) atTop (𝓝 Γ.det) :=
      ((Continuous.matrix_det continuous_id).tendsto Γ).comp hΓn
    exact (this.eventually_ne hΓ.det_pos.ne').mono fun n hn => isUnit_iff_ne_zero.2 hn
  refine AsymptoticStats.tendstoInDistribution_of_convP_norm_sub hD2 (fun n => ?_) ?_
  · exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a =>
      (measurable_pi_iff.1 (hZm (φ n)) a).const_mul _)).aemeasurable
  · intro ε hε
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => Eq.symm ?_)
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    have e : Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ (φ n)) * E.Γ (φ n) E.η₀) (WithLp.toLp 2 (T₀ (φ n) ω)) =
        WithLp.toLp 2 (fun a => ρ (φ n) a * E.Z (φ n) η ω a) := by
      rw [Matrix.toEuclideanCLM_toLp]
      congr 1
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (E.Z (φ n) η ω), Matrix.mul_nonsing_inv _ hn, one_mulVec]
      funext a; simp [Matrix.mulVec_diagonal]
    have hω' : ε ≤ |‖WithLp.toLp 2 (fun a => ρ (φ n) a * E.Z (φ n) η ω a) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ (φ n)) * E.Γ (φ n) E.η₀) (WithLp.toLp 2 (T₀ (φ n) ω))‖| := hω
    rw [e, sub_self, norm_zero, abs_zero] at hω'
    exact absurd hω' (not_le.2 hε)


/-- **The convolution theorem at `(ϑ₀,η)` along a subsequence, any norming `ρₙΔₙ`, `ρₙ → 1`.** -/
theorem exper_conv_56b (X : Exper Ω q N) (η : N) (hP : ∀ n u, IsProbabilityMeasure (X.P n u η))
    (hP0 : ∀ n, IsProbabilityMeasure (X.P n 0 X.η₀))
    (hdens : ∀ n u η, X.P n u η = (X.P n 0 X.η₀).withDensity fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω)))
    (hLm : ∀ n u η, Measurable (X.L n u η)) (hZm : ∀ n, Measurable (X.Z n η)) (hLAN : LANAt X η)
    (hatt : ∀ T : ∀ n, Ω n → Fin q → ℝ, ExpandsUnder X T η η → AttainsAt X T η)
    (hc1 : ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hΓη : Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ)) {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (T : ∀ k, Ω (φ k) → EuclideanSpace ℝ (Fin q)) (L : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure L]
    (hreg : IsRegularEst (Ω := fun k => Ω (φ k))
      (fun (h : EuclideanSpace ℝ (Fin q)) k => X.P (φ k) (fun a => ρ (φ k) a * h.ofLp a) η) T L) :
    ∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧ L = multivariateGaussian 0 Γ⁻¹ ∗ M := by
  have hρφ : ∀ a, Tendsto (fun k => ρ (φ k) a) atTop (𝓝 1) := fun a => (hρ a).comp hφ.tendsto_atTop
  have hΓ0 : Tendsto (fun k => X.Γ (φ k) X.η₀) atTop (𝓝 Γ) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      have h1 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓη i) j).sub ((hc1 i j).comp hφ.tendsto_atTop)
      rw [sub_zero] at h1
      exact h1.congr fun k => by simp only [Function.comp_apply]; ring
  have hdm : ∀ n u, Measurable fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω - X.L n 0 η ω)) := fun n u =>
    ((hLm n u η).sub (hLm n 0 η)).exp.ennreal_ofReal
  have hdη : ∀ n u, X.P n u η = (X.P n 0 η).withDensity
      fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω - X.L n 0 η ω)) := fun n u => by
    rw [hdens n 0 η, ← withDensity_mul _ (hLm n 0 η).exp.ennreal_ofReal (hdm n u), hdens n u η]
    congr 1; funext ω
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hac : ∀ n u, X.P n u η ≪ X.P n 0 η := fun n u => by
    conv_lhs => rw [hdη n u]
    exact withDensity_absolutelyContinuous _ _
  have hrn : ∀ n u, ∀ᵐ ω ∂(X.P n 0 η), ((X.P n u η).rnDeriv (X.P n 0 η) ω).toReal =
      Real.exp (X.L n u η ω - X.L n 0 η ω) := fun n u => by
    have h := Measure.rnDeriv_withDensity (X.P n 0 η) (hdm n u)
    rw [← hdη n u] at h
    filter_upwards [h] with ω hω
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hinner : ∀ (h : EuclideanSpace ℝ (Fin q)) (v : Fin q → ℝ),
      ⟪h, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin q))⟫_ℝ = h.ofLp ⬝ᵥ v := fun h v => by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  -- LAN along `φ` in the norming `ρₙΔₙ` with the limit `Γ`
  have hlan : ∀ h : EuclideanSpace ℝ (Fin q), AsymptoticStats.ConvP (Ω := fun k => Ω (φ k))
      (fun k => X.P (φ k) 0 η) (fun k ω => (X.L (φ k) (fun a => ρ (φ k) a * h.ofLp a) η ω - X.L (φ k) 0 η ω) -
        (⟪h, (WithLp.toLp 2 (fun a => ρ (φ k) a * X.Z (φ k) η ω a) : EuclideanSpace ℝ (Fin q))⟫_ℝ -
          h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)) := fun h => by
    obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖(fun a => ρ n a * h.ofLp a)‖ ≤ C := by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (fun n a => ρ n a * h.ofLp a)
        (tendsto_pi_nhds.2 fun a => (hρ a).mul_const (h.ofLp a))).exists_norm_le
      exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
    have h1 := convP_sub_56b (show AsymptoticStats.ConvP (Pb X η) _ from hLAN (fun n a => ρ n a * h.ofLp a) ⟨C, hC⟩) hφ
    have h2 : Tendsto (fun k => quad (X.Γ (φ k) η) (fun a => ρ (φ k) a * h.ofLp a) / 2 - quad Γ h.ofLp / 2) atTop
        (𝓝 0) := by
      have := (quad_renorm_tendsto_53y hΓη hρφ (u := fun _ => h.ofLp) (fun _ => le_rfl)).div_const 2
      rw [zero_div] at this
      exact this.congr fun n => by ring
    refine (h1.sub (AsymptoticStats.ConvP.of_tendsto (P := fun k => X.P (φ k) 0 η) h2)).congr_abs
      (Eventually.of_forall fun k => ae_of_all _ fun ω => ?_)
    congr 1
    rw [hinner]
    have hdot : (fun a => ρ (φ k) a * h.ofLp a) ⬝ᵥ X.Z (φ k) η ω =
        h.ofLp ⬝ᵥ (fun a => ρ (φ k) a * X.Z (φ k) η ω a) := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hdot]; simp only [quad]; ring
  exact conv_core_56b (P := fun k => X.P (φ k) 0 η)
    (Q := fun (h : EuclideanSpace ℝ (Fin q)) k => X.P (φ k) (fun a => ρ (φ k) a * h.ofLp a) η)
    (fun k => by congr 1; funext a; simp) hΓ (fun h k => hac _ _) (fun h k => hrn _ _) hlan
    (score_clt_sub_56b X η hP hΓ hφ hρφ hΓ0 hΓη hZm hatt) T L hreg

/-- **The convolution theorem of `thm:lk-main`(a)** at the base point `(ϑ₀,η)`: along every subsequence `φ` on which
`Γₙ(η) → Γ ≻ 0`, every estimator `Tₖ` of the local parameter which is regular (`Tₖ - h ⇒ L` under `P_{ϑ₀+Δh,η}` for
every `h`) has `L = N(0,Γ⁻¹) ∗ M` for a probability measure `M`. -/
def ConvSub_56b (X : Exper Ω q N) (η : N) : Prop :=
  ∀ (_hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
    Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
    ∀ (T : ∀ k, Ω (φ k) → EuclideanSpace ℝ (Fin q)) (L : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure L],
      IsRegularEst (Ω := fun k => Ω (φ k)) (fun h k => X.P (φ k) h.ofLp η) T L →
      ∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧ L = multivariateGaussian 0 Γ⁻¹ ∗ M

/-- **The convolution theorem of `cor:adaptive`(a)**, in the paper's norming `ρₙΔₙ^{model}` with limit `Γ`: at every
`(ϑ₀,η)`, `η ∈ H`, every regular estimator with limit law `L` has `L = N(0,Γ⁻¹) ∗ M`. -/
def ConvFull_56b (X : Exper Ω q N) (ρ : ℕ → Fin q → ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (H : Set N) : Prop :=
  ∀ η ∈ H, ∀ (_hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q))
    (L : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure L],
    IsRegularEst (fun (h : EuclideanSpace ℝ (Fin q)) n => X.P n (fun a => ρ n a * h.ofLp a) η) T L →
    ∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧ L = multivariateGaussian 0 Γ⁻¹ ∗ M

end Seq

/-- `ConvSub_56b` for Gaussian covariance data. -/
theorem convSub_cov_56b {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} (hX : IsCovExper X C) {η : N} (hLAN : LANAt X η)
    (hatt : ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, ExpandsUnder X T η η → AttainsAt X T η)
    (hc1 : ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0)) : ConvSub_56b X η := by
  intro hP φ Γ hφ hΓη hΓ T L _ hreg
  refine exper_conv_56b X η hP (fun n => hX.isProbabilityMeasure_all n _ _) (fun n u η => (covExper_dens_56b hX n u η).2)
    (fun n u η => (covExper_dens_56b hX n u η).1) (fun n => measurable_score_55e hX n η) hLAN hatt hc1 hφ hΓ hΓη
    (ρ := fun _ _ => 1) (fun _ => tendsto_const_nhds) T L ?_
  intro h
  have h1 := hreg h
  simpa only [one_mul] using h1

/-- `ConvFull_56b` for Gaussian covariance data. -/
theorem convFull_cov_56b {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} (hX : IsCovExper X C) {H : Set N} (hLAN : ∀ η ∈ H, LANAt X η)
    (hatt : ∀ η ∈ H, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, ExpandsUnder X T η η → AttainsAt X T η)
    (hc1 : ∀ η ∈ H, ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => X.Γ n X.η₀) atTop (𝓝 Γ))
    {ρ : ℕ → Fin q → ℝ} (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) : ConvFull_56b X ρ Γ H := by
  intro η hη hP T L _ hreg
  refine exper_conv_56b X η hP (fun n => hX.isProbabilityMeasure_all n _ _) (fun n u η => (covExper_dens_56b hX n u η).2)
    (fun n u η => (covExper_dens_56b hX n u η).1) (fun n => measurable_score_55e hX n η) (hLAN η hη) (hatt η hη)
    (hc1 η hη) strictMono_id hΓ ?_ hρ T L hreg
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h1 := (hc1 η hη i j).add (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓn i) j)
  rw [zero_add] at h1
  exact h1.congr fun n => by simp only [id]; ring

section LK

open MLEJets.MeanE

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {m : ℕ → ℕ} {C : CovData m q N}
  [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N] {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`thm:lk-main`(a), the convolution theorem**, at the truth and (as (c4) says "(a) holds at `(ϑ₀,η)`") at every
`η ∈ H`: hypotheses of `likThm_concrete`. -/
theorem lk_main_conv_56b {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hP : HypP U 𝒰 H H₁ C.η₀)
    (h : FinHyps C F V U 𝒰 H) : ConvSub_56b C.toExper C.η₀ ∧ ∀ η ∈ H, ConvSub_56b C.toExper η := by
  have hX := C.isCovExper_toExper
  obtain ⟨-, hc, h5, -⟩ := likThm_concrete hP h
  have key : ∀ η ∈ H, ConvSub_56b C.toExper η := fun η hη =>
    convSub_cov_56b hX (hc η hη).2.2.2.1 (fun T hT => ((h5 η hη η hη).2 T hT).2) (hc η hη).1
  exact ⟨key _ hP.2.2.2.2.2.2.1, key⟩

end LK

end MLEJets.Shared56b

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Shared56b GaussianLean.Density

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **The convolution theorem of `thm:efficiency`(a) / `thm:lk-main`(a) on the Part 1 model** (`thm:genlan`,
`thm:main1`(b), (c)): at every value `η ∈ H` of the nuisance, along every subsequence with `Γₙ → Γ ≻ 0`. -/
theorem model_conv_56b [FiniteDimensional ℝ N] (hHo : IsOpen P.H') (hD : Bornology.IsBounded Dset)
    (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    {H : Set N} (hHc : IsCompact H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') : ∀ η ∈ H, ConvSub_56b (𝓜).E η := by
  obtain ⟨Hc, h1, h2, h3, h4, hHH⟩ := P.hull_56b hHo hHc hη₀ hH
  obtain ⟨hc, hLAN, hatt, -, -⟩ := P.modelFacts_56b hx hD hxD hK hΘ hΘU hKt hγd hinfo h1 h2 h3 h4
  have hX := CovData.isCovExper_toExper ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
    (P.DrE (P.Δn K x hx)))
  exact fun η hη => convSub_cov_56b hX (hLAN η (hHH hη)) (hatt η (hHH hη)) (hc η (hHH hη)).1

/-- **The convolution theorem of `cor:adaptive`(a) on the Part 1 model** in any norming `ρₙΔₙ`, `ρₙ → 1`. -/
theorem model_convFull_56b [FiniteDimensional ℝ N] (hHo : IsOpen P.H') (hD : Bornology.IsBounded Dset)
    (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    {H : Set N} (hHc : IsCompact H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => (𝓜).E.Γ n (𝓜).E.η₀) atTop (𝓝 Γ))
    {ρ : ℕ → Fin q → ℝ} (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) : ConvFull_56b (𝓜).E ρ Γ H := by
  obtain ⟨Hc, h1, h2, h3, h4, hHH⟩ := P.hull_56b hHo hHc hη₀ hH
  obtain ⟨hc, hLAN, hatt, -, -⟩ := P.modelFacts_56b hx hD hxD hK hΘ hΘU hKt hγd hinfo h1 h2 h3 h4
  have hX := CovData.isCovExper_toExper ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
    (P.DrE (P.Δn K x hx)))
  exact convFull_cov_56b hX (fun η hη => hLAN η (hHH hη)) (fun η hη => hatt η (hHH hη)) (fun η hη => (hc η (hHH hη)).1)
    hΓ hΓn hρ

end MLEJets.Bridge.P1ScoreFamily

#print axioms MLEJets.Shared56b.lk_main_conv_56b
#print axioms MLEJets.Bridge.P1ScoreFamily.model_conv_56b
#print axioms MLEJets.Bridge.P1ScoreFamily.model_convFull_56b
