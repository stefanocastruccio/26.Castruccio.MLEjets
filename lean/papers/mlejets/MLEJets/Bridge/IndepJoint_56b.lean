import MLEJets.Bridge.NuisAt_56b
import MLEJets.Bridge.GdperiodicInfoLan_53y

/-!
# `thm:nuislan`, `thm:indep`, `cor:adaptive` on designs: the common part

General statements for a Gaussian experiment `X` on the data `(Y(t))_{t∈Tₙ}` of a stationary field, a diagonal
renorming `ρₙ → 1` (the paper's norming is `Δₙ^{paper} = ρₙΔₙ`) and `Γₙ(η₀) → Γ`:

* `lan_renorm_56b`: LAN at `(ϑ₀,η)` in the paper's norming with the limit `Γ`;
* `score_clt_56b`: `ρₙ ⊙ Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}`;
* `score_lik_joint_56b` (`thm:indep`(b)): `(ρₙ ⊙ Zₙ(η₀), Lₙ(η₁), …, Lₙ(η_k)) ⇒ (Z, L(η₁), …, L(η_k))` under `P₀`,
  `Z ~ N(0,Γ)` independent of the field on `D`, along a subsequence `φ`;

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Shared56b

open MeasureTheory Filter Topology Matrix ProbabilityTheory Complex MLEJets.Bridge GaussianLean
open GaussianLean.Skeleton.LK MLEJets.GdperR53y
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv)
open scoped ENNReal InnerProductSpace

section Seq

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}

/-- **LAN at `(ϑ₀,η)` in the norming `ρₙΔₙ`, limit `Γ`.** -/
theorem lan_renorm_56b (E : Exper Ω q N) (η : N) {Γ : Matrix (Fin q) (Fin q) ℝ} {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1)) (hΓη : Tendsto (fun n => E.Γ n η) atTop (𝓝 Γ))
    (hLAN : LANAt E η) (u : ℕ → Fin q → ℝ) (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    ConvP (Pb E η) (fun n ω => (E.L n (fun a => ρ n a * u n a) η ω - E.L n 0 η ω) -
      (u n ⬝ᵥ (fun a => ρ n a * E.Z n η ω a) - quad Γ (u n) / 2)) := by
  obtain ⟨T, hT⟩ := hu
  obtain ⟨Cρ, hCρ⟩ : ∃ C, ∀ n, ‖ρ n‖ ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto ρ (tendsto_pi_nhds.2 hρ)).exists_norm_le
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  have hbdd : ∀ n, ‖(fun a => ρ n a * u n a)‖ ≤ Cρ * T := by
    intro n
    have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
    have hC0 : 0 ≤ Cρ := (norm_nonneg _).trans (hCρ 0)
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hT0)).2 fun a => ?_
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (ρ n) a).trans (hCρ n)) ((norm_le_pi_norm (u n) a).trans (hT n))
      (norm_nonneg _) hC0
  have hY := hLAN (fun n a => ρ n a * u n a) ⟨Cρ * T, hbdd⟩
  have hc : Tendsto (fun n => quad (E.Γ n η) (fun a => ρ n a * u n a) / 2 - quad Γ (u n) / 2) atTop (𝓝 0) := by
    have := (quad_renorm_tendsto_53y hΓη hρ hT).div_const 2
    rw [zero_div] at this
    exact this.congr fun n => by ring
  have hsum := (show AsymptoticStats.ConvP (Pb E η) _ from hY).sub
    (AsymptoticStats.ConvP.of_tendsto (P := Pb E η) hc)
  refine hsum.congr_abs (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
  congr 1
  have hdot : (fun a => ρ n a * u n a) ⬝ᵥ E.Z n η ω = u n ⬝ᵥ (fun a => ρ n a * E.Z n η ω a) := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [hdot]; ring

/-- **`ρₙ ⊙ Zₙ(η) ⇒ N(0,Γ)` under `P_{ϑ₀,η}`.** -/
theorem score_clt_56b (E : Exper Ω q N) (η : N) (hP : ∀ n v, IsProbabilityMeasure (E.P n v η))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (hΓn : Tendsto (fun n => E.Γ n E.η₀) atTop (𝓝 Γ)) (hΓη : Tendsto (fun n => E.Γ n η) atTop (𝓝 Γ))
    (hZm : ∀ n, Measurable (E.Z n η)) (hatt : ∀ T : ∀ n, Ω n → Fin q → ℝ, ExpandsUnder E T η η → AttainsAt E T η) :
    letI : ∀ n, IsProbabilityMeasure (Pb E η n) := fun n => hP n 0
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun a => ρ n a * E.Z n η ω a)) atTop id (Pb E η)
      (multivariateGaussian 0 Γ) := by
  have : ∀ n, IsProbabilityMeasure (Pb E η n) := fun n => hP n 0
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
  have h0 := hatt T₀ hT₀ (fun n v => hP n v) (fun n => (hT₀m n).aemeasurable) id Γ strictMono_id hΓη hΓ 0
  simp only [sub_zero] at h0
  -- multiply by `diag(ρₙ)Γₙ → Γ`
  have hA : Tendsto (fun n => diagonal (ρ n) * E.Γ n E.η₀) atTop (𝓝 Γ) := by
    have h1 : Tendsto (fun n => diagonal (ρ n)) atTop (𝓝 (1 : Matrix (Fin q) (Fin q) ℝ)) := by
      rw [← Matrix.diagonal_one]
      exact (continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.2 hρ)
    have := h1.mul hΓn
    rwa [one_mul] at this
  have hD : TendstoInDistribution
      (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n) * E.Γ n E.η₀) (WithLp.toLp 2 (T₀ n ω))) atTop
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) Γ (id ω)) (Pb E η) (multivariateGaussian 0 Γ⁻¹) :=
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
      (fun n ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n) * E.Γ n E.η₀) (WithLp.toLp 2 (T₀ n ω))) atTop
      id (Pb E η) (multivariateGaussian 0 Γ) := by
    refine ⟨hD.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert hD.tendsto using 2
    apply Subtype.ext
    show (multivariateGaussian 0 Γ).map id = (multivariateGaussian 0 Γ⁻¹).map _
    rw [Measure.map_id, hlaw]
  have hev : ∀ᶠ n in atTop, IsUnit (E.Γ n E.η₀).det := by
    have : Tendsto (fun n => (E.Γ n E.η₀).det) atTop (𝓝 Γ.det) :=
      ((Continuous.matrix_det continuous_id).tendsto Γ).comp hΓn
    exact (this.eventually_ne hΓ.det_pos.ne').mono fun n hn => isUnit_iff_ne_zero.2 hn
  refine AsymptoticStats.tendstoInDistribution_of_convP_norm_sub hD2 (fun n => ?_) ?_
  · exact ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a =>
      (measurable_pi_iff.1 (hZm n) a).const_mul _)).aemeasurable
  · intro ε hε
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => Eq.symm ?_)
    refine measure_mono_null (fun ω hω => ?_) measure_empty
    have e : Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n) * E.Γ n E.η₀) (WithLp.toLp 2 (T₀ n ω)) =
        WithLp.toLp 2 (fun a => ρ n a * E.Z n η ω a) := by
      rw [Matrix.toEuclideanCLM_toLp]
      congr 1
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (E.Z n η ω), Matrix.mul_nonsing_inv _ hn, one_mulVec]
      funext a; simp [Matrix.mulVec_diagonal]
    have hω' : ε ≤ |‖WithLp.toLp 2 (fun a => ρ n a * E.Z n η ω a) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (diagonal (ρ n) * E.Γ n E.η₀) (WithLp.toLp 2 (T₀ n ω))‖| := hω
    rw [e, sub_self, norm_zero, abs_zero] at hω'
    exact absurd hω' (not_le.2 hε)

end Seq

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {t : ∀ n, Fin (m n) → E} {D : Set E}
  {Qf : N → Measure (E → ℝ)}

/-- **`thm:indep`(b)**: joint convergence of the score in the norming `ρₙΔₙ` and the log-likelihood ratios of the
data, the limit score being independent of the field on `D`. -/
theorem score_lik_joint_56b (hind : P1FieldIndep μ X t D) (hZm : ∀ n, Measurable (X.Z n X.η₀))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosSemidef)
    (hΓn : Tendsto (fun i => X.Γ (φ i) X.η₀) atTop (𝓝 Γ)) {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun i => ρ (φ i) a) atTop (𝓝 1)) {k : ℕ} (ηs : Fin k → N)
    (hLm : ∀ n j, Measurable (X.L n 0 (ηs j)))
    (hL : ∀ j, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n y => X.L n 0 (ηs j) (fieldData t n y) - fieldLogLik μ D (Qf (ηs j)) y)) :
    TendstoInDistribution
      (fun i y => scoreLikVec (fun a => ρ (φ i) a * X.Z (φ i) X.η₀ (fieldData t (φ i) y) a)
        (fun j => X.L (φ i) 0 (ηs j) (fieldData t (φ i) y)))
      atTop (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1))
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) := by
  have hZd : ∀ n a, Measurable fun y => X.Z n X.η₀ (fieldData t n y) a := fun n a =>
    (measurable_pi_iff.1 (hZm n) a).comp (measurable_fieldData t n)
  set Y : ℕ → (E → ℝ) → EuclideanSpace ℝ (Fin q ⊕ Fin k) := fun i y =>
    scoreLikVec (X.Z (φ i) X.η₀ (fieldData t (φ i) y)) (fun j => fieldLogLik μ D (Qf (ηs j)) y)
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    AsymptoticStats.measurable_scoreLikVec (fun a => hZd _ a)
      (fun j => AsymptoticStats.measurable_fieldLogLik μ D (Qf (ηs j)))
  have hlimm : Measurable fun p : (E → ℝ) × EuclideanSpace ℝ (Fin q) =>
      scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1) :=
    AsymptoticStats.measurable_scoreLikVec
      (fun a => (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
      (fun j => (AsymptoticStats.measurable_fieldLogLik μ D (Qf (ηs j))).comp measurable_fst)
  have hY : TendstoInDistribution Y atTop (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1))
      (fun _ => (gaussianField μ)) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun i => (hYm i).aemeasurable) hlimm.aemeasurable
      fun s => ?_
    set u : Fin q → ℝ := fun a => s (Sum.inl a)
    set sL : (E → ℝ) → ℝ := fun ω => ∑ j, s (Sum.inr j) * fieldLogLik μ D (Qf (ηs j)) ω
    set V : (E → ℝ) → ℂ := fun ω => cexp (I * ((sL ω : ℝ) : ℂ))
    have hsLm : Measurable[GaussianLean.fieldSigma D] sL :=
      Finset.measurable_sum _ fun j _ => (AsymptoticStats.measurable_fieldLogLik_sub μ D (Qf (ηs j))).const_mul _
    have hVm : StronglyMeasurable[GaussianLean.fieldSigma D] V :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).comp_stronglyMeasurable
        hsLm.stronglyMeasurable
    have hVC : ∀ ω, ‖V ω‖ ≤ 1 := fun ω => by
      simp only [V]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hmix := (hind u 1 V 1 hVm hVC).comp hφ
    have hq : Continuous fun M : Matrix (Fin q) (Fin q) ℝ =>
        cexp (-(((1 : ℝ) ^ 2 * (u ⬝ᵥ M *ᵥ u) / 2 : ℝ) : ℂ)) * ∫ x, V x ∂(gaussianField μ) := by fun_prop
    have hlim := hmix.add ((hq.tendsto Γ).comp hΓn)
    rw [zero_add] at hlim
    have hLi : ∀ i, charFun ((gaussianField μ).map (Y i)) s =
        ∫ ω, cexp (I * ((1 * ∑ a, u a * X.Z (φ i) X.η₀ (fieldData t (φ i) ω) a : ℝ) : ℂ)) * V ω
          ∂(gaussianField μ) := by
      intro i
      rw [charFun_apply, integral_map (hYm i).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Y, V, sL, u]
      rw [AsymptoticStats.inner_scoreLikVec, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    set u' : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 u
    have hR : charFun (((gaussianField μ).prod (multivariateGaussian 0 Γ)).map
        (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1))) s =
        cexp (-(((1 : ℝ) ^ 2 * (u ⬝ᵥ Γ *ᵥ u) / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ) := by
      rw [charFun_apply, integral_map hlimm.aemeasurable (by fun_prop)]
      have h1 : ∀ p : (E → ℝ) × EuclideanSpace ℝ (Fin q),
          cexp (⟪scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1), s⟫_ℝ * I) =
            V p.1 * cexp (⟪p.2, u'⟫_ℝ * I) := by
        intro p
        rw [AsymptoticStats.inner_scoreLikVec, ← Complex.exp_add]
        congr 1
        simp only [sL, u', u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        push_cast
        ring
      simp_rw [h1]
      rw [integral_prod_mul (f := V) (g := fun z => cexp (⟪z, u'⟫_ℝ * I)), ← charFun_apply,
        charFun_multivariateGaussian hΓ, mul_comm]
      congr 1
      simp [u']
    rw [hR]
    refine hlim.congr fun i => ?_
    rw [hLi i]
    simp only [Function.comp_apply]
    ring
  refine AsymptoticStats.tendstoInDistribution_of_convP_norm_sub hY (fun i =>
    (AsymptoticStats.measurable_scoreLikVec (fun a => (hZd _ a).const_mul _)
      (fun j => (hLm _ j).comp (measurable_fieldData t _))).aemeasurable) ?_
  have hb := AsymptoticStats.bddP_norm_of_tendstoInDistribution hY
  have hZb : ∀ a, AsymptoticStats.BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun i y => X.Z (φ i) X.η₀ (fieldData t (φ i) y) a) := fun a => hb.of_abs_le fun i y => by
    rw [abs_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (Y i y) (Sum.inl a)
  have hA : ∀ a, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun i y => |(ρ (φ i) a - 1) * X.Z (φ i) X.η₀ (fieldData t (φ i) y) a + 0|) := fun a =>
    (AsymptoticStats.convP_mul_add_of_bddP (hZb a) (by simpa using (hρ a).sub_const 1) tendsto_const_nhds).abs
  have hj : ∀ j, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => (gaussianField μ))
      (fun i ω => |X.L (φ i) 0 (ηs j) (fieldData t (φ i) ω) - fieldLogLik μ D (Qf (ηs j)) ω|) := fun j ε hε =>
    ((hL j).abs ε hε).comp hφ
  refine ((AsymptoticStats.ConvP.sum Finset.univ fun a _ => hA a).add
    (AsymptoticStats.ConvP.sum Finset.univ fun j _ => hj j)).of_abs_le fun i ω => ?_
  rw [abs_norm]
  refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)
    (Finset.sum_nonneg fun j _ => abs_nonneg _)), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [scoreLikVec, Y, PiLp.sub_apply, PiLp.toLp_apply, Sum.elim_inl]
    congr 1; ring

end Field

end MLEJets.Shared56b
