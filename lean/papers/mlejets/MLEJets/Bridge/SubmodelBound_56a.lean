import MLEJets.Bridge.AdaptTrue_56a
import MLEJets.Bridge.GridNuisLan_52e
import MLEJets.Bridge.NuisBiasModel_56a
import MLEJets.Bridge.ConvolutionFull_56n
import AsymptoticStats.LAMAeMeasurable

/-!
# Convolution and minimax bounds in linear submodels (`cor:boundsS`)

Local submodels `u = B_nw`, `w ∈ ℝ^k`, `B_n → B`, of the grid model at `(ϑ₀,η)`: local asymptotic normality along
bounded sequences gives the convolution theorem and the local asymptotic minimax bound with information `BᵀΓB`.

* `bound_transfer_56a`: the bounds only depend on the laws at each fixed local parameter for large `n`;
* **`submodel_bound_56a`**: the bounds in the submodel, for the true laws; also the squared-error form for one linear
  combination.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats GaussianLean.Density
open scoped ENNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {q r k : ℕ}

/-- The convolution bound for **every** regular estimator, the minimax bound for every estimator and every bowl-shaped
l.s.c. loss, and its squared-error form for real estimators `t` of `⟪a,w⟫`. -/
def Bounds_56a {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : EuclideanSpace ℝ (Fin k) → ∀ n, Measure (Ω n)) [∀ w n, IsProbabilityMeasure (Q w n)]
    (Γ : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  (∀ (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)) (Lm : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure Lm],
    IsRegularEst Q T Lm → ∃ M : Measure (EuclideanSpace ℝ (Fin k)), IsProbabilityMeasure M ∧
      Lm = multivariateGaussian 0 Γ⁻¹ ∗ M) ∧
  (∀ T : ∀ n, Ω n → EuclideanSpace ℝ (Fin k), (∀ n, AEMeasurable (T n) (P n)) →
    ∀ ℓ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
      ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
        ⨆ I : Finset (EuclideanSpace ℝ (Fin k)), liminf (fun n => I.sup fun w => ∫⁻ y, ℓ (T n y - w) ∂(Q w n)) atTop) ∧
  (∀ (a : EuclideanSpace ℝ (Fin k)) (t : ∀ n, Ω n → ℝ), (∀ n, AEMeasurable (t n) (P n)) →
    ENNReal.ofReal (a.ofLp ⬝ᵥ Γ⁻¹ *ᵥ a.ofLp) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin k)),
        liminf (fun n => I.sup fun w => ∫⁻ y, ENNReal.ofReal ((t n y - ⟪a, w⟫_ℝ) ^ 2) ∂(Q w n)) atTop)

/-- The squared-error form follows from the minimax bound. -/
theorem sq_of_lam_56a {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {Q : EuclideanSpace ℝ (Fin k) → ∀ n, Measure (Ω n)} {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef)
    (h : ∀ T : ∀ n, Ω n → EuclideanSpace ℝ (Fin k), (∀ n, AEMeasurable (T n) (P n)) →
      ∀ ℓ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin k)), liminf (fun n => I.sup fun w => ∫⁻ y, ℓ (T n y - w) ∂(Q w n)) atTop)
    (a : EuclideanSpace ℝ (Fin k)) (t : ∀ n, Ω n → ℝ) (ht : ∀ n, AEMeasurable (t n) (P n)) :
    ENNReal.ofReal (a.ofLp ⬝ᵥ Γ⁻¹ *ᵥ a.ofLp) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin k)),
        liminf (fun n => I.sup fun w => ∫⁻ y, ENNReal.ofReal ((t n y - ⟪a, w⟫_ℝ) ^ 2) ∂(Q w n)) atTop := by
  by_cases ha : a = 0
  · subst ha; simp
  have hn : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 ha)
  have h1 := h (fun n y => (t n y / ‖a‖ ^ 2) • a) (fun n => ((ht n).div_const _).smul_const a) _
    (isBowlShaped_inner_sq a) (lowerSemicontinuous_inner_sq a)
  rw [lintegral_inner_sq_multivariateGaussian hΓ.inv.posSemidef a] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1; funext I; congr 1; funext n; congr 1; funext w; congr 1; funext y
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn]

theorem bound_transfer_56a {m : ℕ → ℕ} {P P' : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n)))}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)]
    {Q Q' : EuclideanSpace ℝ (Fin k) → ∀ n, Measure (EuclideanSpace ℝ (Fin (m n)))}
    [∀ w n, IsProbabilityMeasure (Q w n)] [∀ w n, IsProbabilityMeasure (Q' w n)]
    {Γ : Matrix (Fin k) (Fin k) ℝ}
    (hac : ∀ n w, Q' w n ≪ P' n) (hP : ∀ᶠ n in atTop, P' n = P n) (hQ : ∀ w, ∀ᶠ n in atTop, Q' w n = Q w n)
    (hQ0 : Q 0 = P)
    (hΓ : Γ.PosDef)
    (hb1 : ∀ (T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → EuclideanSpace ℝ (Fin k)) (Lm : Measure (EuclideanSpace ℝ (Fin k)))
      [IsProbabilityMeasure Lm], IsRegularEst Q' T Lm → (∀ n, AEMeasurable (T n) (P' n)) →
        ∃ M : Measure (EuclideanSpace ℝ (Fin k)), IsProbabilityMeasure M ∧ Lm = multivariateGaussian 0 Γ⁻¹ ∗ M)
    (hb2 : ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → EuclideanSpace ℝ (Fin k), (∀ n, AEMeasurable (T n) (P' n)) →
      ∀ ℓ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin k)),
            liminf (fun n => I.sup fun w => ∫⁻ y, ℓ (T n y - w) ∂(Q' w n)) atTop) : Bounds_56a P Q Γ := by
  classical
  have hfix : ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → EuclideanSpace ℝ (Fin k),
      (∀ n, AEMeasurable (T n) (P n)) → ∃ T' : ∀ n, EuclideanSpace ℝ (Fin (m n)) → EuclideanSpace ℝ (Fin k),
        (∀ n, AEMeasurable (T' n) (P' n)) ∧ ∀ᶠ n in atTop, T n = T' n := by
    intro T hT
    refine ⟨fun n => if P' n = P n then T n else 0, fun n => ?_, ?_⟩
    · by_cases hn : P' n = P n
      · simp only [if_pos hn]; exact hn ▸ hT n
      · simp only [if_neg hn]; exact aemeasurable_const
    · filter_upwards [hP] with n hn
      rw [if_pos hn]
  have hlam : ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → EuclideanSpace ℝ (Fin k), (∀ n, AEMeasurable (T n) (P n)) →
      ∀ ℓ : EuclideanSpace ℝ (Fin k) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin k)), liminf (fun n => I.sup fun w => ∫⁻ y, ℓ (T n y - w) ∂(Q w n)) atTop := by
    intro T hT ℓ hℓ hlsc
    obtain ⟨T', hT', hTT⟩ := hfix T hT
    refine (hb2 T' hT' ℓ hℓ hlsc).trans (iSup_mono fun I => le_of_eq (liminf_congr ?_))
    have h1 : ∀ᶠ n in atTop, ∀ u ∈ I, Q' u n = Q u n := (Finset.eventually_all I).2 fun u _ => hQ u
    filter_upwards [h1, hTT] with n h1 h2
    refine Finset.sup_congr rfl fun u hu => ?_
    rw [h1 u hu, h2]
  refine ⟨fun T Lm _ hreg => ?_, hlam, fun a t ht => sq_of_lam_56a hΓ hlam a t ht⟩
  have hT0 : ∀ n, AEMeasurable (T n) (P n) := fun n => by
    have h1 := (hreg 0).forall_aemeasurable n
    have h2 : AEMeasurable (fun y => T n y - 0) (P n) := by rw [← hQ0]; exact h1
    simpa using h2
  obtain ⟨T', hT', hTT⟩ := hfix T hT0
  exact hb1 T' Lm (fun u => TendstoInDistribution.congr_ev_56a (hreg u)
    (fun n => ((hT' n).mono_ac (hac n u)).sub_const u) ((hQ u).mono fun n hn => hn.symm)
    (hTT.mono fun n hn => by funext y; show T n y - u = T' n y - u; rw [hn])) hT'

/-- **The convolution theorem for every regular estimator** in a LAN sequence (Prokhorov: no joint convergence). -/
theorem conv_lan_56a {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : EuclideanSpace ℝ (Fin k) → ∀ n, Measure (Ω n)} [∀ w n, IsProbabilityMeasure (Q w n)]
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)} {Λ : EuclideanSpace ℝ (Fin k) → ∀ n, Ω n → ℝ}
    {Γ : Matrix (Fin k) (Fin k) ℝ} (hΓ : Γ.PosDef) (hQP : ∀ w n, Q w n ≪ P n)
    (hΛ : ∀ w n, ∀ᵐ y ∂(P n), ((Q w n).rnDeriv (P n) y).toReal = Real.exp (Λ w n y))
    (hLAN : ∀ w, ConvP P (fun n y => Λ w n y - (⟪w, Z n y⟫_ℝ - w.ofLp ⬝ᵥ Γ *ᵥ w.ofLp / 2)))
    (hZ : TendstoInDistribution Z atTop id P (multivariateGaussian 0 Γ))
    (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin k)) (Lm : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure Lm]
    (hreg : IsRegularEst Q T Lm) (hT : ∀ n, AEMeasurable (T n) (P n)) (h0 : ∀ n, Q 0 n = P n) :
    ∃ M : Measure (EuclideanSpace ℝ (Fin k)), IsProbabilityMeasure M ∧ Lm = multivariateGaussian 0 Γ⁻¹ ∗ M := by
  have hZb := bddP_norm_of_tendstoInDistribution hZ
  have hTb : BddP P (fun n y => ‖T n y‖) := by
    have h1 := bddP_norm_of_tendstoInDistribution (hreg 0)
    have e : Q 0 = P := funext h0
    rw [e] at h1
    simpa using h1
  have hTm : ∀ n, AEMeasurable (fun y => (T n y, Z n y)) (P n) := fun n => (hT n).prodMk (hZ.forall_aemeasurable n)
  have hpr : ∀ n, IsProbabilityMeasure ((P n).map fun y => (T n y, Z n y)) :=
    fun n => (Measure.isProbabilityMeasure_map_iff (hTm n)).2 inferInstance
  let ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) := fun n => ⟨_, hpr n⟩
  have hnb : BddP P (fun n y => ‖(T n y, Z n y)‖) := by
    refine (hTb.add hZb).of_abs_le fun n y => ?_
    rw [abs_norm, Prod.norm_def, abs_of_nonneg (by positivity)]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hcpt := isCompact_closure_of_isTightMeasureSet (S := Set.range ν) (by
    refine (tight_of_bddP hTm hnb).subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩)
  obtain ⟨J, -, φ, hφ, hJ⟩ := hcpt.tendsto_subseq (x := ν) (fun n => subset_closure ⟨n, rfl⟩)
  have hZ' : TendstoInDistribution (fun k => Z (φ k)) atTop id (fun k => P (φ k)) (multivariateGaussian 0 Γ) :=
    ⟨fun k => hZ.forall_aemeasurable (φ k), hZ.aemeasurable_limit, hZ.tendsto.comp hφ.tendsto_atTop⟩
  have hL := localMinimaxConv (P := fun k => P (φ k)) (Q := fun w k => Q w (φ k)) (Λ := fun w k => Λ w (φ k)) hΓ
    (fun w k => hQP w (φ k)) (fun w k => hΛ w (φ k)) (fun w ε hε => (hLAN w ε hε).comp hφ.tendsto_atTop) hZ'
  refine (hL (fun k => T (φ k)) Lm (fun u => ?_) (J : Measure _) ⟨fun k => hTm (φ k), aemeasurable_id, ?_⟩).1
  · exact ⟨fun k => (hreg u).forall_aemeasurable (φ k), (hreg u).aemeasurable_limit,
      (hreg u).tendsto.comp hφ.tendsto_atTop⟩
  · have e : ((J : Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))).map id).toProbabilityMeasure = J := by
      apply Subtype.ext; exact Measure.map_id
    rw [e]
    exact hJ.congr fun k => Subtype.ext rfl

/-- `B ↦ (Bᵀz)` in the Euclidean norm: `‖Bᵀz‖ ≤ (∑|B_{ij}|)‖z‖`. -/
lemma norm_mulVec_le_56a {κ ι : Type*} [Fintype κ] [Fintype ι] (B : Matrix κ ι ℝ) (z : EuclideanSpace ℝ ι) :
    ‖(WithLp.toLp 2 (B *ᵥ z.ofLp) : EuclideanSpace ℝ κ)‖ ≤ (∑ i, ∑ j, |B i j|) * ‖z‖ := by
  have h1 : ‖(WithLp.toLp 2 (B *ᵥ z.ofLp) : EuclideanSpace ℝ κ)‖ ≤ ∑ i, |(B *ᵥ z.ofLp) i| := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le z j) (abs_nonneg _)

section Abstract

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]

/-- `z ⇒ N(0,Γ)` gives `Bᵀz ⇒ N(0,BᵀΓB)`. -/
theorem clt_mat_56a {z : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosSemidef)
    (hz : TendstoInDistribution z atTop id P (multivariateGaussian 0 Γ)) (B0 : Matrix (Fin q) (Fin k) ℝ) :
    TendstoInDistribution (fun n y => (WithLp.toLp 2 (B0ᵀ *ᵥ (z n y).ofLp) : EuclideanSpace ℝ (Fin k)))
      atTop id P (multivariateGaussian 0 (B0ᵀ * Γ * B0)) := by
  have h1 := hz.continuous_comp (matCLM B0ᵀ).continuous
  refine ⟨h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h2 := h1.tendsto
  have e : (((multivariateGaussian 0 Γ).map (matCLM B0ᵀ ∘ id)).toProbabilityMeasure) =
      (((multivariateGaussian 0 (B0ᵀ * Γ * B0)).map id).toProbabilityMeasure) := by
    apply Subtype.ext
    show Measure.map (matCLM B0ᵀ) _ = Measure.map id _
    rw [map_multivariateGaussian_rect B0ᵀ 0 hΓ, map_zero, Measure.map_id, transpose_transpose]
  rw [← e]
  exact h2

/-- Local asymptotic normality along `u_n = b_n → b`, in the limit form. -/
theorem lan_lim_56a {z : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} (hzb : BddP P (fun n y => ‖z n y‖))
    {G : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hG : Tendsto G atTop (𝓝 Γ))
    {b : ℕ → Fin q → ℝ} {b0 : Fin q → ℝ} (hb : Tendsto b atTop (𝓝 b0)) {l : ∀ n, Ω n → ℝ}
    (h1 : ConvP P (fun n y => l n y - (b n ⬝ᵥ (z n y).ofLp - (b n ⬝ᵥ G n *ᵥ b n) / 2))) :
    ConvP P (fun n y => l n y - (b0 ⬝ᵥ (z n y).ofLp - (b0 ⬝ᵥ Γ *ᵥ b0) / 2)) := by
  have hq : Tendsto (fun n => (b n ⬝ᵥ G n *ᵥ b n) / 2 - (b0 ⬝ᵥ Γ *ᵥ b0) / 2) atTop (𝓝 0) := by
    have hc : Continuous fun p : (Fin q → ℝ) × Matrix (Fin q) (Fin q) ℝ => p.1 ⬝ᵥ p.2 *ᵥ p.1 :=
      continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
    have h2 := (hc.tendsto (b0, Γ)).comp (hb.prodMk_nhds hG)
    simpa using (h2.div_const 2).sub_const ((b0 ⬝ᵥ Γ *ᵥ b0) / 2)
  have hv : Tendsto (fun n => ‖(WithLp.toLp 2 (b n - b0) : EuclideanSpace ℝ (Fin q))‖) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => b n - b0) atTop (𝓝 0) := by simpa using hb.sub_const b0
    have h4 := (((PiLp.continuous_toLp 2 (fun _ : Fin q => ℝ)).tendsto 0).comp h3).norm
    simpa using h4
  have h5 : ConvP P (fun n y => (b n - b0) ⬝ᵥ (z n y).ofLp) := by
    refine ((ConvP.of_tendsto (P := P) hv).mul_bddP hzb).of_abs_le fun n y => ?_
    have h6 := abs_real_inner_le_norm (WithLp.toLp 2 (b n - b0) : EuclideanSpace ℝ (Fin q)) (z n y)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h6
    rw [abs_mul, abs_norm, abs_norm, dotProduct_comm]
    simpa using h6
  have h7 := (h1.add h5).sub (ConvP.of_tendsto (P := P) hq)
  refine h7.of_abs_le fun n y => le_of_eq ?_
  congr 1
  rw [sub_dotProduct]
  ring

end Abstract

namespace P3CovData

variable {D : P3CovData q r} {A : P3Atoms q r D.N} {H : Set (P3Vec r)} {Γ : Matrix (Fin q) (Fin q) ℝ}
  {S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}

/-- The central limit theorem for the model's score, on the stage laws. -/
theorem clt_stage_56a (hF : D.NuisFacts_56a A H Γ) {η : P3Vec r} (hη : η ∈ H) :
    TendstoInDistribution (fun n (y : EuclideanSpace ℝ (Fin (D.N n))) => (WithLp.toLp 2 (D.covData.score n η y) : P3Vec q))
      atTop id (fun n => multivariateGaussian 0 (D.Sig n 0 η)) (multivariateGaussian 0 Γ) := by
  have hX : IsCovExper D.covData.toExper D.covData := D.covData.isCovExper_toExper
  have hm : ∀ n, Measurable (fun y : EuclideanSpace ℝ (Fin (D.N n)) =>
      (WithLp.toLp 2 (D.covData.score n η y) : P3Vec q)) := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_score_55e hX n η : Measurable (D.covData.toExper.Z n η))
  refine ⟨fun n => (hm n).aemeasurable, aemeasurable_id, (hF.clt η hη).tendsto.congr fun n => ?_⟩
  apply Subtype.ext
  show ((D.seqLaw η : ProbabilityMeasure D.Ω) : Measure D.Ω).map (fun ω => (D.toModel A).Z n η ω) =
    Measure.map _ (multivariateGaussian 0 (D.Sig n 0 η))
  have hp : Measurable (fun ω : D.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  rw [← D.map_QM_56a n η, Measure.map_map (hm n) hp]
  congr 1
  funext ω
  exact D.score_zero A n η ω

set_option maxHeartbeats 800000 in
/-- **The bounds in a linear local submodel** `u = B_nw`, `B_n → B`, `BᵀΓB ≻ 0`, at `(ϑ₀,η)`, for the true laws. -/
theorem submodel_bound_56a (h : LocEq_56a D H S) (hF : D.NuisFacts_56a A H Γ) {η : P3Vec r} (hη : η ∈ H)
    {B : ℕ → Matrix (Fin q) (Fin k) ℝ} {B0 : Matrix (Fin q) (Fin k) ℝ} (hB : Tendsto B atTop (𝓝 B0))
    (hpd : (B0ᵀ * Γ * B0).PosDef) :
    Bounds_56a (fun n => tLaw_56a S n 0 η)
      (fun (w : EuclideanSpace ℝ (Fin k)) n => tLaw_56a S n (WithLp.toLp 2 (B n *ᵥ w.ofLp)) η)
      (B0ᵀ * Γ * B0) := by
  have hE := hF.cond η hη
  have hX : IsCovExper D.covData.toExper D.covData := D.covData.isCovExper_toExper
  have hlan := lanAt_of_cov_52e hX hE.lan hE.hlind
  have hS := fun n u => D.covData.Sig_pd n u η
  set P' : ∀ n, Measure (EuclideanSpace ℝ (Fin (D.N n))) := fun n => multivariateGaussian 0 (D.Sig n 0 η) with hP'
  set Q' : EuclideanSpace ℝ (Fin k) → ∀ n, Measure (EuclideanSpace ℝ (Fin (D.N n))) := fun w n =>
    multivariateGaussian 0 (D.Sig n (WithLp.toLp 2 (B n *ᵥ w.ofLp)) η) with hQ'
  set z : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → EuclideanSpace ℝ (Fin q) := fun n y =>
    WithLp.toLp 2 (D.covData.score n η y) with hz
  set Λ : EuclideanSpace ℝ (Fin k) → ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → ℝ := fun w n y =>
    Real.log (mvGaussianPDFReal (D.Sig n (WithLp.toLp 2 (B n *ᵥ w.ofLp)) η) y / mvGaussianPDFReal (D.Sig n 0 η) y)
  have hpd' := fun n u => D.Sig_pd n u η
  have hac : ∀ n w, Q' w n ≪ P' n := fun n w => by
    simp only [hQ', hP']
    rw [multivariateGaussian_eq_withDensity_ratio (hpd' n 0) (hpd' n _)]
    exact withDensity_absolutelyContinuous _ _
  have hrn : ∀ w n, ∀ᵐ y ∂(P' n), ((Q' w n).rnDeriv (P' n) y).toReal = Real.exp (Λ w n y) := fun w n => by
    have h1 := rnDeriv_multivariateGaussian (hpd' n 0) (hpd' n (WithLp.toLp 2 (B n *ᵥ w.ofLp)))
    filter_upwards [h1] with y hy
    have hp := div_pos (mvGaussianPDFReal_pos (hpd' n (WithLp.toLp 2 (B n *ᵥ w.ofLp))) y)
      (mvGaussianPDFReal_pos (hpd' n 0) y)
    rw [hy, ENNReal.toReal_ofReal hp.le, Real.exp_log hp]
  have hzclt := clt_stage_56a hF hη
  have hzb : BddP P' (fun n y => ‖z n y‖) := bddP_norm_of_tendstoInDistribution hzclt
  have hclt := clt_mat_56a hF.posDef.posSemidef hzclt B0
  have hΓe : Tendsto (fun n => D.covData.info n η) atTop (𝓝 Γ) :=
    (hF.gam η hη).congr fun n => (D.covData_info_eq_Γn A n η).symm
  have hLAN : ∀ w : EuclideanSpace ℝ (Fin k), ConvP P' (fun n y => Λ w n y -
      (⟪w, (WithLp.toLp 2 (B0ᵀ *ᵥ (z n y).ofLp) : EuclideanSpace ℝ (Fin k))⟫_ℝ -
        w.ofLp ⬝ᵥ (B0ᵀ * Γ * B0) *ᵥ w.ofLp / 2)) := fun w => by
    have hu : Tendsto (fun n => B n *ᵥ w.ofLp) atTop (𝓝 (B0 *ᵥ w.ofLp)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto B0).comp hB
    obtain ⟨T, hT⟩ := hu.norm.bddAbove_range
    have h1 := hlan (fun n => B n *ᵥ w.ofLp) ⟨T, fun n => hT ⟨n, rfl⟩⟩
    have h2 : ConvP P' (fun n y => Λ w n y - ((B n *ᵥ w.ofLp) ⬝ᵥ (z n y).ofLp -
        ((B n *ᵥ w.ofLp) ⬝ᵥ D.covData.info n η *ᵥ (B n *ᵥ w.ofLp)) / 2)) := by
      refine ConvP.of_abs_le (P := P') (show ConvP P' _ from h1) fun n y => le_of_eq ?_
      congr 1
      have hl : Λ w n y = D.covData.toExper.L n (B n *ᵥ w.ofLp) η y - D.covData.toExper.L n 0 η y := by
        show Real.log (_ / _) = _
        rw [Real.log_div (mvGaussianPDFReal_pos (hpd' n _) y).ne' (mvGaussianPDFReal_pos (hpd' n 0) y).ne']
        simp only [CovData.toExper, CovData.logLik]
        rw [Real.log_div (mvGaussianPDFReal_pos (D.covData.Sig_pd n _ _) y).ne'
            (mvGaussianPDFReal_pos (D.covData.Sig_pd n _ _) y).ne',
          Real.log_div (mvGaussianPDFReal_pos (D.covData.Sig_pd n _ _) y).ne'
            (mvGaussianPDFReal_pos (D.covData.Sig_pd n _ _) y).ne', sub_sub_sub_cancel_right]
        rfl
      rw [hl]
      rfl
    have h3 := lan_lim_56a hzb hΓe hu h2
    refine h3.of_abs_le fun n y => le_of_eq ?_
    have e : w.ofLp ⬝ᵥ (B0ᵀ * Γ * B0) *ᵥ w.ofLp = (B0 *ᵥ w.ofLp) ⬝ᵥ Γ *ᵥ (B0 *ᵥ w.ofLp) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have e2 : ⟪w, (WithLp.toLp 2 (B0ᵀ *ᵥ (z n y).ofLp) : EuclideanSpace ℝ (Fin k))⟫_ℝ =
        (B0 *ᵥ w.ofLp) ⬝ᵥ (z n y).ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
    rw [e, e2]
  have hQ0 : (fun n => tLaw_56a S n (WithLp.toLp 2 (B n *ᵥ (0 : EuclideanSpace ℝ (Fin k)).ofLp)) η) =
      fun n => tLaw_56a S n 0 η := by
    funext n
    congr 1
    simp
  have hQ0' : ∀ n, Q' 0 n = P' n := fun n => by simp [hQ', hP']
  refine bound_transfer_56a (P' := P') (Q' := Q') hac (h.law 0 hη) (fun w => ?_) hQ0 hpd
    (fun T Lm _ hreg hT => conv_lan_56a hpd (fun w n => hac n w) hrn hLAN hclt T Lm hreg hT hQ0')
    (fun T hT ℓ hℓ hlsc => lam_of_aemeasurable P' Q' _ Λ hpd (fun w n => hac n w) hrn hLAN hclt T hT ℓ hℓ hlsc)
  obtain ⟨T, hT⟩ := ((((PiLp.continuous_toLp 2 (fun _ : Fin q => ℝ)).tendsto _).comp
    (((continuous_id.matrix_mulVec (continuous_const (y := w.ofLp))).tendsto B0).comp hB)).norm).bddAbove_range
  filter_upwards [h T] with n hn
  exact (congrArg (multivariateGaussian 0) (hn _ (hT ⟨n, rfl⟩) η hη).self_of_nhds).symm
end P3CovData

end MLEJets.Bridge
