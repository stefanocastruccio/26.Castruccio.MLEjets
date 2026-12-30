import AsymptoticStats.GaussianSubmodel

/-!
# Regularity of a Gaussian submodel with a merely measurable, locally bounded derivative

`gaussCurve_densReg` asks for a curve differentiable on all of `ℝ` with continuous derivative. The van Trees argument
needs neither: a continuous curve of positive definite covariances, differentiable on `[-ρ, ρ]` with a derivative that
is measurable and bounded there. This is what domination of `∇_θ f_θ` by an integrable function gives.
-/

set_option autoImplicit false

namespace AsymptoticStats.GaussSub

open MeasureTheory ProbabilityTheory Set Filter Topology Real Matrix GaussianLean GaussianLean.Density
open scoped ENNReal

variable {k : ℕ} {Sig Sig' : ℝ → Matrix (Fin k) (Fin k) ℝ}

lemma measurable_gScore_fam_56b {α : Type*} [MeasurableSpace α] {S D : α → Matrix (Fin k) (Fin k) ℝ} {y : α → EuclideanSpace ℝ (Fin k)}
    (hi : ∀ i j, Measurable fun z => (S z)⁻¹ i j) (hd : ∀ i j, Measurable fun z => D z i j)
    (hy : ∀ i, Measurable fun z => (y z).ofLp i) : Measurable fun z => gScore (S z) (D z) (y z) := by
  have e : (fun z => gScore (S z) (D z) (y z)) = fun z => (1 / 2) * ((∑ i, (y z).ofLp i * ∑ j, (∑ l, (∑ r, (S z)⁻¹ i r * D z r l) * (S z)⁻¹ l j) * (y z).ofLp j)
     - ∑ i, ∑ j, (S z)⁻¹ i j * D z j i) := by
    funext z
    simp only [gScore, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply]
  rw [e]
  have h1 : ∀ i l, Measurable fun z => ∑ r, (S z)⁻¹ i r * D z r l := fun i l =>
    Finset.measurable_fun_sum _ fun r _ => (hi i r).mul (hd r l)
  have h2 : ∀ i j, Measurable fun z => ∑ l, (∑ r, (S z)⁻¹ i r * D z r l) * (S z)⁻¹ l j := fun i j =>
    Finset.measurable_fun_sum _ fun l _ => (h1 i l).mul (hi l j)
  have h3 : ∀ i, Measurable fun z => ∑ j, (∑ l, (∑ r, (S z)⁻¹ i r * D z r l) * (S z)⁻¹ l j) * (y z).ofLp j := fun i =>
    Finset.measurable_fun_sum _ fun j _ => (h2 i j).mul (hy j)
  have h4 : Measurable fun z => ∑ i, (y z).ofLp i * ∑ j, (∑ l, (∑ r, (S z)⁻¹ i r * D z r l) * (S z)⁻¹ l j) * (y z).ofLp j :=
    Finset.measurable_fun_sum _ fun i _ => (hy i).mul (h3 i)
  have h5 : Measurable fun z => ∑ i, ∑ j, (S z)⁻¹ i j * D z j i :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => (hi i j).mul (hd j i)
  exact (h4.sub h5).const_mul _

lemma measurable_gScore_56b (hpd : ∀ x, (Sig x).PosDef) (hc : Continuous Sig)
    (hm : ∀ i j, Measurable fun x => Sig' x i j) :
    Measurable fun z : ℝ × EuclideanSpace ℝ (Fin k) => gScore (Sig z.1) (Sig' z.1) z.2 := by
  refine measurable_gScore_fam_56b (S := fun z : ℝ × EuclideanSpace ℝ (Fin k) => Sig z.1) (D := fun z => Sig' z.1)
    (y := fun z => z.2) (fun i j => ?_) (fun i j => (hm i j).comp measurable_fst) (fun i => ?_)
  · exact (((continuous_inv_curve hpd hc).matrix_elem i j).measurable).comp measurable_fst
  · exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).comp measurable_snd

/-- The information along the curve is measurable, and bounded where the derivative is. -/
lemma gInfo_meas_bdd_56b (hpd : ∀ x, (Sig x).PosDef) (hc : Continuous Sig)
    (hm : ∀ i j, Measurable fun x => Sig' x i j) {ρ B : ℝ} (hb : ∀ x ∈ Icc (-ρ) ρ, ∀ i j, |Sig' x i j| ≤ B) :
    Measurable (gInfo Sig Sig') ∧ ∃ C, ∀ x ∈ Icc (-ρ) ρ, |gInfo Sig Sig' x| ≤ C := by
  have hm' : Measurable Sig' := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hm i j
  set Φ : ℝ × Matrix (Fin k) (Fin k) ℝ → ℝ := fun w =>
    (1 / 2) * ((Sig w.1)⁻¹ * w.2 * (Sig w.1)⁻¹ * w.2).trace with hΦ
  have hΦc : Continuous Φ := by
    have hi : Continuous fun w : ℝ × Matrix (Fin k) (Fin k) ℝ => (Sig w.1)⁻¹ :=
      (continuous_inv_curve hpd hc).comp continuous_fst
    exact continuous_const.mul (((hi.matrix_mul continuous_snd).matrix_mul hi).matrix_mul continuous_snd).matrix_trace
  have e : gInfo Sig Sig' = fun x => Φ (x, Sig' x) := rfl
  refine ⟨by rw [e]; exact hΦc.measurable.comp (measurable_id.prodMk hm'), ?_⟩
  have hK : IsCompact ((Icc (-ρ) ρ) ×ˢ
      (Set.pi univ fun _ : Fin k => Set.pi univ fun _ : Fin k => Icc (-B) B) :
        Set (ℝ × (Fin k → Fin k → ℝ))) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := Φ) hΦc.continuousOn
  exact ⟨C, fun x hx => hC (x, Sig' x) ⟨hx, fun i _ j _ => abs_le.1 (hb x hx i j)⟩⟩

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_gq_at_56b (hpd : ∀ x, (Sig x).PosDef) {x : ℝ}
    (hd : ∀ i j, HasDerivAt (fun t => Sig t i j) (Sig' x i j) x)
    (y : EuclideanSpace ℝ (Fin k)) : HasDerivAt (fun t => gq Sig t y) (gq' Sig Sig' x y) x := by
  have hL : HasDerivAt Sig (Sig' x) x := hasDerivAt_of_hasDerivAt_entry hd
  have h := (hasDerivAt_log_mvGaussianPDFReal hL (hpd x) y).exp
  have e : ∀ t, Real.exp (Real.log (mvGaussianPDFReal (Sig t) y)) = gq Sig t y := fun t =>
    Real.exp_log (mvGaussianPDFReal_pos (hpd t) y)
  simp only [e] at h
  convert h using 1
  unfold gq' gScore gq; ring

/-- **Regularity of the Gaussian submodel** on `[-ρ, ρ]`, derivative only measurable and bounded there. -/
theorem gaussCurve_densReg_56b (hpd : ∀ x, (Sig x).PosDef) (hc : Continuous Sig) {ρ B : ℝ}
    (hd : ∀ x ∈ Icc (-ρ) ρ, ∀ i j, HasDerivAt (fun t => Sig t i j) (Sig' x i j) x)
    (hm : ∀ i j, Measurable fun x => Sig' x i j) (hb : ∀ x ∈ Icc (-ρ) ρ, ∀ i j, |Sig' x i j| ≤ B)
    (hsym : ∀ x, (Sig' x)ᵀ = Sig' x) :
    DensReg volume (gq Sig) (gq' Sig Sig') ρ := by
  have hqc := continuous_gq hpd hc
  have hsc := measurable_gScore_56b hpd hc hm
  have hq'c : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin k) => gq' Sig Sig' z.1 z.2 := by
    unfold gq'; exact hqc.measurable.mul hsc
  have hmass : ∀ x, ∫ y, gq Sig x y = 1 := fun x => by
    have := integral_mul_mvGaussianPDFReal (hpd x) (fun _ => 1)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at this
    exact this
  have hint_q : ∀ x, Integrable (gq Sig x) := fun x => by
    have := (integrable_mul_mvGaussianPDFReal_iff (hpd x) (fun _ => (1 : ℝ))).2 (integrable_const _)
    simp only [one_mul] at this
    exact this
  have : IsFiniteMeasure (volume.restrict (Ioc (-ρ) ρ)) := by
    refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hdens : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) => gq Sig z.1 z.2)
      ((volume.restrict (Ioc (-ρ) ρ)).prod volume) := by
    rw [integrable_prod_iff hqc.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => hint_q x, ?_⟩
    refine (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← hmass x]
    exact (integral_congr_ae (Eventually.of_forall fun y =>
      Real.norm_of_nonneg (mvGaussianPDFReal_pos (hpd x) y).le)).symm
  have hinfo : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin k) => gq' Sig Sig' z.1 z.2 ^ 2 / gq Sig z.1 z.2)
      ((volume.restrict (Ioc (-ρ) ρ)).prod volume) := by
    have hm2 : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
        gScore (Sig z.1) (Sig' z.1) z.2 ^ 2 * mvGaussianPDFReal (Sig z.1) z.2 := (hsc.pow_const 2).mul hqc.measurable
    have e : (fun z : ℝ × EuclideanSpace ℝ (Fin k) => gq' Sig Sig' z.1 z.2 ^ 2 / gq Sig z.1 z.2) =
        fun z => gScore (Sig z.1) (Sig' z.1) z.2 ^ 2 * mvGaussianPDFReal (Sig z.1) z.2 := by
      funext z; exact gq'_sq_div hpd z.1 z.2
    rw [e, integrable_prod_iff hm2.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => integrable_gInfo_dens hpd hsym x, ?_⟩
    obtain ⟨hgm, C, hC⟩ := gInfo_meas_bdd_56b hpd hc hm hb
    have hg : Integrable (gInfo Sig Sig') (volume.restrict (Ioc (-ρ) ρ)) := by
      refine (integrable_const C).mono' hgm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x (Ioc_subset_Icc_self hx)
    refine hg.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← gaussCurve_fisherInfo hpd hsym x, fisherInfo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [gq'_sq_div hpd x y, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mvGaussianPDFReal_pos (hpd x) y).le)]
  refine ⟨fun x y => (mvGaussianPDFReal_pos (hpd x) y).le, fun y x hx => hasDerivAt_gq_at_56b hpd (hd x hx) y,
    fun x _ => hmass x, fun x _ => ?_, hqc.measurable, hinfo, hdens, ?_⟩
  · have := integral_mul_mvGaussianPDFReal (hpd x) (gScore (Sig x) (Sig' x))
    have h0 := integral_score_multivariateGaussian (D := Sig' x) (hpd x) (hpd x).posSemidef
    rw [sub_self, Matrix.mul_zero, Matrix.trace_zero, mul_zero] at h0
    unfold gq'
    simp_rw [mul_comm (mvGaussianPDFReal (Sig x) _)]
    rw [this]
    exact h0
  · refine ((hdens.add hinfo).div_const 2).mono' hq'c.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hp := mvGaussianPDFReal_pos (hpd z.1) z.2
    simp only [Pi.add_apply]
    rw [gq'_sq_div hpd z.1 z.2, Real.norm_eq_abs]
    unfold gq' gq
    set p := mvGaussianPDFReal (Sig z.1) z.2
    set s := gScore (Sig z.1) (Sig' z.1) z.2
    rw [abs_mul, abs_of_pos hp]
    have : 2 * |s| ≤ 1 + s ^ 2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
    nlinarith

end AsymptoticStats.GaussSub
