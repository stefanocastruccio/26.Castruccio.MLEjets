import AsymptoticStats.VanTreesMinimaxAny
import GaussianLean.Densities.ScoreMean
import GaussianLean.Moments.QuadraticForms
import GaussianLean.Traces.SpecCovDeriv

/-!
# Regularity of a one-parameter centred Gaussian submodel

For a curve of positive definite covariances `x ↦ Σ(x)` on `ℝ^k`, differentiable entrywise with continuous
symmetric derivative `Σ'(x)`, the densities `q_x = φ_{Σ(x)}` (`mvGaussianPDFReal`) with `x`-derivatives
`q'_x = q_x · ½(yᵀΣ⁻¹Σ'Σ⁻¹y - tr(Σ⁻¹Σ'))` satisfy the regularity `DensReg` used by the van Trees inequality on every
`[-ρ, ρ]` (mass one, mean-zero score by `integral_score_multivariateGaussian`, product integrability by Tonelli with
continuous bounds), and the Fisher information of the submodel is `½ tr(Σ⁻¹Σ'Σ⁻¹Σ')` (`Var(yᵀAy) = 2tr(ASAS)`,
`variance_quadForm`). Hence `minimax_any` applies to Gaussian experiments with the information formula of `thm:info`
in place of `fisherInfo`.

Main results:
* `memLp_quadForm`: Gaussian quadratic forms are in `L²`.
* `integral_gScore_sq`: `E_{N(0,S)} score² = ½ tr(S⁻¹DS⁻¹D)` (`D` symmetric).
* `gaussCurve_densReg`: `DensReg volume q q' ρ` for every `ρ`.
* `gaussCurve_fisherInfo`: `fisherInfo volume q q' x = ½ tr(Σ(x)⁻¹Σ'(x)Σ(x)⁻¹Σ'(x))`.
* `riskE_gaussCurve`: the risk is `∫⁻ (θ̂ - θ₀ - x)² dN(0, Σ(x))`.
* `gaussian_minimax_any`: the local minimax bound for any measurable estimator in a sequence of Gaussian
  submodels, from a local bound on `½ tr(Σ_n⁻¹Σ_n'Σ_n⁻¹Σ_n')`.
All class 1.
-/

namespace AsymptoticStats.GaussSub

open MeasureTheory ProbabilityTheory Set Filter Topology Real Matrix GaussianLean GaussianLean.Density
open scoped ENNReal

variable {k : ℕ}

/-- **Gaussian quadratic forms are square integrable.** -/
theorem memLp_quadForm (S M : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    MemLp (quadForm M) 2 (multivariateGaussian 0 S) := by
  obtain ⟨R, hR, τ, hτ⟩ := exists_factor_diag S M hS hM
  have hmap := map_quadForm_eq S M R τ hR hτ
  have hq : Measurable (quadForm M) := (continuous_quadForm M).measurable
  have h1 : MemLp (fun z : Fin k → ℝ => ∑ i, τ i * z i ^ 2) 2 (Measure.pi fun _ : Fin k => gaussianReal 0 1) := by
    have := memLp_finsetSum' (μ := Measure.pi fun _ : Fin k => gaussianReal 0 1) (p := 2) Finset.univ
      (f := fun i (z : Fin k → ℝ) => τ i * z i ^ 2) (fun i _ => memLp_coord_sq τ i)
    convert this using 1
    funext z; simp [Finset.sum_apply]
  have hc : Continuous fun z : Fin k → ℝ => ∑ i, τ i * z i ^ 2 := by fun_prop
  have h2 : MemLp id 2 ((Measure.pi fun _ : Fin k => gaussianReal 0 1).map
      (fun z : Fin k → ℝ => ∑ i, τ i * z i ^ 2)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hc.measurable.aemeasurable).2 h1
  rw [← hmap] at h2
  exact (memLp_map_measure_iff aestronglyMeasurable_id hq.aemeasurable).1 h2

/-- The Gaussian score `½(yᵀS⁻¹DS⁻¹y - tr(S⁻¹D))` in direction `D` at covariance `S`. -/
noncomputable def gScore (S D : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2) * (y.ofLp ⬝ᵥ (S⁻¹ * D * S⁻¹) *ᵥ y.ofLp - (S⁻¹ * D).trace)

lemma gScore_eq (S D : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    gScore S D y = (1 / 2) * (quadForm (S⁻¹ * D * S⁻¹) y - (S⁻¹ * D).trace) := rfl

lemma symm_inv_mul {S D : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hD : Dᵀ = D) :
    (S⁻¹ * D * S⁻¹)ᵀ = S⁻¹ * D * S⁻¹ := by
  have hSt : Sᵀ = S := by
    have := hS.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hSt, hD, Matrix.mul_assoc]

/-- **The Gaussian score is square integrable and `E score² = ½ tr(S⁻¹DS⁻¹D)`** (`D` symmetric). -/
theorem integral_gScore_sq {S D : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hD : Dᵀ = D) :
    MemLp (gScore S D) 2 (multivariateGaussian 0 S) ∧
      ∫ y, gScore S D y ^ 2 ∂(multivariateGaussian 0 S) = (1 / 2) * (S⁻¹ * D * S⁻¹ * D).trace := by
  set A := S⁻¹ * D * S⁻¹ with hA
  have hAs : Aᵀ = A := symm_inv_mul hS hD
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hQ := memLp_quadForm S A hS.posSemidef hAs
  have hmem : MemLp (gScore S D) 2 (multivariateGaussian 0 S) := by
    have := (hQ.sub (memLp_const (S⁻¹ * D).trace)).const_mul (1 / 2)
    convert this using 1
    funext y; simp [gScore_eq, Pi.sub_apply, hA]
  refine ⟨hmem, ?_⟩
  have hEQ : ∫ y, quadForm A y ∂(multivariateGaussian 0 S) = (S⁻¹ * D).trace := by
    rw [integral_quadForm S A hS.posSemidef hAs, hA, Matrix.mul_assoc (S⁻¹ * D) S⁻¹ S,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have hvar := variance_quadForm S A hS.posSemidef hAs
  rw [variance_eq_integral (continuous_quadForm A).measurable.aemeasurable, hEQ] at hvar
  have e : ∀ y, gScore S D y ^ 2 = (1 / 4) * (quadForm A y - (S⁻¹ * D).trace) ^ 2 := fun y => by
    rw [gScore_eq]; ring
  simp_rw [e]
  rw [integral_const_mul, hvar]
  have h2 : A * S * A * S = S⁻¹ * D * S⁻¹ * D := by
    rw [hA]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, ← Matrix.mul_assoc S⁻¹ S,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [h2]; ring

/-- Integrals against the Gaussian density are Gaussian expectations. -/
theorem integral_mul_mvGaussianPDFReal {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (g : EuclideanSpace ℝ (Fin k) → ℝ) :
    ∫ y, g y * mvGaussianPDFReal S y = ∫ y, g y ∂(multivariateGaussian 0 S) := by
  rw [multivariateGaussian_eq_withDensity hS, integral_withDensity_eq_integral_toReal_smul
    (measurable_mvGaussianPDF S) (Eventually.of_forall fun y => (mvGaussianPDF_ne_top S y).lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [mvGaussianPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mvGaussianPDFReal_pos hS y).le, mul_comm]

theorem integrable_mul_mvGaussianPDFReal_iff {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    (g : EuclideanSpace ℝ (Fin k) → ℝ) :
    Integrable (fun y => g y * mvGaussianPDFReal S y) ↔ Integrable g (multivariateGaussian 0 S) := by
  rw [multivariateGaussian_eq_withDensity hS, integrable_withDensity_iff (measurable_mvGaussianPDF S)
    (Eventually.of_forall fun y => (mvGaussianPDF_ne_top S y).lt_top)]
  refine integrable_congr (Eventually.of_forall fun y => ?_)
  simp only [mvGaussianPDF]
  rw [ENNReal.toReal_ofReal (mvGaussianPDFReal_pos hS y).le]

section Curve

variable (Sig Sig' : ℝ → Matrix (Fin k) (Fin k) ℝ)

/-- Density of the submodel, `q_x = φ_{Σ(x)}`. -/
noncomputable def gq (x : ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ := mvGaussianPDFReal (Sig x) y

/-- `x`-derivative of the density, `q'_x = q_x · score_x`. -/
noncomputable def gq' (x : ℝ) (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  mvGaussianPDFReal (Sig x) y * gScore (Sig x) (Sig' x) y

/-- The information formula `½ tr(Σ⁻¹Σ'Σ⁻¹Σ')` along the curve. -/
noncomputable def gInfo (x : ℝ) : ℝ := (1 / 2) * ((Sig x)⁻¹ * Sig' x * (Sig x)⁻¹ * Sig' x).trace

variable {Sig Sig'}

lemma continuous_of_entry (hd : ∀ x i j, HasDerivAt (fun t => Sig t i j) (Sig' x i j) x) : Continuous Sig :=
  continuous_matrix fun i j => continuous_iff_continuousAt.2 fun x => (hd x i j).continuousAt

lemma continuous_inv_curve (hpd : ∀ x, (Sig x).PosDef) (hc : Continuous Sig) :
    Continuous fun x => (Sig x)⁻¹ := by
  have e : (fun x => (Sig x)⁻¹) = fun x => ((Sig x).det)⁻¹ • (Sig x).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact ((hc.matrix_det).inv₀ fun x => (hpd x).det_pos.ne').smul hc.matrix_adjugate

lemma continuous_gq (hpd : ∀ x, (Sig x).PosDef) (hc : Continuous Sig) :
    Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => gq Sig z.1 z.2 := by
  have hi := continuous_inv_curve hpd hc
  have hdet : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => (Sig z.1).det ^ (-(1 : ℝ) / 2) :=
    (hc.matrix_det.comp continuous_fst).rpow_const fun z => Or.inl (hpd z.1).det_pos.ne'
  have hy : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.2.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_snd
  have hqf : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.2.ofLp ⬝ᵥ (Sig z.1)⁻¹ *ᵥ z.2.ofLp :=
    hy.dotProduct ((hi.comp continuous_fst).matrix_mulVec hy)
  unfold gq mvGaussianPDFReal
  exact (continuous_const.mul hdet).mul (Real.continuous_exp.comp (hqf.neg.div_const 2))

lemma continuous_gScore (hpd : ∀ x, (Sig x).PosDef) (hc : Continuous Sig) (hc' : Continuous Sig') :
    Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => gScore (Sig z.1) (Sig' z.1) z.2 := by
  have hi : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => (Sig z.1)⁻¹ :=
    (continuous_inv_curve hpd hc).comp continuous_fst
  have hd' : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => Sig' z.1 := hc'.comp continuous_fst
  have hy : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => z.2.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_snd
  unfold gScore
  exact continuous_const.mul ((hy.dotProduct (((hi.matrix_mul hd').matrix_mul hi).matrix_mulVec hy)).sub
    (hi.matrix_mul hd').matrix_trace)

lemma continuous_gInfo (hpd : ∀ x, (Sig x).PosDef) (hc : Continuous Sig) (hc' : Continuous Sig') :
    Continuous (gInfo Sig Sig') := by
  have hi := continuous_inv_curve hpd hc
  unfold gInfo
  exact continuous_const.mul (((hi.matrix_mul hc').matrix_mul hi).matrix_mul hc').matrix_trace

lemma gq'_sq_div (hpd : ∀ x, (Sig x).PosDef) (x : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    gq' Sig Sig' x y ^ 2 / gq Sig x y = gScore (Sig x) (Sig' x) y ^ 2 * mvGaussianPDFReal (Sig x) y := by
  have := (mvGaussianPDFReal_pos (hpd x) y).ne'
  unfold gq' gq; field_simp

open scoped Matrix.Norms.L2Operator in
lemma hasDerivAt_gq (hpd : ∀ x, (Sig x).PosDef) (hd : ∀ x i j, HasDerivAt (fun t => Sig t i j) (Sig' x i j) x)
    (y : EuclideanSpace ℝ (Fin k)) (x : ℝ) : HasDerivAt (fun t => gq Sig t y) (gq' Sig Sig' x y) x := by
  have hL : HasDerivAt Sig (Sig' x) x := hasDerivAt_of_hasDerivAt_entry (hd x)
  have h := (hasDerivAt_log_mvGaussianPDFReal hL (hpd x) y).exp
  have e : ∀ t, Real.exp (Real.log (mvGaussianPDFReal (Sig t) y)) = gq Sig t y := fun t =>
    Real.exp_log (mvGaussianPDFReal_pos (hpd t) y)
  simp only [e] at h
  convert h using 1
  unfold gq' gScore gq; ring

/-- **Fisher information of the Gaussian submodel**: `∫ q'²/q = ½ tr(Σ⁻¹Σ'Σ⁻¹Σ')`. -/
theorem gaussCurve_fisherInfo (hpd : ∀ x, (Sig x).PosDef) (hsym : ∀ x, (Sig' x)ᵀ = Sig' x) (x : ℝ) :
    fisherInfo volume (gq Sig) (gq' Sig Sig') x = gInfo Sig Sig' x := by
  unfold fisherInfo
  simp_rw [gq'_sq_div hpd x]
  rw [integral_mul_mvGaussianPDFReal (hpd x) (fun y => gScore (Sig x) (Sig' x) y ^ 2)]
  exact (integral_gScore_sq (hpd x) (hsym x)).2

lemma integrable_gInfo_dens (hpd : ∀ x, (Sig x).PosDef) (hsym : ∀ x, (Sig' x)ᵀ = Sig' x) (x : ℝ) :
    Integrable (fun y => gScore (Sig x) (Sig' x) y ^ 2 * mvGaussianPDFReal (Sig x) y) :=
  (integrable_mul_mvGaussianPDFReal_iff (hpd x) _).2
    ((integral_gScore_sq (hpd x) (hsym x)).1.integrable_sq)

/-- **Regularity of the Gaussian submodel** on every `[-ρ, ρ]`. -/
theorem gaussCurve_densReg (hpd : ∀ x, (Sig x).PosDef)
    (hd : ∀ x i j, HasDerivAt (fun t => Sig t i j) (Sig' x i j) x) (hc' : Continuous Sig')
    (hsym : ∀ x, (Sig' x)ᵀ = Sig' x) (ρ : ℝ) :
    DensReg volume (gq Sig) (gq' Sig Sig') ρ := by
  have hc := continuous_of_entry hd
  have hqc := continuous_gq hpd hc
  have hsc := continuous_gScore hpd hc hc'
  have hq'c : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) => gq' Sig Sig' z.1 z.2 := by
    unfold gq'; exact hqc.mul hsc
  have hmass : ∀ x, ∫ y, gq Sig x y = 1 := fun x => by
    have := integral_mul_mvGaussianPDFReal (hpd x) (fun _ => 1)
    simp only [one_mul, integral_const, probReal_univ, one_smul] at this
    exact this
  have hint_q : ∀ x, Integrable (gq Sig x) := fun x => by
    have := (integrable_mul_mvGaussianPDFReal_iff (hpd x) (fun _ => (1 : ℝ))).2 (integrable_const _)
    simp only [one_mul] at this
    exact this
  -- the finite measure on `Ioc (-ρ) ρ`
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
    have hm : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin k) =>
        gScore (Sig z.1) (Sig' z.1) z.2 ^ 2 * mvGaussianPDFReal (Sig z.1) z.2 := (hsc.pow 2).mul hqc
    have e : (fun z : ℝ × EuclideanSpace ℝ (Fin k) => gq' Sig Sig' z.1 z.2 ^ 2 / gq Sig z.1 z.2) =
        fun z => gScore (Sig z.1) (Sig' z.1) z.2 ^ 2 * mvGaussianPDFReal (Sig z.1) z.2 := by
      funext z; exact gq'_sq_div hpd z.1 z.2
    rw [e, integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => integrable_gInfo_dens hpd hsym x, ?_⟩
    have hg : Integrable (gInfo Sig Sig') (volume.restrict (Ioc (-ρ) ρ)) :=
      ((continuous_gInfo hpd hc hc').integrableOn_Icc (a := -ρ) (b := ρ)).mono_set Ioc_subset_Icc_self
    refine hg.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← gaussCurve_fisherInfo hpd hsym x, fisherInfo]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [gq'_sq_div hpd x y, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mvGaussianPDFReal_pos (hpd x) y).le)]
  refine ⟨fun x y => (mvGaussianPDFReal_pos (hpd x) y).le, fun y x _ => hasDerivAt_gq hpd hd y x,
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

/-- The risk in the Gaussian submodel is a Gaussian expectation. -/
theorem riskE_gaussCurve (hpd : ∀ x, (Sig x).PosDef) (θhat : EuclideanSpace ℝ (Fin k) → ℝ) (θ0 x : ℝ) :
    riskE volume (gq Sig) θhat θ0 x =
      ∫⁻ y, ENNReal.ofReal ((θhat y - θ0 - x) ^ 2) ∂(multivariateGaussian 0 (Sig x)) := by
  rw [multivariateGaussian_eq_withDensity (hpd x), lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (measurable_mvGaussianPDF _) (Eventually.of_forall fun y => (mvGaussianPDF_ne_top _ y).lt_top)]
  unfold riskE gq
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, mvGaussianPDF]
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- **Local asymptotic minimax bound for Gaussian experiments and arbitrary measurable estimators.** For each `n`,
a curve `x ↦ Σ_n(x)` of positive definite covariances on `ℝ^{k_n}` (the submodel `θ₀ + x e_j`), entrywise
differentiable with continuous symmetric derivative `Σ_n'`, and the local information bound
`sup_{|x|≤M rate_n^{-1/2}} ½tr(Σ_n⁻¹Σ_n'Σ_n⁻¹Σ_n')(x) ≤ (1+ε) K rate_n + C_{ε,M}`:
`lim_M liminf_n rate_n · sup_{|x|≤M rate_n^{-1/2}} E_{N(0,Σ_n(x))}(θ̂_n - θ₀ - x)² ≥ 1/K` for every measurable `θ̂_n`
(risk in `[0, ∞]`). -/
theorem gaussian_minimax_any {k : ℕ → ℕ} {Sig Sig' : ∀ n, ℝ → Matrix (Fin (k n)) (Fin (k n)) ℝ}
    (hpd : ∀ n x, (Sig n x).PosDef)
    (hd : ∀ n x i j, HasDerivAt (fun t => Sig n t i j) (Sig' n x i j) x) (hc' : ∀ n, Continuous (Sig' n))
    (hsym : ∀ n x, (Sig' n x)ᵀ = Sig' n x)
    {θhat : ∀ n, EuclideanSpace ℝ (Fin (k n)) → ℝ} (hT : ∀ n, Measurable (θhat n))
    {θ0 K : ℝ} {rate : ℕ → ℝ} (hK : 0 < K) (hrate : Tendsto rate atTop atTop)
    (hinfo : ∀ M > 0, ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      gInfo (Sig n) (Sig' n) x ≤ (1 + ε) * K * rate n + C)
    {c : ℝ} (hc : c < 1 / K) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ x ∈ Icc (-(M / √(rate n))) (M / √(rate n)),
      ENNReal.ofReal c < ENNReal.ofReal (rate n) *
        ∫⁻ y, ENNReal.ofReal ((θhat n y - θ0 - x) ^ 2) ∂(multivariateGaussian 0 (Sig n x)) := by
  have h := minimax_any (X := fun n => EuclideanSpace ℝ (Fin (k n))) (μ := fun _ => volume)
    (q := fun n => gq (Sig n)) (q' := fun n => gq' (Sig n) (Sig' n)) (θ0 := θ0) one_pos hK hrate
    (fun n => gaussCurve_densReg (hpd n) (hd n) (hc' n) (hsym n) 1) hT (fun M hM ε hε => by
      obtain ⟨C, hC⟩ := hinfo M hM ε hε
      exact ⟨C, hC.mono fun n hn x hx => by rw [gaussCurve_fisherInfo (hpd n) (hsym n)]; exact hn x hx⟩) hc
  refine h.mono fun M hM => hM.mono fun n ⟨x, hx, hlt⟩ => ⟨x, hx, ?_⟩
  rwa [riskE_gaussCurve (hpd n)] at hlt

end Curve

end AsymptoticStats.GaussSub
