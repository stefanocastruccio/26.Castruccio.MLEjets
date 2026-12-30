import MLEJets.Bridge.P3FoldField

/-!
# Field realization of a folded covariance model from its zero-slice spectral densities

General version of `P3FoldModelAB.fieldRealization` / `isFieldModel` (`P3FoldField`): for any folded covariance data
`C : P3FoldCov` whose densities at `u = 0` are the folds `foldSum h (g η)` of spectral densities `g η` on `ℝ^d`
(nonnegative, measurable, `g η ≤ C_η(1+|ξ|)^{-s}` with `s > d`) and whose design points lie on the grid `hₙℤ^d`:

* `fieldMeasOf g η = g η (ξ) dξ`, `Sig_zero_eq_spectralCovOf`: `Σₙ(0,η)ᵢⱼ = ∫cos⟨ξ,xᵢ-xⱼ⟩ g η(ξ)dξ`;
* `fieldRealizationOf`: the data realised by the stationary Gaussian field with spectral measure `fieldMeasOf g η`;
* **`isFieldModelOf`**: the structural link `P3IsFieldModel` (data = field on the grid, `Lₙ(0,η)` = log
  Radon–Nikodym derivative of the field laws on `σ(Y(xₙ,ᵢ))`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid Set
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldCov

/-- **Spectral densities of the zero slice of a folded covariance model**: `F n 0 η = (g η)_h` on the cell, with
`g η ≥ 0` measurable and `g η ≤ C_η(1+|ξ|)^{-s}`, `s > d`; the design points lie on `hₙℤ^d`. -/
structure FieldDensOf (C : P3FoldCov q r d) (g : P3Vec r → (Fin d → ℝ) → ℝ) : Prop where
  hpos : ∀ n, 0 < C.h n
  g_nonneg : ∀ η ξ, 0 ≤ g η ξ
  g_meas : ∀ η, Measurable (g η)
  decay : ∃ s : ℝ, (d : ℝ) < s ∧ ∀ η, ∃ K : ℝ, ∀ ξ, g η ξ ≤ K * (1 + ‖ξ‖) ^ (-s)
  F0 : ∀ n η, ∀ ω ∈ (Ch (C.h n) : Set E), C.F n 0 η ω = foldSum (C.h n) (g η) (WithLp.ofLp ω)
  grid : ∀ n i, ∃ k : Fin d → ℤ, C.x n i = C.h n • GaussianLean.Poisson.zE k

variable {C : P3FoldCov q r d} {g : P3Vec r → (Fin d → ℝ) → ℝ}

/-- The spectral measure `g η (ξ) dξ` on `E`. -/
noncomputable def fieldMeasOf (g : P3Vec r → (Fin d → ℝ) → ℝ) (η : P3Vec r) : Measure E :=
  volume.withDensity fun ω => ENNReal.ofReal (g η (WithLp.ofLp ω))

lemma FieldDensOf.integrable (hg : C.FieldDensOf g) (η : P3Vec r) : Integrable (g η) := by
  obtain ⟨s, hs, hK⟩ := hg.decay
  obtain ⟨K, hKb⟩ := hK η
  have hs' : ((Module.finrank ℝ (Fin d → ℝ) : ℕ) : ℝ) < s := by rw [Module.finrank_fin_fun]; exact hs
  refine ((integrable_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) hs').const_mul K).mono'
    (hg.g_meas η).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hg.g_nonneg η ξ)]; exact hKb ξ

lemma FieldDensOf.integrable_E (hg : C.FieldDensOf g) (η : P3Vec r) :
    Integrable (fun ω : E => g η (WithLp.ofLp ω)) :=
  (PiLp.volume_preserving_ofLp (ι := Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.2 (hg.integrable η)

theorem isFiniteMeasure_fieldMeasOf (hg : C.FieldDensOf g) (η : P3Vec r) : IsFiniteMeasure (fieldMeasOf g η) :=
  isFiniteMeasure_withDensity_ofReal (hg.integrable_E η).2

lemma spectralCov_fieldMeasOf (hg : C.FieldDensOf g) (η : P3Vec r) (v : E) :
    spectralCov (fieldMeasOf g η) v = ∫ ξ : Fin d → ℝ, cos (∑ j, ξ j * WithLp.ofLp v j) * g η ξ := by
  have hm : Measurable fun ω : E => g η (WithLp.ofLp ω) :=
    (hg.g_meas η).comp (PiLp.continuous_ofLp 2 _).measurable
  rw [spectralCov, fieldMeasOf, integral_withDensity_eq_integral_toReal_smul₀
    hm.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : ∀ ω : E, (ENNReal.ofReal (g η (WithLp.ofLp ω))).toReal • cos ⟪ω, v⟫_ℝ =
      cos (∑ j, WithLp.ofLp ω j * WithLp.ofLp v j) * g η (WithLp.ofLp ω) := by
    intro ω
    rw [ENNReal.toReal_ofReal (hg.g_nonneg η _), smul_eq_mul, mul_comm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 2
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [e]
  exact (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    (fun ξ => cos (∑ j, ξ j * WithLp.ofLp v j) * g η ξ)

/-- **The folded covariance at `u = 0` is the covariance of the field on the grid**. -/
theorem Sig_zero_eq_spectralCovOf (hg : C.FieldDensOf g) (n : ℕ) (η : P3Vec r) (i j : Fin (C.N n)) :
    C.toCovData.Sig n 0 η i j = spectralCov (fieldMeasOf g η) (C.x n i - C.x n j) := by
  rw [spectralCov_fieldMeasOf hg]
  set h := C.h n
  set v := C.x n i - C.x n j
  have hh : 0 < h := hg.hpos n
  obtain ⟨s, hs, hK⟩ := hg.decay
  obtain ⟨K, hKb⟩ := hK η
  have hcongr : EqOn (C.F n 0 η) (fun ω : E => foldSum h (g η) (WithLp.ofLp ω)) (Ch h : Set E) :=
    fun ω hω => hg.F0 n η ω hω
  have hint : IntegrableOn (foldSum h (g η)) (ccell h) := by
    have h1 : IntegrableOn (fun ω : E => foldSum h (g η) (WithLp.ofLp ω)) (Ch h : Set E) :=
      (C.F_int n 0 η).congr_fun hcongr (measurableSet_Ch h)
    rw [← (PiLp.volume_preserving_ofLp (ι := Fin d)).integrableOn_comp_preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
    exact h1
  have hz : ∀ k, ∃ m : ℤ, WithLp.ofLp v k = h * m := fun k => by
    obtain ⟨ki, hki⟩ := hg.grid n i
    obtain ⟨kj, hkj⟩ := hg.grid n j
    refine ⟨ki k - kj k, ?_⟩
    simp only [v, hki, hkj, GaussianLean.Poisson.zE, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, GaussianLean.Poisson.zvec_apply]
    push_cast; ring
  rw [integral_cos_mul_eq_foldSum hh (hg.integrable η) (hg.g_meas η) (hg.g_nonneg η)
    (summable_fold_of_le hh hs (hg.g_nonneg η) hKb) hint hz]
  show ∫ ω : E, cos ⟪ω, v⟫_ℝ * (Ch h : Set E).indicator (C.F n 0 η) ω = _
  have e : ∀ ω : E, cos ⟪ω, v⟫_ℝ * (Ch h : Set E).indicator (C.F n 0 η) ω =
      (ccell h).indicator (fun ξ => cos (∑ k, ξ k * WithLp.ofLp v k) * foldSum h (g η) ξ) (WithLp.ofLp ω) := by
    intro ω
    have hc : cos ⟪ω, v⟫_ℝ = cos (∑ k, WithLp.ofLp ω k * WithLp.ofLp v k) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      exact congrArg cos (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    by_cases hω : ω ∈ (Ch h : Set E)
    · have hω' : WithLp.ofLp ω ∈ ccell h := hω
      rw [indicator_of_mem hω, indicator_of_mem hω', hc, hg.F0 n η ω hω]
    · have hω' : WithLp.ofLp ω ∉ ccell h := hω
      rw [indicator_of_notMem hω, indicator_of_notMem hω', mul_zero]
  rw [← integral_indicator (measurableSet_ccell h)]
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  exact (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding _

variable [hfin : ∀ η, IsFiniteMeasure (fieldMeasOf g η)]

/-- **The folded model realised by the field**: `Ω = (E → ℝ)`, `Q η = gaussianField (fieldMeasOf g η)`,
`yₙ = (Y(xₙ,ᵢ))ᵢ`. -/
noncomputable def fieldRealizationOf (hg : C.FieldDensOf g) : C.toCovData.Realization where
  Ω := E → ℝ
  y n x := fun i => x (C.x n i)
  y_meas n := measurable_pi_iff.2 fun i => measurable_pi_apply _
  Q η := ⟨gaussianField (fieldMeasOf g η), inferInstance⟩
  law n η := map_eval_gaussianField (fieldMeasOf g η) (C.x n)
    (C.toCovData.Sig_pd n 0 η).posSemidef (fun i j => Sig_zero_eq_spectralCovOf hg n η i j)

/-- The model on the field realization, with atoms `A`. -/
noncomputable abbrev fieldModelOf (hg : C.FieldDensOf g) (A : P3Atoms q r C.N) : P3Model q r :=
  P3CovData.toModelOn (fieldRealizationOf hg) A

lemma fieldModelOf_QM (hg : C.FieldDensOf g) (A : P3Atoms q r C.N) (η : P3Vec r) :
    (fieldModelOf hg A).QM η = gaussianField (fieldMeasOf g η) := rfl

lemma p3FieldLaw_fieldModelOf (hg : C.FieldDensOf g) (A : P3Atoms q r C.N) (η : P3Vec r) :
    p3FieldLaw (fieldModelOf hg A) (fun ω => ω) η = gaussianField (fieldMeasOf g η) := by
  show ((fieldModelOf hg A).QM η).map (fun ω => ω) = _
  rw [fieldModelOf_QM]; exact Measure.map_id

/-- **The structural link `P3IsFieldModel`** for a folded model realised by its zero-slice field. -/
theorem isFieldModelOf (hg : C.FieldDensOf g) (A : P3Atoms q r C.N) :
    P3IsFieldModel (fieldMeasOf g C.η0) (fieldModelOf hg A) (fun ω => ω) (fun n => C.x n) where
  Y_meas := measurable_id
  law0 := by
    show (gaussianField (fieldMeasOf g C.η0)).map (fun ω => ω) = _
    exact Measure.map_id
  data_eq _ _ := rfl
  L_eq n η := by
    set D := C.toCovData
    set t : Fin (D.N n) → E := C.x n
    set f : (E → ℝ) → EuclideanSpace ℝ (Fin (D.N n)) := fun x => WithLp.toLp 2 (fun i => x (t i)) with hfdef
    have hf : Measurable f := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    have hσ : GaussianLean.fieldSigma (fieldDesign t : Set E) = MeasurableSpace.comap f inferInstance := by
      have e1 : (fieldDesign t : Set E) = Set.range t := by
        simp [fieldDesign, Finset.coe_image, Set.image_univ]
      rw [e1, fieldSigma_range_eq_comap, hfdef, WithLp.measurableSpace, MeasurableSpace.comap_comp]
      rfl
    have hS0 := D.Sig_pd n 0 C.η0
    have hS1 := D.Sig_pd n 0 η
    have hmapf : ∀ η', (gaussianField (fieldMeasOf g η')).map f =
        ProbabilityTheory.multivariateGaussian 0 (D.Sig n 0 η') := by
      intro η'
      have hl := map_eval_gaussianField (fieldMeasOf g η') t (D.Sig_pd n 0 η').posSemidef
        (fun i j => Sig_zero_eq_spectralCovOf hg n η' i j)
      have hm : Measurable fun (x : E → ℝ) (i : Fin (D.N n)) => x (t i) :=
        measurable_pi_iff.2 fun i => measurable_pi_apply _
      calc (gaussianField (fieldMeasOf g η')).map f
          = ((gaussianField (fieldMeasOf g η')).map fun (x : E → ℝ) (i : Fin (D.N n)) => x (t i)).map
              (WithLp.toLp 2) := (Measure.map_map (WithLp.measurable_toLp 2 _) hm).symm
        _ = ((ProbabilityTheory.multivariateGaussian 0 (D.Sig n 0 η')).map WithLp.ofLp).map (WithLp.toLp 2) := by
              rw [hl]
        _ = _ := by
              rw [Measure.map_map (WithLp.measurable_toLp 2 _) (WithLp.measurable_ofLp 2 _)]
              exact Measure.map_id
    set ρ : EuclideanSpace ℝ (Fin (D.N n)) → ℝ≥0∞ := fun y => ENNReal.ofReal
      (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 η) y / GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 C.η0) y)
    have hρ : Measurable ρ := ((GaussianLean.Density.measurable_mvGaussianPDFReal _).div
      (GaussianLean.Density.measurable_mvGaussianPDFReal _)).ennreal_ofReal
    have hQ : (gaussianField (fieldMeasOf g η)).map f =
        ((gaussianField (fieldMeasOf g C.η0)).map f).withDensity ρ := by
      rw [hmapf, hmapf]; exact GaussianLean.Density.multivariateGaussian_eq_withDensity_ratio hS0 hS1
    have hae := trimLR_comap_ae_eq (P := gaussianField (fieldMeasOf g C.η0)) hf hρ hQ
    show (fun ω => (fieldModelOf hg A).L n 0 η ω) =ᵐ[gaussianField (fieldMeasOf g C.η0)] _
    filter_upwards [hae] with x hx
    have hc := congrFun (trimLR_congr (P := gaussianField (fieldMeasOf g C.η0))
      (Q := gaussianField (fieldMeasOf g η)) hσ (GaussianLean.fieldSigma_le _) hf.comap_le) x
    have key : (fieldModelOf hg A).L n 0 η x = Real.log ((ρ (f x)).toReal) := by
      rw [ENNReal.toReal_ofReal
        (div_nonneg (GaussianLean.Density.mvGaussianPDFReal_pos hS1 _).le
          (GaussianLean.Density.mvGaussianPDFReal_pos hS0 _).le),
        Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos hS1 _).ne'
          (GaussianLean.Density.mvGaussianPDFReal_pos hS0 _).ne']
      rfl
    rw [key]
    show _ = Real.log (trimLR _ _ _ x)
    rw [p3FieldLaw_fieldModelOf]
    exact congrArg Real.log (hc.trans hx).symm

end P3FoldCov

end MLEJets.Bridge
