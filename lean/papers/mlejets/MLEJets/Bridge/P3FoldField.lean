import MLEJets.Bridge.P3FoldCovAB
import MLEJets.Bridge.ConcreteP3On
import GaussianLean.GaussianFields.FieldMarginal
import GaussianLean.Traces.GramFoldingEq
import GaussianLean.GaussianFields.RestrictionLRMap
import MLEJets.Bridge.IdentifyField

/-!
# The folded grid model realized by the stationary field on `ℝ^d`

The folded model `P3FoldModelAB` has data covariances `Σₙ(0,η) = Σ[1_{C_h}(f_{ϑ₀,η})_h]` (the folded spectral
density on `C_h`). These are the covariances of the values on the grid `hₙℤ^d` of the stationary Gaussian field with
spectral density `f_{ϑ₀,η}` (`eq:form`): here the data sequence of the folded model is **realized by one field**:

* `fieldMeas η`: the spectral measure `f_{ϑ₀,η}(ω)dω` on `E = ℝ^d` (finite by Assumption A);
* `Sig_zero_eq_spectralCov`: `Σₙ(0,η)ᵢⱼ = ∫cos⟨ω, xᵢ - xⱼ⟩ f_{ϑ₀,η}(ω)dω` for the grid points `xᵢ = hₙmᵢ`
  (`GaussianLean.integral_cos_mul_eq_foldSum`);
* `fieldRealization`: the realization `Ω = (E → ℝ)`, `Q η = gaussianField (fieldMeas η)`, `yₙ = (Y(xₙ,ᵢ))ᵢ`
  (`GaussianLean.map_eval_gaussianField`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid Set
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

/-- The spectral density at `(ϑ₀, η)` (with `η` sent to `η₀` outside `Θ'`), as a function on `E`. -/
noncomputable def fieldDens (η : P3Vec r) (ω : E) : ℝ := M.fθ (M.ϑ0, M.ηs η) (WithLp.ofLp ω)

/-- **The spectral measure of the field at `(ϑ₀, η)`**: `f_{ϑ₀,η}(ω)dω` on `E`. -/
noncomputable def fieldMeas (η : P3Vec r) : Measure E :=
  volume.withDensity fun ω => ENNReal.ofReal (M.fieldDens η ω)

lemma fieldDens_nonneg (η : P3Vec r) (ω : E) : 0 ≤ M.fieldDens η ω := M.f_nonneg (M.base_mem η) _

lemma measurable_fieldDens (η : P3Vec r) : Measurable (M.fieldDens η) :=
  (M.fθ_meas _ (M.base_mem η)).comp (PiLp.continuous_ofLp 2 _).measurable

/-- `f_{ϑ₀,η}` is integrable on `ℝ^d` (Assumption A, `s > d`). -/
lemma integrable_fθ_base (η : P3Vec r) : Integrable (M.fθ (M.ϑ0, M.ηs η)) := by
  have hs : ((Module.finrank ℝ (Fin d → ℝ) : ℕ) : ℝ) < M.s := by
    rw [Module.finrank_fin_fun]; exact M.hAB.s_gt
  refine ((integrable_one_add_norm (μ := (volume : Measure (Fin d → ℝ))) hs).const_mul M.C).mono'
    (M.fθ_meas _ (M.base_mem η)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]; exact M.abs_f_le (M.base_mem η) ξ

lemma integrable_fieldDens (η : P3Vec r) : Integrable (M.fieldDens η) :=
  (PiLp.volume_preserving_ofLp (ι := Fin d)).integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
    |>.2 (M.integrable_fθ_base η)

instance isFiniteMeasure_fieldMeas (η : P3Vec r) : IsFiniteMeasure (M.fieldMeas η) :=
  isFiniteMeasure_withDensity_ofReal (M.integrable_fieldDens η).2

/-- The covariance of the field: `K(v) = ∫ cos⟨ω,v⟩ f_{ϑ₀,η}(ω) dω`, computed on `ℝ^d` (`Fin d → ℝ`). -/
lemma spectralCov_fieldMeas (η : P3Vec r) (v : E) :
    spectralCov (M.fieldMeas η) v =
      ∫ ξ : Fin d → ℝ, cos (∑ j, ξ j * WithLp.ofLp v j) * M.fθ (M.ϑ0, M.ηs η) ξ := by
  rw [spectralCov, fieldMeas, integral_withDensity_eq_integral_toReal_smul₀
    (M.measurable_fieldDens η).ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : ∀ ω : E, (ENNReal.ofReal (M.fieldDens η ω)).toReal • cos ⟪ω, v⟫_ℝ =
      cos (∑ j, WithLp.ofLp ω j * WithLp.ofLp v j) * M.fθ (M.ϑ0, M.ηs η) (WithLp.ofLp ω) := by
    intro ω
    rw [ENNReal.toReal_ofReal (M.fieldDens_nonneg η ω), smul_eq_mul, mul_comm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, fieldDens]
    congr 2
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [e]
  exact (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding (fun ξ => cos (∑ j, ξ j * WithLp.ofLp v j) * M.fθ (M.ϑ0, M.ηs η) ξ)

end P3FoldModelAB

end MLEJets.Bridge

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Metric GaussianLean GaussianLean.Skeleton GaussianLean.TaperGrid Set
open scoped InnerProductSpace ENNReal

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

lemma ptS_zero_eq (n : ℕ) (η : P3Vec r) : M.ptS n 0 η = (M.ϑ0, M.ηs η) := by
  unfold ptS; rw [M.pt_zero, ite_eq_left (M.base_mem η)]

/-- **The folded covariance is the covariance of the field on the grid** (`eq:form`):
`Σₙ(0,η)ᵢⱼ = K_{ϑ₀,η}(xₙ,ᵢ - xₙ,ⱼ)`, `K = spectralCov (fieldMeas η)`. -/
theorem Sig_zero_eq_spectralCov (n : ℕ) (η : P3Vec r) (i j : Fin (M.N n)) :
    M.toFoldCov.toCovData.Sig n 0 η i j =
      spectralCov (M.fieldMeas η) (M.toFoldCov.x n i - M.toFoldCov.x n j) := by
  rw [spectralCov_fieldMeas]
  set g := M.fθ (M.ϑ0, M.ηs η)
  set h := M.h n
  set v := M.toFoldCov.x n i - M.toFoldCov.x n j
  have hh : 0 < h := M.hh n
  have hp := M.base_mem η
  have hint : IntegrableOn (foldSum h g) (ccell h) := by
    have h1 := M.integrableOn_foldE hp n
    rw [← (PiLp.volume_preserving_ofLp (ι := Fin d)).integrableOn_comp_preimage
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
    exact h1
  have hz : ∀ k, ∃ m : ℤ, WithLp.ofLp v k = h * m := fun k =>
    ⟨M.m n i k - M.m n j k, by
      simp only [v, P3FoldModelAB.toFoldCov, GaussianLean.Poisson.zE, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, GaussianLean.Poisson.zvec_apply]
      push_cast; ring⟩
  rw [integral_cos_mul_eq_foldSum hh (M.integrable_fθ_base η) (M.fθ_meas _ hp) (M.f_nonneg hp)
    (summable_fold_of_le hh M.hAB.s_gt (M.f_nonneg hp) ((M.sup_bounds hp).2)) hint hz]
  show ∫ ω : E, cos ⟪ω, v⟫_ℝ * (Ch h).indicator (foldE h (M.fθ (M.ptS n 0 η))) ω = _
  rw [M.ptS_zero_eq, ← integral_indicator (measurableSet_ccell h)]
  have e : ∀ ω : E, cos ⟪ω, v⟫_ℝ * (Ch h).indicator (foldE h g) ω =
      (ccell h).indicator (fun ξ => cos (∑ k, ξ k * WithLp.ofLp v k) * foldSum h g ξ) (WithLp.ofLp ω) := by
    intro ω
    have hc : cos ⟪ω, v⟫_ℝ = cos (∑ k, WithLp.ofLp ω k * WithLp.ofLp v k) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      exact congrArg cos (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    by_cases hω : ω ∈ (Ch h : Set E)
    · have hω' : WithLp.ofLp ω ∈ ccell h := hω
      rw [indicator_of_mem hω, indicator_of_mem hω', hc]; rfl
    · have hω' : WithLp.ofLp ω ∉ ccell h := hω
      rw [indicator_of_notMem hω, indicator_of_notMem hω', mul_zero]
  refine (integral_congr_ae (Eventually.of_forall e)).trans ?_
  exact (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding _

/-- **The folded model realized by the field**: `Ω = (E → ℝ)`, `Q η = gaussianField (fieldMeas η)` (the stationary
Gaussian field with spectral density `f_{ϑ₀,η}`), `yₙ = (Y(xₙ,ᵢ))ᵢ` (the field on the grid `hₙℤ^d ∩ D`). -/
noncomputable def fieldRealization : M.toFoldCov.toCovData.Realization where
  Ω := E → ℝ
  y n x := fun i => x (M.toFoldCov.x n i)
  y_meas n := measurable_pi_iff.2 fun i => measurable_pi_apply _
  Q η := ⟨gaussianField (M.fieldMeas η), inferInstance⟩
  law n η := map_eval_gaussianField (M.fieldMeas η) (M.toFoldCov.x n)
    (M.toFoldCov.toCovData.Sig_pd n 0 η).posSemidef (fun i j => M.Sig_zero_eq_spectralCov n η i j)

/-- The model on the field realization, with atoms `A`. -/
noncomputable abbrev fieldModel (A : P3Atoms q r M.N) : P3Model q r :=
  P3CovData.toModelOn M.fieldRealization A

variable (A : P3Atoms q r M.N)

lemma fieldModel_QM (η : P3Vec r) : (M.fieldModel A).QM η = gaussianField (M.fieldMeas η) := rfl

lemma p3FieldLaw_fieldModel (η : P3Vec r) :
    p3FieldLaw (M.fieldModel A) (fun ω => ω) η = gaussianField (M.fieldMeas η) := by
  show ((M.fieldModel A).QM η).map (fun ω => ω) = _
  rw [fieldModel_QM]; exact Measure.map_id

/-- **The structural link `P3IsFieldModel`** for the folded model on the field realization: the field has law
`gaussianField (fieldMeas η₀)` at the truth, the data are its values on the grid, and the log-likelihood ratio of the
data `Lₙ(0,η)` is the log Radon–Nikodym derivative of the field laws on `σ(Y(xₙ,ᵢ) : i)`. -/
theorem isFieldModel :
    P3IsFieldModel (M.fieldMeas M.η0) (M.fieldModel A) (fun ω => ω) (fun n => M.toFoldCov.x n) where
  Y_meas := measurable_id
  law0 := by
    show (gaussianField (M.fieldMeas M.η0)).map (fun ω => ω) = _
    exact Measure.map_id
  data_eq _ _ := rfl
  L_eq n η := by
    set D := M.toFoldCov.toCovData
    set t : Fin (D.N n) → E := M.toFoldCov.x n
    set f : (E → ℝ) → EuclideanSpace ℝ (Fin (D.N n)) := fun x => WithLp.toLp 2 (fun i => x (t i)) with hfdef
    have hf : Measurable f := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    have hσ : GaussianLean.fieldSigma (fieldDesign t : Set E) = MeasurableSpace.comap f inferInstance := by
      have e1 : (fieldDesign t : Set E) = Set.range t := by
        simp [fieldDesign, Finset.coe_image, Set.image_univ]
      rw [e1, fieldSigma_range_eq_comap, hfdef, WithLp.measurableSpace, MeasurableSpace.comap_comp]
      rfl
    have hS0 := D.Sig_pd n 0 M.η0
    have hS1 := D.Sig_pd n 0 η
    have hmapf : ∀ η', (gaussianField (M.fieldMeas η')).map f = ProbabilityTheory.multivariateGaussian 0 (D.Sig n 0 η') := by
      intro η'
      have hl := map_eval_gaussianField (M.fieldMeas η') t (D.Sig_pd n 0 η').posSemidef
        (fun i j => M.Sig_zero_eq_spectralCov n η' i j)
      have hm : Measurable fun (x : E → ℝ) (i : Fin (D.N n)) => x (t i) :=
        measurable_pi_iff.2 fun i => measurable_pi_apply _
      calc (gaussianField (M.fieldMeas η')).map f
          = ((gaussianField (M.fieldMeas η')).map fun (x : E → ℝ) (i : Fin (D.N n)) => x (t i)).map
              (WithLp.toLp 2) := (Measure.map_map (WithLp.measurable_toLp 2 _) hm).symm
        _ = ((ProbabilityTheory.multivariateGaussian 0 (D.Sig n 0 η')).map WithLp.ofLp).map (WithLp.toLp 2) := by
              rw [hl]
        _ = _ := by
              rw [Measure.map_map (WithLp.measurable_toLp 2 _) (WithLp.measurable_ofLp 2 _)]
              exact Measure.map_id
    set ρ : EuclideanSpace ℝ (Fin (D.N n)) → ℝ≥0∞ := fun y => ENNReal.ofReal
      (GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 η) y / GaussianLean.Density.mvGaussianPDFReal (D.Sig n 0 M.η0) y)
    have hρ : Measurable ρ := ((GaussianLean.Density.measurable_mvGaussianPDFReal _).div
      (GaussianLean.Density.measurable_mvGaussianPDFReal _)).ennreal_ofReal
    have hQ : (gaussianField (M.fieldMeas η)).map f = ((gaussianField (M.fieldMeas M.η0)).map f).withDensity ρ := by
      rw [hmapf, hmapf]; exact GaussianLean.Density.multivariateGaussian_eq_withDensity_ratio hS0 hS1
    have hae := trimLR_comap_ae_eq (P := gaussianField (M.fieldMeas M.η0)) hf hρ hQ
    have hηs : M.ηs M.η0 = M.η0 := by unfold P3FoldModelAB.ηs; rw [ite_eq_left M.mem0]
    show (fun ω => (M.fieldModel A).L n 0 η ω) =ᵐ[gaussianField (M.fieldMeas M.η0)] _
    filter_upwards [hae] with x hx
    have hc := congrFun (trimLR_congr (P := gaussianField (M.fieldMeas M.η0)) (Q := gaussianField (M.fieldMeas η))
      hσ (GaussianLean.fieldSigma_le _) hf.comap_le) x
    have key : (M.fieldModel A).L n 0 η x = Real.log ((ρ (f x)).toReal) := by
      rw [ENNReal.toReal_ofReal
        (div_nonneg (GaussianLean.Density.mvGaussianPDFReal_pos hS1 _).le
          (GaussianLean.Density.mvGaussianPDFReal_pos hS0 _).le),
        Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos hS1 _).ne'
          (GaussianLean.Density.mvGaussianPDFReal_pos hS0 _).ne']
      rfl
    rw [key]
    show _ = Real.log (trimLR _ _ _ x)
    rw [p3FieldLaw_fieldModel]
    exact congrArg Real.log (hc.trans hx).symm

end P3FoldModelAB

end MLEJets.Bridge
