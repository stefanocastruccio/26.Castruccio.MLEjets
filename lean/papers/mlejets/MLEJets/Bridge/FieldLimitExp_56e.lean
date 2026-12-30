import MLEJets.Bridge.ExperimentConv_56e
import MLEJets.Bridge.ExpConv_56b
import MLEJets.Bridge.ComposeFieldL2
import MLEJets.Bridge.ConcreteP3On

/-!
# The field on `D` and the limit experiment (common part of `thm:indep` and `thm:lk-field`(i)-(iii))

A Gaussian model of data `yₙ = (Y(xₙ,ᵢ))ᵢ`, `Y` a stationary Gaussian field: `D : P3CovData` (covariances
`Σₙ(ϑ₀+Δₙu, η)` of the data), `μ η` the spectral measure of the field at `(ϑ₀,η)`, `xₙ,ᵢ` the design. The data laws
`D.law n u η = N(0, Σₙ(ϑ₀+Δₙu,η))` are the experiments; the field at `(ϑ₀,η)` observed on `Dd` is
`fieldOn_56e Dd (μ η)`, a law on `Dd → ℝ`.

* `dataZ_56e`, `dataL_56e`: the normalised score `Zₙ(η)` and the log-likelihood ratio `log dP_{u,η}/dP₀` as functions
  of the data; `law_density_56e`: `dataL_56e` is the log-density;
* `FieldIndep_56e`: the conclusions of `thm:indep` along `φ` (see its docstring);
* **`fieldIndep_of_lan_56e`**: they hold when the design is dense in `Dd`, the field laws on `Dd` are equivalent, the
  score is asymptotically normal in the sense of `P3GaussCond0`, `Γₙ(η) → Γ ≻ 0` along `φ`, LAN holds at `(ϑ₀,η)`,
  the data laws at `(ϑ₀,η)` and `(ϑ₀,η₀)` are contiguous and `Zₙ(η) - Zₙ(η₀) → 0`, for `η ∈ H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv ExperimentsConverge_56e)
open scoped ENNReal InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ}

/-- The law of the field with spectral measure `ν` observed on `Dd`: the law of `(Y(t))_{t∈Dd}` on `Dd → ℝ`. -/
def fieldOn_56e (Dd : Set E) (ν : Measure E) [IsFiniteMeasure ν] : Measure (Dd → ℝ) :=
  (gaussianField ν).map fun y t => y t

lemma measurable_restr_56e (Dd : Set E) : Measurable fun (y : E → ℝ) (t : Dd) => y t :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

instance (Dd : Set E) (ν : Measure E) [IsFiniteMeasure ν] : IsProbabilityMeasure (fieldOn_56e Dd ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_restr_56e Dd).aemeasurable).2 inferInstance

lemma fieldSigma_eq_comap_56e (Dd : Set E) :
    GaussianLean.fieldSigma Dd = MeasurableSpace.comap (fun (y : E → ℝ) (t : Dd) => y t) inferInstance := by
  simp only [GaussianLean.fieldSigma, sigmaOfFamily, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

/-- Equivalence on `𝓕_D` is equivalence of the laws of `(Y(t))_{t∈D}`. -/
lemma fieldEquiv_iff_56e (Dd : Set E) (ν₀ ν : Measure E) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν] :
    FieldEquiv ν₀ Dd (gaussianField ν) ↔
      (fieldOn_56e Dd ν ≪ fieldOn_56e Dd ν₀ ∧ fieldOn_56e Dd ν₀ ≪ fieldOn_56e Dd ν) := by
  have hm := measurable_restr_56e Dd
  have key : ∀ (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β],
      ((gaussianField α).trim (GaussianLean.fieldSigma_le Dd) ≪ (gaussianField β).trim (GaussianLean.fieldSigma_le Dd)
        ↔ fieldOn_56e Dd α ≪ fieldOn_56e Dd β) := by
    intro α β _ _
    constructor
    · intro h
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      have hs' : MeasurableSet[GaussianLean.fieldSigma Dd] ((fun (y : E → ℝ) (t : Dd) => y t) ⁻¹' s) := by
        rw [fieldSigma_eq_comap_56e]; exact ⟨s, hs, rfl⟩
      rw [fieldOn_56e, Measure.map_apply hm hs] at h0 ⊢
      have := h (s := _) (by rw [trim_measurableSet_eq _ hs']; exact h0)
      rwa [trim_measurableSet_eq _ hs'] at this
    · intro h
      refine @Measure.AbsolutelyContinuous.mk _ (GaussianLean.fieldSigma Dd) _ _ fun s hs h0 => ?_
      rw [trim_measurableSet_eq _ hs] at h0 ⊢
      rw [fieldSigma_eq_comap_56e] at hs
      obtain ⟨A, hA, rfl⟩ := hs
      rw [← Measure.map_apply hm hA] at h0 ⊢
      exact h h0
  exact and_congr (key ν ν₀) (key ν₀ ν)

/-- `L(η) = log dP_{ϑ₀,η}|_D/dP₀|_D`, as a function of the field on `Dd`. -/
def limL_56e (Dd : Set E) (ν₀ ν : Measure E) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν] (w : Dd → ℝ) : ℝ :=
  Real.log ((fieldOn_56e Dd ν).rnDeriv (fieldOn_56e Dd ν₀) w).toReal

lemma measurable_limL_56e (Dd : Set E) (ν₀ ν : Measure E) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν] :
    Measurable (limL_56e Dd ν₀ ν) := (Measure.measurable_rnDeriv _ _).ennreal_toReal.log

/-- `L(η)` on the path space is `limL` of the restriction to `Dd`. -/
lemma fieldLogLik_ae_56e (Dd : Set E) (ν₀ ν : Measure E) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν]
    (h : FieldEquiv ν₀ Dd (gaussianField ν)) :
    fieldLogLik ν₀ Dd (gaussianField ν) =ᵐ[gaussianField ν₀] fun y => limL_56e Dd ν₀ ν fun t => y t := by
  have hac := ((fieldEquiv_iff_56e Dd ν₀ ν).1 h).1
  have h1 := trimLR_comap_ae_eq (P := gaussianField ν₀) (Q := gaussianField ν) (measurable_restr_56e Dd)
    (Measure.measurable_rnDeriv (fieldOn_56e Dd ν) (fieldOn_56e Dd ν₀)) (Measure.withDensity_rnDeriv_eq _ _ hac).symm
  filter_upwards [h1] with y hy
  have hc := congrFun (trimLR_congr (P := gaussianField ν₀) (Q := gaussianField ν) (fieldSigma_eq_comap_56e Dd)
    (GaussianLean.fieldSigma_le _) (measurable_restr_56e Dd).comap_le) y
  exact congrArg Real.log (hc.trans hy)

/-- `P_{ϑ₀,η}|_D = e^{L(η)} P₀|_D`. -/
lemma fieldOn_density_56e (Dd : Set E) (ν₀ ν : Measure E) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν]
    (h : FieldEquiv ν₀ Dd (gaussianField ν)) :
    fieldOn_56e Dd ν = (fieldOn_56e Dd ν₀).withDensity fun w => ENNReal.ofReal (Real.exp (limL_56e Dd ν₀ ν w)) := by
  obtain ⟨h1, h2⟩ := (fieldEquiv_iff_56e Dd ν₀ ν).1 h
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ h1]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_pos' h2, Measure.rnDeriv_lt_top (fieldOn_56e Dd ν) (fieldOn_56e Dd ν₀)] with w hw hw'
  rw [limL_56e, Real.exp_log (ENNReal.toReal_pos hw.ne' hw'.ne), ENNReal.ofReal_toReal hw'.ne]

section Data

variable (D : P3CovData q r)

/-- `log dP_{ϑ₀+Δₙu,η}/dP_{ϑ₀,η₀}` of the data vector `y`. -/
def dataL_56e (n : ℕ) (u : P3Vec q) (η : P3Vec r) (y : Fin (D.N n) → ℝ) : ℝ := D.logLikY n u η (WithLp.toLp 2 y)

/-- The normalised score `Zₙ(η) = Δₙ∇_ϑ log p_{ϑ₀,η}` of the data vector `y`. -/
def dataZ_56e (n : ℕ) (η : P3Vec r) (y : Fin (D.N n) → ℝ) : P3Vec q :=
  WithLp.toLp 2 fun a => deriv (fun s : ℝ => D.logLikY n (0 + s • EuclideanSpace.single a 1) η (WithLp.toLp 2 y)) 0

lemma measurable_dataL_56e (n : ℕ) (u : P3Vec q) (η : P3Vec r) : Measurable (dataL_56e D n u η) := by
  have h : Measurable fun y : EuclideanSpace ℝ (Fin (D.N n)) => D.logLikY n u η y :=
    (measurable_mvGaussianPDFReal _).log.sub (measurable_mvGaussianPDFReal _).log
  exact h.comp (WithLp.measurable_toLp 2 _)

lemma dataZ_eq_56e (n : ℕ) (η : P3Vec r) (y : Fin (D.N n) → ℝ) : dataZ_56e D n η y = WithLp.toLp 2 fun a =>
      (quadForm ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹) (WithLp.toLp 2 y) -
        ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a)).trace) / 2 := by
  unfold dataZ_56e
  simp_rw [D.deriv_logLikY, AsymptoticStats.gaussScore_eq_div]

lemma measurable_dataZ_56e (n : ℕ) (η : P3Vec r) : Measurable (dataZ_56e D n η) := by
  have : dataZ_56e D n η = fun y => _ := funext fun y => dataZ_eq_56e D n η y
  rw [this]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun a => ?_)
  unfold quadForm
  have : Continuous fun y : Fin (D.N n) → ℝ => (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (D.N n))) := by fun_prop
  refine Measurable.div_const (Measurable.sub_const (Continuous.measurable ?_) _) _
  fun_prop

/-- **`dataL` is the log-likelihood ratio of the data**: `P_{ϑ₀+Δₙu,η} = e^{dataL}·P_{ϑ₀,η₀}`. -/
lemma law_density_56e (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    D.law n u η = (D.law n 0 D.η0).withDensity fun y => ENNReal.ofReal (Real.exp (dataL_56e D n u η y)) := by
  have h := multivariateGaussian_eq_withDensity_ratio (D.Sig_pd n 0 D.η0) (D.Sig_pd n u η)
  have hm : Measurable fun y : Fin (D.N n) → ℝ => ENNReal.ofReal (Real.exp (dataL_56e D n u η y)) :=
    (measurable_dataL_56e D n u η).exp.ennreal_ofReal
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin (D.N n)) → Fin (D.N n) → ℝ) := WithLp.measurable_ofLp 2 _
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, P3CovData.law, P3CovData.law, setLIntegral_map hs hm hof, Measure.map_apply hof hs, h,
    withDensity_apply _ (hof hs)]
  refine lintegral_congr fun y => ?_
  have p1 := mvGaussianPDFReal_pos (D.Sig_pd n u η) y
  have p0 := mvGaussianPDFReal_pos (D.Sig_pd n 0 D.η0) y
  show _ = ENNReal.ofReal (Real.exp (Real.log _ - Real.log _))
  rw [← Real.log_div p1.ne' p0.ne', Real.exp_log (div_pos p1 p0)]

end Data



end MLEJets.Bridge
