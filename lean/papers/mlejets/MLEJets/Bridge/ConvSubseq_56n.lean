import AsymptoticStats.Efficiency
import AsymptoticStats.WeakConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory AsymptoticStats
open scoped ENNReal
/-- `LocalMinimaxConv` along every subsequence and a tight central sequence give the convolution theorem for EVERY regular
estimator: the joint convergence asked by `LocalMinimaxConv` is not needed. Usable for every row that uses `LamAt`. -/
theorem conv_of_subseq {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n)} [∀ h n, IsProbabilityMeasure (Q h n)] (hQ0 : ∀ n, Q 0 n = P n)
    {Z : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)} (hZ : ∀ n, AEMeasurable (Z n) (P n)) (hZb : BddP P (fun n ω => ‖Z n ω‖))
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hL : ∀ φ : ℕ → ℕ, StrictMono φ → LocalMinimaxConv (Ω := fun k => Ω (φ k)) (fun k => P (φ k)) (fun h k => Q h (φ k)) (fun k => Z (φ k)) Γ)
    (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (L : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure L]
    (hreg : IsRegularEst Q T L) :
    ∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧ L = multivariateGaussian 0 Γ⁻¹ ∗ M := by
  have h0 : TendstoInDistribution (fun n ω => T n ω - 0) atTop id P L := by
    have h := hreg 0
    refine ⟨fun n => hQ0 n ▸ h.forall_aemeasurable n, h.aemeasurable_limit, ?_⟩
    refine h.tendsto.congr fun n => Subtype.ext ?_
    show (Q 0 n).map _ = (P n).map _
    rw [hQ0 n]
  have hT : ∀ n, AEMeasurable (T n) (P n) := fun n => by simpa using h0.forall_aemeasurable n
  have hTb : BddP P (fun n y => ‖T n y‖) := by simpa using bddP_norm_of_tendstoInDistribution h0
  have hTm : ∀ n, AEMeasurable (fun y => (T n y, Z n y)) (P n) := fun n => (hT n).prodMk (hZ n)
  have hpr : ∀ n, IsProbabilityMeasure ((P n).map fun y => (T n y, Z n y)) :=
    fun n => (Measure.isProbabilityMeasure_map_iff (hTm n)).2 inferInstance
  let ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) := fun n => ⟨_, hpr n⟩
  have htight : IsTightMeasureSet (Set.range fun n => (P n).map fun y => (T n y, Z n y)) := by
    refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
    obtain ⟨K1, h1⟩ := hTb (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨K2, h2⟩ := hZb (ε / 2) (ENNReal.half_pos hε.ne')
    filter_upwards [eventually_ge_atTop (max K1 K2)] with R hR
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h1, h2] with n a b
    rw [Measure.map_apply_of_aemeasurable (hTm n) (measurableSet_lt measurable_const measurable_norm)]
    refine (measure_mono (t := {y | K1 < |‖T n y‖|} ∪ {y | K2 < |‖Z n y‖|}) fun y hy => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add a b).trans_eq (ENNReal.add_halves ε)))
    have hy' : R < ‖(T n y, Z n y)‖ := hy
    rw [Prod.norm_def, lt_max_iff] at hy'
    rcases hy' with h3 | h3
    · left; show K1 < |‖T n y‖|; rw [abs_norm]; exact ((le_max_left _ _).trans hR).trans_lt h3
    · right; show K2 < |‖Z n y‖|; rw [abs_norm]; exact ((le_max_right _ _).trans hR).trans_lt h3
  have hcpt := isCompact_closure_of_isTightMeasureSet (S := Set.range ν) (by
    refine htight.subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩)
  obtain ⟨J, -, φ, hφ, hJ⟩ := hcpt.tendsto_subseq (x := ν) (fun n => subset_closure ⟨n, rfl⟩)
  refine (hL φ hφ (fun k => T (φ k)) L (fun u => ?_) (J : Measure _) ⟨fun k => hTm (φ k), aemeasurable_id, ?_⟩).1
  · have h1 := hreg u
    exact ⟨fun k => h1.forall_aemeasurable (φ k), h1.aemeasurable_limit, h1.tendsto.comp hφ.tendsto_atTop⟩
  · have e : ((J : Measure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))).map id).toProbabilityMeasure = J :=
      Subtype.ext Measure.map_id
    rw [e]
    exact hJ.congr fun k => Subtype.ext rfl
