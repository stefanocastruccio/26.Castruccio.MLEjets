import MLEJets.GaussianB
import AsymptoticStats.Rates.Slutsky

/-!
# `thm:efficiency`(b), last sentence: standard errors from the information at the estimate, nominal coverage

Paper `sections/efficiency.tex`, `thm:efficiency`(b): "Standard errors from the Fisher information at the estimate are
asymptotically correct, so the confidence intervals have the nominal coverage."

General `P3Model` statements (any model with the uniform information approximation `InfoUnif η*`):

* `continuousAt_inv_apply`: `G ↦ (G⁻¹)ᵢⱼ` is continuous at every invertible matrix.
* **`P3Model.tendstoInProb_info_at`**: if `Tₙ = O_P(1)` under `P_{ϑ₀,η}`, `InfoUnif η*` and `Γₙ(η₀) → Γ`, then
  `φ(Δₙ Iₙ(Tₙ,η*) Δₙ) → φ(Γ)` in `P_{ϑ₀,η}`-probability for every `φ` continuous at `Γ` (so the normalised
  information at the estimate is consistent, entrywise).
* **`P3Model.studentized_coverage`**: if moreover `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (`Γ` positive definite), then for
  every coordinate `a`, with the standard error `ŝₙ = ((ΔₙIₙ(Tₙ,η*)Δₙ)⁻¹)_{aa}^{1/2}` (in local coordinates: in the
  original ones it is `((Iₙ(ϑ̂ₙ,η*))⁻¹)_{aa}^{1/2} = Δₙ,ₐ ŝₙ` and `ϑ̂ₙ,ₐ - ϑ₀,ₐ = Δₙ,ₐ Tₙ,ₐ`):
  (i) `ŝₙ → ((Γ⁻¹)_{aa})^{1/2}` in probability (the standard error is asymptotically correct);
  (ii) when `ŝₙ` is measurable, `Tₙ,ₐ / ŝₙ ⇒ N(0,1)` and, for every `z`,
  `P_{ϑ₀,η}(|Tₙ,ₐ| ≤ z ŝₙ) → N(0,1)([-z,z])`: the interval `ϑ̂ₙ,ₐ ± z·se` has the nominal coverage.
* `seLoc_eq`, **`P3Model.studentized_coverage_orig`**: the same coverage statement in the original coordinates,
  `P_{ϑ₀,η}(|Δₙ,ₐTₙ,ₐ| ≤ z((Iₙ(Tₙ,η*))⁻¹)_{aa}^{1/2}) → N(0,1)([-z,z])` (positive norming).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {q r : ℕ}

/-- `G ↦ (G⁻¹)ᵢⱼ` is continuous at every invertible matrix. -/
lemma continuousAt_inv_apply {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.det ≠ 0) (a b : Fin q) :
    ContinuousAt (fun G : Matrix (Fin q) (Fin q) ℝ => G⁻¹ a b) Γ := by
  have : (fun G : Matrix (Fin q) (Fin q) ℝ => G⁻¹ a b) = fun G => (G.det)⁻¹ * G.adjugate a b := by
    funext G; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [this]
  exact ((continuous_id.matrix_det).continuousAt.inv₀ hΓ).mul
    ((continuous_id.matrix_adjugate).matrix_elem a b).continuousAt

namespace P3Model

variable {P : P3Model q r}

/-- **Consistency of the normalised information at an `O_P(1)` estimate**: `InfoUnif η*`, `Γₙ(η₀) → Γ` and
`Tₙ = O_P(1)` under `P_{ϑ₀,η}` give `φ(ΔₙIₙ(Tₙ,η*)Δₙ) → φ(Γ)` in `P_{ϑ₀,η}`-probability, for `φ` continuous at `Γ`. -/
theorem tendstoInProb_info_at {ηs η : P3Vec r} (hinfo : P.InfoUnif ηs) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ)) {T : ℕ → P.Ω → P3Vec q}
    (hT : IsBigOP (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop T 1)
    {φ : Matrix (Fin q) (Fin q) ℝ → ℝ} (hφ : ContinuousAt φ Γ) :
    TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => φ (P3norm (P.Δ n) (P.Info n (T n ω) ηs))) (φ Γ) := by
  intro ε hε
  have hφ' : ContinuousAt (fun G : Fin q → Fin q → ℝ => φ G) Γ := hφ
  obtain ⟨δ, hδ, hφδ⟩ := Metric.continuousAt_iff.mp hφ' ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨K, hK⟩ := hT e he
  have hU := hinfo K (δ / 2) (half_pos hδ)
  have hΓe : ∀ᶠ n in atTop, ∀ i j, |P.Γn n P.η0 i j - Γ i j| < δ / 2 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hij : Tendsto (fun n => P.Γn n P.η0 i j) atTop (𝓝 (Γ i j)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓn i) j
    exact (hij.eventually (Metric.ball_mem_nhds _ (half_pos hδ))).mono fun n hn => by
      simpa [Real.dist_eq] using hn
  filter_upwards [hK, hU, hΓe] with n hn hUn hΓn'
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  push Not at hle
  have hle' : ‖T n ω‖ ≤ K := by simpa using hle
  have hd : @dist (Fin q → Fin q → ℝ) _ (P3norm (P.Δ n) (P.Info n (T n ω) ηs)) Γ < δ := by
    refine (dist_pi_lt_iff (X := fun _ : Fin q => Fin q → ℝ) hδ).2 fun i =>
      (dist_pi_lt_iff (X := fun _ : Fin q => ℝ) hδ).2 fun j => ?_
    rw [Real.dist_eq]
    have h1 := hUn (T n ω) hle' i j
    have h2 := hΓn' i j
    have : (P3norm (P.Δ n) (P.Info n (T n ω) ηs) - P.Γn n P.η0) i j =
      P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j - P.Γn n P.η0 i j := rfl
    rw [this] at h1
    calc |P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j - Γ i j|
        ≤ |P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j - P.Γn n P.η0 i j| + |P.Γn n P.η0 i j - Γ i j| := by
          have := abs_sub_le (P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j) (P.Γn n P.η0 i j) (Γ i j)
          exact this
      _ < δ := by linarith
  have := hφδ hd
  rw [Real.dist_eq] at this
  exact absurd hω (not_le.mpr (by simpa using this))

/-- Change of the limit variable: `Xₙ ⇒ Z` under `P'` and `law(Z) = ν` give `Xₙ ⇒ id` under `ν`. -/
lemma tendstoInDistribution_id_of_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (h : TendstoInDistribution X atTop Z (fun _ => μ) P')
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : P'.map Z = ν) :
    TendstoInDistribution X atTop id (fun _ => μ) ν := by
  subst hν
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  simpa [Measure.map_id] using h.tendsto

/-- The coordinate `a` of `N(0,S)`, scaled by `(S_{aa})^{-1/2}`, is `N(0,1)`. -/
lemma map_coord_scaled_multivariateGaussian {S : Matrix (Fin q) (Fin q) ℝ} (hS : S.PosSemidef) (a : Fin q)
    (hpos : 0 < S a a) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) S).map
      (fun x : EuclideanSpace ℝ (Fin q) => (Real.sqrt (S a a))⁻¹ * x a) = gaussianReal 0 1 := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin q) => x a) := by fun_prop
  have h1 := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin q))) hS (i := a)).map_eq
  have : (fun x : EuclideanSpace ℝ (Fin q) => (Real.sqrt (S a a))⁻¹ * x a) =
      (fun y : ℝ => (Real.sqrt (S a a))⁻¹ * y) ∘ (fun x : EuclideanSpace ℝ (Fin q) => x a) := rfl
  rw [this, ← Measure.map_map (by fun_prop) hm, h1, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hpos.le, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hpos.le]
    field_simp

/-- **Coverage from a studentized pair**: `(Xₙ, sₙ) ⇒ (Z, s₀)` with `Z ∼ N(0, s₀²)`, `s₀ > 0`, gives
`P(|Xₙ| ≤ z sₙ) → N(0,1)([-z,z])` for every `z` (portmanteau; the boundary `{|x| = z s₀}` is null). -/
lemma coverage_of_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Zr : Ω' → ℝ} (hZm : Measurable Zr) {s0 : ℝ} (hs0 : 0 < s0)
    (hZ : P'.map Zr = gaussianReal 0 (s0 ^ 2).toNNReal) {X s : ℕ → Ω → ℝ}
    (h : TendstoInDistribution (fun n ω => (X n ω, s n ω)) atTop (fun x => (Zr x, s0)) (fun _ => μ) P')
    (z : ℝ) :
    Tendsto (fun n => μ {ω | |X n ω| ≤ z * s n ω}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  set S : Set (ℝ × ℝ) := {p | |p.1| ≤ z * p.2} with hSdef
  have hSc : IsClosed S := isClosed_le (continuous_abs.comp continuous_fst)
    (continuous_const.mul continuous_snd)
  have hZpm : Measurable (fun x => (Zr x, s0)) := hZm.prodMk measurable_const
  have hv : (s0 ^ 2).toNNReal ≠ 0 := by simpa using hs0.ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  -- the boundary
  have hfr : frontier S ⊆ {p : ℝ × ℝ | |p.1| = z * p.2} := by
    intro p hp
    have h1 : p ∈ S := hSc.frontier_subset hp
    have h2 : p ∉ interior S := hp.2
    have hopen : IsOpen {p : ℝ × ℝ | |p.1| < z * p.2} := isOpen_lt (continuous_abs.comp continuous_fst)
      (continuous_const.mul continuous_snd)
    have h3 : p ∉ {p : ℝ × ℝ | |p.1| < z * p.2} := fun h =>
      h2 (interior_maximal (t := {p : ℝ × ℝ | |p.1| < z * p.2}) (s := S)
        (fun x hx => le_of_lt (show |x.1| < z * x.2 from hx)) hopen h)
    exact le_antisymm h1 (not_lt.1 h3)
  have hnull : (P'.map (fun x => (Zr x, s0))) (frontier S) = 0 := by
    rw [Measure.map_apply hZpm isClosed_frontier.measurableSet]
    refine measure_mono_null (t := Zr ⁻¹' ({z * s0, -(z * s0)} : Set ℝ)) (fun x hx => ?_) ?_
    · have := hfr hx
      simp only [Set.mem_ofPred_eq] at this
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases abs_choice (Zr x) with h' | h'
      · left; linarith
      · right; linarith
    · rw [← Measure.map_apply hZm (Set.toFinite _).measurableSet, hZ]
      exact (Set.toFinite _).measure_zero _
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto (E := S)
    (by simpa only [Measure.coe_toProbabilityMeasure] using hnull)
  simp only [Measure.coe_toProbabilityMeasure] at hport
  have hlhs : ∀ n, (μ.map (fun ω => (X n ω, s n ω))) S = μ {ω | |X n ω| ≤ z * s n ω} := by
    intro n
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hSc.measurableSet]
    rfl
  have hset : {y : ℝ | |y| ≤ z * s0} = (fun y => s0⁻¹ * y) ⁻¹' Icc (-z) z := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [le_inv_mul_iff₀ hs0]; linarith
      · rw [inv_mul_le_iff₀ hs0]; linarith
    · rintro ⟨h1, h2⟩
      rw [le_inv_mul_iff₀ hs0] at h1
      rw [inv_mul_le_iff₀ hs0] at h2
      constructor <;> linarith
  have hrhs : (P'.map (fun x => (Zr x, s0))) S = gaussianReal 0 1 (Icc (-z) z) := by
    rw [Measure.map_apply hZpm hSc.measurableSet]
    have : (fun x => (Zr x, s0)) ⁻¹' S = Zr ⁻¹' {y : ℝ | |y| ≤ z * s0} := rfl
    rw [this, ← Measure.map_apply hZm (by rw [hset]; exact measurableSet_Icc.preimage (by fun_prop)), hZ, hset,
      ← Measure.map_apply (by fun_prop) measurableSet_Icc, gaussianReal_map_const_mul]
    congr 2
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (pow_pos hs0 2).le, NNReal.coe_one, inv_pow]
      field_simp
  rw [← hrhs]
  simpa only [hlhs] using hport

/-- The standard error of coordinate `a` in local coordinates, from the information at `(u, η*)`:
`((ΔₙIₙ(u,η*)Δₙ)⁻¹)_{aa}^{1/2}`. In the original coordinates the standard error is
`((Iₙ(ϑ₀ + Δₙu,η*))⁻¹)_{aa}^{1/2} = Δₙ,ₐ · seLoc`. -/
noncomputable def seLoc (P : P3Model q r) (ηs : P3Vec r) (a : Fin q) (n : ℕ) (u : P3Vec q) : ℝ :=
  Real.sqrt ((P3norm (P.Δ n) (P.Info n u ηs))⁻¹ a a)

/-- **`thm:efficiency`(b), standard errors and coverage** (general `P3Model`). Let `InfoUnif η*` hold,
`Γₙ(η₀) → Γ` positive definite, and `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (`Tₙ = Δₙ⁻¹(ϑ̂ₙ - ϑ₀)`, e.g. the one-step
or maximum-likelihood estimator). Then under `P_{ϑ₀,η}`:
1. the normalised information at the estimate is consistent: `(ΔₙIₙ(Tₙ,η*)Δₙ)ᵢⱼ → Γᵢⱼ` in probability;
2. the standard error is asymptotically correct: `seLoc → ((Γ⁻¹)_{aa})^{1/2} > 0` in probability;
3. if the standard error is measurable, `Tₙ,ₐ / seLoc ⇒ N(0,1)` and, for every `z`, the coverage
   `P_{ϑ₀,η}(|Tₙ,ₐ| ≤ z·seLoc)` of the interval `ϑ̂ₙ,ₐ ± z·se` tends to `N(0,1)([-z,z])`. -/
theorem studentized_coverage {ηs η : P3Vec r} (hinfo : P.InfoUnif ηs) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ)) {T : ℕ → P.Ω → P3Vec q}
    (hT : TendstoInDistribution T atTop id (fun _ => P.QM η) (multivariateGaussian 0 Γ⁻¹)) (a : Fin q) :
    (∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j) (Γ i j)) ∧
    0 < Γ⁻¹ a a ∧
    TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => seLoc P ηs a n (T n ω))
      (Real.sqrt (Γ⁻¹ a a)) ∧
    ((∀ n, AEMeasurable (fun ω => seLoc P ηs a n (T n ω)) (P.QM η)) →
      TendstoInDistribution (fun n ω => T n ω a / seLoc P ηs a n (T n ω)) atTop id (fun _ => P.QM η)
        (gaussianReal 0 1) ∧
      ∀ z : ℝ, Tendsto (fun n => P.QM η {ω | |T n ω a| ≤ z * seLoc P ηs a n (T n ω)}) atTop
        (𝓝 (gaussianReal 0 1 (Icc (-z) z)))) := by
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hpos : 0 < Γ⁻¹ a a := hΓ.inv.diag_pos
  have hspos : 0 < Real.sqrt (Γ⁻¹ a a) := Real.sqrt_pos.2 hpos
  have hBig := AsymptoticStats.TendstoInDistribution.isBigOP_one hT
  have hentry : ∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j) (Γ i j) := fun i j =>
    tendstoInProb_info_at (φ := fun G => G i j) hinfo hΓn hBig
      ((continuous_apply j).comp (continuous_apply i)).continuousAt
  have hcs : ContinuousAt (fun G : Matrix (Fin q) (Fin q) ℝ => Real.sqrt (G⁻¹ a a)) Γ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_inv_apply hdet a a)
  have hse : TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => seLoc P ηs a n (T n ω))
      (Real.sqrt (Γ⁻¹ a a)) := by
    have := tendstoInProb_info_at (φ := fun G => Real.sqrt (G⁻¹ a a)) hinfo hΓn hBig hcs
    simpa only [seLoc] using this
  refine ⟨hentry, hpos, hse, fun hm => ?_⟩
  have hga : Continuous (fun x : P3Vec q => x a) := by fun_prop
  have hXa : TendstoInDistribution (fun n ω => T n ω a) atTop (fun x : P3Vec q => x a) (fun _ => P.QM η)
      (multivariateGaussian 0 Γ⁻¹) := AsymptoticStats.TendstoInDistribution.continuous_comp' hga hT
  have hw : TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
      (fun n ω => (seLoc P ηs a n (T n ω))⁻¹) (Real.sqrt (Γ⁻¹ a a))⁻¹ := by
    have := tendstoInProb_info_at (φ := fun G => (Real.sqrt (G⁻¹ a a))⁻¹) hinfo hΓn hBig (hcs.inv₀ hspos.ne')
    simpa only [seLoc] using this
  have hmul := AsymptoticStats.TendstoInDistribution.mul_tendstoInProb hXa hw (fun n => (hm n).inv)
  constructor
  · have h2 := tendstoInDistribution_id_of_map hmul
      (map_coord_scaled_multivariateGaussian hΓ.inv.posSemidef a hpos)
    have : (fun n ω => T n ω a / seLoc P ηs a n (T n ω)) =
        (fun n ω => (seLoc P ηs a n (T n ω))⁻¹ * T n ω a) := by
      funext n ω; rw [div_eq_inv_mul]
    rw [this]; exact h2
  · intro z
    have hpair := AsymptoticStats.TendstoInDistribution.prodMk_tendstoInProb hXa hse hm
    have hlaw : (multivariateGaussian (0 : P3Vec q) Γ⁻¹).map (fun x : P3Vec q => x a) =
        gaussianReal 0 ((Real.sqrt (Γ⁻¹ a a)) ^ 2).toNNReal := by
      rw [Real.sq_sqrt hpos.le]
      simpa using (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin q)))
        hΓ.inv.posSemidef (i := a)).map_eq
    exact coverage_of_pair (by fun_prop) hspos hlaw hpair z

/-- The local standard error in the original coordinates: `seLoc = ((Iₙ(u,η*))⁻¹)_{aa}^{1/2} / Δₙ,ₐ` when the norming
is positive. -/
lemma seLoc_eq (P : P3Model q r) (ηs : P3Vec r) (a : Fin q) (n : ℕ) (u : P3Vec q) (hΔ : ∀ b, 0 < P.Δ n b) :
    seLoc P ηs a n u = Real.sqrt ((P.Info n u ηs)⁻¹ a a) / P.Δ n a := by
  have hinvD : (Matrix.diagonal (P.Δ n))⁻¹ = Matrix.diagonal (fun b => (P.Δ n b)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext b; exact inv_mul_cancel₀ (hΔ b).ne'
  have hent : (P3norm (P.Δ n) (P.Info n u ηs))⁻¹ a a = (P.Info n u ηs)⁻¹ a a / P.Δ n a ^ 2 := by
    rw [P3norm, P3diag, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvD, ← Matrix.mul_assoc,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp
  rw [seLoc, hent, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (hΔ a).le]

/-- **`thm:efficiency`(b), coverage of the interval in the original coordinates**: with `ϑ̂ₙ,ₐ - ϑ₀,ₐ = Δₙ,ₐTₙ,ₐ`
and the standard error `((Iₙ(ϑ̂ₙ,η*))⁻¹)_{aa}^{1/2}` from the information at the estimate,
`P_{ϑ₀,η}(|ϑ̂ₙ,ₐ - ϑ₀,ₐ| ≤ z·se) → N(0,1)([-z,z])` (hypotheses of `studentized_coverage`, positive norming, measurable
standard error). -/
theorem studentized_coverage_orig {ηs η : P3Vec r} (hinfo : P.InfoUnif ηs) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Γ.PosDef) (hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ)) {T : ℕ → P.Ω → P3Vec q}
    (hT : TendstoInDistribution T atTop id (fun _ => P.QM η) (multivariateGaussian 0 Γ⁻¹)) (a : Fin q)
    (hΔ : ∀ n b, 0 < P.Δ n b) (hm : ∀ n, AEMeasurable (fun ω => seLoc P ηs a n (T n ω)) (P.QM η)) (z : ℝ) :
    Tendsto (fun n => P.QM η {ω | |P.Δ n a * T n ω a| ≤ z * Real.sqrt ((P.Info n (T n ω) ηs)⁻¹ a a)}) atTop
      (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  refine (((studentized_coverage hinfo hΓ hΓn hT a).2.2.2 hm).2 z).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [seLoc_eq P ηs a n _ (hΔ n), abs_mul, abs_of_pos (hΔ n a), mul_div_assoc', le_div_iff₀ (hΔ n a),
    mul_comm (|T n ω a|)]

end P3Model

end MLEJets.Bridge
