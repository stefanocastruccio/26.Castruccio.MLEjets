import MLEJets.Bridge.GridCoverage50c
import MLEJets.Bridge.P1OneStepMeas

/-!
# standard errors from the information at the estimate, and interval coverage (general statements)

`thm:efficiency`(b), last sentence, for estimators on varying sample spaces (`Exper`) and for every linear combination of the jet terms.

* `EffLaw_57f μ T G`: along every subsequence with `G_{φk} → Γ ≻ 0`, `T_{φk} ⇒ N(0,Γ⁻¹)`.
* **`consist_57f`**: the information at the estimate is consistent, `I_n(T_n) - G_n → 0` in probability.
* **`coverage_lin_57f`**: `P(|b_nᵀT_n| ≤ z(b_nᵀĜ_n⁻¹b_n)^{1/2}) → N(0,1)([-z,z])` for every sequence of nonzero vectors `b_n` and every
  `Ĝ_n` with `Ĝ_n - G_n → 0` in probability.
* `coverage_reparam_57f`: the same for a coordinate of `B_nT_n`, `B_n` invertible, with the standard error from `B_n^{-T}Ĝ_nB_n^{-1}`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.Skeleton ProbabilityTheory
open WithLp (toLp)
open scoped ENNReal NNReal

variable {q : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- Efficient limit law: `T_{φk} ⇒ N(0,Γ⁻¹)` along every subsequence with `G_{φk} → Γ ≻ 0`. -/
def EffLaw_57f (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (T : ∀ n, Ω n → Fin q → ℝ) (G : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ → Tendsto (fun k => G (φ k)) atTop (𝓝 Γ) → Γ.PosDef →
    TendstoInDistribution (fun k ω => toLp 2 (T (φ k) ω)) atTop id (fun k => μ (φ k)) (multivariateGaussian 0 Γ⁻¹)

/-- Every subsequence has a further one along which `G → Γ ≻ 0`. -/
lemma subseq_57f {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (G n).IsHermitian) (hE : LK.EigBdd G) {ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) : ∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono (fun k => ns (φ k)) ∧ StrictMono φ ∧
      Tendsto (fun k => G (ns (φ k))) atTop (𝓝 Γ) ∧ Γ.PosDef := by
  obtain ⟨φ₁, hφ₁, hφ₁m⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hE' : LK.EigBdd (fun k => G (ns (φ₁ k))) := by
    obtain ⟨c, C, hc, h⟩ := hE
    exact ⟨c, C, hc, hφ₁m.tendsto_atTop.eventually h⟩
  obtain ⟨φ₂, Γ, hφ₂, hΓ, hpd⟩ := exists_subseq_posDef_of_eigBdd (fun k => hs _) hE'
  exact ⟨fun k => φ₁ (φ₂ k), Γ, hφ₁m.comp hφ₂, hφ₁.comp hφ₂, hΓ, hpd⟩

/-- **The information at the estimate is consistent.** -/
theorem consist_57f {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (G n).IsHermitian) (hE : LK.EigBdd G) {T : ∀ n, Ω n → Fin q → ℝ}
    (hT : EffLaw_57f μ T G) {I : ℕ → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    (hI : ∀ B ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ B → ∀ i j, |I n u i j - G n i j| ≤ ε) (i j : Fin q) :
    LK.ConvP μ (fun n ω => I n (T n ω) i j - G n i j) := by
  intro ε hε
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, Γ, hφ, hφ', hΓ, hpd⟩ := subseq_57f hs hE hns
  refine ⟨φ, ?_⟩
  have hbig := AsymptoticStats.TendstoInDistribution.isBigOP_one (hT _ Γ hφ hΓ hpd)
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨M, hM⟩ := hbig e he
  filter_upwards [hM, hφ.tendsto_atTop.eventually (hI M (ε / 2) (half_pos hε))] with k h1 h2
  refine (measure_mono fun ω hω => ?_).trans h1
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  have h3 : ‖T (ns (φ k)) ω‖ ≤ M := by
    have h4 : ‖toLp 2 (T (ns (φ k)) ω)‖ ≤ M := by simpa using not_lt.1 hc
    refine le_trans ?_ h4
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (toLp 2 (T (ns (φ k)) ω)) i
  linarith [h2 _ h3 i j]

/-- **Coverage from a studentized pair** (`coverage_of_pair`) on varying sample spaces. -/
lemma coverage_of_pair_57f {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Zr : Ω' → ℝ} (hZm : Measurable Zr) {s0 : ℝ} (hs0 : 0 < s0)
    (hZ : P'.map Zr = gaussianReal 0 (s0 ^ 2).toNNReal) {X s : ∀ n, Ω n → ℝ}
    (h : TendstoInDistribution (fun n ω => (X n ω, s n ω)) atTop (fun x => (Zr x, s0)) μ P') (z : ℝ) :
    Tendsto (fun n => μ n {ω | |X n ω| ≤ z * s n ω}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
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
  have hlhs : ∀ n, ((μ n).map (fun ω => (X n ω, s n ω))) S = μ n {ω | |X n ω| ≤ z * s n ω} := by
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

lemma gauss_Icc_57f (z : ℝ) : gaussianReal 0 1 (Icc (-z) z) = ENNReal.ofReal (∫ x in (-z)..z, gaussianPDFReal 0 1 x) := by
  rcases le_or_gt 0 z with hz | hz
  · rw [gaussianReal_apply_eq_integral 0 one_ne_zero, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  · rw [Icc_eq_empty (by linarith), measure_empty, eq_comm, ENNReal.ofReal_eq_zero, intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg (by linarith) fun x _ => gaussianPDFReal_nonneg _ _ _

lemma gauss_Icc_cont_57f : Continuous fun z : ℝ => (gaussianReal 0 1 (Icc (-z) z)).toReal := by
  simp_rw [gauss_Icc_57f, ENNReal.toReal_ofReal']
  refine Continuous.max ?_ continuous_const
  have hi : ∀ a b : ℝ, IntervalIntegrable (gaussianPDFReal 0 1) volume a b := fun a b => (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have h1 : Continuous fun z : ℝ => ∫ x in (0 : ℝ)..z, gaussianPDFReal 0 1 x := intervalIntegral.continuous_primitive hi 0
  have e : (fun z : ℝ => ∫ x in (-z)..z, gaussianPDFReal 0 1 x) =
      fun z => (∫ x in (0 : ℝ)..z, gaussianPDFReal 0 1 x) - ∫ x in (0 : ℝ)..(-z), gaussianPDFReal 0 1 x := by
    funext z
    rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rw [e]
  exact h1.sub (h1.comp continuous_neg)

/-- **Coverage from a studentized pair, no measurability of the standard error** (outer probabilities). -/
lemma coverage_outer_57f {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Zr : Ω' → ℝ} (hZm : Measurable Zr) {s0 : ℝ} (hs0 : 0 < s0)
    (hZ : P'.map Zr = gaussianReal 0 (s0 ^ 2).toNNReal) {X s : ∀ n, Ω n → ℝ}
    (h : TendstoInDistribution X atTop Zr μ P') (hs : AsymptoticStats.TendstoInProb μ atTop s s0) (z : ℝ) :
    Tendsto (fun n => μ n {ω | |X n ω| ≤ z * s n ω}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  set H : ℝ → ℝ := fun z => (gaussianReal 0 1 (Icc (-z) z)).toReal with hH
  have hHc : Continuous H := gauss_Icc_cont_57f
  have hc : ∀ z', Tendsto (fun n => (μ n {ω | |X n ω| ≤ z' * s0}).toReal) atTop (𝓝 (H z')) := fun z' => by
    have h1 := coverage_of_pair_57f hZm hs0 hZ (X := X) (s := fun _ _ => s0)
      (AsymptoticStats.TendstoInDistribution.prodMk_tendstoInProb h (fun ε hε => by simp [hε.not_ge]) fun _ => aemeasurable_const) z'
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  refine (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.1 (hHc.continuousAt (x := z)) (ε / 3) (by positivity)
  set e := δ / 2 * s0 / (|z| + 1) with he
  have he0 : 0 < e := by positivity
  have hzδ : |z| * e ≤ δ / 2 * s0 := by
    simp only [e]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ δ / 2 * s0 := by positivity
    nlinarith [abs_nonneg z]
  have hbad : Tendsto (fun n => (μ n {ω | e ≤ ‖s n ω - s0‖}).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hs e he0)
    rw [ENNReal.toReal_zero] at this
    exact this
  have d1 : |H (z + δ / 2) - H z| < ε / 3 := by
    have := hδH (x := z + δ / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    rwa [Real.dist_eq] at this
  have d2 : |H (z - δ / 2) - H z| < ε / 3 := by
    have := hδH (x := z - δ / 2) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith)
    rwa [Real.dist_eq] at this
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((Metric.tendsto_nhds.1 (hc (z + δ / 2)) (ε / 3) (by positivity)).and
    (Metric.tendsto_nhds.1 (hc (z - δ / 2)) (ε / 3) (by positivity))).and (hbad.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hn₀ n hn.le
  rw [Real.dist_eq] at h1 h2 ⊢
  have key : ∀ ω, ‖s n ω - s0‖ < e → |z * s n ω - z * s0| ≤ δ / 2 * s0 := fun ω hω => by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hω.le (abs_nonneg z)).trans hzδ
  have up : (μ n {ω | |X n ω| ≤ z * s n ω}).toReal ≤ (μ n {ω | |X n ω| ≤ (z + δ / 2) * s0}).toReal + (μ n {ω | e ≤ ‖s n ω - s0‖}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have := (abs_le.1 (key ω hcon.2)).2
    linarith [hcon.1]
  have lo : (μ n {ω | |X n ω| ≤ (z - δ / 2) * s0}).toReal ≤ (μ n {ω | |X n ω| ≤ z * s n ω}).toReal + (μ n {ω | e ≤ ‖s n ω - s0‖}).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) ((measure_mono fun ω hω => ?_).trans (measure_union_le _ _))
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have := (abs_le.1 (key ω hcon.2)).1
    linarith [hcon.1]
  rw [abs_lt] at h1 h2 d1 d2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, d1.1, d1.2, d2.1, d2.2]

/-- `(c,G) ↦ (cᵀG⁻¹c)^{1/2}` is continuous where `G` is invertible. -/
lemma se_cont_57f {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.det ≠ 0) (c : Fin q → ℝ) :
    ContinuousAt (fun p : (Fin q → ℝ) × Matrix (Fin q) (Fin q) ℝ => Real.sqrt (p.1 ⬝ᵥ (p.2⁻¹ *ᵥ p.1))) (c, Γ) := by
  refine Real.continuous_sqrt.continuousAt.comp ?_
  simp only [dotProduct, mulVec]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Tendsto.mul ((continuous_apply i).continuousAt.comp continuousAt_fst) ?_
  refine tendsto_finsetSum _ fun j _ => ?_
  refine Tendsto.mul ?_ ((continuous_apply j).continuousAt.comp continuousAt_fst)
  have h1 := continuousAt_inv_apply hΓ i j
  have h2 : ContinuousAt (fun p : (Fin q → ℝ) × Matrix (Fin q) (Fin q) ℝ => p.2) (c, Γ) := continuousAt_snd
  exact ContinuousAt.comp (f := fun p : (Fin q → ℝ) × Matrix (Fin q) (Fin q) ℝ => p.2) (g := fun G : Matrix (Fin q) (Fin q) ℝ => G⁻¹ i j) h1 h2

/-- The estimated standard error along a subsequence. -/
lemma se_sub_57f {G : ℕ → Matrix (Fin q) (Fin q) ℝ} {Gh : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ}
    (hG : ∀ i j, LK.ConvP μ (fun n ω => Gh n ω i j - G n i j)) {χ : ℕ → ℕ} (hχ : StrictMono χ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ' : Tendsto (fun k => G (χ k)) atTop (𝓝 Γ)) (hpd : Γ.PosDef) {c : ℕ → Fin q → ℝ} {c0 : Fin q → ℝ}
    (hcψ : Tendsto (fun k => c (χ k)) atTop (𝓝 c0)) :
    AsymptoticStats.TendstoInProb (fun k => μ (χ k)) atTop
      (fun k ω => Real.sqrt (c (χ k) ⬝ᵥ ((Gh (χ k) ω)⁻¹ *ᵥ c (χ k)))) (Real.sqrt (c0 ⬝ᵥ (Γ⁻¹ *ᵥ c0))) := by
  intro ε hε
  have hct : ContinuousAt (fun p : (Fin q → ℝ) × (Fin q → Fin q → ℝ) => Real.sqrt (p.1 ⬝ᵥ ((Matrix.of p.2)⁻¹ *ᵥ p.1))) (c0, Γ) :=
    se_cont_57f hpd.det_pos.ne' c0
  obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousAt_iff.mp hct ε hε
  have hent : ∀ p : Fin q × Fin q, Tendsto (fun k => μ (χ k) {ω | δ / 2 ≤ |Gh (χ k) ω p.1 p.2 - G (χ k) p.1 p.2|})
      atTop (𝓝 0) := fun p => (hG p.1 p.2 (δ / 2) (half_pos hδ)).comp hχ.tendsto_atTop
  have hsum : Tendsto (fun k => ∑ p : Fin q × Fin q, μ (χ k) {ω | δ / 2 ≤ |Gh (χ k) ω p.1 p.2 - G (χ k) p.1 p.2|})
      atTop (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ fun p _ => hent p
  have hΓe : ∀ᶠ k in atTop, ∀ i j, |G (χ k) i j - Γ i j| < δ / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have h1 : Tendsto (fun k => G (χ k) i j) atTop (𝓝 (Γ i j)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓ' i) j
      exact (h1.eventually (Metric.ball_mem_nhds _ (half_pos hδ))).mono fun n hn => by simpa [Real.dist_eq] using hn
  have hce : ∀ᶠ k in atTop, dist (c (χ k)) c0 < δ := hcψ.eventually (Metric.ball_mem_nhds _ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hΓe, hce] with k h1 h2
  refine (measure_mono (t := ⋃ p : Fin q × Fin q, {ω | δ / 2 ≤ |Gh (χ k) ω p.1 p.2 - G (χ k) p.1 p.2|})
    fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
  have hd : dist (c (χ k), fun i j => Gh (χ k) ω i j) (c0, fun i j => Γ i j) < δ := by
    rw [Prod.dist_eq]
    refine max_lt h2 ((dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_)
    rw [Real.dist_eq]
    have h3 := abs_add_le (Gh (χ k) ω i j - G (χ k) i j) (G (χ k) i j - Γ i j)
    rw [sub_add_sub_cancel] at h3
    linarith [hno (i, j), h1 i j]
  have h4 := hcδ hd
  rw [Real.dist_eq] at h4
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
  exact absurd h4 (not_lt.2 hω)
/-- **The standard errors are asymptotically correct**: `(bᵀĜ_n⁻¹b)^{1/2}/(bᵀG_n⁻¹b)^{1/2} → 1` in probability, `b = b_n ≠ 0`. -/
theorem se_ratio_57f {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (G n).IsHermitian) (hE : LK.EigBdd G)
    {Gh : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ} (hG : ∀ i j, LK.ConvP μ (fun n ω => Gh n ω i j - G n i j))
    {b : ℕ → Fin q → ℝ} (hb : ∀ n, b n ≠ 0) :
    LK.ConvP μ (fun n ω => Real.sqrt (b n ⬝ᵥ ((Gh n ω)⁻¹ *ᵥ b n)) / Real.sqrt (b n ⬝ᵥ ((G n)⁻¹ *ᵥ b n)) - 1) := by
  set c : ℕ → Fin q → ℝ := fun n => ‖b n‖⁻¹ • b n with hc
  have hbn : ∀ n, 0 < ‖b n‖ := fun n => norm_pos_iff.2 (hb n)
  have hc1 : ∀ n, ‖c n‖ = 1 := fun n => by simp only [c]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hbn n).ne']
  have hse : ∀ n (A : Matrix (Fin q) (Fin q) ℝ), Real.sqrt (c n ⬝ᵥ (A *ᵥ c n)) = ‖b n‖⁻¹ * Real.sqrt (b n ⬝ᵥ (A *ᵥ b n)) := fun n A => by
    simp only [c]
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (inv_nonneg.2 (norm_nonneg _))]
  have hrat : ∀ n ω, Real.sqrt (b n ⬝ᵥ ((Gh n ω)⁻¹ *ᵥ b n)) / Real.sqrt (b n ⬝ᵥ ((G n)⁻¹ *ᵥ b n)) =
      Real.sqrt (c n ⬝ᵥ ((Gh n ω)⁻¹ *ᵥ c n)) / Real.sqrt (c n ⬝ᵥ ((G n)⁻¹ *ᵥ c n)) := fun n ω => by
    rw [hse, hse, mul_div_mul_left _ _ (inv_pos.2 (hbn n)).ne']
  simp only [hrat]
  intro ε hε
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, Γ, hφ, hφ', hΓ, hpd⟩ := subseq_57f hs hE hns
  obtain ⟨c0, hc0, ψ, hψ, hcψ⟩ := (isCompact_sphere (0 : Fin q → ℝ) 1).tendsto_subseq (x := fun k => c (ns (φ k)))
    fun k => by simpa using hc1 _
  refine ⟨fun k => φ (ψ k), ?_⟩
  have hχ : StrictMono fun k => ns (φ (ψ k)) := hφ.comp hψ
  have hΓ' : Tendsto (fun k => G (ns (φ (ψ k)))) atTop (𝓝 Γ) := hΓ.comp hψ.tendsto_atTop
  have hc00 : c0 ≠ 0 := by
    have : ‖c0‖ = 1 := by simpa using hc0
    intro h; rw [h, norm_zero] at this; exact zero_ne_one this
  have hpos : 0 < c0 ⬝ᵥ (Γ⁻¹ *ᵥ c0) := by simpa using hpd.inv.dotProduct_mulVec_pos hc00
  set s0 := Real.sqrt (c0 ⬝ᵥ (Γ⁻¹ *ᵥ c0)) with hs0
  have hspos : 0 < s0 := Real.sqrt_pos.2 hpos
  have h1 := se_sub_57f hG hχ hΓ' hpd (c := c) hcψ
  have h2 : Tendsto (fun k => Real.sqrt (c (ns (φ (ψ k))) ⬝ᵥ ((G (ns (φ (ψ k))))⁻¹ *ᵥ c (ns (φ (ψ k)))))) atTop (𝓝 s0) := by
    have hct : ContinuousAt (fun p : (Fin q → ℝ) × (Fin q → Fin q → ℝ) => Real.sqrt (p.1 ⬝ᵥ ((Matrix.of p.2)⁻¹ *ᵥ p.1))) (c0, Γ) :=
      se_cont_57f hpd.det_pos.ne' c0
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousAt_iff.mp hct e he
    have hΓe : ∀ᶠ k in atTop, ∀ i j, |G (ns (φ (ψ k))) i j - Γ i j| < δ :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        have h1 : Tendsto (fun k => G (ns (φ (ψ k))) i j) atTop (𝓝 (Γ i j)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hΓ' i) j
        exact (h1.eventually (Metric.ball_mem_nhds _ hδ)).mono fun n hn => by simpa [Real.dist_eq] using hn
    have hce : ∀ᶠ k in atTop, dist (c (ns (φ (ψ k)))) c0 < δ := hcψ.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hΓe, hce] with k h3 h4
    have hd : dist (c (ns (φ (ψ k))), fun i j => G (ns (φ (ψ k))) i j) (c0, fun i j => Γ i j) < δ := by
      rw [Prod.dist_eq]
      exact max_lt h4 ((dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => by rw [Real.dist_eq]; exact h3 i j)
    have h5 := hcδ hd
    rw [Real.dist_eq] at h5 ⊢
    exact h5
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have he1 : 0 < min ε 1 * s0 / 4 := div_pos (mul_pos hm0 hspos) (by norm_num)
  have h3 := h1 _ he1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h2.eventually (Metric.ball_mem_nhds _ he1)] with k hk
  rw [Real.dist_eq] at hk
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  set t := Real.sqrt (c (ns (φ (ψ k))) ⬝ᵥ ((G (ns (φ (ψ k))))⁻¹ *ᵥ c (ns (φ (ψ k))))) with ht
  set s := Real.sqrt (c (ns (φ (ψ k))) ⬝ᵥ ((Gh (ns (φ (ψ k))) ω)⁻¹ *ᵥ c (ns (φ (ψ k))))) with hs
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have hmε : min ε 1 ≤ ε := min_le_left _ _
  have ht2 : s0 / 2 < t := by have := (abs_lt.1 hk).1; nlinarith
  have ht0 : 0 < t := by linarith
  have e : s / t - 1 = (s - t) / t := by field_simp
  rw [e, abs_div, abs_of_pos ht0, le_div_iff₀ ht0] at hω
  have h5 : min ε 1 * (s0 / 2) ≤ |s - t| := (mul_le_mul hmε ht2.le (by positivity) hε.le).trans hω
  have h6 := abs_sub_abs_le_abs_sub (s - t) (s0 - t)
  have h7 : |s - t| ≤ |s - s0| + |s0 - t| := by have := abs_add_le (s - s0) (s0 - t); rwa [sub_add_sub_cancel] at this
  rw [abs_sub_comm s0 t] at h7
  linarith

/-- **Interval coverage, every linear combination** (`thm:efficiency`(b)): `T_n` with the efficient limit law, `Ĝ_n` a consistent
estimate of the normalised information, `b_n ≠ 0`. No convergence of `G_n` or of `b_n` is assumed. -/
theorem coverage_lin_57f {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (G n).IsHermitian) (hE : LK.EigBdd G) {T : ∀ n, Ω n → Fin q → ℝ}
    (hT : EffLaw_57f μ T G) {Gh : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ} (hG : ∀ i j, LK.ConvP μ (fun n ω => Gh n ω i j - G n i j))
    {b : ℕ → Fin q → ℝ} (hb : ∀ n, b n ≠ 0) (z : ℝ) :
    Tendsto (fun n => μ n {ω | |b n ⬝ᵥ T n ω| ≤ z * Real.sqrt (b n ⬝ᵥ ((Gh n ω)⁻¹ *ᵥ b n))}) atTop (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  -- normalise `b`
  set c : ℕ → Fin q → ℝ := fun n => ‖b n‖⁻¹ • b n with hc
  have hbn : ∀ n, 0 < ‖b n‖ := fun n => norm_pos_iff.2 (hb n)
  have hc1 : ∀ n, ‖c n‖ = 1 := fun n => by simp only [c]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hbn n).ne']
  have hse : ∀ n (A : Matrix (Fin q) (Fin q) ℝ), Real.sqrt (c n ⬝ᵥ (A *ᵥ c n)) = ‖b n‖⁻¹ * Real.sqrt (b n ⬝ᵥ (A *ᵥ b n)) := fun n A => by
    simp only [c]
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (inv_nonneg.2 (norm_nonneg _))]
  have hset : ∀ n, {ω | |b n ⬝ᵥ T n ω| ≤ z * Real.sqrt (b n ⬝ᵥ ((Gh n ω)⁻¹ *ᵥ b n))} =
      {ω | |c n ⬝ᵥ T n ω| ≤ z * Real.sqrt (c n ⬝ᵥ ((Gh n ω)⁻¹ *ᵥ c n))} := fun n => by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hse]
    have e : c n ⬝ᵥ T n ω = ‖b n‖⁻¹ * (b n ⬝ᵥ T n ω) := by simp only [c]; rw [smul_dotProduct, smul_eq_mul]
    rw [e, abs_mul, abs_of_pos (inv_pos.2 (hbn n)), mul_left_comm]
    exact (mul_le_mul_iff_right₀ (inv_pos.2 (hbn n))).symm
  simp_rw [hset]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, Γ, hφ, hφ', hΓ, hpd⟩ := subseq_57f hs hE hns
  -- the direction converges along a further subsequence
  obtain ⟨c0, hc0, ψ, hψ, hcψ⟩ := (isCompact_sphere (0 : Fin q → ℝ) 1).tendsto_subseq (x := fun k => c (ns (φ k)))
    fun k => by simpa using hc1 _
  refine ⟨fun k => φ (ψ k), ?_⟩
  have hχ : StrictMono fun k => ns (φ (ψ k)) := hφ.comp hψ
  have hΓ' : Tendsto (fun k => G (ns (φ (ψ k)))) atTop (𝓝 Γ) := hΓ.comp hψ.tendsto_atTop
  have hc00 : c0 ≠ 0 := by
    have : ‖c0‖ = 1 := by simpa using hc0
    intro h; rw [h, norm_zero] at this; exact zero_ne_one this
  have hlaw := hT _ Γ hχ hΓ' hpd
  have hpos : 0 < c0 ⬝ᵥ (Γ⁻¹ *ᵥ c0) := by simpa using hpd.inv.dotProduct_mulVec_pos hc00
  have hspos := Real.sqrt_pos.2 hpos
  -- the linear combination
  have hX0 : TendstoInDistribution (fun k ω => c0 ⬝ᵥ T (ns (φ (ψ k))) ω) atTop (fun x : EuclideanSpace ℝ (Fin q) => c0 ⬝ᵥ x.ofLp)
      (fun k => μ (ns (φ (ψ k)))) (multivariateGaussian 0 Γ⁻¹) :=
    AsymptoticStats.TendstoInDistribution.continuous_comp' (g := fun x : EuclideanSpace ℝ (Fin q) => c0 ⬝ᵥ x.ofLp)
      (by simp only [dotProduct]; fun_prop) hlaw
  have hbig := AsymptoticStats.TendstoInDistribution.isBigOP_one hlaw
  have hdiff : AsymptoticStats.TendstoInProb (fun k => μ (ns (φ (ψ k)))) atTop
      (fun k ω => (c (ns (φ (ψ k))) - c0) ⬝ᵥ T (ns (φ (ψ k))) ω) 0 := by
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    obtain ⟨M, hM⟩ := hbig e he
    have h1 : Tendsto (fun k => (q : ℝ) * ‖c (ns (φ (ψ k))) - c0‖ * |M|) atTop (𝓝 0) := by
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hcψ)
      simpa using (h2.const_mul (q : ℝ)).mul_const |M|
    filter_upwards [hM, h1.eventually (gt_mem_nhds hε)] with k h2 h3
    refine (measure_mono fun ω hω => ?_).trans h2
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_contra hcon
    have h4 : ‖T (ns (φ (ψ k))) ω‖ ≤ |M| := by
      have h5 : ‖toLp 2 (T (ns (φ (ψ k))) ω)‖ ≤ M := by simpa using not_lt.1 hcon
      refine le_trans ?_ (h5.trans (le_abs_self M))
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le (toLp 2 (T (ns (φ (ψ k))) ω)) i
    have h6 : |(c (ns (φ (ψ k))) - c0) ⬝ᵥ T (ns (φ (ψ k))) ω| ≤ q * ‖c (ns (φ (ψ k))) - c0‖ * |M| := by
      calc _ ≤ ∑ i, |(c (ns (φ (ψ k))) - c0) i * T (ns (φ (ψ k))) ω i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin q, ‖c (ns (φ (ψ k))) - c0‖ * |M| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm (c (ns (φ (ψ k))) - c0) i) ((norm_le_pi_norm (T (ns (φ (ψ k))) ω) i).trans h4)
              (abs_nonneg _) (norm_nonneg _)
        _ = _ := by simp [mul_assoc]
    linarith
  have hTm : ∀ k, AEMeasurable (fun ω => T (ns (φ (ψ k))) ω) (μ (ns (φ (ψ k)))) := fun k =>
    (WithLp.measurable_ofLp 2 _).comp_aemeasurable (hlaw.forall_aemeasurable k)
  have hX : TendstoInDistribution (fun k ω => c (ns (φ (ψ k))) ⬝ᵥ T (ns (φ (ψ k))) ω) atTop
      (fun x : EuclideanSpace ℝ (Fin q) => c0 ⬝ᵥ x.ofLp) (fun k => μ (ns (φ (ψ k)))) (multivariateGaussian 0 Γ⁻¹) := by
    have h1 := AsymptoticStats.TendstoInDistribution.add_tendstoInProb hX0 hdiff (fun k => by
      have : Measurable fun x : Fin q → ℝ => (c (ns (φ (ψ k))) - c0) ⬝ᵥ x := by simp only [dotProduct]; fun_prop
      exact this.comp_aemeasurable (hTm k))
    simpa [sub_dotProduct] using h1
  -- the standard error
  have hsd : AsymptoticStats.TendstoInProb (fun k => μ (ns (φ (ψ k)))) atTop
      (fun k ω => Real.sqrt (c (ns (φ (ψ k))) ⬝ᵥ ((Gh (ns (φ (ψ k))) ω)⁻¹ *ᵥ c (ns (φ (ψ k))))))
      (Real.sqrt (c0 ⬝ᵥ (Γ⁻¹ *ᵥ c0))) :=
    se_sub_57f hG hχ hΓ' hpd (c := c) hcψ
  have hlawZ : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) Γ⁻¹).map (fun x : EuclideanSpace ℝ (Fin q) => c0 ⬝ᵥ x.ofLp) =
      gaussianReal 0 ((Real.sqrt (c0 ⬝ᵥ (Γ⁻¹ *ᵥ c0))) ^ 2).toNNReal := by
    rw [Real.sq_sqrt hpos.le]
    have h1 := (measurePreserving_inner_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin q))) hpd.inv.posSemidef (toLp 2 c0)).map_eq
    rw [inner_zero_right] at h1
    rw [← h1]
    congr 1
    funext x
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  exact coverage_outer_57f (μ := fun k => μ (ns (φ (ψ k)))) (by simp only [dotProduct]; fun_prop) hspos hlawZ hX hsd z

/-- **Coverage in other coordinates**: `ϑ̂ - ϑ₀ = B_nT_n`, `B_n` invertible; the information in these coordinates is `B_n^{-T}Ĝ_nB_n^{-1}`. -/
theorem coverage_reparam_57f {G : ℕ → Matrix (Fin q) (Fin q) ℝ} (hs : ∀ n, (G n).IsHermitian) (hE : LK.EigBdd G) {T : ∀ n, Ω n → Fin q → ℝ}
    (hT : EffLaw_57f μ T G) {Gh : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ} (hG : ∀ i j, LK.ConvP μ (fun n ω => Gh n ω i j - G n i j))
    {B : ℕ → Matrix (Fin q) (Fin q) ℝ} (hB : ∀ n, IsUnit (B n).det) (a : Fin q) (z : ℝ) :
    Tendsto (fun n => μ n {ω | |(B n *ᵥ T n ω) a| ≤ z * Real.sqrt (((B n)⁻¹ᵀ * Gh n ω * (B n)⁻¹)⁻¹ a a)}) atTop
      (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  have hrow : ∀ n, (B n a : Fin q → ℝ) ≠ 0 := fun n h0 =>
    (hB n).ne_zero (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h0 j)
  have e : ∀ n ω, ((B n)⁻¹ᵀ * Gh n ω * (B n)⁻¹)⁻¹ a a = B n a ⬝ᵥ ((Gh n ω)⁻¹ *ᵥ B n a) := fun n ω => by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (hB n), ← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (hB n)]
    rw [Matrix.mul_apply]
    simp only [dotProduct, mulVec, transpose_apply, Matrix.mul_apply]
  simp only [e]
  exact coverage_lin_57f hs hE hT hG (b := fun n => B n a) hrow z

end MLEJets.Bridge
