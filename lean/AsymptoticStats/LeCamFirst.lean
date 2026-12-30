import AsymptoticStats.WeakConvergence
import AsymptoticStats.ProbLimits

/-!
# Le Cam's first lemma

Sufficient conditions for contiguity `Qₙ ◁ Pₙ` in terms of the weak limit of the likelihood ratio
`Lₙ = dQₙ/dPₙ` under `Pₙ` (van der Vaart 1998, Lemma 6.4 (iii) ⇒ (i), and Example 6.5).
Throughout, `Ω : ℕ → Type*`, `P n`, `Q n` are probability measures with `Q n ≪ P n`, and the likelihood ratio is
`Lₙ ω = ((Q n).rnDeriv (P n) ω).toReal` (Mathlib's `Measure.rnDeriv`).

## Main results

* `measureReal_le_mul_add_one_sub_integral_min`: the uniform-integrability bound: for `μ ≪ ν` probability measures,
  every (not necessarily measurable) set `s` and every `M`,
  `μ(s) ≤ M ν(s) + 1 - ∫ min(dμ/dν, M) dν`.
* `contig_of_tendstoInDistribution_rnDeriv_of_one_le`: **Le Cam's first lemma**: if `Lₙ ⇒ V` under `Pₙ`,
  `V` integrable with `1 ≤ E V`, then `Q ◁ P`.
* `contig_of_tendstoInDistribution_rnDeriv`: the same with the textbook hypothesis `E V = 1`.
* `integral_exp_gaussianReal_neg_half`: `E exp Z = 1` for `Z ~ N(-σ²/2, σ²)` (any random variable with that law).
* `contig_of_tendstoInDistribution_rnDeriv_exp_gaussian`: if `Lₙ ⇒ exp Z` with `Z ~ N(-σ²/2, σ²)`, then `Q ◁ P`.
* `contig_of_tendstoInDistribution_log_gaussian`: **log-normal form** (Example 6.5): if `Lₙ = exp Λₙ` `Pₙ`-a.s. and
  `Λₙ ⇒ N(-σ²/2, σ²)`, then `Q ◁ P`.

## Implementation notes

* No measurability of the sets `Aₙ` in `Contig` is needed: `∫_s (dμ/dν).toReal dν = μ(s)` holds for every set `s`
  (`Measure.setIntegral_toReal_rnDeriv`), so the bound of step 1 is stated for arbitrary sets.
* The limit `V` need not be assumed nonnegative: the proof uses the bounded continuous truncations
  `x ↦ max 0 (min x M)`, whose expectations under `V` increase to `E V⁺ ≥ E V`.
* The log-normal form is stated with `Λₙ` such that `Lₙ = exp Λₙ` `Pₙ`-a.s. (this forces `Lₙ > 0` `Pₙ`-a.s.,
  i.e. `Pₙ ≪ Qₙ` too); when `Lₙ` may vanish with positive probability, use the form
  `contig_of_tendstoInDistribution_rnDeriv_exp_gaussian` (convergence of `Lₙ` itself to `exp Z`).
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AsymptoticStats

/-! ### Step 1: the uniform-integrability bound -/

section Bound

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

/-- The truncated likelihood ratio `min (dμ/dν, M)` is `ν`-integrable (for finite `μ`, `ν` and `M ≥ 0`). -/
lemma integrable_min_toReal_rnDeriv [IsFiniteMeasure μ] [IsFiniteMeasure ν] (M : ℝ) :
    Integrable (fun x => min ((μ.rnDeriv ν x).toReal) M) ν :=
  Measure.integrable_toReal_rnDeriv.inf (integrable_const M)

/-- **Uniform integrability step of Le Cam's first lemma.** For probability measures `μ ≪ ν`, every set `s` (not
necessarily measurable) and every `M` (meaningful for `M ≥ 0`): `μ(s) ≤ M ν(s) + (1 - ∫ min(dμ/dν, M) dν)`. -/
theorem measureReal_le_mul_add_one_sub_integral_min [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (s : Set α) (M : ℝ) :
    μ.real s ≤ M * ν.real s + (1 - ∫ x, min ((μ.rnDeriv ν x).toReal) M ∂ν) := by
  set L : α → ℝ := fun x => (μ.rnDeriv ν x).toReal with hLdef
  have hL : Integrable L ν := Measure.integrable_toReal_rnDeriv
  have hm : Integrable (fun x => min (L x) M) ν := integrable_min_toReal_rnDeriv M
  have hd : Integrable (fun x => L x - min (L x) M) ν := hL.sub hm
  have h1 : ∫ x, L x ∂ν = 1 := by
    rw [hLdef, Measure.integral_toReal_rnDeriv hμν]; simp
  have hs : μ.real s = ∫ x in s, min (L x) M ∂ν + ∫ x in s, (L x - min (L x) M) ∂ν := by
    rw [← integral_add hm.integrableOn hd.integrableOn, ← Measure.setIntegral_toReal_rnDeriv hμν s]
    congr 1; ext x; ring
  have hA : ∫ x in s, min (L x) M ∂ν ≤ M * ν.real s := by
    calc ∫ x in s, min (L x) M ∂ν ≤ ∫ _ in s, M ∂ν :=
          integral_mono hm.integrableOn (integrable_const M) fun x => min_le_right _ _
      _ = M * ν.real s := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hB : ∫ x in s, (L x - min (L x) M) ∂ν ≤ 1 - ∫ x, min (L x) M ∂ν := by
    calc ∫ x in s, (L x - min (L x) M) ∂ν ≤ ∫ x, (L x - min (L x) M) ∂ν :=
          setIntegral_le_integral hd (ae_of_all _ fun x => sub_nonneg.2 (min_le_left _ _))
      _ = 1 - ∫ x, min (L x) M ∂ν := by rw [integral_sub hL hm, h1]
  rw [hs]; linarith

end Bound

/-! ### Step 2: Le Cam's first lemma -/

/-- The bounded continuous truncation `x ↦ max 0 (min x M)` (for `M ≥ 0`), used to test weak convergence. -/
noncomputable def truncBCF (M : ℝ) (hM : 0 ≤ M) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max 0 (min x M)) (by fun_prop) M fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le hM (min_le_right _ _)

@[simp] lemma truncBCF_apply (M : ℝ) (hM : 0 ≤ M) (x : ℝ) : truncBCF M hM x = max 0 (min x M) := rfl

/-- If `V` is integrable with `1 ≤ E V`, then for every `ε > 0` some truncation level `M ∈ ℕ` gives
`1 - ε < E max(0, min(V, M))` (dominated convergence: `max(0, min(V, M)) ↑ V⁺`). -/
lemma exists_integral_trunc_gt {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {V : Ω' → ℝ}
    (hVint : Integrable V μ) (hV1 : 1 ≤ ∫ ω, V ω ∂μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 - ε < ∫ ω, max 0 (min (V ω) M) ∂μ := by
  have hlim : Tendsto (fun M : ℕ => ∫ ω, max 0 (min (V ω) M) ∂μ) atTop (𝓝 (∫ ω, max 0 (V ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |V ω|)
      (fun M => (aemeasurable_const.max (hVint.aemeasurable.min aemeasurable_const)).aestronglyMeasurable)
      hVint.abs (fun M => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) ((min_le_left _ _).trans (le_abs_self _))
    · refine tendsto_const_nhds.max (tendsto_atTop_of_eventually_const (i₀ := ⌈V ω⌉₊) fun M hM => ?_)
      exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM))
  have hpos : ∫ ω, V ω ∂μ ≤ ∫ ω, max 0 (V ω) ∂μ :=
    integral_mono hVint ((integrable_zero _ _ μ).sup hVint) fun ω => le_max_right _ _
  exact ((tendsto_order.1 hlim).1 _ (by linarith)).exists

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

/-- **Le Cam's first lemma** (van der Vaart 1998, Lemma 6.4, (iii) ⇒ (i)), with the hypothesis `1 ≤ E V`: if
`Qₙ ≪ Pₙ` and the likelihood ratio `Lₙ = (dQₙ/dPₙ).toReal` converges in distribution under `Pₙ` to an integrable
`V` with `1 ≤ E V`, then `Qₙ ◁ Pₙ`. (By Fatou, `E V⁺ ≤ 1` always, so this is the case `E V = 1`.) -/
theorem contig_of_tendstoInDistribution_rnDeriv_of_one_le (hQP : ∀ n, Q n ≪ P n)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {V : Ω' → ℝ}
    (hL : TendstoInDistribution (fun n ω => ((Q n).rnDeriv (P n) ω).toReal) atTop V P μ)
    (hVint : Integrable V μ) (hV1 : 1 ≤ ∫ ω, V ω ∂μ) : Contig P Q := by
  intro A hA
  have hA' : Tendsto (fun n => (P n).real (A n)) atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
  have hfd := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hL.forall_aemeasurable
    hL.aemeasurable_limit).1 hL
  suffices h : Tendsto (fun n => (Q n).real (A n)) atTop (𝓝 0) by
    rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top (Q n) (A n)) ENNReal.zero_ne_top]
    simpa [measureReal_def] using h
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le measureReal_nonneg,
    fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := exists_integral_trunc_gt hVint hV1 (ε := ε / 3) (by positivity)
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  have h1 := (tendsto_order.1 (hfd (truncBCF M hM0))).1 (1 - 2 * ε / 3) (by simp; linarith)
  have h2 := (tendsto_order.1 (hA'.const_mul (M : ℝ))).2 (ε / 3) (by simp; positivity)
  filter_upwards [h1, h2] with n hn1 hn2
  have hb := measureReal_le_mul_add_one_sub_integral_min (hQP n) (A n) M
  have heq : ∫ ω, min (((Q n).rnDeriv (P n) ω).toReal) M ∂P n =
      ∫ ω, truncBCF M hM0 (((Q n).rnDeriv (P n) ω).toReal) ∂P n := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [truncBCF_apply]
    exact (max_eq_right (le_min ENNReal.toReal_nonneg hM0)).symm
  rw [heq] at hb
  linarith

/-- **Le Cam's first lemma** (van der Vaart 1998, Lemma 6.4, (iii) ⇒ (i)): if `Qₙ ≪ Pₙ` and the likelihood ratio
`Lₙ = (dQₙ/dPₙ).toReal` converges in distribution under `Pₙ` to an integrable `V` with `E V = 1`, then
`Qₙ ◁ Pₙ`. -/
theorem contig_of_tendstoInDistribution_rnDeriv (hQP : ∀ n, Q n ≪ P n)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {V : Ω' → ℝ}
    (hL : TendstoInDistribution (fun n ω => ((Q n).rnDeriv (P n) ω).toReal) atTop V P μ)
    (hVint : Integrable V μ) (hV1 : ∫ ω, V ω ∂μ = 1) : Contig P Q :=
  contig_of_tendstoInDistribution_rnDeriv_of_one_le hQP hL hVint hV1.ge

/-! ### Step 3: the log-normal case -/

/-- If `Z ~ N(-σ²/2, σ²)`, then `exp Z` is integrable. -/
lemma integrable_exp_of_hasLaw_gaussianReal {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {Z : Ω' → ℝ} {m : ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal m v) μ) :
    Integrable (fun ω => Real.exp (Z ω)) μ := by
  have := (mgf_pos_iff (X := Z) (μ := μ) (t := 1)).1 (by rw [mgf_gaussianReal hZ]; positivity)
  simpa using this

/-- If `Z ~ N(-σ²/2, σ²)`, then `E exp Z = 1`. -/
lemma integral_exp_gaussianReal_neg_half {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {Z : Ω' → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal (-(v : ℝ) / 2) v) μ) :
    ∫ ω, Real.exp (Z ω) ∂μ = 1 := by
  have h := mgf_gaussianReal hZ 1
  simp only [mgf, one_mul, one_pow, mul_one] at h
  rw [h]; ring_nf; simp

/-- **Le Cam's first lemma, log-normal limit, general form**: if `Qₙ ≪ Pₙ` and the likelihood ratio
`Lₙ = (dQₙ/dPₙ).toReal` converges in distribution under `Pₙ` to `exp Z` with `Z ~ N(-σ²/2, σ²)`, then `Qₙ ◁ Pₙ`.
(Here `Lₙ` may vanish with positive probability.) -/
theorem contig_of_tendstoInDistribution_rnDeriv_exp_gaussian (hQP : ∀ n, Q n ≪ P n)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal (-(v : ℝ) / 2) v) μ)
    (hL : TendstoInDistribution (fun n ω => ((Q n).rnDeriv (P n) ω).toReal) atTop
      (fun ω => Real.exp (Z ω)) P μ) : Contig P Q :=
  contig_of_tendstoInDistribution_rnDeriv hQP hL (integrable_exp_of_hasLaw_gaussianReal hZ)
    (integral_exp_gaussianReal_neg_half hZ)

/-- **Le Cam's first lemma, log-normal form** (van der Vaart 1998, Example 6.5): if `Qₙ ≪ Pₙ`, the likelihood ratio
satisfies `(dQₙ/dPₙ).toReal = exp Λₙ` `Pₙ`-a.s., and `Λₙ` converges in distribution under `Pₙ` to `Z ~ N(-σ²/2, σ²)`,
then `Qₙ ◁ Pₙ`. -/
theorem contig_of_tendstoInDistribution_log_gaussian (hQP : ∀ n, Q n ≪ P n) {Λ : ∀ n, Ω n → ℝ}
    (hΛ : ∀ n, ∀ᵐ ω ∂P n, ((Q n).rnDeriv (P n) ω).toReal = Real.exp (Λ n ω))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ] {Z : Ω' → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal (-(v : ℝ) / 2) v) μ)
    (h : TendstoInDistribution Λ atTop Z P μ) : Contig P Q := by
  have hexp := h.continuous_comp Real.continuous_exp
  refine contig_of_tendstoInDistribution_rnDeriv_exp_gaussian hQP hZ
    (hexp.congr (fun n => ?_) (ae_of_all _ fun _ => rfl))
  filter_upwards [hΛ n] with ω hω
  exact hω.symm

end AsymptoticStats
