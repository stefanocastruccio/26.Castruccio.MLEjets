import Mathlib
import AsymptoticStats.LeCamFirst

/-!
# Likelihood ratios of restrictions to sub-σ-algebras

General measure theory used for `thm:lk-field`(i) of the MLE-jets paper ("the likelihood ratio of the data is a
conditional expectation of that of the field").

Let `P`, `Q` be finite measures on `(Ω, mΩ)` and `m ≤ mΩ` a sub-σ-algebra. The likelihood ratio of the restrictions is
`trimLR P Q hm = (d(Q|_m)/d(P|_m)).toReal` (Mathlib's `Measure.rnDeriv` of the trimmed measures `Measure.trim`), an
`m`-measurable function; `trimLogLR P Q hm` is its logarithm.

## Main results

* `trimLR_ae_eq_condExp`: if `Q|_m ≪ P|_m` and `m' ≤ m`, then `d(Q|_{m'})/d(P|_{m'}) = E_P[d(Q|_m)/d(P|_m) | m']`
  `P`-a.e. (Mathlib's `MeasureTheory.toReal_rnDeriv_trim` is the case `m = mΩ`, with `Q ≪ P` on the whole space.)
* `abs_log_sub_log_le_div`: `|log a - log b| ≤ |a - b| / min a b` for `a, b > 0`.
* `tendstoInMeasure_log_of_tendsto_integral_abs_sub`: if `ρₙ → ρ` in `L¹(P)` and `ρ > 0` `P`-a.e., then
  `log ρₙ → log ρ` in `P`-probability.
* `tendstoInMeasure_trimLogLR`: for sub-σ-algebras `mₙ ≤ m_D` with `E_P[ρ | mₙ] → ρ` in `L¹(P)`
  (`ρ = d(Q|_{m_D})/d(P|_{m_D})`) and `Q|_{m_D}`, `P|_{m_D}` equivalent, the log-likelihood ratios of the
  restrictions to `mₙ` converge in `P`-probability to that of the restrictions to `m_D`.
* `exists_measureReal_le_of_absolutelyContinuous`: the `ε`-`δ` form of `μ ≪ ν` (probability measures, arbitrary sets),
  from the uniform-integrability bound of Le Cam's first lemma (`AsymptoticStats.measureReal_le_mul_add_one_sub_integral_min`).
* `contig_trim_of_absolutelyContinuous`, `mutContig_trim_of_equiv`: if `Q|_{m_D} ≪ P|_{m_D}` then for every sequence of
  sub-σ-algebras `mₙ ≤ m_D` the restrictions `Q|_{mₙ}` are contiguous to `P|_{mₙ}` (`AsymptoticStats.Contig`, on the
  spaces `(Ω, mₙ)`); mutual contiguity under equivalence.
* `map_trim_eq_map`: the law of an `m`-measurable variable is the same under `P|_m` and `P`.
* `contig_of_tendstoInDistribution_rnDeriv_pos` (**Le Cam's first lemma, form (ii) ⇒ (i)**): if
  `dQₙ/dPₙ ⇒ V` under `Pₙ` with `V > 0` a.s., then `Pₙ ◁ Qₙ`.

Remark on the paper's proof of `thm:lk-field`(i): mutual contiguity of the restricted sequences only needs the
equivalence on `m_D ⊇ mₙ` (`mutContig_trim_of_equiv`), which is how it is proved here; Le Cam's first lemma
(`E ρ = 1`, `P(ρ = 0) = 0`) gives the same conclusion.
-/

open MeasureTheory Filter ProbabilityTheory AsymptoticStats
open scoped Topology ENNReal NNReal

namespace GaussianLean

section Restriction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The likelihood ratio `d(Q|_m)/d(P|_m)` of the restrictions of `Q` and `P` to the sub-σ-algebra `m`, as a real
function (an `m`-measurable version). -/
noncomputable def trimLR (P Q : Measure Ω) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) : Ω → ℝ :=
  fun ω => ((Q.trim hm).rnDeriv (P.trim hm) ω).toReal

/-- The log-likelihood ratio `log d(Q|_m)/d(P|_m)` of the restrictions to `m` (`log 0 = 0` by Mathlib's convention;
irrelevant when the restrictions are equivalent). -/
noncomputable def trimLogLR (P Q : Measure Ω) {m : MeasurableSpace Ω} (hm : m ≤ mΩ) : Ω → ℝ :=
  fun ω => Real.log (trimLR P Q hm ω)

end Restriction

section RestrictionLemmas

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P Q : Measure Ω}

lemma stronglyMeasurable_trimLR (hm : m ≤ mΩ) : StronglyMeasurable[m] (trimLR P Q hm) :=
  (Measure.measurable_rnDeriv (Q.trim hm) (P.trim hm)).ennreal_toReal.stronglyMeasurable

lemma measurable_trimLR_sub (hm : m ≤ mΩ) : Measurable[m] (trimLR P Q hm) :=
  (Measure.measurable_rnDeriv (Q.trim hm) (P.trim hm)).ennreal_toReal

lemma measurable_trimLR (hm : m ≤ mΩ) : Measurable (trimLR P Q hm) :=
  (measurable_trimLR_sub hm).mono hm le_rfl

lemma measurable_trimLogLR_sub (hm : m ≤ mΩ) : Measurable[m] (trimLogLR P Q hm) :=
  Real.measurable_log.comp (measurable_trimLR_sub hm)

lemma measurable_trimLogLR (hm : m ≤ mΩ) : Measurable (trimLogLR P Q hm) :=
  (measurable_trimLogLR_sub hm).mono hm le_rfl

lemma trimLR_nonneg (hm : m ≤ mΩ) (ω : Ω) : 0 ≤ trimLR P Q hm ω := ENNReal.toReal_nonneg

lemma integrable_trimLR [IsFiniteMeasure Q] (hm : m ≤ mΩ) : Integrable (trimLR P Q hm) P :=
  integrable_of_integrable_trim hm Measure.integrable_toReal_rnDeriv

/-- `∫_s d(Q|_m)/d(P|_m) dP = Q(s)` for `s ∈ m`, when `Q|_m ≪ P|_m`. -/
lemma setIntegral_trimLR [IsFiniteMeasure P] [IsFiniteMeasure Q] (hm : m ≤ mΩ) (hQP : Q.trim hm ≪ P.trim hm)
    {s : Set Ω} (hs : MeasurableSet[m] s) : ∫ ω in s, trimLR P Q hm ω ∂P = Q.real s := by
  rw [setIntegral_trim hm (stronglyMeasurable_trimLR hm) hs]
  unfold trimLR
  rw [Measure.setIntegral_toReal_rnDeriv hQP s, measureReal_def, measureReal_def, trim_measurableSet_eq hm hs]

/-- Absolute continuity of restrictions passes to smaller σ-algebras. -/
lemma trim_absolutelyContinuous_of_le {m' : MeasurableSpace Ω} (hm : m ≤ mΩ) (hm' : m' ≤ m)
    (h : Q.trim hm ≪ P.trim hm) : Q.trim (hm'.trans hm) ≪ P.trim (hm'.trans hm) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hPs => ?_
  rw [trim_measurableSet_eq _ hs] at hPs ⊢
  rw [← trim_measurableSet_eq hm (hm' s hs)] at hPs ⊢
  exact h hPs

/-- **The likelihood ratio of a restriction is a conditional expectation.** If `Q|_m ≪ P|_m` and `m' ≤ m`, then
`d(Q|_{m'})/d(P|_{m'}) = E_P[d(Q|_m)/d(P|_m) | m']` `P`-a.e. -/
theorem trimLR_ae_eq_condExp [IsFiniteMeasure P] [IsFiniteMeasure Q] {m' : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hm' : m' ≤ m) (hQP : Q.trim hm ≪ P.trim hm) :
    trimLR P Q (hm'.trans hm) =ᵐ[P] P[trimLR P Q hm | m'] := by
  have hQP' := trim_absolutelyContinuous_of_le hm hm' hQP
  refine ae_eq_condExp_of_forall_setIntegral_eq (hm'.trans hm) (integrable_trimLR hm)
    (fun s _ _ => (integrable_trimLR _).integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_trimLR _).aestronglyMeasurable
  rw [setIntegral_trimLR _ hQP' hs, setIntegral_trimLR hm hQP (hm' s hs)]

/-- If `P|_m ≪ Q|_m`, the likelihood ratio `d(Q|_m)/d(P|_m)` is positive `P`-a.e. -/
lemma trimLR_pos_ae [IsFiniteMeasure P] [IsFiniteMeasure Q] (hm : m ≤ mΩ) (hPQ : P.trim hm ≪ Q.trim hm) :
    ∀ᵐ ω ∂P, 0 < trimLR P Q hm ω := by
  refine ae_of_ae_trim hm ?_
  filter_upwards [Measure.rnDeriv_pos' hPQ, Measure.rnDeriv_lt_top (Q.trim hm) (P.trim hm)] with ω h1 h2
  exact ENNReal.toReal_pos h1.ne' h2.ne

/-- `exp (log LR) = LR` `P`-a.e. when the restrictions are equivalent. -/
lemma exp_trimLogLR_ae [IsFiniteMeasure P] [IsFiniteMeasure Q] (hm : m ≤ mΩ) (hPQ : P.trim hm ≪ Q.trim hm) :
    ∀ᵐ ω ∂P, Real.exp (trimLogLR P Q hm ω) = trimLR P Q hm ω := by
  filter_upwards [trimLR_pos_ae hm hPQ] with ω hω
  exact Real.exp_log hω

/-- `E_P[d(Q|_m)/d(P|_m)] = 1` for probability measures with `Q|_m ≪ P|_m`. -/
lemma integral_trimLR [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hm : m ≤ mΩ)
    (hQP : Q.trim hm ≪ P.trim hm) : ∫ ω, trimLR P Q hm ω ∂P = 1 := by
  rw [← setIntegral_univ, setIntegral_trimLR hm hQP MeasurableSet.univ]
  simp

/-- `E_P[exp (log d(Q|_m)/d(P|_m))] = 1` when the restrictions are equivalent. -/
lemma integral_exp_trimLogLR [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hm : m ≤ mΩ)
    (hQP : Q.trim hm ≪ P.trim hm) (hPQ : P.trim hm ≪ Q.trim hm) :
    ∫ ω, Real.exp (trimLogLR P Q hm ω) ∂P = 1 := by
  rw [integral_congr_ae (exp_trimLogLR_ae hm hPQ), integral_trimLR hm hQP]

lemma integrable_exp_trimLogLR [IsFiniteMeasure P] [IsFiniteMeasure Q] (hm : m ≤ mΩ)
    (hPQ : P.trim hm ≪ Q.trim hm) : Integrable (fun ω => Real.exp (trimLogLR P Q hm ω)) P :=
  (integrable_trimLR hm).congr (by filter_upwards [exp_trimLogLR_ae hm hPQ] with ω h; exact h.symm)

/-- The law of an `m`-measurable variable is the same under `P|_m` and under `P`. -/
lemma map_trim_eq_map {β : Type*} [MeasurableSpace β] (hm : m ≤ mΩ) {X : Ω → β} (hX : Measurable[m] X) :
    @Measure.map _ _ m _ X (P.trim hm) = P.map X := by
  ext s hs
  rw [@Measure.map_apply _ _ m _ _ _ hX _ hs, Measure.map_apply (hX.mono hm le_rfl) hs, trim_measurableSet_eq hm (hX hs)]

instance isProbabilityMeasure_trim_rlr [IsProbabilityMeasure P] (hm : m ≤ mΩ) :
    @IsProbabilityMeasure Ω m (P.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩

end RestrictionLemmas

/-! ### Logarithms of `L¹`-convergent densities -/

/-- `|log a - log b| ≤ |a - b| / min a b` for `a, b > 0`. -/
lemma abs_log_sub_log_le_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log ha h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h), ← Real.log_div hb.ne' ha.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (b - a) / a := by field_simp
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hb h)), abs_of_nonneg (sub_nonneg.2 h),
      ← Real.log_div ha.ne' hb.ne']
    calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (a - b) / b := by field_simp

section LogConv

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- If `ρ > 0` a.e., then `P(ρ ≤ c)` is small for small `c > 0`. -/
lemma exists_pos_measure_le_le [IsFiniteMeasure P] {ρ : Ω → ℝ} (hρm : Measurable ρ) (hpos : ∀ᵐ ω ∂P, 0 < ρ ω)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ c > (0 : ℝ), P {ω | ρ ω ≤ c} < δ := by
  set s : ℕ → Set Ω := fun k => {ω | ρ ω ≤ 1 / ((k : ℝ) + 1)}
  have hanti : Antitone s := by
    intro i j hij ω hω
    simp only [s, Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hlim := tendsto_measure_iInter_atTop (μ := P)
    (fun k => (measurableSet_le hρm measurable_const).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : P (⋂ k, s k) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hpos)
    simp only [Set.mem_iInter, s, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq, not_lt]
    refine le_of_not_gt fun hc => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
    linarith [hω k]
  rw [h0] at hlim
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 δ hδ).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-- **`L¹` convergence of densities gives convergence in probability of their logarithms.** If `ρₙ → ρ` in `L¹(P)`
(`∫ |ρₙ - ρ| dP → 0`) and `ρ > 0` `P`-a.e., then `log ρₙ → log ρ` in `P`-probability. -/
theorem tendstoInMeasure_log_of_tendsto_integral_abs_sub [IsFiniteMeasure P] {ρ : Ω → ℝ} {ρn : ℕ → Ω → ℝ}
    (hρm : Measurable ρ) (hpos : ∀ᵐ ω ∂P, 0 < ρ ω) (hint : ∀ n, Integrable (fun ω => ρn n ω - ρ ω) P)
    (hL1 : Tendsto (fun n => ∫ ω, |ρn n ω - ρ ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => Real.log (ρn n ω)) atTop (fun ω => Real.log (ρ ω)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨c, hc, hcδ⟩ := exists_pos_measure_le_le hρm hpos (ENNReal.half_pos hδ.ne')
  set κ : ℝ := min (c / 2) (ε * c / 4) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (by positivity)
  -- Markov: `P(κ ≤ |ρₙ - ρ|) ≤ ∫ |ρₙ - ρ| / κ → 0`
  have hreal : Tendsto (fun n => P.real {ω | κ ≤ |ρn n ω - ρ ω|}) atTop (𝓝 0) := by
    have hb : ∀ n, P.real {ω | κ ≤ |ρn n ω - ρ ω|} ≤ (∫ ω, |ρn n ω - ρ ω| ∂P) / κ := by
      intro n
      rw [le_div_iff₀ hκ0, mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) (hint n).abs κ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => measureReal_nonneg) hb
    simpa using hL1.div_const κ
  have hennr : Tendsto (fun n => P {ω | κ ≤ |ρn n ω - ρ ω|}) atTop (𝓝 0) := by
    rw [← ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top]
    simpa [measureReal_def] using hreal
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hennr (δ / 2) (ENNReal.half_pos hδ.ne')] with n hn
  calc P {ω | ε ≤ dist (Real.log (ρn n ω)) (Real.log (ρ ω))}
      ≤ P ({ω | ρ ω ≤ c} ∪ {ω | κ ≤ |ρn n ω - ρ ω|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hω ⊢
        refine or_iff_not_imp_left.2 fun h1 => le_of_not_gt fun h2 => ?_
        replace h1 := lt_of_not_ge h1
        have hκc : κ ≤ c / 2 := min_le_left _ _
        have hκe : κ ≤ ε * c / 4 := min_le_right _ _
        have hρn : c / 2 < ρn n ω := by
          have := neg_abs_le (ρn n ω - ρ ω)
          linarith
        have hmin : c / 2 ≤ min (ρn n ω) (ρ ω) := le_min hρn.le (by linarith)
        have hlog := abs_log_sub_log_le_div (a := ρn n ω) (b := ρ ω) (by linarith) (by linarith : 0 < ρ ω)
        have : |ρn n ω - ρ ω| / min (ρn n ω) (ρ ω) ≤ κ / (c / 2) :=
          div_le_div₀ hκ0.le h2.le (by positivity) hmin
        have h3 : κ / (c / 2) ≤ ε / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
    _ ≤ P {ω | ρ ω ≤ c} + P {ω | κ ≤ |ρn n ω - ρ ω|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hcδ.le hn
    _ = δ := ENNReal.add_halves δ

end LogConv

/-! ### Log-likelihood ratios and contiguity of restrictions -/

section Contiguity

variable {Ω : Type*} {mD mΩ : MeasurableSpace Ω} {P Q : Measure Ω}

/-- **Data log-likelihood ratios converge to the field log-likelihood ratio** (abstract form of `thm:lk-field`(i)):
for sub-σ-algebras `mₙ ≤ m_D ≤ mΩ`, if `Q|_{m_D}` and `P|_{m_D}` are equivalent and
`E_P[ρ | mₙ] → ρ` in `L¹(P)` with `ρ = d(Q|_{m_D})/d(P|_{m_D})`, then
`log d(Q|_{mₙ})/d(P|_{mₙ}) → log ρ` in `P`-probability. -/
theorem tendstoInMeasure_trimLogLR [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hD : mD ≤ mΩ)
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mD) (hQP : Q.trim hD ≪ P.trim hD)
    (hPQ : P.trim hD ≪ Q.trim hD)
    (hL1 : Tendsto (fun n => ∫ ω, |P[trimLR P Q hD | m n] ω - trimLR P Q hD ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => trimLogLR P Q ((hm n).trans hD)) atTop (trimLogLR P Q hD) := by
  refine tendstoInMeasure_log_of_tendsto_integral_abs_sub (ρn := fun n => trimLR P Q ((hm n).trans hD))
    (measurable_trimLR hD) (trimLR_pos_ae hD hPQ)
    (fun n => (integrable_trimLR _).sub (integrable_trimLR _)) (hL1.congr fun n => integral_congr_ae ?_)
  filter_upwards [trimLR_ae_eq_condExp hD (hm n) hQP] with ω hω
  rw [hω]

/-- The `ε`-`δ` form of absolute continuity for probability measures, for arbitrary (not necessarily measurable)
sets: if `μ ≪ ν`, then for every `ε > 0` there is `δ > 0` with `ν(s) ≤ δ ⇒ μ(s) ≤ ε`. -/
theorem exists_measureReal_le_of_absolutelyContinuous {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : μ ≪ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : Set α, ν.real s ≤ δ → μ.real s ≤ ε := by
  have hVint : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hV1 : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by rw [Measure.integral_toReal_rnDeriv h]; simp
  obtain ⟨M, hM⟩ := exists_integral_trunc_gt hVint hV1.ge (ε := ε / 2) (by positivity)
  have heq : ∫ x, max 0 (min ((μ.rnDeriv ν x).toReal) M) ∂ν = ∫ x, min ((μ.rnDeriv ν x).toReal) M ∂ν :=
    integral_congr_ae (ae_of_all _ fun x => max_eq_right (le_min ENNReal.toReal_nonneg M.cast_nonneg))
  have hM0 : (0 : ℝ) ≤ M := M.cast_nonneg
  refine ⟨ε / (2 * ((M : ℝ) + 1)), by positivity, fun s hs => ?_⟩
  have hb := measureReal_le_mul_add_one_sub_integral_min h s M
  have h2 : (M : ℝ) * ν.real s ≤ ε / 2 := by
    calc (M : ℝ) * ν.real s ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hs hM0
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  linarith

/-- A measurable cover inside `m` of a set, for the restrictions to `m ≤ m_D`. -/
lemma exists_measurableSet_trim_cover {m : MeasurableSpace Ω} (hD : mD ≤ mΩ) (hm : m ≤ mD) (A : Set Ω) :
    ∃ B : Set Ω, MeasurableSet[m] B ∧ P.trim (hm.trans hD) A = P.trim hD B ∧
      Q.trim (hm.trans hD) A ≤ Q.trim hD B := by
  refine ⟨@toMeasurable Ω m (P.trim (hm.trans hD)) A, @measurableSet_toMeasurable Ω m _ A, ?_, ?_⟩
  · rw [← @measure_toMeasurable Ω m (P.trim (hm.trans hD)) A, trim_measurableSet_eq _
      (@measurableSet_toMeasurable Ω m _ A), trim_measurableSet_eq _ (hm _ (@measurableSet_toMeasurable Ω m _ A))]
  · refine (measure_mono (@subset_toMeasurable Ω m (P.trim (hm.trans hD)) A)).trans_eq ?_
    rw [trim_measurableSet_eq _ (@measurableSet_toMeasurable Ω m _ A),
      trim_measurableSet_eq _ (hm _ (@measurableSet_toMeasurable Ω m _ A))]

/-- **Contiguity of restrictions.** If `Q|_{m_D} ≪ P|_{m_D}` (probability measures), then for every sequence of
sub-σ-algebras `mₙ ≤ m_D` the restrictions satisfy `Q|_{mₙ} ◁ P|_{mₙ}` (on the spaces `(Ω, mₙ)`). -/
theorem contig_trim_of_absolutelyContinuous [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hD : mD ≤ mΩ)
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mD) (hQP : Q.trim hD ≪ P.trim hD) :
    @Contig (fun _ => Ω) m (fun n => P.trim ((hm n).trans hD)) (fun n => Q.trim ((hm n).trans hD)) := by
  intro A hA
  choose B hBm hPB hQB using fun n => @exists_measurableSet_trim_cover Ω mD mΩ P Q (m n) hD (hm n) (A n)
  have hPB' : Tendsto (fun n => (P.trim hD).real (B n)) atTop (𝓝 0) := by
    have : Tendsto (fun n => P.trim hD (B n)) atTop (𝓝 0) := hA.congr fun n => hPB n
    simpa [measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
  have hQB' : Tendsto (fun n => (Q.trim hD).real (B n)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le measureReal_nonneg,
      fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδs⟩ := exists_measureReal_le_of_absolutelyContinuous hQP (ε := ε / 2) (by positivity)
    filter_upwards [(tendsto_order.1 hPB').2 δ hδ] with n hn
    exact (hδs _ hn.le).trans_lt (by linarith)
  have hQB'' : Tendsto (fun n => Q.trim hD (B n)) atTop (𝓝 0) := by
    have h' : Tendsto (fun n => ((Q.trim hD) (B n)).toReal) atTop (𝓝 0) := by
      simpa [measureReal_def] using hQB'
    exact (ENNReal.tendsto_toReal_iff (fun n => @measure_ne_top Ω mD (Q.trim hD) _ (B n)) ENNReal.zero_ne_top).1 h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQB'' (fun _ => bot_le) hQB

/-- **Mutual contiguity of restrictions** of two probability measures whose restrictions to `m_D` are equivalent, along
every sequence of sub-σ-algebras `mₙ ≤ m_D`. -/
theorem mutContig_trim_of_equiv [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hD : mD ≤ mΩ)
    {m : ℕ → MeasurableSpace Ω} (hm : ∀ n, m n ≤ mD) (hQP : Q.trim hD ≪ P.trim hD)
    (hPQ : P.trim hD ≪ Q.trim hD) :
    @MutContig (fun _ => Ω) m (fun n => P.trim ((hm n).trans hD)) (fun n => Q.trim ((hm n).trans hD)) :=
  ⟨contig_trim_of_absolutelyContinuous hD hm hQP, contig_trim_of_absolutelyContinuous hD hm hPQ⟩

end Contiguity

/-! ### Le Cam's first lemma, positive-limit form -/

section LeCamPos

/-- The bounded continuous cut-off `x ↦ max 0 (min 1 (2 - x / c))`: `1` on `x ≤ c`, `0` on `x ≥ 2c`. -/
noncomputable def cutoffBCF (c : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max 0 (min 1 (2 - x / c))) (by fun_prop) 1 fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

lemma cutoffBCF_apply (c x : ℝ) : cutoffBCF c x = max 0 (min 1 (2 - x / c)) := rfl

lemma cutoffBCF_eq_one {c x : ℝ} (hc : 0 < c) (hx : x ≤ c) : cutoffBCF c x = 1 := by
  rw [cutoffBCF_apply]
  have : 1 ≤ 2 - x / c := by rw [le_sub_comm, div_le_iff₀ hc]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

lemma cutoffBCF_eq_zero {c x : ℝ} (hc : 0 < c) (hx : 2 * c ≤ x) : cutoffBCF c x = 0 := by
  rw [cutoffBCF_apply]
  have : 2 - x / c ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hc]; linarith
  exact max_eq_left ((min_le_right _ _).trans this)

lemma cutoffBCF_nonneg (c x : ℝ) : 0 ≤ cutoffBCF c x := le_max_left _ _

lemma cutoffBCF_le_one (c x : ℝ) : cutoffBCF c x ≤ 1 := by
  rw [cutoffBCF_apply]; exact max_le zero_le_one (min_le_left _ _)

/-- If `V > 0` a.s., then `E f_c(V) → 0` as `c = 1/(k+1) → 0`, `f_c` the cut-off at `c`. -/
lemma tendsto_integral_cutoffBCF {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsFiniteMeasure μ]
    {V : Ω' → ℝ} (hVm : AEMeasurable V μ) (hV : ∀ᵐ x ∂μ, 0 < V x) :
    Tendsto (fun k : ℕ => ∫ x, cutoffBCF (1 / ((k : ℝ) + 1)) (V x) ∂μ) atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => ((cutoffBCF _).continuous.measurable.comp_aemeasurable hVm).aestronglyMeasurable) (integrable_const 1)
    (fun k => ae_of_all _ fun x => ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (cutoffBCF_nonneg _ _)]; exact cutoffBCF_le_one _ _
  · filter_upwards [hV] with x hx
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hx)
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk => cutoffBCF_eq_zero (by positivity) ?_
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P Q : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]

omit [∀ n, IsProbabilityMeasure (Q n)] in
/-- **Le Cam's first lemma, form (ii) ⇒ (i)** (van der Vaart 1998, Lemma 6.4): if the likelihood ratio
`Lₙ = (dQₙ/dPₙ).toReal` converges in distribution under `Pₙ` to `V` with `V > 0` a.s., then `Pₙ ◁ Qₙ`.
(No absolute continuity is needed; `Pₙ(A) ≤ Qₙ(A)/c + Pₙ(Lₙ < c)` for every set `A`.) -/
theorem contig_of_tendstoInDistribution_rnDeriv_pos {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {V : Ω' → ℝ}
    (hL : TendstoInDistribution (fun n ω => ((Q n).rnDeriv (P n) ω).toReal) atTop V P μ)
    (hV : ∀ᵐ x ∂μ, 0 < V x) : Contig Q P := by
  intro A hA
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact Eventually.of_forall fun _ => le_top
  set ε' := ε.toReal with hε'
  have hε'0 : 0 < ε' := ENNReal.toReal_pos hε.ne' hεtop
  have hfd := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hL.forall_aemeasurable
    hL.aemeasurable_limit).1 hL
  obtain ⟨k, hk⟩ := ((tendsto_order.1 (tendsto_integral_cutoffBCF hL.aemeasurable_limit hV)).2 (ε' / 2)
    (by positivity)).exists
  set c : ℝ := 1 / ((k : ℝ) + 1) with hc_def
  have hc : 0 < c := by positivity
  have h1 := (tendsto_order.1 (hfd (cutoffBCF c))).2 (ε' / 2) hk
  have hcε : (0 : ℝ≥0∞) < ENNReal.ofReal c * (ε / 2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc).ne' (ENNReal.half_pos hε.ne').ne'
  filter_upwards [h1, (ENNReal.tendsto_nhds_zero.1 hA) _ hcε] with n hn1 hn2
  set r : Ω n → ℝ≥0∞ := (Q n).rnDeriv (P n)
  set S : Set (Ω n) := {ω | ENNReal.ofReal c ≤ r ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _)
  -- the part where the likelihood ratio is small
  have hSc : P n Sᶜ ≤ ε / 2 := by
    have hsub : Sᶜ ⊆ {ω | (r ω).toReal < c} := fun ω hω => by
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact ENNReal.toReal_lt_of_lt_ofReal hω
    have hreal : (P n).real Sᶜ ≤ ∫ ω, cutoffBCF c ((r ω).toReal) ∂P n := by
      rw [← integral_indicator_one hS.compl]
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Integrable.of_bound ((cutoffBCF c).continuous.measurable.comp_aemeasurable
          (Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (cutoffBCF_nonneg _ _)]; exact cutoffBCF_le_one _ _))
        (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ Sᶜ
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        exact (cutoffBCF_eq_one hc (le_of_lt (hsub hω))).symm.le
      · rw [Set.indicator_of_notMem hω]; exact cutoffBCF_nonneg _ _
    have : (P n).real Sᶜ ≤ ε' / 2 := hreal.trans hn1.le
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) Sᶜ), ENNReal.div_eq_inv_mul]
    rw [measureReal_def] at this
    calc ENNReal.ofReal (P n Sᶜ).toReal ≤ ENNReal.ofReal (ε' / 2) := ENNReal.ofReal_le_ofReal this
      _ = 2⁻¹ * ε := by
        rw [hε', ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hεtop, ENNReal.div_eq_inv_mul,
          mul_comm]
        simp [mul_comm]
  -- the part where it is large: Markov under `Pₙ` restricted to `Aₙ`
  have hSA : P n (S ∩ A n) ≤ ε / 2 := by
    have hM := mul_meas_ge_le_lintegral₀ (μ := (P n).restrict (A n))
      (Measure.measurable_rnDeriv (Q n) (P n)).aemeasurable (ENNReal.ofReal c)
    rw [Measure.restrict_apply hS] at hM
    have hQ := (hM.trans (Measure.setLIntegral_rnDeriv_le (A n))).trans hn2
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    calc P n (S ∩ A n) = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * P n (S ∩ A n)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * (ε / 2)) := by gcongr
      _ = ε / 2 := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  calc P n (A n) ≤ P n ((S ∩ A n) ∪ Sᶜ) := measure_mono fun ω hω => by
        by_cases h : ω ∈ S
        · exact Or.inl ⟨h, hω⟩
        · exact Or.inr h
    _ ≤ P n (S ∩ A n) + P n Sᶜ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hSA hSc
    _ = ε := ENNReal.add_halves ε

end LeCamPos

/-! ### Chain rule and laws under restrictions -/

section ChainRule

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P Q R : Measure Ω}

/-- **Chain rule for log-likelihood ratios of restrictions**: if `R|_m` and `Q|_m` are equivalent and `P|_m ≪ Q|_m`,
then `log dR|_m/dP|_m = log dR|_m/dQ|_m + log dQ|_m/dP|_m` `P`-a.e. -/
theorem trimLogLR_ae_eq_add [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure R] (hm : m ≤ mΩ)
    (hRQ : R.trim hm ≪ Q.trim hm) (hQR : Q.trim hm ≪ R.trim hm) (hPQ : P.trim hm ≪ Q.trim hm) :
    ∀ᵐ ω ∂P, trimLogLR P R hm ω = trimLogLR Q R hm ω + trimLogLR P Q hm ω := by
  refine ae_of_ae_trim hm ?_
  have h1 := Measure.rnDeriv_mul_rnDeriv (κ := P.trim hm) hRQ
  have h2 : ∀ᵐ ω ∂(P.trim hm), 0 < (Q.trim hm).rnDeriv (P.trim hm) ω := Measure.rnDeriv_pos' hPQ
  have h3 : ∀ᵐ ω ∂(P.trim hm), 0 < (R.trim hm).rnDeriv (Q.trim hm) ω := hPQ.ae_le (Measure.rnDeriv_pos' hQR)
  have h4 : ∀ᵐ ω ∂(P.trim hm), (R.trim hm).rnDeriv (Q.trim hm) ω < ∞ :=
    hPQ.ae_le (Measure.rnDeriv_lt_top _ _)
  have h5 : ∀ᵐ ω ∂(P.trim hm), (Q.trim hm).rnDeriv (P.trim hm) ω < ∞ := Measure.rnDeriv_lt_top _ _
  filter_upwards [h1, h2, h3, h4, h5] with ω h1 h2 h3 h4 h5
  simp only [trimLogLR, trimLR]
  rw [← h1, Pi.mul_apply, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h3.ne' h4.ne).ne'
    (ENNReal.toReal_pos h2.ne' h5.ne).ne']

/-- Convergence in distribution of variables measurable with respect to `mₙ`, under `P`, is the same as under the
restrictions `P|_{mₙ}` (the laws coincide, `map_trim_eq_map`). -/
theorem tendstoInDistribution_trim_of_measurable {E' : Type*} [TopologicalSpace E'] [MeasurableSpace E']
    [OpensMeasurableSpace E'] [IsProbabilityMeasure P] {mn : ℕ → MeasurableSpace Ω} (hmn : ∀ n, mn n ≤ mΩ)
    {X : ℕ → Ω → E'} (hX : ∀ n, Measurable[mn n] (X n)) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → E'}
    (h : TendstoInDistribution X atTop Z (fun _ => P) μ') :
    TendstoInDistribution (Ω := fun _ => Ω) (m := mn) X atTop Z (fun n => P.trim (hmn n)) μ' where
  forall_aemeasurable n := (hX n).aemeasurable
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    refine h.tendsto.congr fun n => ?_
    congr 1
    exact (map_trim_eq_map (hmn n) (hX n)).symm

end ChainRule

end GaussianLean
