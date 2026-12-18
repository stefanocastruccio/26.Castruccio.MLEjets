import GaussianLean.FeldmanHajek.ProductMartingale
/-!
# Feldman–Hájek for shifts (Cameron–Martin, diagonal case)

For means `a b : ℕ → ℝ`, the unit-variance Gaussian product measures `gaussPiMean a = ⊗ N(aᵢ, 1)` and
`gaussPiMean b` are equivalent iff `∑ (bᵢ - aᵢ)² < ∞`, and mutually singular otherwise.

Equivalence: `N(b,1) = exp((b-a)x - (b²-a²)/2) · N(a,1)`, whose second moment under `N(a,1)` is `exp((b-a)²)`, so the
likelihood-ratio martingale is L²-bounded by `exp(∑ (bᵢ-aᵢ)²)` (abstract layer `FHProduct`).
Singularity: Chebyshev on `Sₙ = ∑_{i<n} (bᵢ-aᵢ)(xᵢ - aᵢ)` (mean `0` vs `Tₙ = ∑_{i<n} (bᵢ-aᵢ)²`, variance `Tₙ` under
both) and Borel–Cantelli along `T_{n_k} ≥ 2^k`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Filter Topology Measure Real
open scoped ENNReal NNReal

/-- Unit-variance Gaussian product measure with means `m i`. -/
noncomputable abbrev gaussPiMean (m : ℕ → ℝ) : Measure (ℕ → ℝ) := infinitePi (fun i => gaussianReal (m i) 1)

/-- Density of `N(b, 1)` with respect to `N(a, 1)`. -/
noncomputable def shiftRatio (a b x : ℝ) : ℝ := Real.exp ((b - a) * x - (b ^ 2 - a ^ 2) / 2)

@[fun_prop]
lemma measurable_shiftRatio (a b : ℝ) : Measurable (shiftRatio a b) := by unfold shiftRatio; fun_prop

theorem gaussianReal_eq_withDensity_shiftRatio (a b : ℝ) :
    gaussianReal b 1 = (gaussianReal a 1).withDensity (fun x => ENNReal.ofReal (shiftRatio a b x)) := by
  rw [gaussianReal_of_var_ne_zero b one_ne_zero, gaussianReal_of_var_ne_zero a one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_shiftRatio _ _).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, shiftRatio, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem lintegral_shiftRatio_sq (a b : ℝ) :
    ∫⁻ x, ENNReal.ofReal (shiftRatio a b x) ^ 2 ∂gaussianReal a 1 = ENNReal.ofReal (Real.exp ((b - a) ^ 2)) := by
  have hpt : ∀ x, ENNReal.ofReal (shiftRatio a b x) ^ 2 =
      ENNReal.ofReal (Real.exp (-(b ^ 2 - a ^ 2)) * Real.exp (2 * (b - a) * x)) := by
    intro x
    rw [shiftRatio, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_mul_gaussianReal _).const_mul _) (ae_of_all _ fun x => by positivity),
    integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := a) (v := 1)) (2 * (b - a))
  simp only [mgf, id] at hm
  rw [hm, ← Real.exp_add]
  congr 2
  push_cast; ring

/-- **Cameron–Martin, `ℓ²` shift ⇒ `≪`.** -/
theorem gaussPiMean_absolutelyContinuous (a b : ℕ → ℝ) (hsum : Summable fun i => (b i - a i) ^ 2) :
    gaussPiMean b ≪ gaussPiMean a := by
  refine infinitePi_absolutelyContinuous_of_uniformIntegrable (g := fun i => shiftRatio (a i) (b i))
    (fun i => measurable_shiftRatio _ _) (fun i x => (Real.exp_pos _).le)
    (fun i => gaussianReal_eq_withDensity_shiftRatio _ _) ?_
  refine uniformIntegrable_of_lintegral_sq_le (fun n => measurable_cylDens (fun i => measurable_shiftRatio _ _) n)
    (M := ENNReal.ofReal (Real.exp (∑' i, (b i - a i) ^ 2))) ENNReal.ofReal_ne_top fun n => ?_
  rw [lintegral_cylDens_sq _ (fun i => measurable_shiftRatio _ _) (fun i x => (Real.exp_pos _).le)]
  simp_rw [lintegral_shiftRatio_sq]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  exact hsum.sum_le_tsum _ (fun i _ => sq_nonneg _)

/-- One summand of the shift test statistic. -/
noncomputable def shiftTerm (a b : ℕ → ℝ) (i : ℕ) (y : ℝ) : ℝ := (b i - a i) * (y - a i)

@[fun_prop]
lemma measurable_shiftTerm (a b : ℕ → ℝ) (i : ℕ) : Measurable (shiftTerm a b i) := by
  unfold shiftTerm; fun_prop

/-- The shift test statistic `Sₙ(x) = ∑_{i<n} (bᵢ - aᵢ)(xᵢ - aᵢ)`. -/
noncomputable def shiftStat (a b : ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, shiftTerm a b i (x i)

lemma memLp_id_gaussianReal_two (m : ℝ) : MemLp (fun y : ℝ => y) 2 (gaussianReal m 1) := by
  have := memLp_id_gaussianReal' (μ := m) (v := 1) 2 (by norm_num)
  exact this

section Moments

variable (a b w : ℕ → ℝ)

lemma memLp_shiftTerm_pi (i : ℕ) : MemLp (fun x : ℕ → ℝ => shiftTerm a b i (x i)) 2 (gaussPiMean w) := by
  have h0 : MemLp (fun y : ℝ => y - a i) 2 (gaussianReal (w i) 1) :=
    (memLp_id_gaussianReal_two (w i)).sub (memLp_const (a i))
  have h : MemLp (shiftTerm a b i) 2 (gaussianReal (w i) 1) := by
    unfold shiftTerm; exact h0.const_mul (b i - a i)
  exact h.comp_measurePreserving (measurePreserving_eval_infinitePi (fun i => gaussianReal (w i) 1) i)

lemma shiftStat_eq (n : ℕ) :
    shiftStat a b n = ∑ i ∈ Finset.range n, fun x : ℕ → ℝ => shiftTerm a b i (x i) := by
  funext x; simp [shiftStat]

lemma memLp_shiftStat (n : ℕ) : MemLp (shiftStat a b n) 2 (gaussPiMean w) := by
  rw [shiftStat_eq]; exact memLp_finsetSum' _ fun i _ => memLp_shiftTerm_pi a b w i

lemma integral_shiftStat (n : ℕ) :
    ∫ x, shiftStat a b n x ∂gaussPiMean w = ∑ i ∈ Finset.range n, (b i - a i) * (w i - a i) := by
  unfold shiftStat
  rw [integral_finsetSum _ fun i _ => (memLp_shiftTerm_pi a b w i).integrable one_le_two]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmap : ∫ x, shiftTerm a b i (x i) ∂gaussPiMean w = ∫ y, shiftTerm a b i y ∂gaussianReal (w i) 1 := by
    rw [← (measurePreserving_eval_infinitePi (fun i => gaussianReal (w i) 1) i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (measurable_shiftTerm a b i).aestronglyMeasurable]
  rw [hmap]
  unfold shiftTerm
  rw [integral_const_mul, integral_sub ((memLp_id_gaussianReal_two (w i)).integrable one_le_two)
    (integrable_const _), integral_const, integral_id_gaussianReal]
  simp

lemma variance_shiftStat (n : ℕ) :
    Var[shiftStat a b n; gaussPiMean w] = ∑ i ∈ Finset.range n, (b i - a i) ^ 2 := by
  rw [shiftStat_eq, IndepFun.variance_sum (fun i _ => memLp_shiftTerm_pi a b w i)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h := (measurePreserving_eval_infinitePi (fun i => gaussianReal (w i) 1) i).variance_fun_comp
      (f := shiftTerm a b i) (measurable_shiftTerm a b i).aemeasurable
    refine h.trans ?_
    have e : shiftTerm a b i = fun y => (b i - a i) * ((fun y : ℝ => y) y - a i) := rfl
    rw [e, variance_const_mul, variance_sub_const (by fun_prop), variance_fun_id_gaussianReal]
    simp
  · intro i _ j _ hij
    exact (iIndepFun_infinitePi (P := fun i => gaussianReal (w i) 1)
      (X := fun i y => shiftTerm a b i y) (fun i => measurable_shiftTerm a b i)).indepFun hij

end Moments

/-- **Cameron–Martin, singular half**: if `∑ (bᵢ - aᵢ)² = ∞` then `gaussPiMean b ⟂ₘ gaussPiMean a`. -/
theorem gaussPiMean_mutuallySingular (a b : ℕ → ℝ) (hns : ¬ Summable fun i => (b i - a i) ^ 2) :
    gaussPiMean b ⟂ₘ gaussPiMean a := by
  set T : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, (b i - a i) ^ 2 with hTdef
  have hT : Tendsto T atTop atTop := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => sq_nonneg _)).1 hns
  have hex : ∀ k : ℕ, ∃ n, (2 : ℝ) ^ k ≤ T n := fun k => (tendsto_atTop.1 hT ((2 : ℝ) ^ k)).exists
  choose N hN using hex
  have hTpos : ∀ k, 0 < T (N k) := fun k => lt_of_lt_of_le (by positivity) (hN k)
  set A : ℕ → Set (ℕ → ℝ) := fun k => {x | T (N k) / 2 ≤ shiftStat a b (N k) x} with hA
  have hmeasS : ∀ n, Measurable (shiftStat a b n) := fun n =>
    Finset.measurable_sum _ fun i _ => (measurable_shiftTerm a b i).comp (measurable_pi_apply i)
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le measurable_const (hmeasS _)
  have hinv : ∀ k, 1 / T (N k) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    rw [one_div_pow, one_div_le_one_div (hTpos k) (by positivity)]
    exact hN k
  have hbound : ∀ k, Var[shiftStat a b (N k); gaussPiMean a] / (T (N k) / 2) ^ 2 ≤ 4 * (1 / 2 : ℝ) ^ k ∧
      Var[shiftStat a b (N k); gaussPiMean b] / (T (N k) / 2) ^ 2 ≤ 4 * (1 / 2 : ℝ) ^ k := by
    intro k
    have hT0 := hTpos k
    have e : T (N k) / (T (N k) / 2) ^ 2 = 4 * (1 / T (N k)) := by field_simp; ring
    rw [variance_shiftStat, variance_shiftStat]
    change T (N k) / _ ≤ _ ∧ T (N k) / _ ≤ _
    rw [e]
    have := hinv k
    constructor <;> linarith
  have h1 : ∀ k, gaussPiMean a (A k) ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hmean : ∫ x, shiftStat a b (N k) x ∂gaussPiMean a = 0 := by
      rw [integral_shiftStat]; simp
    calc gaussPiMean a (A k)
        ≤ gaussPiMean a {x | T (N k) / 2 ≤ |shiftStat a b (N k) x - ∫ y, shiftStat a b (N k) y ∂gaussPiMean a|} := by
          refine measure_mono fun x hx => ?_
          simp only [Set.mem_ofPred_eq, hA] at hx ⊢
          rw [hmean, sub_zero]; exact hx.trans (le_abs_self _)
      _ ≤ ENNReal.ofReal (Var[shiftStat a b (N k); gaussPiMean a] / (T (N k) / 2) ^ 2) :=
          meas_ge_le_variance_div_sq (memLp_shiftStat a b a _) (by linarith [hTpos k])
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hbound k).1
  have h2 : ∀ k, gaussPiMean b (A k)ᶜ ≤ ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hmean : ∫ x, shiftStat a b (N k) x ∂gaussPiMean b = T (N k) := by
      rw [integral_shiftStat]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    calc gaussPiMean b (A k)ᶜ
        ≤ gaussPiMean b {x | T (N k) / 2 ≤ |shiftStat a b (N k) x - ∫ y, shiftStat a b (N k) y ∂gaussPiMean b|} := by
          refine measure_mono fun x hx => ?_
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hA, not_le] at hx ⊢
          rw [hmean, abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith
      _ ≤ ENNReal.ofReal (Var[shiftStat a b (N k); gaussPiMean b] / (T (N k) / 2) ^ 2) :=
          meas_ge_le_variance_div_sq (memLp_shiftStat a b b _) (by linarith [hTpos k])
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hbound k).2
  have hsum : ∑' k, ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ k) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((summable_geometric_two).mul_left 4)]
    exact ENNReal.ofReal_ne_top
  have hBC1 : gaussPiMean a (limsup A atTop) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum h1))
  have hBC2 : gaussPiMean b (limsup (fun k => (A k)ᶜ) atTop) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum h2))
  have hmeas : MeasurableSet (limsup A atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hAm i
  refine ⟨(limsup A atTop)ᶜ, hmeas.compl, ?_, by rw [compl_compl]; exact hBC1⟩
  refine measure_mono_null (fun x hx => ?_) hBC2
  rw [Set.mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently] at hx
  rw [mem_limsup_iff_frequently_mem]
  exact hx.frequently

/-- **Dichotomy for shifts.** `⊗ N(aᵢ,1)` and `⊗ N(bᵢ,1)` are equivalent iff `∑ (bᵢ - aᵢ)² < ∞`, and mutually
singular otherwise. -/
theorem gaussPiMean_dichotomy (a b : ℕ → ℝ) :
    ((gaussPiMean b ≪ gaussPiMean a ∧ gaussPiMean a ≪ gaussPiMean b) ↔ Summable fun i => (b i - a i) ^ 2) ∧
    (gaussPiMean b ⟂ₘ gaussPiMean a ↔ ¬ Summable fun i => (b i - a i) ^ 2) := by
  have hsymm : (Summable fun i => (b i - a i) ^ 2) ↔ Summable fun i => (a i - b i) ^ 2 := by
    simp_rw [show ∀ i, (b i - a i) ^ 2 = (a i - b i) ^ 2 from fun i => by ring]
  have hiff : (gaussPiMean b ≪ gaussPiMean a ∧ gaussPiMean a ≪ gaussPiMean b) ↔
      Summable fun i => (b i - a i) ^ 2 := by
    refine ⟨fun h => ?_, fun hs =>
      ⟨gaussPiMean_absolutelyContinuous a b hs, gaussPiMean_absolutelyContinuous b a (hsymm.1 hs)⟩⟩
    by_contra hns
    have h0 := eq_zero_of_absolutelyContinuous_of_mutuallySingular h.1 (gaussPiMean_mutuallySingular a b hns)
    have : gaussPiMean b Set.univ = 1 := measure_univ
    rw [h0] at this; simp at this
  refine ⟨hiff, fun hs hsum => ?_, gaussPiMean_mutuallySingular a b⟩
  have h0 := eq_zero_of_absolutelyContinuous_of_mutuallySingular (hiff.2 hsum).1 hs
  have : gaussPiMean b Set.univ = 1 := measure_univ
  rw [h0] at this; simp at this

end GaussianLean
