import Mathlib

/-!
# Continuous dyadic shells: `∫_{a<|x|≤b} |x|^{-d} w(x̂) dx = A log(b/a)/log 2 + O(A)`

The continuous analogue of `CompanionShellSharp`/`CompanionShellCesaro` (lattice sums), used for the Whittle side
of `cor:closedform` (a2): the integrand `homK w x = |x|^{-d} w(x̂)` is homogeneous of degree `-d`, so the shell
integral `shellI w a b = ∫_{a<|x|≤b} homK w` is invariant under `(a, b) ↦ (ta, tb)` (`shellI_scale`, change of
variables `x = t y`); dyadic shells all carry `A = shellI w 1 2` (`shellI_one_pow`), and

* **`abs_shellI_sub_log_le`**: `|shellI w a b − A log(b/a)/log 2| ≤ A` for `0 < a ≤ b`, `w ≥ 0`.

General (any `d`, any nonnegative angular weight whose shell integrand is integrable). No `sorry`, no `axiom`.
-/

open Real MeasureTheory Set Filter Topology Pointwise

namespace MLEJets.ShellCont

variable {d : ℕ}


/-- The open-closed annulus `{a < |x| ≤ b}`. -/
def ann (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | a < ‖x‖ ∧ ‖x‖ ≤ b}

/-- The homogeneous integrand `|x|^{-d} w(x̂)`. -/
noncomputable def homK (w : (EuclideanSpace ℝ (Fin d)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x‖ ^ (-(d : ℝ)) * w (‖x‖⁻¹ • x)

/-- The shell integral `∫_{a<|x|≤b} |x|^{-d} w(x̂)`. -/
noncomputable def shellI (w : (EuclideanSpace ℝ (Fin d)) → ℝ) (a b : ℝ) : ℝ := ∫ x in ann (d := d) a b, homK w x

lemma measurableSet_ann (a b : ℝ) : MeasurableSet (ann (d := d) a b) :=
  (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

lemma smul_ann {t : ℝ} (ht : 0 < t) (a b : ℝ) : t • ann (d := d) a b = ann (t * a) (t * b) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [ann, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have := (lt_inv_mul_iff₀ ht).1 h1; linarith
    · have := (inv_mul_le_iff₀ ht).1 h2; linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(lt_inv_mul_iff₀ ht).2 (by linarith), (inv_mul_le_iff₀ ht).2 (by linarith)⟩

lemma homK_smul (w : (EuclideanSpace ℝ (Fin d)) → ℝ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    homK w (t • x) = (t ^ d)⁻¹ * homK w x := by
  unfold homK
  have hn : ‖t • x‖ = t * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hdir : ‖t • x‖⁻¹ • (t • x) = ‖x‖⁻¹ • x := by
    rw [hn, smul_smul, mul_inv, mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  rw [hdir, hn, Real.mul_rpow ht.le (norm_nonneg _), Real.rpow_neg ht.le, Real.rpow_natCast]
  ring

/-- **Scale invariance** of the shell integral. -/
theorem shellI_scale (w : (EuclideanSpace ℝ (Fin d)) → ℝ) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    shellI w (t * a) (t * b) = shellI w a b := by
  have h := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (homK w) (ann a b) ht
  simp_rw [homK_smul w ht, smul_ann ht, finrank_euclideanSpace_fin, smul_eq_mul] at h
  rw [integral_const_mul] at h
  have htd : (t ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ht.ne')
  exact (mul_left_cancel₀ htd h).symm

lemma ann_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ann (d := d) a b ∪ ann b c = ann a c := by
  ext x; simp only [ann, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hbc⟩
    · exact ⟨lt_of_le_of_lt hab h1, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases h : ‖x‖ ≤ b
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, h2⟩

lemma ann_disjoint (a b c : ℝ) : Disjoint (ann (d := d) a b) (ann b c) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, h2⟩ ⟨h3, -⟩
  linarith

variable {w : (EuclideanSpace ℝ (Fin d)) → ℝ}

/-- Additivity over adjacent shells. -/
theorem shellI_add (hint : ∀ a b, 0 < a → IntegrableOn (homK w) (ann (d := d) a b)) {a b c : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) : shellI w a b + shellI w b c = shellI w a c := by
  unfold shellI
  rw [← ann_union hab hbc, setIntegral_union (ann_disjoint a b c) (measurableSet_ann b c) (hint a b ha)
    (hint b c (lt_of_lt_of_le ha hab))]

lemma homK_nonneg (hw0 : ∀ x, 0 ≤ w x) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ homK w x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 _)

lemma shellI_nonneg (hw0 : ∀ x, 0 ≤ w x) (a b : ℝ) : 0 ≤ shellI w a b :=
  setIntegral_nonneg (measurableSet_ann a b) fun x _ => homK_nonneg hw0 x

/-- Dyadic shells: `shellI w 1 2^n = n · shellI w 1 2`. -/
theorem shellI_one_pow (hint : ∀ a b, 0 < a → IntegrableOn (homK w) (ann (d := d) a b)) (n : ℕ) :
    shellI w 1 (2 ^ n) = n * shellI w 1 2 := by
  induction n with
  | zero =>
    have h0 : ann (d := d) (1 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun x hx => absurd hx.2 (not_le.2 hx.1)
    simp [shellI, h0]
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [← shellI_add hint one_pos h1 (by rw [pow_succ]; linarith), ih]
    have := shellI_scale w (pow_pos (by norm_num : (0 : ℝ) < 2) n) 1 2
    rw [mul_one, ← pow_succ] at this
    rw [this]; push_cast; ring

/-- Monotonicity in the outer radius. -/
theorem shellI_mono (hint : ∀ a b, 0 < a → IntegrableOn (homK w) (ann (d := d) a b)) (hw0 : ∀ x, 0 ≤ w x)
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) : shellI w a b ≤ shellI w a c := by
  rw [← shellI_add hint ha hab hbc]; linarith [shellI_nonneg hw0 b c]

/-- **Log asymptotic with bounded error**: `|shellI w 1 R − A log R/log 2| ≤ A` for `R ≥ 1`, `A = shellI w 1 2`. -/
theorem abs_shellI_one_sub_log_le (hint : ∀ a b, 0 < a → IntegrableOn (homK w) (ann (d := d) a b))
    (hw0 : ∀ x, 0 ≤ w x) {R : ℝ} (hR : 1 ≤ R) :
    |shellI w 1 R - shellI w 1 2 * Real.log R / Real.log 2| ≤ shellI w 1 2 := by
  set A := shellI w 1 2
  have hA : 0 ≤ A := shellI_nonneg hw0 1 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hR
  set x := Real.log R / Real.log 2
  have hx : 0 ≤ x := div_nonneg hlR hl2.le
  set n := ⌊x⌋₊
  have hn1 : (n : ℝ) ≤ x := Nat.floor_le hx
  have hn2 : x < n + 1 := Nat.lt_floor_add_one x
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ m ≤ R ↔ (m : ℝ) ≤ x := fun m => by
    rw [le_div_iff₀ hl2, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by linarith)]
  have hlo : (2 : ℝ) ^ n ≤ R := (hpow n).2 hn1
  have hhi : R ≤ (2 : ℝ) ^ (n + 1) := by
    by_contra hc; push Not at hc
    have := (hpow (n + 1)).1 hc.le; push_cast at this; linarith
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have L1 := shellI_mono hint hw0 one_pos h1 hlo
  have L2 := shellI_mono hint hw0 one_pos hR hhi
  rw [shellI_one_pow hint] at L1 L2
  have hxA : A * Real.log R / Real.log 2 = A * x := by simp only [x]; ring
  rw [hxA, abs_le]
  push_cast at L2
  constructor <;> nlinarith

/-- **`|shellI w a b − A log(b/a)/log 2| ≤ A`** for `0 < a ≤ b`. -/
theorem abs_shellI_sub_log_le (hint : ∀ a b, 0 < a → IntegrableOn (homK w) (ann (d := d) a b))
    (hw0 : ∀ x, 0 ≤ w x) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |shellI w a b - shellI w 1 2 * Real.log (b / a) / Real.log 2| ≤ shellI w 1 2 := by
  have h := abs_shellI_one_sub_log_le hint hw0 (R := b / a) ((one_le_div ha).2 hab)
  rwa [← shellI_scale w ha 1 (b / a), mul_one, mul_div_cancel₀ _ ha.ne'] at h

/-- Bounded, nonnegative-norm-measurable weights give integrable shell integrands. -/
theorem integrableOn_homK {M : ℝ} (hwm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => w (‖x‖⁻¹ • x)))
    (hwM : ∀ x, |w x| ≤ M) {a b : ℝ} (ha : 0 < a) : IntegrableOn (homK w) (ann (d := d) a b) := by
  have hfin : volume (ann (d := d) a b) < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => (Metric.mem_closedBall.2 (by simpa using hx.2)))
      (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := b))
  refine Measure.integrableOn_of_bounded (M := a ^ (-(d : ℝ)) * M) hfin.ne ?_ ?_
  · show AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (-(d : ℝ)) * w (‖x‖⁻¹ • x)) _
    exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable.mul hwm
  · refine (ae_restrict_iff' (measurableSet_ann a b)).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < ‖x‖ := lt_trans ha hx.1
    rw [homK, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have hM : 0 ≤ M := le_trans (abs_nonneg _) (hwM 0)
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hx.1.le (by simp)) (hwM _) (abs_nonneg _)
      (Real.rpow_nonneg ha.le _)

/-- Weights continuous and bounded on the unit sphere give integrable shell integrands. -/
theorem integrableOn_homK_sphere {M : ℝ}
    (hwc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => w (‖x‖⁻¹ • x)) {0}ᶜ)
    (hwM : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |w y| ≤ M) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (homK w) (ann (d := d) a b) := by
  have hsub : ann (d := d) a b ⊆ {0}ᶜ := fun x hx h0 => by
    rw [Set.mem_singleton_iff] at h0; have := hx.1; rw [h0, norm_zero] at this; linarith
  have hfin : volume (ann (d := d) a b) < ⊤ :=
    lt_of_le_of_lt (measure_mono fun x hx => (Metric.mem_closedBall.2 (by simpa using hx.2)))
      (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := b))
  refine IntegrableOn.of_bound hfin ?_ (a ^ (-(d : ℝ)) * M) ?_
  · have hn : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ (-(d : ℝ))) {0}ᶜ :=
      continuous_norm.continuousOn.rpow_const fun x hx => Or.inl (norm_ne_zero_iff.2 hx)
    exact ((hn.mul hwc).mono hsub).aestronglyMeasurable (measurableSet_ann a b)
  · refine (ae_restrict_iff' (measurableSet_ann a b)).2 (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < ‖x‖ := lt_trans ha hx.1
    have hsph : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    rw [homK, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hx.1.le (by simp)) (hwM _ hsph) (abs_nonneg _)
      (Real.rpow_nonneg ha.le _)

end MLEJets.ShellCont
