import MLEJets.NlBetaMaternBand
import MLEJets.NlBetaNondeg
import MLEJets.NlBetaLogBook

/-!
# `ass:nlbeta`(ii) for Matérn with the range held fixed: the correlation of `1` and `L_a`

Paper: `supp/part2.tex`, after `ass:nlbeta`: "after `ω = Kξ`, `1` and `log(K/|ω|)` are fixed linearly independent
functions on the unit ball, giving (ii) for `d ≤ 3`". For the Matérn log-density `τ − β log(a + |ω|²)` the functions
of `ass:nlbeta`(ii) at frequency `K` (range held at `a`) are `1` and `s_β^{(K)} = L_a = −log{(a+|ω|²)/K²}`.

Quantitatively, on `S_K = {1 ≤ |ω| ≤ K}`:
* `L_a ≥ log 8` on `{K/8 ≤ |ω| ≤ K/4}` and `L_a ≤ log 4` on `{K/2 ≤ |ω| ≤ K}` (`K² ≥ 16a`), two sub-bands of volume
  `≍ K^d`, so `∫_{S_K}(L_a − t)² ≥ (log 2/2)²c_vK^d` for every `t` (`spread_two_sets`);
* `|L_a| ≤ (2 + C_a)Λ_K` (`Λ_K = lamE K⁻¹`), so `∫_{S_K}L_a² ≤ C K^d` (`intLam_ball_le`);
* hence `∫(L_a − t)² ≥ θ∫L_a²` and `(∫L_a)² ≤ (1 − θ/2)²|S_K|∫L_a²` (`corr_one_of_spread`).

* **`matern_assNlBetaNondeg`**: `AssNlBetaNondeg` on `{1 ≤ |ω| ≤ K}` for `(1, L_a)`, every `d ≥ 1`, `a > 0`
  (`assNlBetaNondeg_two`). This is `ass:nlbeta`(ii) for Matérn when the range is not a jet coordinate (`d ≤ 3`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric Module GaussianLean GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Correlation with the constant from a spread bound**: if `θ∫_Sg² ≤ ∫_S(g − X/|S|)²` (`X = ∫_Sg`), then
`(∫_S 1·g)² ≤ (1 − θ/2)²(∫_S 1²)(∫_S g²)`. -/
lemma corr_one_of_spread {S : Set E} (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤) {g : E → ℝ}
    (hg1 : IntegrableOn g S) (hg2 : IntegrableOn (fun ω => g ω ^ 2) S) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hA : 0 < volume.real S)
    (hspread : θ * ∫ ω in S, g ω ^ 2 ≤ ∫ ω in S, (g ω - (∫ ω in S, g ω) / volume.real S) ^ 2) :
    (∫ ω in S, (fun _ => (1 : ℝ)) ω * g ω) ^ 2 ≤
      (1 - θ / 2) ^ 2 * ((∫ ω in S, (fun _ => (1 : ℝ)) ω ^ 2) * ∫ ω in S, g ω ^ 2) := by
  set A := volume.real S
  set X := ∫ ω in S, g ω
  set B := ∫ ω in S, g ω ^ 2
  have hB : 0 ≤ B := setIntegral_nonneg hSm fun ω _ => sq_nonneg _
  simp only [one_mul, one_pow]
  rw [setIntegral_const, smul_eq_mul, mul_one]
  have hc : IntegrableOn (fun _ : E => (1 : ℝ)) S := integrableOn_const hSf
  have hexp : ∫ ω in S, (g ω - X / A) ^ 2 = B - X ^ 2 / A := by
    have e : (fun ω => (g ω - X / A) ^ 2) = fun ω => g ω ^ 2 - 2 * (X / A) * g ω + (X / A) ^ 2 := by
      funext ω; ring
    have i1 : IntegrableOn (fun ω => g ω ^ 2 - 2 * (X / A) * g ω) S := hg2.sub (hg1.const_mul _)
    have i2 : IntegrableOn (fun ω => 2 * (X / A) * g ω) S := hg1.const_mul _
    rw [e, integral_add i1 (integrableOn_const hSf), integral_sub hg2 i2,
      integral_const_mul, setIntegral_const, smul_eq_mul]
    field_simp
    ring
  rw [hexp] at hspread
  have h1 : X ^ 2 ≤ (1 - θ) * (A * B) := by
    have : X ^ 2 / A ≤ (1 - θ) * B := by linarith
    rw [div_le_iff₀ hA] at this
    linarith
  have h2 : 1 - θ ≤ (1 - θ / 2) ^ 2 := by nlinarith [sq_nonneg θ]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hA.le hB))

/-- **Spread from two sub-sets**: `g ≥ α` on `S₁ ⊆ S`, `g ≤ β` on `S₂ ⊆ S`, `α − β ≥ δ ≥ 0` give
`(δ/2)²min(|S₁|, |S₂|) ≤ ∫_S(g − t)²` for every `t`. -/
lemma spread_two_sets {S S₁ S₂ : Set E} (hSm : MeasurableSet S) (h1m : MeasurableSet S₁) (h2m : MeasurableSet S₂)
    (h1S : S₁ ⊆ S) (h2S : S₂ ⊆ S) (h1f : volume S₁ ≠ ⊤) (h2f : volume S₂ ≠ ⊤) {g : E → ℝ}
    {α β δ : ℝ} (hδ : 0 ≤ δ) (hαβ : δ ≤ α - β) (hg1 : ∀ ω ∈ S₁, α ≤ g ω) (hg2 : ∀ ω ∈ S₂, g ω ≤ β) (t : ℝ)
    (hint : IntegrableOn (fun ω => (g ω - t) ^ 2) S) :
    (δ / 2) ^ 2 * min (volume.real S₁) (volume.real S₂) ≤ ∫ ω in S, (g ω - t) ^ 2 := by
  have hnn : ∀ᵐ ω ∂(volume.restrict S), 0 ≤ (g ω - t) ^ 2 := ae_of_all _ fun ω => sq_nonneg _
  rcases le_or_gt t ((α + β) / 2) with ht | ht
  · have hS1 : (δ / 2) ^ 2 * volume.real S₁ ≤ ∫ ω in S₁, (g ω - t) ^ 2 := by
      have := setIntegral_ge_of_const_le_real (c := (δ / 2) ^ 2) h1m h1f (fun ω hω => by
        have := hg1 ω hω
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2) (hint.mono_set h1S)
      linarith
    calc (δ / 2) ^ 2 * min (volume.real S₁) (volume.real S₂) ≤ (δ / 2) ^ 2 * volume.real S₁ :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ _ := hS1.trans (setIntegral_mono_set hint hnn (Eventually.of_forall h1S))
  · have hS2 : (δ / 2) ^ 2 * volume.real S₂ ≤ ∫ ω in S₂, (g ω - t) ^ 2 := by
      have := setIntegral_ge_of_const_le_real (c := (δ / 2) ^ 2) h2m h2f (fun ω hω => by
        have := hg2 ω hω
        have h' : δ / 2 ≤ t - g ω := by linarith
        calc (δ / 2) ^ 2 ≤ (t - g ω) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
          _ = (g ω - t) ^ 2 := by ring) (hint.mono_set h2S)
      linarith
    calc (δ / 2) ^ 2 * min (volume.real S₁) (volume.real S₂) ≤ (δ / 2) ^ 2 * volume.real S₂ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ _ := hS2.trans (setIntegral_mono_set hint hnn (Eventually.of_forall h2S))

/-- `L_a = −log{(a+|ω|²)/K²}`, the Matérn `s_β^{(K)}` with the range held at `a`. -/
def maternLa (a K : ℝ) (ω : E) : ℝ := -Real.log ((a + ‖ω‖ ^ 2) / K ^ 2)

lemma measurable_maternLa (a K : ℝ) : Measurable (maternLa (d := d) a K) := by
  unfold maternLa
  exact (Real.measurable_log.comp ((measurable_const.add (measurable_norm.pow_const 2)).div_const _)).neg

/-- The constant of `|L_a| ≤ C_aΛ_K`. -/
def maternCa (a : ℝ) : ℝ := 2 + (Real.log (a + 1) + |Real.log (a / (2 * (a + 1)))|)

/-- `|L_a| ≤ C_aΛ_K`, `Λ_K = lamE K⁻¹`. -/
lemma maternLa_abs_le {a : ℝ} (ha : 0 < a) {K : ℝ} (hK : 0 < K) (ω : E) :
    |maternLa a K ω| ≤ maternCa a * lamE K⁻¹ ω := by
  set x := ‖ω‖
  set u := 1 + x
  have hx : 0 ≤ x := norm_nonneg ω
  have hu : 0 < u := by positivity
  have hax : 0 < a + x ^ 2 := by positivity
  have hup : a + x ^ 2 ≤ (a + 1) * u ^ 2 := by simp only [u]; nlinarith
  have hlo : a / (2 * (a + 1)) * u ^ 2 ≤ a + x ^ 2 := by
    have h1 : a / (2 * (a + 1)) * u ^ 2 ≤ a / (a + 1) * (1 + x ^ 2) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simp only [u]; nlinarith [mul_nonneg (mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ a + 1)) (sq_nonneg (x - 1))]
    have h2 : a / (a + 1) * (1 + x ^ 2) ≤ a + x ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hlogu : Real.log (u ^ 2) = 2 * Real.log u := by rw [Real.log_pow]; norm_num
  have hl1 : Real.log (a + x ^ 2) ≤ Real.log (a + 1) + 2 * Real.log u := by
    have := Real.log_le_log hax hup
    rw [Real.log_mul (by positivity) (by positivity), hlogu] at this; exact this
  have hl2 : Real.log (a / (2 * (a + 1))) + 2 * Real.log u ≤ Real.log (a + x ^ 2) := by
    have := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) (by positivity), hlogu] at this; exact this
  have hla1 : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  set Cb := Real.log (a + 1) + |Real.log (a / (2 * (a + 1)))|
  have hCb : |Real.log (a + x ^ 2) - 2 * Real.log u| ≤ Cb := by
    rw [abs_le]; constructor
    · have := neg_abs_le (Real.log (a / (2 * (a + 1)))); simp only [Cb]; linarith
    · have := abs_nonneg (Real.log (a / (2 * (a + 1)))); simp only [Cb]; linarith
  have hLa : maternLa a K ω = -(Real.log (a + x ^ 2) - 2 * Real.log u) - 2 * (Real.log u - Real.log K) := by
    unfold maternLa
    rw [Real.log_div hax.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hlam : lamE K⁻¹ ω = 1 + |Real.log u - Real.log K| := by
    unfold lamE
    rw [Real.log_mul (inv_pos.2 hK).ne' hu.ne', Real.log_inv]; ring_nf
  have hl1' : 1 ≤ lamE K⁻¹ ω := one_le_lamE _ _
  have hCb0 : 0 ≤ Cb := by positivity
  rw [hLa]
  calc |-(Real.log (a + x ^ 2) - 2 * Real.log u) - 2 * (Real.log u - Real.log K)|
      ≤ |Real.log (a + x ^ 2) - 2 * Real.log u| + 2 * |Real.log u - Real.log K| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_two]
    _ ≤ Cb + 2 * |Real.log u - Real.log K| := by linarith
    _ ≤ Cb * lamE K⁻¹ ω + 2 * lamE K⁻¹ ω := by
        rw [hlam]; nlinarith [abs_nonneg (Real.log u - Real.log K)]
    _ = maternCa a * lamE K⁻¹ ω := by simp only [maternCa, Cb]; ring

lemma maternCa_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ maternCa a := by
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ a + 1)
  unfold maternCa; positivity

lemma annulus_sub {α α' K : ℝ} (hK : 0 < K) (h1 : 1 ≤ α * K) (hα' : α' ≤ 1) :
    {ω : E | α * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ α' * K} ⊆ (closedAnnulus 1 K : Set E) := fun ω hω =>
  ⟨h1.trans hω.1, hω.2.trans (by nlinarith)⟩

/-- **`ass:nlbeta`(ii) for Matérn with the range held at `a > 0`**: `AssNlBetaNondeg` on `{1 ≤ |ω| ≤ K}` for
`(1, L_a)`, every `d ≥ 1`. -/
theorem matern_assNlBetaNondeg (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    AssNlBetaNondeg (fun K => (closedAnnulus 1 K : Set E))
      (fun K (i : Fin 2) => ![fun _ : E => (1 : ℝ), maternLa a K] i) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set cv : ℝ := min ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) (1 - (1 / 2) ^ d)
  have hcv : 0 < cv := by
    have h1 : (1 / 8 : ℝ) ^ d < (1 / 4) ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact lt_min (by linarith) (by linarith)
  set Ca := maternCa a
  set CS := intSConst (volume : Measure E) 2
  have hCS : 0 ≤ CS := by
    simp only [CS, intSConst]
    exact setIntegral_nonneg measurableSet_closedBall fun w _ => by positivity
  set θ : ℝ := min 1 ((Real.log 2 / 2) ^ 2 * cv * V / (Ca ^ 2 * CS + 1))
  have hθ0 : 0 < θ := lt_min one_pos (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  set K₀ : ℝ := max 8 (4 * Real.sqrt a)
  refine assNlBetaNondeg_two (fun K => (closedAnnulus 1 K : Set E)) (fun _ _ => 1) (fun K => maternLa a K)
    (c := θ / 2) (K₀ := K₀) (by positivity) (by linarith) (fun K hK => ?_) (fun K hK => ?_) (fun K hK => ?_)
  all_goals
    have hK8 : 8 ≤ K := (le_max_left _ _).trans hK
    have hK0 : 0 < K := by linarith
    have hSm : MeasurableSet (closedAnnulus 1 K : Set E) := closedAnnulus_measurableSet _ _
    have hSsub : (closedAnnulus 1 K : Set E) ⊆ closedBall (0 : E) K := fun ω hω => mem_closedBall_zero_iff.2 hω.2
    have hSf : volume (closedAnnulus 1 K : Set E) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hSsub)
    have : IsFiniteMeasure (volume.restrict (closedAnnulus 1 K : Set E)) := isFiniteMeasure_restrict.2 hSf
  · exact memLp_const 1
  · refine MemLp.of_bound (measurable_maternLa a K).aestronglyMeasurable
      (Ca * (1 + Real.log 3 + Real.log K)) ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun ω hω => ?_))
    rw [Real.norm_eq_abs]
    refine (maternLa_abs_le ha hK0 ω).trans (mul_le_mul_of_nonneg_left
      (lamE_inv_le (by linarith) (by linarith [hω.2])) (maternCa_nonneg ha))
  · -- the correlation bound
    set S : Set E := closedAnnulus 1 K
    set g := maternLa (d := d) a K
    have hgm := measurable_maternLa (d := d) a K
    have hgb : ∀ ω ∈ S, |g ω| ≤ Ca * (1 + Real.log 3 + Real.log K) := fun ω hω =>
      (maternLa_abs_le ha hK0 ω).trans (mul_le_mul_of_nonneg_left
        (lamE_inv_le (by linarith) (by linarith [hω.2])) (maternCa_nonneg ha))
    have hg1 : IntegrableOn g S := Measure.integrableOn_of_bounded hSf hgm.aestronglyMeasurable
      ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun ω hω => by rw [Real.norm_eq_abs]; exact hgb ω hω))
    have hg2 : IntegrableOn (fun ω => g ω ^ 2) S := by
      refine Measure.integrableOn_of_bounded (M := (Ca * (1 + Real.log 3 + Real.log K)) ^ 2) hSf
        (hgm.pow_const 2).aestronglyMeasurable
        ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun ω hω => ?_))
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω hω) 2
    -- the two sub-bands
    set S₁ : Set E := {ω : E | 1 / 8 * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ 1 / 4 * K}
    set S₂ : Set E := {ω : E | 1 / 2 * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ 1 * K}
    have hS1m : MeasurableSet S₁ :=
      (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
    have hS2m : MeasurableSet S₂ :=
      (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
    have hS1S : S₁ ⊆ S := annulus_sub hK0 (by linarith) (by norm_num)
    have hS2S : S₂ ⊆ S := annulus_sub hK0 (by linarith) le_rfl
    have hS1f : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hS1S)
    have hS2f : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hS2S)
    have hv1 := vol_annulus (d := d) hd (α := 1 / 8) (α' := 1 / 4) (by norm_num) (by norm_num) hK0
    have hv2 := vol_annulus (d := d) hd (α := 1 / 2) (α' := 1) (by norm_num) (by norm_num) hK0
    have hvmin : cv * K ^ d * V ≤ min (volume.real S₁) (volume.real S₂) := by
      rw [hv1, hv2, one_pow]
      have hKV : 0 ≤ K ^ d * V := by positivity
      refine le_min ?_ ?_
      · have := mul_le_mul_of_nonneg_right (min_le_left ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) (1 - (1 / 2) ^ d)) hKV
        simp only [cv]; linarith [show ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) * K ^ d * V =
          ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) * (K ^ d * V) by ring,
          show min ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) (1 - (1 / 2) ^ d) * K ^ d * V =
          min ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) (1 - (1 / 2) ^ d) * (K ^ d * V) by ring]
      · have := mul_le_mul_of_nonneg_right (min_le_right ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) (1 - (1 / 2) ^ d)) hKV
        simp only [cv]; linarith [show (1 - (1 / 2 : ℝ) ^ d) * K ^ d * V = (1 - (1 / 2 : ℝ) ^ d) * (K ^ d * V) by ring,
          show min ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) (1 - (1 / 2) ^ d) * K ^ d * V =
          min ((1 / 4 : ℝ) ^ d - (1 / 8) ^ d) (1 - (1 / 2) ^ d) * (K ^ d * V) by ring]
    -- `L_a ≥ log 8` on `S₁`, `L_a ≤ log 4` on `S₂`
    have hK16 : 16 * a ≤ K ^ 2 := by
      have h4 : 4 * Real.sqrt a ≤ K := (le_max_right _ _).trans hK
      have := Real.sq_sqrt ha.le
      nlinarith [Real.sqrt_nonneg a]
    have hg1' : ∀ ω ∈ S₁, Real.log 8 ≤ g ω := fun ω hω => by
      have hx := hω.2
      have hy0 : 0 < (a + ‖ω‖ ^ 2) / K ^ 2 := by positivity
      have hy : (a + ‖ω‖ ^ 2) / K ^ 2 ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : ‖ω‖ ^ 2 ≤ (1 / 4 * K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        nlinarith
      have := Real.log_le_log hy0 hy
      rw [one_div, Real.log_inv] at this
      simp only [g, maternLa]; linarith
    have hg2' : ∀ ω ∈ S₂, g ω ≤ Real.log 4 := fun ω hω => by
      have hx := hω.1
      have hy : 1 / 4 ≤ (a + ‖ω‖ ^ 2) / K ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : (1 / 2 * K) ^ 2 ≤ ‖ω‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
        nlinarith
      have := Real.log_le_log (by norm_num) hy
      rw [one_div, Real.log_inv] at this
      simp only [g, maternLa]; linarith
    have hδ : Real.log 2 ≤ Real.log 8 - Real.log 4 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hA : 0 < volume.real S := by
      have h2 : 0 < volume.real S₂ := by
        rw [hv2]
        have : (1 / 2 : ℝ) ^ d < 1 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
        have : 0 < (1 : ℝ) ^ d - (1 / 2) ^ d := by linarith
        positivity
      exact h2.trans_le (measureReal_mono hS2S hSf)
    -- `∫L_a² ≤ C_a²C_SK^d`
    have hB : ∫ ω in S, g ω ^ 2 ≤ Ca ^ 2 * (CS * K ^ d) := by
      have hSB : S ⊆ closedBall (0 : E) (2 * K) := fun ω hω =>
        mem_closedBall_zero_iff.2 (by linarith [hω.2])
      have hiL := (integrableOn_lamE_sq (volume : Measure E) (inv_pos.2 hK0) (2 * K)).const_mul (Ca ^ 2)
      calc ∫ ω in S, g ω ^ 2 ≤ ∫ ω in S, Ca ^ 2 * lamE K⁻¹ ω ^ 2 := by
            refine setIntegral_mono_on hg2 (IntegrableOn.mono_set hiL hSB) hSm fun ω _ => ?_
            rw [← mul_pow, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (maternLa_abs_le ha hK0 ω) 2
        _ ≤ ∫ ω in closedBall (0 : E) (2 * K), Ca ^ 2 * lamE K⁻¹ ω ^ 2 :=
            setIntegral_mono_set hiL (ae_of_all _ fun ω => by positivity) (Eventually.of_forall hSB)
        _ = Ca ^ 2 * ∫ ω in closedBall (0 : E) (2 * K), lamE K⁻¹ ω ^ 2 := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (intLam_ball_le hd (by linarith)) (sq_nonneg _)
    -- the spread
    set t := (∫ ω in S, g ω) / volume.real S
    have hint : IntegrableOn (fun ω => (g ω - t) ^ 2) S := by
      have e : (fun ω => (g ω - t) ^ 2) = fun ω => g ω ^ 2 - 2 * t * g ω + t ^ 2 := by funext ω; ring
      rw [e]; exact (hg2.sub (hg1.const_mul _)).add (integrableOn_const hSf)
    have hsp := spread_two_sets hSm hS1m hS2m hS1S hS2S hS1f hS2f (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      hδ hg1' hg2' t hint
    have hspread : θ * ∫ ω in S, g ω ^ 2 ≤ ∫ ω in S, (g ω - t) ^ 2 := by
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hvmin (by positivity)) hsp)
      have hB0 : 0 ≤ ∫ ω in S, g ω ^ 2 := setIntegral_nonneg hSm fun ω _ => sq_nonneg _
      have hden : 0 < Ca ^ 2 * CS + 1 := by positivity
      have hθle : θ ≤ (Real.log 2 / 2) ^ 2 * cv * V / (Ca ^ 2 * CS + 1) := min_le_right _ _
      have hKd : 0 < K ^ d := by positivity
      calc θ * ∫ ω in S, g ω ^ 2 ≤ (Real.log 2 / 2) ^ 2 * cv * V / (Ca ^ 2 * CS + 1) * (Ca ^ 2 * (CS * K ^ d)) :=
            mul_le_mul hθle hB hB0 (by positivity)
        _ ≤ (Real.log 2 / 2) ^ 2 * (cv * K ^ d * V) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]
            have : 0 ≤ (Real.log 2 / 2) ^ 2 * cv * V * K ^ d := by positivity
            nlinarith
    have := corr_one_of_spread hSm hSf hg1 hg2 hθ0.le hθ1 hA hspread
    simpa using this

end MLEJets.NlBeta
