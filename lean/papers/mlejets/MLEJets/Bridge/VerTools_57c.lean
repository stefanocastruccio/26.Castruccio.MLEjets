import MLEJets.Bridge.VerDefs_57c

/-!
# Tools for `thm:lk-verify`: restricted norms, spectrum, Bessel bounds, spectral measure, with noise and on a set `Ω`
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace MLEJets.Verify57c

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric Matrix
open scoped ENNReal ComplexConjugate ComplexOrder

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section One

variable {F : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin d)}
  {Ω : Set (EuclideanSpace ℝ (Fin d))}

lemma mul_mono_Ω (hF0 : ∀ ω, 0 ≤ F ω) (hoff : ∀ ω ∉ Ω, F ω = 0) {a b c : E → ℝ} (hc : ∀ ω, 0 ≤ c ω)
    (h : ∀ ω ∈ Ω, a ω ≤ b ω) (ω : E) : a ω * c ω * F ω ≤ b ω * c ω * F ω := by
  by_cases hω : ω ∈ Ω
  · rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (h ω hω) (mul_nonneg (hc ω) (hF0 ω))
  · rw [hoff ω hω, mul_zero, mul_zero]

lemma sigma_mono_57c (hF0 : ∀ ω, 0 ≤ F ω) (hoff : ∀ ω ∉ Ω, F ω = 0) {g h : E → ℝ} (hgh : ∀ ω ∈ Ω, |g ω| ≤ h ω) (c : ℝ) :
    sigmaG_55e F s t g c ≤ sigmaG_55e F s t h c := by
  refine iSup₂_mono fun a _ => ENNReal.rpow_le_rpow (add_le_add ?_ le_rfl) (by norm_num)
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (mul_mono_Ω hF0 hoff
    (a := fun ω => g ω ^ 2) (b := fun ω => h ω ^ 2) (c := fun ω => ‖trig t a ω‖ ^ 2) (fun _ => sq_nonneg _) (fun ω hω => ?_) ω)
  show g ω ^ 2 ≤ h ω ^ 2
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgh ω hω) 2

lemma rpow_half_le {x : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B) (h : x ≤ ENNReal.ofReal (B ^ 2)) : x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B := by
  calc _ ≤ (ENNReal.ofReal B ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow (by rwa [← ENNReal.ofReal_pow hB]) (by norm_num)
    _ = ENNReal.ofReal B := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma sigma_le_57c (hF0 : ∀ ω, 0 ≤ F ω) (hoff : ∀ ω ∉ Ω, F ω = 0) {g : E → ℝ} {c B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ ω ∈ Ω, |g ω| ≤ B) (hc : |c| ≤ B) : sigmaG_55e F s t g c ≤ ENNReal.ofReal B := by
  refine iSup₂_le fun a ha => rpow_half_le hB ?_
  have h2 : ∀ x : ℝ, |x| ≤ B → x ^ 2 ≤ B ^ 2 := fun x hx => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  calc gNormSq_55e F s t g c a ≤ ENNReal.ofReal (B ^ 2) * vNormSq_55e F s t a := by
        unfold gNormSq_55e vNormSq_55e
        rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine add_le_add (lintegral_mono fun ω => ?_) (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (h2 c hc) (by positivity)))
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_mono_Ω hF0 hoff (fun _ => sq_nonneg _) (fun ω hω => h2 _ (hg ω hω)) ω)
    _ = _ := by rw [ha, mul_one]

lemma sigma_trunc_57c (hFm : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω) {g : E → ℝ} (hgm : Measurable g) {A B1 B2 B3 B c : ℝ}
    (hB : 0 ≤ B) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (h1 : ∀ ω, ‖ω‖ ≤ A → g ω ^ 2 ≤ B1)
    (h2 : varkappa_55e F s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * F ω) ≤ ENNReal.ofReal B2)
    (h3 : c ^ 2 ≤ B3) (hB12 : B1 + B3 + B2 ≤ B ^ 2) : sigmaG_55e F s t g c ≤ ENNReal.ofReal B := by
  have hB3 : 0 ≤ B3 := (sq_nonneg _).trans h3
  have h := sigma_sq_le_55e (s := s) (t := t) hFm hF0 hgm c A
  have h4 : sigmaG_55e F s t g c ^ 2 ≤ ENNReal.ofReal B ^ 2 := by
    refine h.trans ?_
    refine (add_le_add (add_le_add (iSup₂_le fun ω hω => ENNReal.ofReal_le_ofReal (h1 ω hω))
      (ENNReal.ofReal_le_ofReal h3)) h2).trans ?_
    rw [← ENNReal.ofReal_add hB1 hB3, ← ENNReal.ofReal_add (by positivity) hB2, ← ENNReal.ofReal_pow hB]
    exact ENNReal.ofReal_le_ofReal hB12
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h4

lemma spec_range_57c (hF0 : ∀ ω, 0 ≤ F ω) (hoff : ∀ ω ∉ Ω, F ω = 0) {r : E → ℝ} {ρ c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ ω ∈ Ω, c ≤ 1 + r ω ∧ 1 + r ω ≤ C) (hρ : c ≤ 1 + ρ ∧ 1 + ρ ≤ C) : SpecIn_57c F s t r ρ c C := by
  intro a
  have hn : 0 ≤ s ^ 2 * ∑ k, ‖a k‖ ^ 2 := by positivity
  unfold quadF_57c vNormSq_55e
  rw [mul_add, mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hC]
  constructor
  · refine add_le_add (lintegral_mono fun ω => ?_) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ.1 hn))
    rw [← ENNReal.ofReal_mul hc, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_mono_Ω hF0 hoff (a := fun _ => c) (b := fun ω => 1 + r ω) (fun _ => sq_nonneg _)
      (fun ω hω => (h ω hω).1) ω)
  · refine add_le_add (lintegral_mono fun ω => ?_) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ.2 hn))
    rw [← ENNReal.ofReal_mul hC, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_mono_Ω hF0 hoff (b := fun _ => C) (a := fun ω => 1 + r ω) (fun _ => sq_nonneg _)
      (fun ω hω => (h ω hω).2) ω)

lemma vNorm_fin_57c (hI : Integrable F) (a : Fin n → ℂ) : vNormSq_55e F s t a ≠ ∞ := by
  unfold vNormSq_55e
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩
  have := (integrable_mul_norm_trig_sq t a hI).lintegral_lt_top.ne
  simpa only [mul_comm] using this

/-- `|w₁(ω)|² ≤ ϰ‖w‖²` if `ϰ < ∞`. -/
lemma sq_le_vk_57c (hFm : Measurable F) (hI : Integrable F) (hvk : varkappa_55e F s t ≠ ∞) (c : Fin n → ℂ) (ω : E) :
    ENNReal.ofReal (‖trig t c ω‖ ^ 2) ≤ varkappa_55e F s t * vNormSq_55e F s t c := by
  have hfin := vNorm_fin_57c (s := s) (t := t) hI c
  rcases eq_or_ne (vNormSq_55e F s t c) 0 with h0 | h0
  · -- `‖w‖ = 0`: scale
    rw [h0, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    by_contra hcon
    push Not at hcon
    set x := ‖trig t c ω‖ ^ 2
    set K := (varkappa_55e F s t).toReal
    have hK : 0 ≤ K := ENNReal.toReal_nonneg
    set a : ℂ := ((√((K + 1) / x) : ℝ) : ℂ)
    have ha : ‖a‖ ^ 2 = (K + 1) / x := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    have h1 : vNormSq_55e F s t (fun k => a * c k) ≤ 1 := by rw [vNormSq_smul_55e hFm, h0, mul_zero]; exact zero_le_one
    have h := sq_le_varkappa_55e h1 ω
    rw [trig_smul_55e, norm_mul, mul_pow, ha, div_mul_cancel₀ _ hcon.ne', ← ENNReal.ofReal_toReal hvk,
      ENNReal.ofReal_le_ofReal_iff hK] at h
    linarith
  · set r := (vNormSq_55e F s t c).toReal with hr
    have hr0 : 0 < r := ENNReal.toReal_pos h0 hfin
    set a : ℂ := ((1 / √r : ℝ) : ℂ)
    have ha : ‖a‖ ^ 2 = 1 / r := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hr0.le, one_pow]
    have hunit : vNormSq_55e F s t (fun k => a * c k) = 1 := by
      rw [vNormSq_smul_55e hFm, ha, ← ENNReal.ofReal_toReal hfin, ← hr, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel hr0.ne', ENNReal.ofReal_one]
    have h := sq_le_varkappa_55e hunit.le ω
    rw [trig_smul_55e, norm_mul, mul_pow, ha] at h
    rw [← ENNReal.ofReal_toReal hfin, ← hr]
    calc ENNReal.ofReal (‖trig t c ω‖ ^ 2) = ENNReal.ofReal (1 / r * ‖trig t c ω‖ ^ 2) * ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_left h _

/-- **Truncated symbols** (F1): `1+r ∈ [c,C]` for `|ω| ≤ A`, `1+ρ ∈ [c,C]`, tails `ϰ∫_{|ω|>A}F ≤ 1/2`, `ϰ∫_{|ω|>A}(1+r)F ≤ 1`. -/
theorem spec_trunc_57c (hFm : Measurable F) (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) (hvk : varkappa_55e F s t ≠ ∞)
    {r : E → ℝ} (hrm : Measurable r) (hr0 : ∀ ω, 0 ≤ 1 + r ω) {ρ c C A : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ ω, ‖ω‖ ≤ A → c ≤ 1 + r ω ∧ 1 + r ω ≤ C) (hρ : c ≤ 1 + ρ ∧ 1 + ρ ≤ C)
    (h1 : varkappa_55e F s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (F ω) ≤ ENNReal.ofReal (1 / 2))
    (h2 : varkappa_55e F s t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal ((1 + r ω) * F ω) ≤ 1) :
    SpecIn_57c F s t r ρ (c / 2) (C + 1) := by
  intro a
  set V := vNormSq_55e F s t a with hV
  have htm : Measurable (trig t a) := (continuous_trig_55e a).measurable
  have hVfin : V ≠ ∞ := vNorm_fin_57c hI a
  set S : Set E := {ω | A < ‖ω‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  set V2 := ENNReal.ofReal (s ^ 2 * ∑ k, ‖a k‖ ^ 2) with hV2
  have hn : 0 ≤ s ^ 2 * ∑ k, ‖a k‖ ^ 2 := by positivity
  set I1 := ∫⁻ ω in S, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * F ω)
  set I2 := ∫⁻ ω in Sᶜ, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * F ω)
  have hVs : V = I1 + (I2 + V2) := by
    rw [hV]; unfold vNormSq_55e; rw [← lintegral_add_compl _ hS, add_assoc]
  have htail : ∀ g : E → ℝ, (∀ ω, 0 ≤ g ω) → Measurable g → ∫⁻ ω in S, ENNReal.ofReal (g ω * ‖trig t a ω‖ ^ 2 * F ω) ≤
      (varkappa_55e F s t * ∫⁻ ω in S, ENNReal.ofReal (g ω * F ω)) * V := by
    intro g hg hgm
    calc _ ≤ ∫⁻ ω in S, (varkappa_55e F s t * V) * ENNReal.ofReal (g ω * F ω) := by
          refine lintegral_mono fun ω => ?_
          have e : g ω * ‖trig t a ω‖ ^ 2 * F ω = ‖trig t a ω‖ ^ 2 * (g ω * F ω) := by ring
          rw [e, ENNReal.ofReal_mul (sq_nonneg _)]
          exact mul_le_mul_left (sq_le_vk_57c hFm hI hvk a ω) _
      _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]; ring
  have htail1 : I1 ≤ ENNReal.ofReal (1 / 2) * V := by
    have := htail (fun _ => 1) (fun _ => zero_le_one) measurable_const
    simp only [one_mul] at this
    exact this.trans (mul_le_mul_left h1 _)
  have hhalf : ENNReal.ofReal (1 / 2) * V ≤ I2 + V2 := by
    have h5 : V ≤ ENNReal.ofReal (1 / 2) * V + (I2 + V2) := hVs.le.trans (add_le_add htail1 le_rfl)
    have h6 : V = ENNReal.ofReal (1 / 2) * V + ENNReal.ofReal (1 / 2) * V := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h7 : ENNReal.ofReal (1 / 2) * V ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin
    conv_lhs at h5 => rw [h6]
    exact (ENNReal.add_le_add_iff_left h7).1 h5
  have hin : ∀ ω ∈ Sᶜ, ‖ω‖ ≤ A := fun ω hω => not_lt.1 hω
  have hq : quadF_57c F s t r ρ a = (∫⁻ ω in S, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * F ω)) +
      ((∫⁻ ω in Sᶜ, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * F ω)) +
        ENNReal.ofReal ((1 + ρ) * (s ^ 2 * ∑ k, ‖a k‖ ^ 2))) := by
    unfold quadF_57c; rw [← lintegral_add_compl _ hS, add_assoc]
  rw [hq]
  constructor
  · calc ENNReal.ofReal (c / 2) * V = ENNReal.ofReal c * (ENNReal.ofReal (1 / 2) * V) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc]; congr 2; ring
      _ ≤ ENNReal.ofReal c * (I2 + V2) := mul_le_mul_right hhalf _
      _ ≤ (∫⁻ ω in Sᶜ, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * F ω)) +
          ENNReal.ofReal ((1 + ρ) * (s ^ 2 * ∑ k, ‖a k‖ ^ 2)) := by
          rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hc]
          refine add_le_add (setLIntegral_mono' hS.compl fun ω hω => ?_)
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ.1 hn))
          rw [← ENNReal.ofReal_mul hc, mul_assoc (1 + r ω)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h ω (hin ω hω)).1 (mul_nonneg (sq_nonneg _) (hF0 ω)))
      _ ≤ _ := le_add_self
  · have h3 := (htail (fun ω => 1 + r ω) hr0 (by fun_prop)).trans (mul_le_mul_left h2 _)
    have h4 : (∫⁻ ω in Sᶜ, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * F ω)) +
        ENNReal.ofReal ((1 + ρ) * (s ^ 2 * ∑ k, ‖a k‖ ^ 2)) ≤ ENNReal.ofReal C * V := by
      calc _ ≤ ENNReal.ofReal C * (I2 + V2) := by
            rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hC]
            refine add_le_add (setLIntegral_mono' hS.compl fun ω hω => ?_)
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ.2 hn))
            rw [← ENNReal.ofReal_mul hC, mul_assoc (1 + r ω)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h ω (hin ω hω)).2 (mul_nonneg (sq_nonneg _) (hF0 ω)))
        _ ≤ _ := mul_le_mul_right (by rw [hVs]; exact le_add_self) _
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hC zero_le_one, ENNReal.ofReal_one]; ring

/-! ### The Gram matrix of the observation vectors -/

/-- `⟨v_k, v_l⟩`. -/
def gramV (F : E → ℝ) (s : ℝ) (t : Fin n → E) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k l =>
  vInner_57c F s t (Pi.single k 1) (Pi.single l 1)

lemma trig_single (k : Fin n) (ω : E) : trig t (Pi.single k 1) ω = Complex.exp (Complex.I * (inner ℝ (t k) ω : ℂ)) := by
  unfold trig
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

lemma trig_eq_sum (c : Fin n → ℂ) (ω : E) : trig t c ω = ∑ k, c k * trig t (Pi.single k 1) ω := by
  simp only [trig_single]; rfl

lemma int_trig (hI : Integrable F) (c c' : Fin n → ℂ) :
    Integrable fun ω => conj (trig t c ω) * trig t c' ω * (F ω : ℂ) := by
  refine Integrable.bdd_mul (c := (∑ l, ‖c l‖) * ∑ l, ‖c' l‖) hI.ofReal ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((Complex.continuous_conj.comp (continuous_trig_55e c)).mul (continuous_trig_55e c')).aestronglyMeasurable
  · rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (norm_trig_le t c ξ) (norm_trig_le t c' ξ) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

lemma vInner_eq (hI : Integrable F) (c c' : Fin n → ℂ) :
    vInner_57c F s t c c' = star c ⬝ᵥ (gramV F s t *ᵥ c') := by
  have h1 : ∫ ω, conj (trig t c ω) * trig t c' ω * (F ω : ℂ) = ∑ k, ∑ l, conj (c k) * c' l *
      ∫ ω, conj (trig t (Pi.single k 1) ω) * trig t (Pi.single l 1) ω * (F ω : ℂ) := by
    have e : (fun ω => conj (trig t c ω) * trig t c' ω * (F ω : ℂ)) = fun ω => ∑ k, ∑ l, conj (c k) * c' l *
        (conj (trig t (Pi.single k 1) ω) * trig t (Pi.single l 1) ω * (F ω : ℂ)) := by
      funext ω
      rw [trig_eq_sum c, trig_eq_sum c', map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]; ring
    rw [e, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (int_trig hI _ _).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (int_trig hI _ _).const_mul _]
    simp only [integral_const_mul]
  have h2 : ∀ k l : Fin n, ∑ j, conj ((Pi.single k 1 : Fin n → ℂ) j) * (Pi.single l 1 : Fin n → ℂ) j = if k = l then 1 else 0 := by
    intro k l
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp [Pi.single_apply]
  unfold vInner_57c gramV
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, vInner_57c, h2, Pi.star_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e3 : (s : ℂ) ^ 2 * (conj (c k) * c' k) = ∑ l, conj (c k) * c' l * ((s : ℂ) ^ 2 * if k = l then 1 else 0) := by
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl.symm]) (by simp)]; simp; ring
  rw [e3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by simp only [RCLike.star_def]; ring

lemma vInner_self (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) (c : Fin n → ℂ) :
    vInner_57c F s t c c = (((vNormSq_55e F s t c).toReal : ℝ) : ℂ) := by
  have hint : Integrable fun ω => ‖trig t c ω‖ ^ 2 * F ω := by
    simpa only [mul_comm] using integrable_mul_norm_trig_sq t c hI
  have h1 : ∫ ω, conj (trig t c ω) * trig t c ω * (F ω : ℂ) = ((∫ ω, ‖trig t c ω‖ ^ 2 * F ω : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show conj (trig t c ω) * trig t c ω * (F ω : ℂ) = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
  have h2 : ∑ k, conj (c k) * c k = ((∑ k, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
  unfold vInner_57c vNormSq_55e
  rw [h1, h2, ENNReal.toReal_add ?_ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hF0 ω)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (hF0 ω))]
  · push_cast; ring
  · exact hint.lintegral_lt_top.ne

/-- The rows of `A` are orthonormal in `V`. -/
def ONB (F : E → ℝ) (s : ℝ) (t : Fin n → E) (A : Fin n → Fin n → ℂ) : Prop :=
  ∀ i k, vInner_57c F s t (A i) (A k) = if i = k then 1 else 0

lemma ONB.mat (hI : Integrable F) {A : Fin n → Fin n → ℂ} (hA : ONB F s t A) :
    (Matrix.of A).map conj * (gramV F s t * (Matrix.of A)ᵀ) = 1 := by
  ext i k
  rw [Matrix.one_apply, ← hA i k, vInner_eq hI]
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
    Pi.star_apply, RCLike.star_def]

/-- `‖∑_iβ_iA_i‖² = ∑|β_i|²`. -/
lemma ONB.norm (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) {A : Fin n → Fin n → ℂ} (hA : ONB F s t A) (β : Fin n → ℂ) :
    vNormSq_55e F s t ((Matrix.of A)ᵀ *ᵥ β) = ENNReal.ofReal (∑ i, ‖β i‖ ^ 2) := by
  have h1 := vInner_self (s := s) (t := t) hI hF0 ((Matrix.of A)ᵀ *ᵥ β)
  rw [vInner_eq hI] at h1
  have h2 : star ((Matrix.of A)ᵀ *ᵥ β) ⬝ᵥ (gramV F s t *ᵥ ((Matrix.of A)ᵀ *ᵥ β)) = star β ⬝ᵥ β := by
    have e : star ((Matrix.of A)ᵀ *ᵥ β) = star β ᵥ* (Matrix.of A).map conj := by
      rw [Matrix.star_mulVec]; rfl
    rw [e, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hA.mat hI, Matrix.one_mulVec]
  have h3 : star β ⬝ᵥ β = ((∑ i, ‖β i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [h2, h3] at h1
  have h4 : ∑ i, ‖β i‖ ^ 2 = (vNormSq_55e F s t ((Matrix.of A)ᵀ *ᵥ β)).toReal := by exact_mod_cast h1
  rw [h4, ENNReal.ofReal_toReal (vNorm_fin_57c hI _)]

lemma trig_comb (A : Fin n → Fin n → ℂ) (β : Fin n → ℂ) (ω : E) :
    trig t ((Matrix.of A)ᵀ *ᵥ β) ω = ∑ i, β i * trig t (A i) ω := by
  unfold trig
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- `∑_i|φ_i(ω)|² = k(ω)` for an orthonormal basis. -/
lemma ONB.christ (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) {A : Fin n → Fin n → ℂ} (hA : ONB F s t A) (ω : E) :
    ENNReal.ofReal (∑ i, ‖trig t (A i) ω‖ ^ 2) = christK_55e F s t ω := by
  set S := ∑ i, ‖trig t (A i) ω‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine le_antisymm ?_ (iSup₂_le fun c hc => ENNReal.ofReal_le_ofReal ?_)
  · rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    set z : ℂ := (((√S)⁻¹ : ℝ) : ℂ)
    have hz : ‖z‖ ^ 2 = S⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hS0]
    set β : Fin n → ℂ := fun i => z * conj (trig t (A i) ω)
    have hnorm : vNormSq_55e F s t ((Matrix.of A)ᵀ *ᵥ β) ≤ 1 := by
      rw [hA.norm hI hF0, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [β, norm_mul, mul_pow, hz, RCLike.norm_conj]
      rw [← Finset.mul_sum]; exact inv_mul_cancel₀ h0.ne'
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (le_iSup₂ (f := fun (c : Fin n → ℂ)
      (_ : vNormSq_55e F s t c ≤ 1) => ENNReal.ofReal (‖trig t c ω‖ ^ 2)) _ hnorm)
    have e6 : trig t ((Matrix.of A)ᵀ *ᵥ β) ω = z * ((S : ℝ) : ℂ) := by
      rw [trig_comb]
      simp only [β, S]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [e6, norm_mul, mul_pow, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
  · -- every `c` is a combination of the rows
    have h1 := hA.mat hI
    rw [← Matrix.mul_assoc] at h1
    have h2 : (Matrix.of A)ᵀ * ((Matrix.of A).map conj * gramV F s t) = 1 := mul_eq_one_comm.1 h1
    set β : Fin n → ℂ := ((Matrix.of A).map conj * gramV F s t) *ᵥ c
    have hc' : (Matrix.of A)ᵀ *ᵥ β = c := by simp only [β]; rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    have h3 : ∑ i, ‖β i‖ ^ 2 ≤ 1 := by
      rw [← hc', hA.norm hI hF0, ← ENNReal.ofReal_one] at hc
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hc
    rw [← hc', trig_comb]
    calc ‖∑ i, β i * trig t (A i) ω‖ ^ 2 ≤ (∑ i, ‖β i‖ * ‖trig t (A i) ω‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
          exact Finset.sum_congr rfl fun i _ => norm_mul _ _
      _ ≤ (∑ i, ‖β i‖ ^ 2) * ∑ i, ‖trig t (A i) ω‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 1 * S := mul_le_mul_of_nonneg_right h3 hS0
      _ = S := one_mul _

lemma muT_eq_57c (hFm : Measurable F) :
    muT_55e F s t = volume.withDensity fun ω => ENNReal.ofReal (F ω) * christK_55e F s t ω := by
  unfold muT_55e
  rw [← withDensity_mul _ (by fun_prop) measurable_christK_55e]
  rfl

/-- `∑_i∫h|φ_i|²F = ∫h dμ_T`. -/
lemma ONB.bessel (hFm : Measurable F) (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) {A : Fin n → Fin n → ℂ} (hA : ONB F s t A)
    {h : E → ℝ} (hhm : Measurable h) (hh : ∀ ω, 0 ≤ h ω) :
    ∑ i, ∫⁻ ω, ENNReal.ofReal (h ω * ‖trig t (A i) ω‖ ^ 2 * F ω) = ∫⁻ ω, ENNReal.ofReal (h ω) ∂(muT_55e F s t) := by
  have htm : ∀ i, Measurable (trig t (A i)) := fun i => (continuous_trig_55e (A i)).measurable
  rw [← lintegral_finsetSum _ (fun i _ => by have := htm i; fun_prop), muT_eq_57c hFm,
    lintegral_withDensity_eq_lintegral_mul volume (f := fun ω => ENNReal.ofReal (F ω) * christK_55e F s t ω)
      ((by fun_prop : Measurable fun ω => ENNReal.ofReal (F ω)).mul measurable_christK_55e) (by fun_prop)]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [← hA.christ hI hF0, ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg (hh ω) (sq_nonneg _)) (hF0 ω),
    ← ENNReal.ofReal_mul (hF0 ω), ← ENNReal.ofReal_mul (mul_nonneg (hF0 ω) (Finset.sum_nonneg fun i _ => sq_nonneg _)),
    ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1; ring

/-- The noise parts of an orthonormal basis: `∑_i s²|A_i|² ≤ n`. -/
lemma ONB.noise (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) {A : Fin n → Fin n → ℂ} (hA : ONB F s t A) :
    ∑ i, s ^ 2 * ∑ k, ‖A i k‖ ^ 2 ≤ n := by
  have h : ∀ i, s ^ 2 * ∑ k, ‖A i k‖ ^ 2 ≤ 1 := by
    intro i
    have h1 := vInner_self (s := s) (t := t) hI hF0 (A i)
    rw [hA i i, ite_eq_left rfl] at h1
    have h2 : (vNormSq_55e F s t (A i)).toReal = 1 := by exact_mod_cast h1.symm
    have h3 : vNormSq_55e F s t (A i) = 1 := by
      rw [← ENNReal.ofReal_toReal (vNorm_fin_57c hI _), h2, ENNReal.ofReal_one]
    have h4 : ENNReal.ofReal (s ^ 2 * ∑ k, ‖A i k‖ ^ 2) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one, ← h3]; exact le_add_self
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h4
  calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = n := by simp

/-- **(F3) for the spectral measure** (`lem:gdhs`(a)), with or without noise. -/
theorem F3at_muT (hFm : Measurable F) (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) : F3at_57c F s t (muT_55e F s t) := by
  intro A hA g hg c
  have hA : ONB F s t A := hA
  have hn : ∀ x : ℝ, 0 ≤ x → ∑ i, ENNReal.ofReal (x * (s ^ 2 * ∑ k, ‖A i k‖ ^ 2)) ≤ ENNReal.ofReal (x * n) := fun x hx => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hA.noise hI hF0) hx)
  constructor
  · unfold gNormSq_55e
    rw [Finset.sum_add_distrib]
    exact add_le_add (hA.bessel hFm hI hF0 (h := fun ω => g ω ^ 2) (by fun_prop) fun ω => sq_nonneg _).le (hn _ (sq_nonneg _))
  · rw [Finset.sum_add_distrib]
    exact add_le_add (hA.bessel hFm hI hF0 (h := fun ω => |g ω|) (by fun_prop) fun ω => abs_nonneg _).le (hn _ (abs_nonneg _))

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma exists_factor {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) : ∃ U : Matrix (Fin n) (Fin n) ℂ, G = Uᴴ * U :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg

/-- `V` has an orthonormal basis. -/
lemma exists_ONB (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω) (hind : ∀ c : Fin n → ℂ, vNormSq_55e F s t c = 0 → c = 0) :
    ∃ A, ONB F s t A := by
  have hG : (gramV F s t).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_
    · ext k l
      rw [Matrix.conjTranspose_apply]
      simp only [gramV, Matrix.of_apply, vInner_57c, RCLike.star_def, map_add, map_mul, map_sum, map_pow, Complex.conj_ofReal,
        ← integral_conj]
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
      · congr 1; exact Finset.sum_congr rfl fun j _ => by simp only [Complex.conj_conj]; ring
    · rw [← vInner_eq hI, vInner_self hI hF0]
      have h1 : 0 < (vNormSq_55e F s t c).toReal := ENNReal.toReal_pos (fun h => hc (hind c h)) (vNorm_fin_57c hI c)
      exact_mod_cast h1
  obtain ⟨U, hU⟩ := exists_factor hG.posSemidef
  have hdet : IsUnit U.det := by
    have h1 := hG.det_pos.ne'
    rw [hU, Matrix.det_mul] at h1
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h1)
  refine ⟨fun i k => U⁻¹ k i, fun i k => ?_⟩
  rw [vInner_eq hI]
  have h2 : U⁻¹ᴴ * gramV F s t * U⁻¹ = 1 := by
    rw [hU, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]
  rw [← Matrix.one_apply, ← h2, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply]

/-- **A measure satisfying (F3) dominates the spectral measure.** -/
theorem muT_le_of_F3 (hFm : Measurable F) (hI : Integrable F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hind : ∀ c : Fin n → ℂ, vNormSq_55e F s t c = 0 → c = 0) {μ : Measure E} (h : F3at_57c F s t μ) : muT_55e F s t ≤ μ := by
  obtain ⟨A, hA⟩ := exists_ONB hI hF0 hind
  refine Measure.le_iff.2 fun S hS => ?_
  have hi : Measurable (S.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hS
  have h1 := (h A hA _ hi 0).1
  have e1 : ∀ ν : Measure E, ∫⁻ ω, ENNReal.ofReal (S.indicator (fun _ => (1 : ℝ)) ω ^ 2) ∂ν = ν S := fun ν => by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ S <;> simp [hω]
  have e2 := hA.bessel hFm hI hF0 (h := fun ω => S.indicator (fun _ => (1 : ℝ)) ω ^ 2) (by fun_prop) fun ω => sq_nonneg _
  rw [e1] at e2
  rw [e1] at h1
  unfold gNormSq_55e at h1
  simpa [e2] using h1

/-- **Comparison of two base densities**, the noise unchanged: `aF ≤ F₁ ≤ bF`, `0 < a ≤ 1`, gives `μ_{T,1} ≤ (b/a)μ_T`. -/
theorem base_mono_57c {F₁ : E → ℝ} (hFm : Measurable F) (hF1m : Measurable F₁) (hF0 : ∀ ω, 0 ≤ F ω) {a b : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hlo : ∀ ω, a * F ω ≤ F₁ ω) (hhi : ∀ ω, F₁ ω ≤ b * F ω) :
    muT_55e F₁ s t ≤ ENNReal.ofReal (b / a) • muT_55e F s t := by
  have hk : ∀ ω, christK_55e F₁ s t ω ≤ ENNReal.ofReal a⁻¹ * christK_55e F s t ω := by
    intro ω
    refine iSup₂_le fun c hc => ?_
    set z : ℂ := ((√a : ℝ) : ℂ)
    have hz : ‖z‖ ^ 2 = a := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha.le]
    have h1 : vNormSq_55e F s t (fun k => z * c k) ≤ 1 := by
      rw [vNormSq_smul_55e hFm, hz]
      refine le_trans ?_ hc
      unfold vNormSq_55e
      rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul ha.le]
      refine add_le_add (lintegral_mono fun ω => ?_)
        (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) ha1))
      rw [← ENNReal.ofReal_mul ha.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc a * (‖trig t c ω‖ ^ 2 * F ω) = ‖trig t c ω‖ ^ 2 * (a * F ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlo ω) (sq_nonneg _)
    have h2 := le_iSup₂ (f := fun (c : Fin n → ℂ) (_ : vNormSq_55e F s t c ≤ 1) => ENNReal.ofReal (‖trig t c ω‖ ^ 2))
      (fun k => z * c k) h1
    rw [trig_smul_55e, norm_mul, mul_pow, hz] at h2
    calc ENNReal.ofReal (‖trig t c ω‖ ^ 2) = ENNReal.ofReal a⁻¹ * ENNReal.ofReal (a * ‖trig t c ω‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_right h2 _
  rw [muT_eq_57c hFm, muT_eq_57c hF1m, ← withDensity_smul _ (by
    exact (by fun_prop : Measurable fun ω => ENNReal.ofReal (F ω)).mul measurable_christK_55e)]
  refine withDensity_mono (Eventually.of_forall fun ω => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (F₁ ω) * christK_55e F₁ s t ω
      ≤ ENNReal.ofReal (b * F ω) * (ENNReal.ofReal a⁻¹ * christK_55e F s t ω) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hhi ω)) (hk ω)
    _ = _ := by rw [ENNReal.ofReal_mul hb, div_eq_mul_inv, ENNReal.ofReal_mul hb]; ring

end One

end MLEJets.Verify57c
