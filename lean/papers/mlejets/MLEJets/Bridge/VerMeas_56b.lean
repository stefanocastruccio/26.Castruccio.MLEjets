import MLEJets.Bridge.LemTrSigmaPaper_55e
import MLEJets.RatesPaper
import GaussianLean.Traces.DesignMeasureBounds
import GaussianLean.Traces.NoisyDesign

/-!
# Restricted norms, Rayleigh quotients and the spectral measure for `pa-lem:verify`

No noise. For a base density `f₀` and a design `t`: `V = span{e^{i⟨t_k,·⟩}} ⊂ L²(f₀)`, `w_c = trig t c`,
`vNormSq_55e f₀ 0 t c = ‖w_c‖²`, `sigmaG_55e f₀ 0 t g 0 = σ(g)`, `christK_55e f₀ 0 t = k_T`, `muT_55e f₀ 0 t = μ_T`,
`varkappa_55e f₀ 0 t = ϰ` (`LemTrSigmaPaper_55e.lean`).

* `SpecIn_56b f₀ t r c C`: the spectrum of `I + E`, `E = ΠrΠ`, on `V` lies in `[c,C]`: `c‖w‖² ≤ ⟨(1+r)w,w⟩ ≤ C‖w‖²`;
* `sigma_le_56b`, `spec_of_range_56b`: bounded symbols; `spec_trunc_56b`: truncated symbols;
* `christ_gram_56b`: `k_T f₀ ≤ gramDens` (Cauchy-Schwarz), hence `mass_56b` `μ_T(ℝ^d) ≤ n` and `dens_56b` `dμ_T/dω ≤ C₀`;
* `muT_mono_56b`, `varkappa_mono_56b`: comparison of two base densities;
* `bessel_56b`: (F3).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Verify56b

open MeasureTheory Filter Topology Set GaussianLean MLEJets.Wendland MLEJets.TrSigmaR55e Metric
open GaussianLean.Christoffel
open scoped ENNReal RealInnerProductSpace ComplexConjugate Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma vNorm_56b (f₀ : E → ℝ) {n : ℕ} (t : Fin n → E) (c : Fin n → ℂ) :
    vNormSq_55e f₀ 0 t c = ∫⁻ ω, ENNReal.ofReal (‖trig t c ω‖ ^ 2 * f₀ ω) := by
  unfold vNormSq_55e; simp

lemma gNorm_56b (f₀ : E → ℝ) {n : ℕ} (t : Fin n → E) (g : E → ℝ) (c : Fin n → ℂ) :
    gNormSq_55e f₀ 0 t g 0 c = ∫⁻ ω, ENNReal.ofReal (g ω ^ 2 * ‖trig t c ω‖ ^ 2 * f₀ ω) := by
  unfold gNormSq_55e; simp

/-- **The spectrum of `I + E` on `V` lies in `[c, C]`**, `E = ΠrΠ`, as bounds of the quadratic form
`⟨(1+r)w,w⟩ = ∫(1+r)|w|²f₀` (`1 + r ≥ 0`). -/
def SpecIn_56b (f₀ : E → ℝ) {n : ℕ} (t : Fin n → E) (r : E → ℝ) (c C : ℝ) : Prop :=
  ∀ a : Fin n → ℂ, ENNReal.ofReal c * vNormSq_55e f₀ 0 t a ≤ ∫⁻ ω, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * f₀ ω) ∧
    ∫⁻ ω, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * f₀ ω) ≤ ENNReal.ofReal C * vNormSq_55e f₀ 0 t a

lemma sigma_le_56b {f₀ : E → ℝ} (hf0 : ∀ ω, 0 ≤ f₀ ω) {n : ℕ} (t : Fin n → E) {g : E → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ ω, |g ω| ≤ B) : sigmaG_55e f₀ 0 t g 0 ≤ ENNReal.ofReal B := by
  refine iSup₂_le fun c hc => ?_
  have h1 : gNormSq_55e f₀ 0 t g 0 c ≤ ENNReal.ofReal B ^ 2 := by
    rw [gNorm_56b]
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (‖trig t c ω‖ ^ 2 * f₀ ω) := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (hf0 ω)))
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg ω) 2
      _ = ENNReal.ofReal B ^ 2 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← vNorm_56b, hc, mul_one, ENNReal.ofReal_pow hB]
  calc _ ≤ (ENNReal.ofReal B ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal B := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- `σ(g) ≤ B` from the truncated bound `sup_{|ω|≤A}g² ≤ B²/2`, `ϰ∫_{|ω|>A}g²f₀ ≤ B²/2`. -/
lemma sigma_trunc_56b {f₀ : E → ℝ} (hfm : Measurable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) {n : ℕ} (t : Fin n → E) {g : E → ℝ}
    (hgm : Measurable g) {A B1 B2 B : ℝ} (hB : 0 ≤ B) (h1 : ∀ ω, ‖ω‖ ≤ A → g ω ^ 2 ≤ B1)
    (h2 : varkappa_55e f₀ 0 t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (g ω ^ 2 * f₀ ω) ≤ ENNReal.ofReal B2)
    (hB12 : max B1 0 + max B2 0 ≤ B ^ 2) : sigmaG_55e f₀ 0 t g 0 ≤ ENNReal.ofReal B := by
  have h := sigma_sq_le_55e (s := 0) (t := t) hfm hf0 hgm 0 A
  have h3 : sigmaG_55e f₀ 0 t g 0 ^ 2 ≤ ENNReal.ofReal B ^ 2 := by
    refine h.trans ?_
    have h4 : (⨆ (ω : E) (_ : ‖ω‖ ≤ A), ENNReal.ofReal (g ω ^ 2)) ≤ ENNReal.ofReal (max B1 0) :=
      iSup₂_le fun ω hω => ENNReal.ofReal_le_ofReal ((h1 ω hω).trans (le_max_left _ _))
    have h5 := h2.trans (ENNReal.ofReal_le_ofReal (le_max_left B2 0))
    refine (add_le_add (add_le_add h4 le_rfl) h5).trans ?_
    rw [zero_pow two_ne_zero, ENNReal.ofReal_zero, add_zero, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_pow hB]
    exact ENNReal.ofReal_le_ofReal hB12
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h3

lemma spec_of_range_56b {f₀ : E → ℝ} (hf0 : ∀ ω, 0 ≤ f₀ ω) {n : ℕ} (t : Fin n → E) {r : E → ℝ} {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (h : ∀ ω, c ≤ 1 + r ω ∧ 1 + r ω ≤ C) : SpecIn_56b f₀ t r c C := by
  intro a
  rw [vNorm_56b, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul hc, mul_assoc (1 + r ω)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h ω).1 (mul_nonneg (sq_nonneg _) (hf0 ω)))
  · refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul hC, mul_assoc (1 + r ω)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h ω).2 (mul_nonneg (sq_nonneg _) (hf0 ω)))

/-- `|w(ω)|² ≤ ϰ‖w‖²`. -/
lemma sq_le_vk_56b {f₀ : E → ℝ} (hfm : Measurable f₀) (hpos : ∀ ω, 0 < f₀ ω) {n : ℕ} (t : Fin n → E) (c : Fin n → ℂ)
    (hfin : vNormSq_55e f₀ 0 t c ≠ ∞) (ω : E) :
    ENNReal.ofReal (‖trig t c ω‖ ^ 2) ≤ varkappa_55e f₀ 0 t * vNormSq_55e f₀ 0 t c := by
  rcases eq_or_ne (vNormSq_55e f₀ 0 t c) 0 with h0 | h0
  · have h1 := h0
    rw [vNorm_56b, lintegral_eq_zero_iff (by have := (continuous_trig_55e (t := t) c).measurable; fun_prop)] at h1
    have h2 : trig t c =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h1] with ω hω
      have h3 : ‖trig t c ω‖ ^ 2 * f₀ ω ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
      have h4 : ‖trig t c ω‖ ^ 2 ≤ 0 := by
        by_contra hcon
        exact absurd h3 (not_le.2 (mul_pos (not_le.1 hcon) (hpos ω)))
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))
    have h6 := (continuous_trig_55e c).ae_eq_iff_eq volume continuous_const |>.1 h2
    rw [h6]; simp
  · set r := (vNormSq_55e f₀ 0 t c).toReal with hr
    have hr0 : 0 < r := ENNReal.toReal_pos h0 hfin
    set a : ℂ := ((1 / √r : ℝ) : ℂ)
    have ha : ‖a‖ ^ 2 = 1 / r := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hr0.le, one_pow]
    have hunit : vNormSq_55e f₀ 0 t (fun k => a * c k) = 1 := by
      rw [vNormSq_smul_55e hfm, ha, ← ENNReal.ofReal_toReal hfin, ← hr, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel hr0.ne', ENNReal.ofReal_one]
    have h := sq_le_varkappa_55e hunit.le ω
    rw [trig_smul_55e, norm_mul, mul_pow, ha] at h
    rw [← ENNReal.ofReal_toReal hfin, ← hr]
    calc ENNReal.ofReal (‖trig t c ω‖ ^ 2) = ENNReal.ofReal (1 / r * ‖trig t c ω‖ ^ 2) * ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_left h _

/-- **Truncated symbols**: if `1+r ∈ [c,C]` for `|ω| ≤ A` and the tails `ϰ∫_{|ω|>A}f₀`, `ϰ∫_{|ω|>A}(1+r)f₀` are at most
`1/2`, `1`, the spectrum of `I + E` lies in `[c/2, C+1]`. -/
theorem spec_trunc_56b {f₀ : E → ℝ} (hfm : Measurable f₀) (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω) {n : ℕ}
    (t : Fin n → E) {r : E → ℝ} (hrm : Measurable r) (hr0 : ∀ ω, 0 ≤ 1 + r ω) {c C A : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ ω, ‖ω‖ ≤ A → c ≤ 1 + r ω ∧ 1 + r ω ≤ C)
    (h1 : varkappa_55e f₀ 0 t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal (f₀ ω) ≤ ENNReal.ofReal (1 / 2))
    (h2 : varkappa_55e f₀ 0 t * ∫⁻ ω in {ω | A < ‖ω‖}, ENNReal.ofReal ((1 + r ω) * f₀ ω) ≤ 1) :
    SpecIn_56b f₀ t r (c / 2) (C + 1) := by
  intro a
  set N := vNormSq_55e f₀ 0 t a with hN
  have htm : Measurable (trig t a) := (continuous_trig_55e a).measurable
  have hNfin : N ≠ ∞ := by
    rw [hN, vNorm_56b]
    have := (integrable_mul_norm_trig_sq t a hI).lintegral_lt_top.ne
    simpa only [mul_comm] using this
  set S : Set E := {ω | A < ‖ω‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_norm
  have hNsplit : N = (∫⁻ ω in S, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω)) +
      ∫⁻ ω in Sᶜ, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) := by
    rw [hN, vNorm_56b, lintegral_add_compl _ hS]
  -- tails
  have htail : ∀ g : E → ℝ, (∀ ω, 0 ≤ g ω) → Measurable g → ∫⁻ ω in S, ENNReal.ofReal (g ω * ‖trig t a ω‖ ^ 2 * f₀ ω) ≤
      (varkappa_55e f₀ 0 t * ∫⁻ ω in S, ENNReal.ofReal (g ω * f₀ ω)) * N := by
    intro g hg hgm
    calc _ ≤ ∫⁻ ω in S, (varkappa_55e f₀ 0 t * N) * ENNReal.ofReal (g ω * f₀ ω) := by
          refine lintegral_mono fun ω => ?_
          have e : g ω * ‖trig t a ω‖ ^ 2 * f₀ ω = ‖trig t a ω‖ ^ 2 * (g ω * f₀ ω) := by ring
          rw [e, ENNReal.ofReal_mul (sq_nonneg _)]
          exact mul_le_mul_left (sq_le_vk_56b hfm hpos t a hNfin ω) _
      _ = _ := by rw [lintegral_const_mul _ (by fun_prop)]; ring
  have htail1 : ∫⁻ ω in S, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) ≤ ENNReal.ofReal (1 / 2) * N := by
    have := htail (fun _ => 1) (fun _ => zero_le_one) measurable_const
    simp only [one_mul] at this
    exact this.trans (mul_le_mul_left h1 _)
  have hhalf : ENNReal.ofReal (1 / 2) * N ≤ ∫⁻ ω in Sᶜ, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) := by
    have h5 : N ≤ ENNReal.ofReal (1 / 2) * N + ∫⁻ ω in Sᶜ, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) :=
      hNsplit.le.trans (add_le_add htail1 le_rfl)
    have h6 : N = ENNReal.ofReal (1 / 2) * N + ENNReal.ofReal (1 / 2) * N := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h7 : ENNReal.ofReal (1 / 2) * N ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfin
    conv_lhs at h5 => rw [h6]
    exact (ENNReal.add_le_add_iff_left h7).1 h5
  have hin : ∀ ω ∈ Sᶜ, ‖ω‖ ≤ A := fun ω hω => not_lt.1 hω
  constructor
  · calc ENNReal.ofReal (c / 2) * N = ENNReal.ofReal c * (ENNReal.ofReal (1 / 2) * N) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc]; congr 2; ring
      _ ≤ ENNReal.ofReal c * ∫⁻ ω in Sᶜ, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) := mul_le_mul_right hhalf _
      _ = ∫⁻ ω in Sᶜ, ENNReal.ofReal c * ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ω in Sᶜ, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * f₀ ω) := by
          refine setLIntegral_mono' hS.compl fun ω hω => ?_
          rw [← ENNReal.ofReal_mul hc, mul_assoc (1 + r ω)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h ω (hin ω hω)).1
            (mul_nonneg (sq_nonneg _) (hpos ω).le))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · rw [← lintegral_add_compl _ hS]
    have h3 := (htail (fun ω => 1 + r ω) hr0 (by fun_prop)).trans (mul_le_mul_left h2 _)
    have h4 : ∫⁻ ω in Sᶜ, ENNReal.ofReal ((1 + r ω) * ‖trig t a ω‖ ^ 2 * f₀ ω) ≤ ENNReal.ofReal C * N := by
      calc _ ≤ ∫⁻ ω in Sᶜ, ENNReal.ofReal C * ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) := by
            refine setLIntegral_mono' hS.compl fun ω hω => ?_
            rw [← ENNReal.ofReal_mul hC, mul_assoc (1 + r ω)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h ω (hin ω hω)).2
              (mul_nonneg (sq_nonneg _) (hpos ω).le))
        _ = ENNReal.ofReal C * ∫⁻ ω in Sᶜ, ENNReal.ofReal (‖trig t a ω‖ ^ 2 * f₀ ω) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by
            refine mul_le_mul_right ?_ _
            rw [hN, vNorm_56b]; exact setLIntegral_le_lintegral _ _
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add hC zero_le_one, ENNReal.ofReal_one]; ring

/-! ### The spectral measure -/

/-- `2a·y ≤ aᵀSa + yᵀS⁻¹y`. -/
lemma young_quad_56b {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (a y : Fin n → ℝ) :
    2 * (a ⬝ᵥ y) ≤ a ⬝ᵥ (S *ᵥ a) + y ⬝ᵥ (S⁻¹ *ᵥ y) := by
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hSt : S.transpose = S := by
    have := hS.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h := hS.posSemidef.dotProduct_mulVec_nonneg (a - S⁻¹ *ᵥ y)
  simp only [star_trivial] at h
  have e1 : S *ᵥ (S⁻¹ *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub, e1, sub_dotProduct, dotProduct_sub, dotProduct_sub] at h
  have e2 : (S⁻¹ *ᵥ y) ⬝ᵥ (S *ᵥ a) = y ⬝ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, e1]
  rw [e2, dotProduct_comm y a, dotProduct_comm (S⁻¹ *ᵥ y) y] at h
  linarith

/-- **`k_T(ω) ≤ e(ω)*Σ₀⁻¹e(ω)`**, so `k_Tf₀ ≤ gramDens`. -/
theorem christ_gram_56b {f₀ : E → ℝ} (hfm : Measurable f₀) (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω)
    (hfe : ∀ ω, f₀ (-ω) = f₀ ω) {n : ℕ} {t : Fin n → E} (ht : Function.Injective t) (ω : E) :
    ENNReal.ofReal (f₀ ω) * christK_55e f₀ 0 t ω ≤ ENNReal.ofReal (gramDens volume t f₀ ω) := by
  set S := specCov volume t f₀ with hSdef
  have hS : S.PosDef := specCov_posDef ht hI hpos
  set Q := ∑ j, ∑ k, S⁻¹ j k * Real.cos ⟪ω, t j - t k⟫ with hQ
  have hg : gramDens volume t f₀ ω = f₀ ω * Q := rfl
  rw [hg, ENNReal.ofReal_mul (hpos ω).le]
  refine mul_le_mul_right (iSup₂_le fun w hw => ENNReal.ofReal_le_ofReal ?_) _
  set a : Fin n → ℝ := fun j => (w j).re
  set b : Fin n → ℝ := fun j => (w j).im
  set c : Fin n → ℝ := fun j => Real.cos ⟪ω, t j⟫
  set s : Fin n → ℝ := fun j => Real.sin ⟪ω, t j⟫
  have hQ' : Q = c ⬝ᵥ (S⁻¹ *ᵥ c) + s ⬝ᵥ (S⁻¹ *ᵥ s) := sum_inv_cos_eq S⁻¹ t ω
  -- `‖w‖² = aᵀSa + bᵀSb ≤ 1`
  have hSsym : ∀ j k, S j k = S k j := fun j k => specCov_comm t f₀ j k
  have hE1 : a ⬝ᵥ (S *ᵥ a) + b ⬝ᵥ (S *ᵥ b) ≤ 1 := by
    have h := integral_norm_sq_trig hI hfe w t
    have e : ∀ ω, ∑ j, w j * Christoffel.wave (t j) ω = trig t w ω := fun ω => by
      unfold trig Christoffel.wave
      exact Finset.sum_congr rfl fun j _ => by rw [mul_comm Complex.I]
    simp_rw [e] at h
    have e2 : ∑ j, ∑ k, (w j * conj (w k)).re * specCov volume t f₀ j k = a ⬝ᵥ (S *ᵥ a) + b ⬝ᵥ (S *ᵥ b) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.mul_re, a, b, hSdef]; ring
    rw [e2] at h
    rw [← h]
    have h2 : ∫⁻ ω, ENNReal.ofReal (‖trig t w ω‖ ^ 2 * f₀ ω) ≤ 1 := by rw [← vNorm_56b]; exact hw
    have h3 : ENNReal.ofReal (∫ ω, f₀ ω * ‖trig t w ω‖ ^ 2) ≤ ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_mul_norm_trig_sq t w hI)
        (Eventually.of_forall fun ω => mul_nonneg (hpos ω).le (sq_nonneg _)), ENNReal.ofReal_one]
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
      rw [mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h3
  -- real and imaginary parts of `w(ω)`
  set P := a ⬝ᵥ c - b ⬝ᵥ s
  set I := a ⬝ᵥ s + b ⬝ᵥ c
  have hz : ‖trig t w ω‖ ^ 2 = P ^ 2 + I ^ 2 := by
    have e1 : trig t w ω = (P : ℂ) + (I : ℂ) * Complex.I := by
      unfold trig
      simp only [P, I, dotProduct]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hw : w j = (a j : ℂ) + (b j : ℂ) * Complex.I := (Complex.re_add_im _).symm
      rw [mul_comm Complex.I, real_inner_comm ω (t j), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      conv_lhs => rw [hw]
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      simp only [c, s]
      linear_combination ((b j : ℂ) * (Real.sin ⟪ω, t j⟫ : ℂ)) * hII
    rw [e1, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  set y : Fin n → ℝ := P • c + I • s
  set y' : Fin n → ℝ := I • c - P • s
  have hN : P ^ 2 + I ^ 2 = a ⬝ᵥ y + b ⬝ᵥ y' := by
    simp only [y, y', dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [P, I]; ring
  have hsy : c ⬝ᵥ (S⁻¹ *ᵥ s) = s ⬝ᵥ (S⁻¹ *ᵥ c) := by
    have hSit : (S⁻¹).transpose = S⁻¹ := by
      have := hS.inv.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSit, dotProduct_comm]
  have hy : y ⬝ᵥ (S⁻¹ *ᵥ y) + y' ⬝ᵥ (S⁻¹ *ᵥ y') = (P ^ 2 + I ^ 2) * Q := by
    simp only [y, y', Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsy, hQ']
    ring
  rw [hz]
  set Nn := P ^ 2 + I ^ 2
  have hNn : 0 ≤ Nn := by positivity
  rcases hNn.eq_or_lt with h0 | h0
  · rw [← h0, hQ']
    have h1 := hS.inv.posSemidef.dotProduct_mulVec_nonneg c
    have h2 := hS.inv.posSemidef.dotProduct_mulVec_nonneg s
    simp only [star_trivial] at h1 h2
    linarith
  -- scaled Young inequality with weight `N`
  set lam := Real.sqrt Nn
  have hl0 : 0 < lam := Real.sqrt_pos.2 h0
  have hl2 : lam ^ 2 = Nn := Real.sq_sqrt hNn
  have h1 := young_quad_56b hS (lam • a) (lam⁻¹ • y)
  have h2 := young_quad_56b hS (lam • b) (lam⁻¹ • y')
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1 h2
  have c1 : lam * (lam⁻¹ * (a ⬝ᵥ y)) = a ⬝ᵥ y := by field_simp
  have c2 : lam * (lam⁻¹ * (b ⬝ᵥ y')) = b ⬝ᵥ y' := by field_simp
  have c1' : lam⁻¹ * (lam * (a ⬝ᵥ y)) = a ⬝ᵥ y := by field_simp
  have c2' : lam⁻¹ * (lam * (b ⬝ᵥ y')) = b ⬝ᵥ y' := by field_simp
  simp only [c1, c2, c1', c2'] at h1 h2
  have h3 : 2 * Nn ≤ lam ^ 2 * (a ⬝ᵥ (S *ᵥ a) + b ⬝ᵥ (S *ᵥ b)) + lam⁻¹ ^ 2 * (y ⬝ᵥ (S⁻¹ *ᵥ y) + y' ⬝ᵥ (S⁻¹ *ᵥ y')) := by
    rw [show Nn = a ⬝ᵥ y + b ⬝ᵥ y' from hN]; nlinarith
  rw [hy, inv_pow, hl2, ← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul] at h3
  nlinarith

lemma muT_eq_56b {f₀ : E → ℝ} (hfm : Measurable f₀) {n : ℕ} (t : Fin n → E) :
    muT_55e f₀ 0 t = volume.withDensity fun ω => ENNReal.ofReal (f₀ ω) * christK_55e f₀ 0 t ω := by
  unfold muT_55e
  rw [← withDensity_mul _ (by fun_prop) measurable_christK_55e]
  rfl

/-- **`μ_T(ℝ^d) ≤ n`.** -/
theorem mass_56b {f₀ : E → ℝ} (hfm : Measurable f₀) (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω)
    (hfe : ∀ ω, f₀ (-ω) = f₀ ω) {n : ℕ} {t : Fin n → E} (ht : Function.Injective t) :
    ∫⁻ ω, ENNReal.ofReal (f₀ ω) * christK_55e f₀ 0 t ω ≤ ENNReal.ofReal n :=
  (lintegral_mono fun ω => christ_gram_56b hfm hI hpos hfe ht ω).trans
    (le_of_eq ((lintegral_gramDens t (fun ω => (hpos ω).le) hfm hI (specCov_det_isUnit ht hI hpos)).trans
      (ENNReal.ofReal_natCast n).symm))

/-- **`dμ_T/dω ≤ C₀`**, `C₀` depending on `D` and the constants of the ratio bound only. -/
theorem dens_56b {D : Set E} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ f₀ : E → ℝ, Measurable f₀ → Integrable f₀ → (∀ ω, 0 < f₀ ω) → (∀ ω, f₀ (-ω) = f₀ ω) →
      (∀ ω ζ, f₀ ω ≤ CF * (1 + ‖ζ‖) ^ M * f₀ (ω - ζ)) → ∀ {n : ℕ} {t : Fin n → E}, Function.Injective t →
      (∀ j, t j ∈ D) → ∀ ω, ENNReal.ofReal (f₀ ω) * christK_55e f₀ 0 t ω ≤ ENNReal.ofReal C₀ := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := christDens_le hD CF M hCF
  refine ⟨C₀, hC₀, fun f₀ hfm hI hpos hfe hr n t ht htD ω => ?_⟩
  refine (christ_gram_56b hfm hI hpos hfe ht ω).trans ((gramDens_le_christDens ht hI hpos hfe ω).trans
    (h f₀ hpos hfm hr _ (fun y hy => ?_) ω))
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
  exact htD j

/-- **Comparison of two base densities**: `a f₀ ≤ f₁ ≤ b f₀` gives `ϰ₁ ≤ a⁻¹ϰ₀` and `μ₁ ≤ (b/a)μ₀`. -/
theorem base_mono_56b {f₀ f₁ : E → ℝ} (hf0m : Measurable f₀) (hf1m : Measurable f₁) (hpos : ∀ ω, 0 ≤ f₀ ω) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hlo : ∀ ω, a * f₀ ω ≤ f₁ ω) (hhi : ∀ ω, f₁ ω ≤ b * f₀ ω) {n : ℕ} (t : Fin n → E) :
    varkappa_55e f₁ 0 t ≤ ENNReal.ofReal a⁻¹ * varkappa_55e f₀ 0 t ∧
      muT_55e f₁ 0 t ≤ ENNReal.ofReal (b / a) • muT_55e f₀ 0 t := by
  have hk : ∀ ω, christK_55e f₁ 0 t ω ≤ ENNReal.ofReal a⁻¹ * christK_55e f₀ 0 t ω := by
    intro ω
    refine iSup₂_le fun c hc => ?_
    set z : ℂ := ((√a : ℝ) : ℂ)
    have hz : ‖z‖ ^ 2 = a := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha.le]
    have h1 : vNormSq_55e f₀ 0 t (fun k => z * c k) ≤ 1 := by
      rw [vNormSq_smul_55e hf0m, hz]
      refine le_trans ?_ hc
      rw [vNorm_56b, vNorm_56b, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul ha.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc a * (‖trig t c ω‖ ^ 2 * f₀ ω) = ‖trig t c ω‖ ^ 2 * (a * f₀ ω) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlo ω) (sq_nonneg _)
    have h2 := le_iSup₂ (f := fun (c : Fin n → ℂ) (_ : vNormSq_55e f₀ 0 t c ≤ 1) => ENNReal.ofReal (‖trig t c ω‖ ^ 2))
      (fun k => z * c k) h1
    rw [trig_smul_55e, norm_mul, mul_pow, hz] at h2
    calc ENNReal.ofReal (‖trig t c ω‖ ^ 2) = ENNReal.ofReal a⁻¹ * ENNReal.ofReal (a * ‖trig t c ω‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
      _ ≤ _ := mul_le_mul_right h2 _
  refine ⟨iSup_le fun ω => (hk ω).trans (mul_le_mul_right (christK_le_55e ω) _), ?_⟩
  rw [muT_eq_56b hf0m, muT_eq_56b hf1m, ← withDensity_smul _ (by
    exact (by fun_prop : Measurable fun ω => ENNReal.ofReal (f₀ ω)).mul measurable_christK_55e)]
  refine withDensity_mono (Eventually.of_forall fun ω => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ENNReal.ofReal (f₁ ω) * christK_55e f₁ 0 t ω
      ≤ ENNReal.ofReal (b * f₀ ω) * (ENNReal.ofReal a⁻¹ * christK_55e f₀ 0 t ω) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hhi ω)) (hk ω)
    _ = _ := by rw [ENNReal.ofReal_mul hb, div_eq_mul_inv, ENNReal.ofReal_mul hb]; ring

/-- **(F3)**: `‖GΠ‖²_HS = ∑_i‖Gφ_i‖² ≤ ∫g²dμ_T` and `tr(Π|G|Π) = ∑_i⟨|G|φ_i,φ_i⟩ ≤ ∫|g|dμ_T` for every orthonormal basis
`φ_i = trig t (A i)` of `V`; stated for `h = g²` and `h = |g|`. -/
theorem bessel_56b {f₀ : E → ℝ} (hfm : Measurable f₀) (hI : Integrable f₀) (hf0 : ∀ ω, 0 ≤ f₀ ω) {n : ℕ} (t : Fin n → E)
    {A : Fin n → Fin n → ℂ}
    (hA : ∀ i k, ∫ ω, conj (trig t (A i) ω) * trig t (A k) ω * (f₀ ω : ℂ) = if i = k then 1 else 0)
    {h : E → ℝ} (hhm : Measurable h) (hh : ∀ ω, 0 ≤ h ω) :
    ∑ i, ∫⁻ ω, ENNReal.ofReal (h ω * ‖trig t (A i) ω‖ ^ 2 * f₀ ω) ≤ ∫⁻ ω, ENNReal.ofReal (h ω) ∂(muT_55e f₀ 0 t) := by
  have htm : ∀ i, Measurable (trig t (A i)) := fun i => (continuous_trig_55e (A i)).measurable
  -- `∑_i|φ_i|² ≤ k`
  have hk : ∀ ω, ENNReal.ofReal (∑ i, ‖trig t (A i) ω‖ ^ 2) ≤ christK_55e f₀ 0 t ω := by
    intro ω
    set S := ∑ i, ‖trig t (A i) ω‖ ^ 2
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    set z : ℂ := (((√S)⁻¹ : ℝ) : ℂ)
    have hz : ‖z‖ ^ 2 = S⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hS0]
    set β : Fin n → ℂ := fun i => z * conj (trig t (A i) ω)
    set c : Fin n → ℂ := fun k => ∑ i, β i * A i k
    have htr : ∀ ξ, trig t c ξ = ∑ i, β i * trig t (A i) ξ := fun ξ => by
      unfold trig
      simp only [c, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have hnorm : vNormSq_55e f₀ 0 t c ≤ 1 := by
      rw [vNorm_56b]
      have hIc : Integrable fun ξ => ‖trig t c ξ‖ ^ 2 * f₀ ξ := by
        simpa only [mul_comm] using integrable_mul_norm_trig_sq t c hI
      rw [← ofReal_integral_eq_lintegral_ofReal hIc (Eventually.of_forall fun ξ => mul_nonneg (sq_nonneg _) (hf0 ξ)),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hbd : ∀ i ξ, ‖trig t (A i) ξ‖ ≤ ∑ k, ‖A i k‖ := fun i ξ => norm_trig_le t (A i) ξ
      have hik : ∀ i k, Integrable fun ξ => conj (trig t (A i) ξ) * trig t (A k) ξ * (f₀ ξ : ℂ) := fun i k => by
        refine Integrable.bdd_mul (c := (∑ l, ‖A i l‖) * ∑ l, ‖A k l‖) hI.ofReal ?_ (Eventually.of_forall fun ξ => ?_)
        · exact ((Complex.continuous_conj.comp (continuous_trig_55e (A i))).mul
            (continuous_trig_55e (A k))).aestronglyMeasurable
        · rw [norm_mul, RCLike.norm_conj]
          exact mul_le_mul (hbd i ξ) (hbd k ξ) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have e1 : ((∫ ξ, ‖trig t c ξ‖ ^ 2 * f₀ ξ : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        have e2 : (fun ξ => ((‖trig t c ξ‖ ^ 2 * f₀ ξ : ℝ) : ℂ)) = fun ξ =>
            ∑ i, ∑ k, conj (β i) * β k * (conj (trig t (A i) ξ) * trig t (A k) ξ * (f₀ ξ : ℂ)) := by
          funext ξ
          have e3 : ((‖trig t c ξ‖ ^ 2 : ℝ) : ℂ) = conj (trig t c ξ) * trig t c ξ := by
            rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          push_cast at e3 ⊢
          rw [e3, htr, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul]; ring
        rw [e2, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hik i k).const_mul _]
        have e4 : ∀ i, ∫ ξ, ∑ k, conj (β i) * β k * (conj (trig t (A i) ξ) * trig t (A k) ξ * (f₀ ξ : ℂ)) =
            conj (β i) * β i := fun i => by
          rw [integral_finsetSum _ fun k _ => (hik i k).const_mul _]
          simp only [integral_const_mul, hA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [e4]
        have e5 : ∀ i, conj (β i) * β i = ((S⁻¹ * ‖trig t (A i) ω‖ ^ 2 : ℝ) : ℂ) := fun i => by
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          congr 1
          simp only [β]
          rw [norm_mul, mul_pow, hz, RCLike.norm_conj]
        simp only [e5]
        rw [← Complex.ofReal_sum, ← Finset.mul_sum]
        congr 1
        exact inv_mul_cancel₀ h0.ne'
      exact_mod_cast e1
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (le_iSup₂ (f := fun (c : Fin n → ℂ)
      (_ : vNormSq_55e f₀ 0 t c ≤ 1) => ENNReal.ofReal (‖trig t c ω‖ ^ 2)) c hnorm)
    have e6 : trig t c ω = z * ((S : ℝ) : ℂ) := by
      rw [htr]
      simp only [β, S]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [e6, norm_mul, mul_pow, hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
  rw [← lintegral_finsetSum _ (fun i _ => by have := htm i; fun_prop), muT_eq_56b hfm,
    lintegral_withDensity_eq_lintegral_mul volume
      (f := fun ω => ENNReal.ofReal (f₀ ω) * christK_55e f₀ 0 t ω)
      ((by fun_prop : Measurable fun ω => ENNReal.ofReal (f₀ ω)).mul measurable_christK_55e) (by fun_prop)]
  refine lintegral_mono fun ω => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg (hh ω) (sq_nonneg _)) (hf0 ω),
    ← Finset.sum_mul, ← Finset.mul_sum, ENNReal.ofReal_mul (mul_nonneg (hh ω) (Finset.sum_nonneg fun i _ => sq_nonneg _)),
    ENNReal.ofReal_mul (hh ω)]
  calc _ = ENNReal.ofReal (f₀ ω) * ENNReal.ofReal (∑ i, ‖trig t (A i) ω‖ ^ 2) * ENNReal.ofReal (h ω) := by ring
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right (hk ω) _) _

end MLEJets.Verify56b
