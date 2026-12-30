import Mathlib
import GaussianLean.PeriodogramRegression.TaperedQuadForms
import GaussianLean.Tapers.ModulatedWindow
import GaussianLean.Tapers.WindowRiemann
import GaussianLean.Fourier.Aliasing

/-!
# Two-sided window bounds for tapered grid coefficients
(from the microergodic paper: `appendix.tex`, Section `app:grid`, "Representation", item 2 of "Uniform versions"
(`v^h_k ≥ c|k|^{-2β}`) and "Regressors and remainder" (Lemma `lem:alias` + Peetre: `|B^h_g(k)| ≤ C|k|^{-s}`))

For real weights `a_i` at points `t_i`, the tapered coefficient with frequency `k` has complex weights
`w_i = a_i e^{-ik·t_i}`, and its quadratic form under a spectral density `g` is `∫ g Q_w` with the window
`Q_w = wQ w t` (`coefCov_specMat_re`). Here:

* `trigQ_eq_norm_sq`: `trigQ a t ω = |S_a(ω)|²`, `S_a(ξ) = ∑_i a_i e^{iξ·t_i}` (`ptSum`);
* `wQ_modulated`: `Q_w(ω) = (|S_a(ω-k)|² + |S_a(ω+k)|²)/2`;
* `ptSum_eq_latticeFT`: on the grid `t_i = hm_i` (injective `m`, covering the points of `hℤ^d` where `χ ≠ 0`),
  with `a_i = h^dχ(t_i)`, `S_a = T_h` is the lattice sum `latticeFT χ h` of Lemma `lem:disctaper`;
* `window_upper`: `|∫ g Q_w| ≤ A C (1+|k|)^{-s}` for `|g| ≤ A(1+|ω|)^{-s}`, `s > d`, `|k| ≤ cπ/h`, `c < 2`,
  `0 < h ≤ min(1, (2-c)π)`, with `C` depending only on `χ, s, c` (Lemma `lem:alias` + Peetre,
  `integral_abs_mul_window_le`, and the decay `latticeFT_sq_le_perWeight`);
* `window_lower`: `∫ b Q_w ≥ c₁ c (1+|k|)^{-2β}` for `b ≥ c₁(1+|ω|)^{-2β}`, `2β > d`, `0 < h ≤ h₀`, all `k`
  (Peetre and the uniform window mass `windowMass_lower`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace GaussianLean

variable {d n : ℕ}

/-- On a grid covering the support of `χ`, `S_a` with `a_i = h^dχ(t_i)` is the lattice sum `T_h`. -/
theorem trigSum_eq_latticeFT {χ : Freq d → ℝ} {h : ℝ} {m : Fin n → Fin d → ℤ} (hm : Function.Injective m)
    (hcov : ∀ q : Fin d → ℤ, χ (latticePt d h q) ≠ 0 → ∃ i, m i = q) (ξ : Freq d) :
    trigSum (fun i => h ^ d * χ (latticePt d h (m i))) (fun i => latticePt d h (m i)) ξ = latticeFT χ h ξ := by
  classical
  unfold latticeFT
  rw [tsum_eq_sum (s := Finset.univ.image m), Finset.sum_image fun i _ j _ hij => hm hij]
  · rfl
  · intro q hq
    have : χ (latticePt d h q) = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := hcov q hne
      exact hq (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    simp [this]

lemma wQ_modW_le (a : Fin n → ℝ) (t : Fin n → Freq d) (k ω : Freq d) :
    wQ (modW a t k) t ω ≤ (∑ i, |a i|) ^ 2 := by
  rw [wQ_modulated]
  have h1 := norm_trigSum_le a t (ω - k)
  have h2 := norm_trigSum_le a t (ω + k)
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

lemma half_le_wQ_modW (a : Fin n → ℝ) (t : Fin n → Freq d) (k ω : Freq d) :
    ‖trigSum a t (ω - k)‖ ^ 2 / 2 ≤ wQ (modW a t k) t ω := by
  rw [wQ_modulated]
  have := sq_nonneg ‖trigSum a t (ω + k)‖
  linarith

lemma integrable_mul_wQ_modW {g : Freq d → ℝ} (hg : Integrable g) (a : Fin n → ℝ) (t : Fin n → Freq d)
    (k : Freq d) : Integrable fun ω => g ω * wQ (modW a t k) t ω :=
  hg.mul_bdd (c := (∑ i, |a i|) ^ 2) (continuous_wQ _ _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (wQ_nonneg _ _ _)]; exact wQ_modW_le a t k ω)

lemma integrable_mul_sq_trigSum {g : Freq d → ℝ} (hg : Integrable g) (a : Fin n → ℝ) (t : Fin n → Freq d)
    (k : Freq d) : Integrable fun ω => g ω * ‖trigSum a t (ω - k)‖ ^ 2 :=
  hg.mul_bdd (c := (∑ i, |a i|) ^ 2)
    (((continuous_trigSum a t).comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le a t _) 2)

lemma latticeZeta_nonneg (s : ℝ) : 0 ≤ latticeZeta d s :=
  tsum_nonneg fun _ => rpow_nonneg (norm_nonneg _) _

/-- `h^s ≤ (1+|c|π)^s (1+|k|)^{-s}` for `0 < h ≤ 1`, `|k| ≤ cπ/h`, `s ≥ 0`. -/
lemma rpow_h_le_bracket {s c h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h ≤ 1) {k : Freq d}
    (hk : ‖k‖ ≤ c * π / h) : h ^ s ≤ (1 + |c| * π) ^ s * (1 + ‖k‖) ^ (-s) := by
  have hcπ : 0 < 1 + |c| * π := by positivity
  have h1 : 1 + ‖k‖ ≤ (1 + |c| * π) / h := by
    rw [add_div]
    have : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
    have : ‖k‖ ≤ |c| * π / h := hk.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self c) Real.pi_pos.le) hh.le)
    linarith
  have h2 : ((1 + |c| * π) / h) ^ (-s) ≤ (1 + ‖k‖) ^ (-s) :=
    rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  have e : ((1 + |c| * π) / h) ^ (-s) = h ^ s * ((1 + |c| * π) ^ s)⁻¹ := by
    rw [div_rpow hcπ.le hh.le, rpow_neg hcπ.le, rpow_neg hh.le]
    have : 0 < h ^ s := rpow_pos_of_pos hh s
    field_simp
  rw [e] at h2
  have h3 : 0 < (1 + |c| * π) ^ s := rpow_pos_of_pos hcπ s
  calc h ^ s = (1 + |c| * π) ^ s * (h ^ s * ((1 + |c| * π) ^ s)⁻¹) := by field_simp
    _ ≤ (1 + |c| * π) ^ s * (1 + ‖k‖) ^ (-s) := mul_le_mul_of_nonneg_left h2 h3.le

/-- **Upper window bound** (Lemma `lem:alias` + Peetre for the grid window): for a smooth compactly supported
taper `χ`, `s > d`, `c < 2`, there is `C` such that for every grid whose trigonometric sum is the lattice sum `T_h`,
`0 < h ≤ min(1, (2-c)π)`, every `g` with `|g| ≤ A(1+|ω|)^{-s}` and every `|k| ≤ cπ/h`,
`∫ |g| Q_k ≤ A C (1+|k|)^{-s}`. -/
theorem window_upper {χ : Freq d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ)
    {s c : ℝ} (hsd : (d : ℝ) < s) (hc : c < 2) :
    ∃ C ≥ 0, ∀ {n : ℕ} (a : Fin n → ℝ) (t : Fin n → Freq d) (h : ℝ), 0 < h → h ≤ 1 → h ≤ (2 - c) * π →
      (∀ ξ, trigSum a t ξ = latticeFT χ h ξ) →
      ∀ (g : Freq d → ℝ) (A : ℝ), AEStronglyMeasurable g → (∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s)) →
      ∀ k : Freq d, ‖k‖ ≤ c * π / h →
        ∫ ω, |g ω| * wQ (modW a t k) t ω ≤ A * C * (1 + ‖k‖) ^ (-s) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hsd.le
  set M := s + d + 1
  obtain ⟨CT, hCT0, hCT⟩ := latticeFT_sq_le_perWeight (M := M) hχ hs (by simp only [M]; linarith)
  set Z := ((2 - c) * π) ^ (-s) * latticeZeta d s
  have hZ : 0 ≤ Z := mul_nonneg (rpow_nonneg (by nlinarith [Real.pi_pos]) _) (latticeZeta_nonneg s)
  refine ⟨CT * bracketInt d (M - s) * (1 + Z * (1 + |c| * π) ^ s),
    mul_nonneg (mul_nonneg hCT0 (bracketInt_nonneg _)) (by positivity), ?_⟩
  intro n a t h hh hh1 hh2 hTeq g A hgm hgA k hk
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hgA 0)
    exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos (by positivity) _)
  have hgi : Integrable fun ω => |g ω| :=
    ((integrable_bracket hsd).const_mul A).mono' hgm.norm
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hgA ω)
  have hT : ∀ ξ, ‖trigSum a t ξ‖ ^ 2 ≤ CT * perWeight d (2 * π / h) M ξ := fun ξ => by
    rw [hTeq]; exact hCT h hh hh1 ξ
  have hB := integral_abs_mul_window_le hsd hgm hgA (continuous_trigSum a t) (by simp only [M]; linarith)
    hCT0 hT hh hc hh2 hk
  have hk' : ‖-k‖ ≤ c * π / h := by rwa [norm_neg]
  have hB' := integral_abs_mul_window_le hsd hgm hgA (continuous_trigSum a t) (by simp only [M]; linarith)
    hCT0 hT hh hc hh2 hk'
  simp only [norm_neg, sub_neg_eq_add] at hB'
  have hsplit : ∫ ω, |g ω| * wQ (modW a t k) t ω =
      (∫ ω, |g ω| * ‖trigSum a t (ω - k)‖ ^ 2) / 2 + (∫ ω, |g ω| * ‖trigSum a t (ω + k)‖ ^ 2) / 2 := by
    have i1 := integrable_mul_sq_trigSum hgi a t k
    have i2 := integrable_mul_sq_trigSum hgi a t (-k)
    simp only [sub_neg_eq_add] at i2
    rw [← integral_div, ← integral_div, ← integral_add (i1.div_const 2) (i2.div_const 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [wQ_modulated]; ring
  have hhs := rpow_h_le_bracket (d := d) hs0 hh hh1 hk
  have hI : 0 ≤ A * CT * bracketInt d (M - s) := mul_nonneg (mul_nonneg hA hCT0) (bracketInt_nonneg _)
  rw [hsplit]
  calc (∫ ω, |g ω| * ‖trigSum a t (ω - k)‖ ^ 2) / 2 + (∫ ω, |g ω| * ‖trigSum a t (ω + k)‖ ^ 2) / 2
      ≤ A * CT * bracketInt d (M - s) * ((1 + ‖k‖) ^ (-s) + Z * h ^ s) := by
        simp only [Z] at *; linarith
    _ ≤ A * CT * bracketInt d (M - s) * ((1 + ‖k‖) ^ (-s) + Z * ((1 + |c| * π) ^ s * (1 + ‖k‖) ^ (-s))) := by
        gcongr
    _ = A * (CT * bracketInt d (M - s) * (1 + Z * (1 + |c| * π) ^ s)) * (1 + ‖k‖) ^ (-s) := by ring

/-- **Lower window bound** (item 2 of "Uniform versions": `v^h_k ≥ c|k|^{-2β}`): for a smooth compactly supported
taper `χ ≢ 0` and `2β > d` there are `c > 0`, `h₀ > 0` such that for every grid whose trigonometric sum is `T_h`,
`0 < h ≤ h₀`, every integrable `b ≥ c₁(1+|ω|)^{-2β}` and every `k`, `∫ b Q_k ≥ c₁ c (1+|k|)^{-2β}`. -/
theorem window_lower {χ : Freq d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ)
    (hne : ∃ x, χ x ≠ 0) {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    ∃ c > 0, ∃ h₀ > 0, ∀ {n : ℕ} (a : Fin n → ℝ) (t : Fin n → Freq d) (h : ℝ), 0 < h → h ≤ h₀ →
      (∀ ξ, trigSum a t ξ = latticeFT χ h ξ) →
      ∀ (b : Freq d → ℝ) (c₁ : ℝ), 0 ≤ c₁ → Integrable b → (∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ b ω) →
      ∀ k : Freq d, c₁ * c * (1 + ‖k‖) ^ (-(2 * β)) ≤ ∫ ω, b ω * wQ (modW a t k) t ω := by
  have hβ0 : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans hβ.le
  obtain ⟨cw, hcw, h₀, hh₀, hW⟩ := windowMass_lower hχ hs hne hβ
  refine ⟨cw / 2, by positivity, h₀, hh₀, ?_⟩
  intro n a t h hh hhh hTeq b c₁ hc₁ hb hbl k
  set F : Freq d → ℝ := fun η => (1 + ‖η‖) ^ (-(2 * β)) * ‖trigSum a t η‖ ^ 2
  have hFi : Integrable F := by
    have := integrable_mul_sq_trigSum (integrable_bracket hβ) a t 0
    simpa [F] using this
  have hFk : Integrable fun ω => c₁ * (1 + ‖k‖) ^ (-(2 * β)) / 2 * F (ω - k) :=
    (hFi.comp_sub_right k).const_mul _
  have hpt : ∀ ω, c₁ * (1 + ‖k‖) ^ (-(2 * β)) / 2 * F (ω - k) ≤ b ω * wQ (modW a t k) t ω := by
    intro ω
    have hP : (1 + ‖k‖) ^ (-(2 * β)) * (1 + ‖ω - k‖) ^ (-(2 * β)) ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by
      rw [← mul_rpow (by positivity) (by positivity)]
      refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have := norm_le_norm_add_norm_sub' ω k
      nlinarith [norm_nonneg k, norm_nonneg (ω - k)]
    have hQ := half_le_wQ_modW a t k ω
    have hT0 : 0 ≤ ‖trigSum a t (ω - k)‖ ^ 2 := by positivity
    have hb0 : 0 ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * β)) := mul_nonneg hc₁ (rpow_nonneg (by positivity) _)
    calc c₁ * (1 + ‖k‖) ^ (-(2 * β)) / 2 * F (ω - k)
        = c₁ * ((1 + ‖k‖) ^ (-(2 * β)) * (1 + ‖ω - k‖) ^ (-(2 * β))) * (‖trigSum a t (ω - k)‖ ^ 2 / 2) := by
          simp only [F]; ring
      _ ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * β)) * (‖trigSum a t (ω - k)‖ ^ 2 / 2) := by gcongr
      _ ≤ b ω * wQ (modW a t k) t ω := mul_le_mul (hbl ω) hQ (by positivity) (hb0.trans (hbl ω))
  have hmono := integral_mono hFk (integrable_mul_wQ_modW hb a t k) hpt
  rw [integral_const_mul, integral_sub_right_eq_self (fun η => F η) k] at hmono
  have hFW : cw ≤ ∫ η, F η := by
    have := hW h hh hhh
    simpa [F, hTeq] using this
  have hk0 : 0 ≤ c₁ * (1 + ‖k‖) ^ (-(2 * β)) := mul_nonneg hc₁ (rpow_nonneg (by positivity) _)
  calc c₁ * (cw / 2) * (1 + ‖k‖) ^ (-(2 * β)) = c₁ * (1 + ‖k‖) ^ (-(2 * β)) / 2 * cw := by ring
    _ ≤ c₁ * (1 + ‖k‖) ^ (-(2 * β)) / 2 * ∫ η, F η := by gcongr
    _ ≤ _ := hmono

end GaussianLean
