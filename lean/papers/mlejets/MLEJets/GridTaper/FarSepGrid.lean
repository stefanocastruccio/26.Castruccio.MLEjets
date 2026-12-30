import MLEJets.GridTaper.FarSparseFold
import MLEJets.FarLatticeLip

/-!
# Separation (`far-H3`) on grids from the band condition (`cor:far`(a), step "far-H3")

For two densities `f`, `f₀` of the class `𝒢_h` (sup-norm form; the paper's Euclidean bounds transfer by
`supBounds_of_euclid`), `x = log(f_h/f_{0,h})` satisfies `|x(k+ζ) - x(k)| ≤ 4Lh|ζ|` for `k ∈ B_h`, `|ζ| ≤ √d s/2`
(`lipAt_foldE` twice, `abs_log_ratio_sub_le`). With `far_lattice_paper_lip` at `K = π/(2h)` this gives
* `far_sep_grid`: `∑_{k∈𝒦} min{x(k)²,1} ≥ c' m {K^{-d}∫_{B_h} min{x²,1} - C'(s/K + 4Lh s)}`;
* `far_sep_grid_band`: under `eq:far-bandgrid` at `a = 0`, `h^d∫_{B_h} min{x²,1} ≥ c_b b`, and the smallness
  `C'(2/π + 4L) h s ≤ ½(2/π)^d c_b b`: `∑_{k∈𝒦} min{x(k)²,1} ≥ ½ c'(2/π)^d c_b · m · b`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.TaperGrid
open MeasureTheory Set Metric GaussianLean
open Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|log y| ≤ 2|y - 1|` for `|y - 1| ≤ 1/2`. -/
lemma abs_log_le_two_mul {y : ℝ} (hy : |y - 1| ≤ 1 / 2) : |log y| ≤ 2 * |y - 1| := by
  have hy' := abs_le.1 hy
  have hy0 : 0 < y := by linarith
  have h1 : log y ≤ y - 1 := log_le_sub_one_of_pos hy0
  have h2 : log y⁻¹ ≤ y⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.2 hy0)
  rw [log_inv] at h2
  have h3 : 1 - y⁻¹ = (y - 1) / y := by field_simp
  have h4 : -(2 * |y - 1|) ≤ (y - 1) / y := by
    rw [le_div_iff₀ hy0]
    have := neg_abs_le (y - 1)
    have := abs_nonneg (y - 1)
    nlinarith
  rw [abs_le]; constructor
  · linarith
  · linarith [le_abs_self (y - 1)]

/-- **Log-ratio Lipschitz bound** from two multiplicative `LipAt` bounds. -/
lemma abs_log_ratio_sub_le {F F₀ : E → ℝ} {L R : ℝ} {k ζ : E} (hF : LipAt F L R k) (hF₀ : LipAt F₀ L R k)
    (hpos : ∀ ω, 0 < F ω) (hpos₀ : ∀ ω, 0 < F₀ ω) (hζ : ‖ζ‖ ≤ R) (hsm : L * ‖ζ‖ ≤ 1 / 2) :
    |log (F (k + ζ) / F₀ (k + ζ)) - log (F k / F₀ k)| ≤ 4 * L * ‖ζ‖ := by
  have key : ∀ G : E → ℝ, LipAt G L R k → (∀ ω, 0 < G ω) → |log (G (k + ζ) / G k)| ≤ 2 * (L * ‖ζ‖) := by
    intro G hG hGp
    have h1 := hG ζ hζ
    rw [add_comm ζ k] at h1
    have hk := hGp k
    have e : |G (k + ζ) / G k - 1| = |G (k + ζ) - G k| / G k := by
      rw [div_sub_one hk.ne', abs_div, abs_of_pos hk]
    have h2 : |G (k + ζ) / G k - 1| ≤ L * ‖ζ‖ := by
      rw [e, div_le_iff₀ hk]; linarith
    exact (abs_log_le_two_mul (h2.trans hsm)).trans (by linarith)
  have e : log (F (k + ζ) / F₀ (k + ζ)) - log (F k / F₀ k) =
      log (F (k + ζ) / F k) - log (F₀ (k + ζ) / F₀ k) := by
    rw [log_div (hpos _).ne' (hpos₀ _).ne', log_div (hpos _).ne' (hpos₀ _).ne', log_div (hpos _).ne' (hpos _).ne',
      log_div (hpos₀ _).ne' (hpos₀ _).ne']
    ring
  rw [e]
  have := key F hF hpos
  have := key F₀ hF₀ hpos₀
  calc _ ≤ |log (F (k + ζ) / F k)| + |log (F₀ (k + ζ) / F₀ k)| := abs_sub _ _
    _ ≤ 4 * L * ‖ζ‖ := by linarith

/-- The class `𝒢_h` (sup-norm form) at exponent `s`, with constants `c, C, A`. -/
def InFarClass (c C A s : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  (d : ℝ) < s ∧ (∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) ∧ (∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) ∧ Measurable f ∧
    (∀ η, f (-η) = f η) ∧ ∃ f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ,
      (∀ y, y ≠ 0 → HasFDerivAt f (f' y) y) ∧ (∀ y, y ≠ 0 → ‖f' y‖ ≤ A * wEnv 1 y * f y)

/-- The log ratio `x = log(f_h/f_{0,h})` of folded densities. -/
def logRatioFold (h : ℝ) (f f₀ : (Fin d → ℝ) → ℝ) (ω : E) : ℝ := log (foldE h f ω / foldE h f₀ ω)

/-- **`|∇x| ≤ Ch` on the band (Lipschitz form)**: for `f, f₀ ∈ 𝒢_h`, `k ∈ B_h`, `|ζ| ≤ r/h`, `L h|ζ| ≤ 1/2`:
`|x(k+ζ) - x(k)| ≤ 4Lh|ζ|`, with `L`, `r` depending only on `A`, `d`. -/
theorem logRatioFold_lip {A : ℝ} (hA : 0 ≤ A) :
    ∃ L r : ℝ, 0 ≤ L ∧ 0 < r ∧ ∀ (c C s s₀ : ℝ) (f f₀ : (Fin d → ℝ) → ℝ), 0 < c → InFarClass c C A s f →
      InFarClass c C A s₀ f₀ → ∀ h : ℝ, 0 < h → ∀ k : E, π / (4 * h) ≤ ‖k‖ → ‖k‖ ≤ π / (2 * h) →
      ∀ ζ : E, ‖ζ‖ ≤ r / h → L * h * ‖ζ‖ ≤ 1 / 2 →
        |logRatioFold h f f₀ (k + ζ) - logRatioFold h f f₀ k| ≤ 4 * (L * h) * ‖ζ‖ := by
  set K := max 1 √(d : ℝ)
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  set c₁ := π / (4 * K)
  have hc₁ : 0 < c₁ := by positivity
  set r := min (π / 2) (c₁ / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨2 * A / c₁ * Real.exp (2 * A * r / c₁), r, by positivity, hr,
    fun c C s s₀ f f₀ hc hf hf₀ h hh k hk1 hk2 ζ hζ hsm => ?_⟩
  have hrδ : r ≤ 1 / 2 * π := by have := min_le_left (π / 2) (c₁ / 2); linarith
  have hrc : 2 * r ≤ c₁ := by have := min_le_right (π / 2) (c₁ / 2); linarith
  have hkC : k ∈ Chd h (1 / 2) := fun i => by
    have := abs_apply_le_norm k i
    have e : π / (2 * h) = (1 - 1 / 2) * π / h := by field_simp; ring
    linarith
  have hkn : c₁ / h ≤ ‖WithLp.ofLp k‖ := by
    have hn := norm_le_sqrt_ofLp k
    have e : c₁ / h = π / (4 * h) / K := by simp only [c₁]; field_simp
    rw [e, div_le_iff₀ hK]
    linarith
  obtain ⟨hs, hlo, hhi, -, -, f', hfd, hf'⟩ := hf
  obtain ⟨hs₀, hlo₀, hhi₀, -, -, f₀', hfd₀, hf₀'⟩ := hf₀
  have L1 := lipAt_foldE hc hlo hhi hs hh hA hfd hf' hr.le hrδ hc₁ hrc hkC hkn
  have L2 := lipAt_foldE hc hlo₀ hhi₀ hs₀ hh hA hfd₀ hf₀' hr.le hrδ hc₁ hrc hkC hkn
  have := abs_log_ratio_sub_le L1 L2 (fun ω => foldSum_pos hc hlo hhi hs hh _)
    (fun ω => foldSum_pos hc hlo₀ hhi₀ hs₀ hh _) hζ (by linarith)
  simpa only [logRatioFold, mul_assoc] using this

/-- **far-H3 on grids** (`lem:far-lattice` at `K = π/(2h)`, `x = log(f_h/f_{0,h})`, `s` the lattice step). -/
theorem far_sep_grid (hd : 0 < d) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C₀ cm Cm c' C' L r : ℝ, 0 < C₀ ∧ 0 < cm ∧ 0 < Cm ∧ 0 < c' ∧ 0 ≤ C' ∧ 0 ≤ L ∧ 0 < r ∧
      ∀ (H : Set E) (u : E), HalfSpaceLike H u → ∀ h s : ℝ, 0 < h → h ≤ π / 2 → 0 < s →
      s ≤ π / (2 * h) / C₀ → √d * s / 2 ≤ r / h → L * h * (√d * s / 2) ≤ 1 / 2 →
      cm * (π / (2 * h)) ^ d / s ^ d ≤ 2 * ((bandIdx d s (π / (2 * h)) H).card : ℝ) ∧
      2 * ((bandIdx d s (π / (2 * h)) H).card : ℝ) ≤ Cm * (π / (2 * h)) ^ d / s ^ d ∧
      ∀ (c C s₁ s₀ : ℝ) (f f₀ : (Fin d → ℝ) → ℝ), 0 < c → InFarClass c C A s₁ f → InFarClass c C A s₀ f₀ →
        c' * (2 * ((bandIdx d s (π / (2 * h)) H).card : ℝ)) *
            ((∫ ω in closedAnnulus (π / (2 * h) / 2) (π / (2 * h)), min (logRatioFold h f f₀ ω ^ 2) 1) /
              (π / (2 * h)) ^ d - C' * (s / (π / (2 * h)) + 4 * (L * h) * s)) ≤
          ∑ m ∈ bandIdx d s (π / (2 * h)) H, min (logRatioFold h f f₀ (lcPt d s m) ^ 2) 1 := by
  obtain ⟨C₀, cm, Cm, c', C', hC₀, hcm, hCm, hc', hC', HL⟩ := far_lattice_paper_lip (d := d) hd
  obtain ⟨L, r, hL, hr, Hx⟩ := logRatioFold_lip (d := d) hA
  refine ⟨C₀, cm, Cm, c', C', L, r, hC₀, hcm, hCm, hc', hC', hL, hr,
    fun H u hH h s hh hh2 hs hsK hsr hsL => ?_⟩
  have hK1 : 1 ≤ π / (2 * h) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨h1, h2, h3⟩ := HL H u hH (π / (2 * h)) s hK1 hs hsK
  refine ⟨h1, h2, fun c C s₁ s₀ f f₀ hc hf hf₀ => ?_⟩
  have hev : ∀ ω, logRatioFold h f f₀ (-ω) = logRatioFold h f f₀ ω := fun ω => by
    simp only [logRatioFold, foldE_neg_of_even hf.2.2.2.2.1, foldE_neg_of_even hf₀.2.2.2.2.1]
  have hm : Measurable (logRatioFold h f f₀) :=
    (((measurable_foldSum hf.2.2.2.1 h).comp (WithLp.measurable_ofLp 2 _)).div
      ((measurable_foldSum hf₀.2.2.2.1 h).comp (WithLp.measurable_ofLp 2 _))).log
  refine h3 (4 * (L * h)) _ (by positivity) hev hm fun k hk ζ hζ => ?_
  have hk' : π / (4 * h) ≤ ‖k‖ := by
    have e : π / (2 * h) / 2 = π / (4 * h) := by field_simp; ring
    rw [← e]; exact hk.1
  have hζL : L * h * ‖ζ‖ ≤ 1 / 2 := le_trans (by gcongr) hsL
  exact Hx c C s₁ s₀ f f₀ hc hf hf₀ h hh k hk' hk.2 ζ (hζ.trans hsr) hζL

/-- `K^{-d} I = (2/π)^d h^d I` for `K = π/(2h)`. -/
lemma div_band_pow {h I : ℝ} (hh : 0 < h) : I / (π / (2 * h)) ^ d = (2 / π) ^ d * (h ^ d * I) := by
  rw [div_pow, div_div_eq_mul_div, div_pow, mul_pow]
  field_simp

/-- **far-H3 on grids from `eq:far-bandgrid` at `a = 0`**: if `h^d∫_{B_h} min{x²,1} ≥ c_b b` and the lattice step is
small, `C'(s/K + 4Lh s) ≤ ½(2/π)^d c_b b`, then `∑_{k∈𝒦} min{x(k)²,1} ≥ ½ c'(2/π)^d c_b · m · b` (`m = 2#𝒦`). -/
theorem far_sep_grid_band (hd : 0 < d) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C₀ cm Cm c' C' L r : ℝ, 0 < C₀ ∧ 0 < cm ∧ 0 < Cm ∧ 0 < c' ∧ 0 ≤ C' ∧ 0 ≤ L ∧ 0 < r ∧
      ∀ (H : Set E) (u : E), HalfSpaceLike H u → ∀ h s : ℝ, 0 < h → h ≤ π / 2 → 0 < s →
      s ≤ π / (2 * h) / C₀ → √d * s / 2 ≤ r / h → L * h * (√d * s / 2) ≤ 1 / 2 →
      cm * (π / (2 * h)) ^ d / s ^ d ≤ 2 * ((bandIdx d s (π / (2 * h)) H).card : ℝ) ∧
      2 * ((bandIdx d s (π / (2 * h)) H).card : ℝ) ≤ Cm * (π / (2 * h)) ^ d / s ^ d ∧
      ∀ (c C s₁ s₀ cb b : ℝ) (f f₀ : (Fin d → ℝ) → ℝ), 0 < c → InFarClass c C A s₁ f → InFarClass c C A s₀ f₀ →
        cb * b ≤ h ^ d * ∫ ω in closedAnnulus (π / (4 * h)) (π / (2 * h)), min (logRatioFold h f f₀ ω ^ 2) 1 →
        C' * (s / (π / (2 * h)) + 4 * (L * h) * s) ≤ (2 / π) ^ d * (cb * b) / 2 →
        c' * (2 / π) ^ d * cb / 2 * (2 * ((bandIdx d s (π / (2 * h)) H).card : ℝ)) * b ≤
          ∑ m ∈ bandIdx d s (π / (2 * h)) H, min (logRatioFold h f f₀ (lcPt d s m) ^ 2) 1 := by
  obtain ⟨C₀, cm, Cm, c', C', L, r, hC₀, hcm, hCm, hc', hC', hL, hr, HS⟩ := far_sep_grid (d := d) hd hA
  refine ⟨C₀, cm, Cm, c', C', L, r, hC₀, hcm, hCm, hc', hC', hL, hr,
    fun H u hH h s hh hh2 hs hsK hsr hsL => ?_⟩
  obtain ⟨h1, h2, h3⟩ := HS H u hH h s hh hh2 hs hsK hsr hsL
  refine ⟨h1, h2, fun c C s₁ s₀ cb b f f₀ hc hf hf₀ hband hsmall => ?_⟩
  have key := h3 c C s₁ s₀ f f₀ hc hf hf₀
  have e : π / (2 * h) / 2 = π / (4 * h) := by field_simp; ring
  rw [e, div_band_pow hh] at key
  set I := h ^ d * ∫ ω in closedAnnulus (π / (4 * h)) (π / (2 * h)), min (logRatioFold h f f₀ ω ^ 2) 1
  set m := 2 * ((bandIdx d s (π / (2 * h)) H).card : ℝ)
  have hm : 0 ≤ m := by positivity
  have hp : 0 ≤ (2 / π) ^ d := by positivity
  have h4 : (2 / π) ^ d * (cb * b) / 2 ≤ (2 / π) ^ d * I - C' * (s / (π / (2 * h)) + 4 * (L * h) * s) := by
    have := mul_le_mul_of_nonneg_left hband hp
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hc'.le hm)
  calc c' * (2 / π) ^ d * cb / 2 * m * b = c' * m * ((2 / π) ^ d * (cb * b) / 2) := by ring
    _ ≤ _ := h5
    _ ≤ _ := key

end GaussianLean.TaperGrid
