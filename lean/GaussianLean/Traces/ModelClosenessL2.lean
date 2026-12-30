import Mathlib

/-!
# `lem:tv-close`(a),(b): from the pointwise bound on `g - g(k)` to `L²(f)` bounds

Complements `GaussianLean.Traces.ModelCloseness` (whose `dk_le` takes the norm form of the pointwise bound as a
hypothesis). Here `L²(f)` is `L²(ν)` for any measure `ν` (`ν = f dω`), vectors are functions `φ : α → F`, the norm is
`‖φ‖ = (eLpNorm φ 2 ν).toReal`, and multiplication by a real function `h` is `x ↦ h x • φ x`.

* `eLpNorm_smul_le_of_pointwise`: if `|h| ≤ B(|W| + w)` a.e., then `‖hφ‖ ≤ B(‖Wφ‖ + w‖φ‖)` (in `ℝ≥0∞`);
* `norm_smul_le_of_pointwise`: the same for the real norms of `L²` functions;
* `dk_le_L2`: **`lem:tv-close`(a), `d_k` step**: from `|g - g(k)| ≤ B(|W| + w)`, `‖Wδ‖ ≤ C₁εw`, `‖Wũ‖ ≤ C₂w`,
  `‖δ‖ ≤ 3ε`, `‖ũ‖ = 1`: `d_k = ‖(g-g(k))δ‖ + ‖(g-g(k))ũ‖‖δ‖ ≤ B(C₁ + 6 + 3C₂)εw` (with `W = w_γ`, `w = w_γ(k)`);
* `one_add_abs_log_div_le`: `1 + |log((1+a)/(1+b))| ≤ (1 + 1/log 2)(log(2+a) + log(2+b))` for `a, b ≥ 0`;
* `dk_le_log`: **`lem:tv-close`(b)**: if `|g(ω) - g(k)| ≤ B(1 + |log((1+|ω|)/(1+|k|))|)`, `|k| ≤ Ω`, and with
  `W = log(2+|ω|)`: `‖Wδ‖ ≤ C₁ε log(2+Ω)`, `‖Wũ‖ ≤ C₂ log(2+Ω)`, `‖δ‖ ≤ 3ε`, `‖ũ‖ = 1`, then
  `d_k ≤ B(1 + 1/log 2)(C₁ + 6 + 3C₂)ε log(2+Ω)`. (The bound `‖Wδ‖ ≤ C₁ε log(2+Ω)` is `weighted_delta_sq_le` with
  `T` = multiplication by `W` and the hypothesis `∫log²(2+|ω|)f|p_k-q_k|² ≤ C log²(2+Ω)ε²f(k)`.)
-/

open MeasureTheory
open scoped ENNReal

namespace GaussianLean.ModelClose

variable {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `|h| ≤ B(|W| + w)` a.e., then `‖hφ‖₂ ≤ B(‖Wφ‖₂ + w‖φ‖₂)`. -/
theorem eLpNorm_smul_le_of_pointwise (h W : α → ℝ) (φ : α → F) {B w : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hhφ : AEStronglyMeasurable (fun x => h x • φ x) ν) (hWφ : AEStronglyMeasurable (fun x => W x • φ x) ν)
    (hφ : AEStronglyMeasurable φ ν)
    (hpt : ∀ᵐ x ∂ν, |h x| ≤ B * (|W x| + w)) :
    eLpNorm (fun x => h x • φ x) 2 ν ≤
      ENNReal.ofReal B * (eLpNorm (fun x => W x • φ x) 2 ν + ENNReal.ofReal w * eLpNorm φ 2 ν) := by
  have h1 : eLpNorm (fun x => h x • φ x) 2 ν ≤
      eLpNorm (B • ((fun x => ‖W x • φ x‖) + w • fun x => ‖φ x‖)) 2 ν := by
    refine eLpNorm_mono_ae_real hhφ (hpt.mono fun x hx => ?_)
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs]
    calc |h x| * ‖φ x‖ ≤ B * (|W x| + w) * ‖φ x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = B * (|W x| * ‖φ x‖ + w * ‖φ x‖) := by ring
  refine h1.trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hB]
  gcongr
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hw]
  rw [eLpNorm_norm _ hWφ, eLpNorm_norm _ hφ]

/-- `‖hφ‖ ≤ B(‖Wφ‖ + w‖φ‖)` for the real `L²` norms, if `|h| ≤ B(|W| + w)` a.e. and `Wφ, φ ∈ L²`. -/
theorem norm_smul_le_of_pointwise (h W : α → ℝ) (φ : α → F) {B w : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hhφ : AEStronglyMeasurable (fun x => h x • φ x) ν) (hWφ : MemLp (fun x => W x • φ x) 2 ν)
    (hφ : MemLp φ 2 ν) (hpt : ∀ᵐ x ∂ν, |h x| ≤ B * (|W x| + w)) :
    (eLpNorm (fun x => h x • φ x) 2 ν).toReal ≤
      B * ((eLpNorm (fun x => W x • φ x) 2 ν).toReal + w * (eLpNorm φ 2 ν).toReal) := by
  have h1 := eLpNorm_smul_le_of_pointwise h W φ hB hw hhφ hWφ.aestronglyMeasurable hφ.aestronglyMeasurable hpt
  have hfin : ENNReal.ofReal B * (eLpNorm (fun x => W x • φ x) 2 ν + ENNReal.ofReal w * eLpNorm φ 2 ν) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hWφ.eLpNorm_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.eLpNorm_ne_top⟩)
  refine (ENNReal.toReal_mono hfin h1).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hWφ.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hw]

/-- **`lem:tv-close`(a), the `d_k` step in `L²(ν)`**: if `|g - g(k)| = |h| ≤ B(|W| + w)` a.e., `‖Wδ‖ ≤ C₁εw`,
`‖Wũ‖ ≤ C₂w`, `‖δ‖ ≤ 3ε`, `‖ũ‖ = 1`, then `d_k = ‖hδ‖ + ‖hũ‖‖δ‖ ≤ B(C₁ + 6 + 3C₂)εw`. -/
theorem dk_le_L2 (h W : α → ℝ) (δ ut : α → F) {B w ε C1 C2 : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w)
    (hpt : ∀ᵐ x ∂ν, |h x| ≤ B * (|W x| + w))
    (hhδ : AEStronglyMeasurable (fun x => h x • δ x) ν) (hhu : AEStronglyMeasurable (fun x => h x • ut x) ν)
    (hWδm : MemLp (fun x => W x • δ x) 2 ν) (hWum : MemLp (fun x => W x • ut x) 2 ν) (hδm : MemLp δ 2 ν)
    (hum : MemLp ut 2 ν) (hδ : (eLpNorm δ 2 ν).toReal ≤ 3 * ε) (hut : (eLpNorm ut 2 ν).toReal = 1)
    (hWδ : (eLpNorm (fun x => W x • δ x) 2 ν).toReal ≤ C1 * ε * w)
    (hWu : (eLpNorm (fun x => W x • ut x) 2 ν).toReal ≤ C2 * w) :
    (eLpNorm (fun x => h x • δ x) 2 ν).toReal +
        (eLpNorm (fun x => h x • ut x) 2 ν).toReal * (eLpNorm δ 2 ν).toReal ≤ B * (C1 + 6 + 3 * C2) * ε * w := by
  have h1 := norm_smul_le_of_pointwise h W δ hB hw hhδ hWδm hδm hpt
  have h2 := norm_smul_le_of_pointwise h W ut hB hw hhu hWum hum hpt
  rw [hut, mul_one] at h2
  have hC2 : 0 ≤ C2 * w := ENNReal.toReal_nonneg.trans hWu
  have e1 : (eLpNorm (fun x => h x • δ x) 2 ν).toReal ≤ B * (C1 * ε * w + w * (3 * ε)) := h1.trans (by gcongr)
  have e2 : (eLpNorm (fun x => h x • ut x) 2 ν).toReal ≤ B * (C2 * w + w) := h2.trans (by gcongr)
  have e3 := mul_le_mul e2 hδ ENNReal.toReal_nonneg (by positivity)
  nlinarith

/-- `1 + |log((1+a)/(1+b))| ≤ (1 + 1/log 2)(log(2+a) + log(2+b))` for `a, b ≥ 0`. -/
lemma one_add_abs_log_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + |Real.log ((1 + a) / (1 + b))| ≤ (1 + 1 / Real.log 2) * (Real.log (2 + a) + Real.log (2 + b)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_div (by positivity) (by positivity)]
  have la0 : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have lb0 : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
  have la : Real.log (1 + a) ≤ Real.log (2 + a) := Real.log_le_log (by positivity) (by linarith)
  have lb : Real.log (1 + b) ≤ Real.log (2 + b) := Real.log_le_log (by positivity) (by linarith)
  have l2b : Real.log 2 ≤ Real.log (2 + b) := Real.log_le_log (by norm_num) (by linarith)
  have hone : 1 ≤ 1 / Real.log 2 * Real.log (2 + b) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hl2, one_mul]; exact l2b
  have habs : |Real.log (1 + a) - Real.log (1 + b)| ≤ Real.log (2 + a) + Real.log (2 + b) := by
    rw [abs_le]; constructor <;> linarith
  have hpos : 0 ≤ 1 / Real.log 2 * Real.log (2 + a) := by
    have : 0 ≤ Real.log (2 + a) := la0.trans la
    positivity
  nlinarith

/-- **`lem:tv-close`(b)** (logarithmic envelope), `d_k` step in `L²(ν)`: let `ρ ≥ 0` be the radius (`|ω|`),
`0 ≤ ρₖ ≤ Ω` (`|k| ≤ Ω`), `|h| ≤ B(1 + |log((1+ρ)/(1+ρₖ))|)` (`h = g - g(k)`), and with `W = log(2+ρ)`:
`‖Wδ‖ ≤ C₁ε log(2+Ω)`, `‖Wũ‖ ≤ C₂ log(2+Ω)`, `‖δ‖ ≤ 3ε`, `‖ũ‖ = 1`. Then
`d_k ≤ B(1 + 1/log 2)(C₁ + 6 + 3C₂)ε log(2+Ω)`. -/
theorem dk_le_log (h ρ : α → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (δ ut : α → F) {B ρk Ω ε C1 C2 : ℝ} (hB : 0 ≤ B)
    (hρk : 0 ≤ ρk) (hkΩ : ρk ≤ Ω)
    (hpt : ∀ᵐ x ∂ν, |h x| ≤ B * (1 + |Real.log ((1 + ρ x) / (1 + ρk))|))
    (hhδ : AEStronglyMeasurable (fun x => h x • δ x) ν) (hhu : AEStronglyMeasurable (fun x => h x • ut x) ν)
    (hWδm : MemLp (fun x => Real.log (2 + ρ x) • δ x) 2 ν) (hWum : MemLp (fun x => Real.log (2 + ρ x) • ut x) 2 ν)
    (hδm : MemLp δ 2 ν) (hum : MemLp ut 2 ν) (hδ : (eLpNorm δ 2 ν).toReal ≤ 3 * ε)
    (hut : (eLpNorm ut 2 ν).toReal = 1)
    (hWδ : (eLpNorm (fun x => Real.log (2 + ρ x) • δ x) 2 ν).toReal ≤ C1 * ε * Real.log (2 + Ω))
    (hWu : (eLpNorm (fun x => Real.log (2 + ρ x) • ut x) 2 ν).toReal ≤ C2 * Real.log (2 + Ω)) :
    (eLpNorm (fun x => h x • δ x) 2 ν).toReal +
        (eLpNorm (fun x => h x • ut x) 2 ν).toReal * (eLpNorm δ 2 ν).toReal ≤
      B * (1 + 1 / Real.log 2) * (C1 + 6 + 3 * C2) * ε * Real.log (2 + Ω) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 ≤ Real.log (2 + Ω) := Real.log_nonneg (by linarith)
  have hkw : Real.log (2 + ρk) ≤ Real.log (2 + Ω) := Real.log_le_log (by linarith) (by linarith)
  refine dk_le_L2 h (fun x => Real.log (2 + ρ x)) δ ut (by positivity) hw (hpt.mono fun x hx => ?_) hhδ hhu
    hWδm hWum hδm hum hδ hut hWδ hWu
  have hL := one_add_abs_log_div_le (hρ x) hρk
  have hWx : 0 ≤ Real.log (2 + ρ x) := Real.log_nonneg (by linarith [hρ x])
  rw [abs_of_nonneg hWx]
  calc |h x| ≤ B * (1 + |Real.log ((1 + ρ x) / (1 + ρk))|) := hx
    _ ≤ B * ((1 + 1 / Real.log 2) * (Real.log (2 + ρ x) + Real.log (2 + ρk))) :=
        mul_le_mul_of_nonneg_left hL hB
    _ ≤ B * ((1 + 1 / Real.log 2) * (Real.log (2 + ρ x) + Real.log (2 + Ω))) := by gcongr
    _ = B * (1 + 1 / Real.log 2) * (Real.log (2 + ρ x) + Real.log (2 + Ω)) := by ring

end GaussianLean.ModelClose
