import Mathlib
import GaussianLean.Traces.RestrictedNormTruncation

/-!
# `lem:tr-sigma`(b) for a cell discretisation of the design measure

A finite family of frequencies `i ∈ ι` with radii `ρ i ≥ 0` and weights `w i ≥ 0` is a **cell discretisation** of
`ϰ f₀ dω` when there are pairwise disjoint measurable cells `S i ⊆ E` with `ρ i ≤ |ω|` on `S i` (the radius of a
cell is at most that of its points) and `w i ≤ ϰ ∫_{S i} f₀` (the weight of a cell is at most its `ϰ f₀ dω`-mass;
equality for a design measure `μ_T = k f₀ dω`, `k ≤ ϰ`, by `tr_sigma_a_measure`).

* `tr_sigma_truncation_cells`: for such a discretisation and values `0 ≤ v i ≤ (B n^{C₄}(1+ρ i)^κ)²` (`κ ≥ 0`),
  under the hypotheses of `tr_sigma_truncation`, `∑_{ρ i > n^{C₂}} v i w i ≤ n^{-C₃}` with the same `C₂ = truncC2 …`:
  the finite tail sums are bounded by the continuous tail integral `ϰ ∫_{|ω|>n^{C₂}} g² f₀` with
  `g = B n^{C₄}(1+|ω|)^κ`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Finite tails from `lem:tr-sigma`(b)** (see the module docstring). -/
theorem tr_sigma_truncation_cells {ι : Type*} (s : Finset ι) {β κ δ B Cf C₁ C₃ C₄ n ϰ : ℝ} (hδ : 0 < δ)
    (hκβ : 2 * κ + Module.finrank ℝ E + δ ≤ 2 * β) (hB : 0 ≤ B) (hCf : 0 ≤ Cf) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃)
    (hC₄ : 0 ≤ C₄) (hn : 2 ≤ n) (hϰ0 : 0 ≤ ϰ) (hϰ : ϰ ≤ n ^ C₁) (hκ : 0 ≤ κ) (f₀ : E → ℝ)
    (hf0 : ∀ x, 0 ≤ f₀ x) (hf : ∀ x, f₀ x ≤ Cf * (1 + ‖x‖) ^ (-(2 * β)))
    (S : ι → Set E) (hSm : ∀ i, MeasurableSet (S i)) (hSd : Pairwise (Function.onFun Disjoint S)) (w ρ v : ι → ℝ)
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρS : ∀ i, ∀ x ∈ S i, ρ i ≤ ‖x‖) (hw0 : ∀ i, 0 ≤ w i)
    (hw : ∀ i, ENNReal.ofReal (w i) ≤ ENNReal.ofReal ϰ * ∫⁻ x in S i, ENNReal.ofReal (f₀ x) ∂μ)
    (hv0 : ∀ i, 0 ≤ v i) (hv : ∀ i, v i ≤ (B * n ^ C₄ * (1 + ρ i) ^ κ) ^ 2) :
    ∑ i ∈ s.filter (fun i => n ^ truncC2 C₁ C₃ C₄ δ (B ^ 2 * Cf * tailConst μ δ) < ρ i), v i * w i ≤ n ^ (-C₃) := by
  have hn0 : 0 < n := by linarith
  set A := n ^ truncC2 C₁ C₃ C₄ δ (B ^ 2 * Cf * tailConst μ δ)
  set T := s.filter (fun i => A < ρ i)
  set g : E → ℝ := fun x => B * n ^ C₄ * (1 + ‖x‖) ^ κ
  have hg : ∀ x, |g x| ≤ B * n ^ C₄ * (1 + ‖x‖) ^ κ := fun x => by
    rw [abs_of_nonneg (by positivity)]
  have key := tr_sigma_truncation μ hδ hκβ hB hCf hC₁ hC₃ hC₄ hn hϰ0 hϰ f₀ g hf0 hf hg
  set F : E → ℝ≥0∞ := fun x => ENNReal.ofReal (g x ^ 2 * f₀ x)
  have hterm : ∀ i, ENNReal.ofReal (v i * w i) ≤ ENNReal.ofReal ϰ * ∫⁻ x in S i, F x ∂μ := by
    intro i
    rw [ENNReal.ofReal_mul (hv0 i)]
    calc ENNReal.ofReal (v i) * ENNReal.ofReal (w i)
        ≤ ENNReal.ofReal (v i) * (ENNReal.ofReal ϰ * ∫⁻ x in S i, ENNReal.ofReal (f₀ x) ∂μ) := by
          gcongr; exact hw i
      _ = ENNReal.ofReal ϰ * ∫⁻ x in S i, ENNReal.ofReal (v i) * ENNReal.ofReal (f₀ x) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
      _ ≤ ENNReal.ofReal ϰ * ∫⁻ x in S i, F x ∂μ := by
          gcongr ENNReal.ofReal ϰ * ?_
          refine setLIntegral_mono' (hSm i) fun x hx => ?_
          rw [← ENNReal.ofReal_mul (hv0 i)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hf0 x))
          refine (hv i).trans (pow_le_pow_left₀ (by have := hρ0 i; positivity) ?_ 2)
          have h1 : 0 ≤ 1 + ρ i := by linarith [hρ0 i]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow h1 (by linarith [hρS i x hx]) hκ) (by positivity)
  have hsum : ENNReal.ofReal (∑ i ∈ T, v i * w i) ≤ ENNReal.ofReal (n ^ (-C₃)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hv0 i) (hw0 i)]
    calc ∑ i ∈ T, ENNReal.ofReal (v i * w i) ≤ ∑ i ∈ T, ENNReal.ofReal ϰ * ∫⁻ x in S i, F x ∂μ :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ENNReal.ofReal ϰ * ∫⁻ x in ⋃ i ∈ T, S i, F x ∂μ := by
          rw [← Finset.mul_sum, lintegral_biUnion_finset (hSd.set_pairwise _) (fun i _ => hSm i)]
      _ ≤ ENNReal.ofReal ϰ * ∫⁻ x in {x : E | A < ‖x‖}, F x ∂μ := by
          gcongr ENNReal.ofReal ϰ * ?_
          refine lintegral_mono_set ?_
          intro x hx
          simp only [mem_iUnion] at hx
          obtain ⟨i, hi, hxi⟩ := hx
          exact lt_of_lt_of_le (Finset.mem_filter.1 hi).2 (hρS i x hxi)
      _ ≤ ENNReal.ofReal (n ^ (-C₃)) := key
  exact (ENNReal.ofReal_le_ofReal_iff (rpow_nonneg hn0.le _)).1 hsum

end GaussianLean
