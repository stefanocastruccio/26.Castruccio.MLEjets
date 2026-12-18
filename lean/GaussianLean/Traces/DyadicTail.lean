import Mathlib

/-!
# Tail integrals by dyadic shells

`lintegral_tail_dyadic_le`: if a measure gives the tail `{|x| > 2^jR}` mass at most `a r^j` (`0 < r < 1`) and a
function is at most `b(j+1)^k` on the shell `2^jR < |x| ≤ 2^{j+1}R`, then its integral over `{|x| > R}` is at most
`a b Σ_j (j+1)^k r^j < ∞`. This is the summation step of `prop:quorders` (*Mass at high frequencies*: `μ_T(|ω| >
Mn^{1/d}) ≤ CM^{d-2β₀}n` and `m_β ≤ C(1 + log M)` give `∫ m_β^k dμ_T ≤ C_k n`).
-/

open MeasureTheory Filter
open scoped ENNReal

namespace GaussianLean

lemma summable_succ_pow_mul_geometric (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ k * r ^ j := by
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ k * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr)
  have h2 := ((summable_nat_add_iff 1).2 h1).mul_left r⁻¹
  refine h2.congr fun j => ?_
  push_cast
  rw [pow_succ]; field_simp

/-- For `x` with `R < |x|`, `R > 0`, there is a dyadic shell `2^jR < |x| ≤ 2^{j+1}R` containing it. -/
lemma exists_dyadic_shell {R t : ℝ} (hR : 0 < R) (ht : R < t) :
    ∃ j : ℕ, 2 ^ j * R < t ∧ t ≤ 2 ^ (j + 1) * R := by
  classical
  have hex : ∃ j : ℕ, t ≤ 2 ^ (j + 1) * R := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (t / R) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    rw [div_lt_iff₀ hR] at hj
    have : (2 : ℝ) ^ j * R ≤ 2 ^ (j + 1) * R := by
      gcongr; norm_num; omega
    linarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using ht
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel hpos] at hmin
    exact lt_of_not_ge hmin

/-- **Dyadic tail bound**: `μ{|x| > 2^jR} ≤ a r^j` and `G ≤ b(j+1)^k` on `2^jR < |x| ≤ 2^{j+1}R` give
`∫_{|x|>R} G dμ ≤ a b Σ_j (j+1)^k r^j` (`0 < r < 1`, the sum is finite). -/
theorem lintegral_tail_dyadic_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E)
    (G : E → ℝ≥0∞) {R a b r : ℝ} (k : ℕ) (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 < r) (hr : r < 1)
    (hmass : ∀ j : ℕ, μ {x | 2 ^ j * R < ‖x‖} ≤ ENNReal.ofReal (a * r ^ j))
    (hG : ∀ j : ℕ, ∀ x : E, 2 ^ j * R < ‖x‖ → ‖x‖ ≤ 2 ^ (j + 1) * R → G x ≤ ENNReal.ofReal (b * ((j : ℝ) + 1) ^ k)) :
    ∫⁻ x in {x | R < ‖x‖}, G x ∂μ ≤ ENNReal.ofReal (a * b * ∑' j : ℕ, ((j : ℝ) + 1) ^ k * r ^ j) := by
  set S : ℕ → Set E := fun j => {x | 2 ^ j * R < ‖x‖ ∧ ‖x‖ ≤ 2 ^ (j + 1) * R}
  have hsub : {x : E | R < ‖x‖} ⊆ ⋃ j, S j := fun x hx => by
    obtain ⟨j, h1, h2⟩ := exists_dyadic_shell hR hx
    exact Set.mem_iUnion.2 ⟨j, h1, h2⟩
  have hsum := summable_succ_pow_mul_geometric k hr0 hr
  calc ∫⁻ x in {x | R < ‖x‖}, G x ∂μ ≤ ∫⁻ x in ⋃ j, S j, G x ∂μ := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ x in S j, G x ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (a * b * (((j : ℝ) + 1) ^ k * r ^ j)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        calc ∫⁻ x in S j, G x ∂μ ≤ ∫⁻ _ in S j, ENNReal.ofReal (b * ((j : ℝ) + 1) ^ k) ∂μ :=
              setLIntegral_mono' ((measurableSet_lt measurable_const measurable_norm).inter
                (measurableSet_le measurable_norm measurable_const)) fun x (hx : x ∈ S j) => hG j x hx.1 hx.2
          _ = ENNReal.ofReal (b * ((j : ℝ) + 1) ^ k) * μ (S j) := setLIntegral_const _ _
          _ ≤ ENNReal.ofReal (b * ((j : ℝ) + 1) ^ k) * ENNReal.ofReal (a * r ^ j) := by
              gcongr
              exact (measure_mono fun x (hx : x ∈ S j) => (hx.1 : x ∈ {x : E | 2 ^ j * R < ‖x‖})).trans (hmass j)
          _ = ENNReal.ofReal (a * b * (((j : ℝ) + 1) ^ k * r ^ j)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal (∑' j : ℕ, a * b * (((j : ℝ) + 1) ^ k * r ^ j)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum.mul_left _)).symm
    _ = ENNReal.ofReal (a * b * ∑' j : ℕ, ((j : ℝ) + 1) ^ k * r ^ j) := by rw [tsum_mul_left]

end GaussianLean
