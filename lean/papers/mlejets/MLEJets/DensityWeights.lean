import Mathlib

/-!
# `lem:pd-weights`: the step `ε_n → 0` (`supp/part2.tex`, proof of `lem:pd-weights`)

With local-polynomial weights `u_t(x)` (`∑_t u_t(x) = 1`, `∑_t |u_t(x)| ≤ C`), `w_t = ∫u_t`, and
`|nρ(t)w_t - 1| ≤ a`, `|ρ(x)/ρ(t) - 1| ≤ b` for the `t` with `u_t(x) ≠ 0`:
`|nρ(x)∑_t u_t(x)w_t - 1| ≤ C(a + b + ab)` (`P2_pd_weights_eps`). The paper writes
`nρ(x)∑u_tw_t = ∑u_t(ρ(x)/ρ(t))nρ(t)w_t = 1 + o(1)`; this is that identity with explicit constants.
The analytic inputs (`nρ(t)w_t → 1` uniformly, from (E1) and `G_y → G_o`) stay in the paper.
-/

namespace MLEJets

/-- **`ε_n` of `lem:pd-weights`.** -/
theorem P2_pd_weights_eps {ι : Type*} (s : Finset ι) (u w ρt : ι → ℝ) {ρx n C a b : ℝ}
    (hsum : ∑ t ∈ s, u t = 1) (habs : ∑ t ∈ s, |u t| ≤ C) (hρt : ∀ t ∈ s, ρt t ≠ 0)
    (ha : ∀ t ∈ s, |n * ρt t * w t - 1| ≤ a) (hb : ∀ t ∈ s, |ρx / ρt t - 1| ≤ b)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    |n * ρx * ∑ t ∈ s, u t * w t - 1| ≤ C * (a + b + a * b) := by
  have e : n * ρx * ∑ t ∈ s, u t * w t - 1 =
      ∑ t ∈ s, u t * ((ρx / ρt t) * (n * ρt t * w t) - 1) := by
    have h1 : ∑ t ∈ s, u t * ((ρx / ρt t) * (n * ρt t * w t) - 1) =
        n * ρx * ∑ t ∈ s, u t * w t - ∑ t ∈ s, u t := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have h2 : ρx / ρt t * (n * ρt t * w t) = n * ρx * w t := by
        rw [div_mul_eq_mul_div, div_eq_iff (hρt t ht)]; ring
      rw [h2]; ring
    rw [h1, hsum]
  rw [e]
  have hterm : ∀ t ∈ s, |u t * ((ρx / ρt t) * (n * ρt t * w t) - 1)| ≤ |u t| * (a + b + a * b) := by
    intro t ht
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set α := n * ρt t * w t - 1
    set β := ρx / ρt t - 1
    have h : (ρx / ρt t) * (n * ρt t * w t) - 1 = α + β + β * α := by
      simp only [α, β]; ring
    rw [h]
    have hα := ha t ht
    have hβ := hb t ht
    calc |α + β + β * α| ≤ |α| + |β| + |β| * |α| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          linarith [abs_add_le α β]
      _ ≤ a + b + a * b := by
          have := mul_le_mul hβ hα (abs_nonneg _) hb0
          nlinarith
  calc |∑ t ∈ s, u t * ((ρx / ρt t) * (n * ρt t * w t) - 1)|
      ≤ ∑ t ∈ s, |u t * ((ρx / ρt t) * (n * ρt t * w t) - 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ s, |u t| * (a + b + a * b) := Finset.sum_le_sum hterm
    _ = (∑ t ∈ s, |u t|) * (a + b + a * b) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * (a + b + a * b) := mul_le_mul_of_nonneg_right habs (by positivity)

end MLEJets
