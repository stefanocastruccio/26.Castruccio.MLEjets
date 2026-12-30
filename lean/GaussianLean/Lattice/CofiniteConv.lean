import Mathlib
/-!
# Discrete convolution with a summable kernel preserves decay at infinity

For a nonnegative summable kernel `K` on `ℤ^d` and a nonnegative `g` with `g → 0` along the cofinite filter,
`k ↦ ∑_l K(k-l) g(l)` is summable termwise and tends to `0` along the cofinite filter (`tendsto_cofinite_conv`).
This is the step "the weights concentrate on `|ℓ ∓ k| = O(1)`" of the companion paper's Step 2 (`app:grid`).
-/

open Filter Topology

namespace GaussianLean

variable {d : ℕ}

lemma summable_conv {K g : (Fin d → ℤ) → ℝ} (hK0 : ∀ q, 0 ≤ K q) (hK : Summable K) (hg0 : ∀ l, 0 ≤ g l)
    {B : ℝ} (hB : ∀ l, g l ≤ B) (k : Fin d → ℤ) : Summable fun l => K (k - l) * g l := by
  have hs : Summable fun l => K (k - l) * B :=
    (hK.comp_injective (sub_right_injective (b := k))).mul_right B
  exact Summable.of_nonneg_of_le (fun l => mul_nonneg (hK0 _) (hg0 l))
    (fun l => mul_le_mul_of_nonneg_left (hB l) (hK0 _)) hs

/-- **Convolution with a summable kernel maps `c₀(ℤ^d)` to `c₀(ℤ^d)`** (nonnegative case). -/
theorem tendsto_cofinite_conv {K g : (Fin d → ℤ) → ℝ} (hK0 : ∀ q, 0 ≤ K q) (hK : Summable K)
    (hg0 : ∀ l, 0 ≤ g l) (hg : Tendsto g cofinite (𝓝 0)) :
    Tendsto (fun k => ∑' l, K (k - l) * g l) cofinite (𝓝 0) := by
  obtain ⟨B, hB⟩ := hg.bddAbove_range_of_cofinite
  have hB' : ∀ l, g l ≤ B := fun l => hB ⟨l, rfl⟩
  have hB0 : 0 ≤ B := (hg0 0).trans (hB' 0)
  set S := ∑' q, K q
  have hS0 : 0 ≤ S := tsum_nonneg hK0
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / (2 * (S + 1))
  have hε' : 0 < ε' := by positivity
  have hF : {l | ¬ g l < ε'}.Finite := hg.eventually (eventually_lt_nhds hε')
  set F := hF.toFinset
  have hloc : Tendsto (fun k => ∑ l ∈ F, K (k - l)) cofinite (𝓝 0) := by
    have := tendsto_finsetSum F fun l _ =>
      hK.tendsto_cofinite_zero.comp ((sub_left_injective (b := l)).tendsto_cofinite)
    simpa using this
  have hev := hloc.eventually (eventually_lt_nhds (show 0 < ε / (2 * (B + 1)) by positivity))
  filter_upwards [hev] with k hk
  have hsum := summable_conv hK0 hK hg0 hB' k
  have hsK : Summable fun l => K (k - l) := hK.comp_injective (sub_right_injective (b := k))
  have hSk : ∑' l, K (k - l) = S := (Equiv.subLeft k).tsum_eq K
  have hpt : ∀ l, K (k - l) * g l ≤ ε' * K (k - l) + B * (if l ∈ F then K (k - l) else 0) := by
    intro l
    by_cases hl : l ∈ F
    · simp only [hl, ite_true]
      nlinarith [hK0 (k - l), hB' l, hε'.le]
    · simp only [hl, ite_false]
      have : g l < ε' := by
        by_contra h
        exact hl (hF.mem_toFinset.2 h)
      nlinarith [hK0 (k - l)]
  have hind : ∑' l, (if l ∈ F then K (k - l) else 0) = ∑ l ∈ F, K (k - l) := by
    rw [tsum_eq_sum (s := F) fun l hl => ite_eq_right hl]
    exact Finset.sum_congr rfl fun l hl => ite_eq_left hl
  have hsI : Summable fun l => (if l ∈ F then K (k - l) else 0) :=
    summable_of_ne_finset_zero (s := F) fun l hl => ite_eq_right hl
  have hle : ∑' l, K (k - l) * g l ≤ ε' * S + B * ∑ l ∈ F, K (k - l) := by
    calc ∑' l, K (k - l) * g l ≤ ∑' l, (ε' * K (k - l) + B * (if l ∈ F then K (k - l) else 0)) :=
          hsum.tsum_le_tsum hpt ((hsK.mul_left ε').add (hsI.mul_left B))
      _ = ε' * S + B * ∑ l ∈ F, K (k - l) := by
          rw [(hsK.mul_left ε').tsum_add (hsI.mul_left B), tsum_mul_left, tsum_mul_left, hSk, hind]
  have h0 : 0 ≤ ∑' l, K (k - l) * g l := tsum_nonneg fun l => mul_nonneg (hK0 _) (hg0 l)
  have hF0 : 0 ≤ ∑ l ∈ F, K (k - l) := Finset.sum_nonneg fun l _ => hK0 _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have e1 : ε' * S < ε / 2 := by
    simp only [ε']
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hk' : ∑ l ∈ F, K (k - l) < ε / (2 * (B + 1)) := by simpa [Real.dist_eq, abs_of_nonneg hF0] using hk
  have e2 : B * ∑ l ∈ F, K (k - l) ≤ ε / 2 := by
    have : B * ∑ l ∈ F, K (k - l) ≤ (B + 1) * (ε / (2 * (B + 1))) := by
      nlinarith
    calc B * ∑ l ∈ F, K (k - l) ≤ (B + 1) * (ε / (2 * (B + 1))) := this
      _ = ε / 2 := by field_simp
  linarith

end GaussianLean
