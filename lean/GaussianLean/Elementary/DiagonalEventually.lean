import Mathlib

/-!
# A diagonal sequence for "for every `ε > 0`, eventually"

`exists_seq_tendsto_zero_of_forall_eventually`: if `P ε n` holds eventually in `n` for every fixed `ε > 0`, there is
one sequence `e n > 0`, `e n → 0`, with `P (e n) n` eventually.
-/

namespace GaussianLean

open Filter Topology

/-- **Diagonal choice**: from `∀ ε > 0, ∀ᶠ n, P ε n` to a single `e n → 0`, `e n > 0`, with `∀ᶠ n, P (e n) n`. -/
theorem exists_seq_tendsto_zero_of_forall_eventually (P : ℝ → ℕ → Prop)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, P ε n) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P (e n) n := by
  have hN : ∀ i : ℕ, ∃ N : ℕ, ∀ n ≥ N, P (1 / ((i : ℝ) + 1)) n := fun i =>
    eventually_atTop.1 (h _ (by positivity))
  choose N hN using hN
  -- `M i = i + ∑_{j ≤ i} N j`: monotone, `M i ≥ i`, `M i ≥ N i`
  set M : ℕ → ℕ := fun i => i + ∑ j ∈ Finset.range (i + 1), N j with hM
  have hMi : ∀ i, i ≤ M i := fun i => Nat.le_add_right _ _
  have hMN : ∀ i, N i ≤ M i := fun i =>
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ i)).trans
      (Nat.le_add_left _ _)
  set ι : ℕ → ℕ := fun n => Nat.findGreatest (fun i => M i ≤ n) n
  refine ⟨fun n => 1 / ((ι n : ℝ) + 1), fun n => by positivity, ?_, ?_⟩
  · -- `ι n ≥ i₀` once `n ≥ M i₀`
    have hι : ∀ i₀, ∀ n ≥ M i₀, i₀ ≤ ι n := fun i₀ n hn =>
      Nat.le_findGreatest ((hMi i₀).trans hn) hn
    have hιt : Tendsto (fun n => (ι n : ℝ) + 1) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨i₀, hi₀⟩ := exists_nat_ge b
      filter_upwards [eventually_ge_atTop (M i₀)] with n hn
      have : (i₀ : ℝ) ≤ ι n := by exact_mod_cast hι i₀ n hn
      linarith
    have := hιt.inv_tendsto_atTop
    refine this.congr fun n => ?_
    simp
  · filter_upwards [eventually_ge_atTop (M 0)] with n hn
    have hspec : M (ι n) ≤ n := by
      have := Nat.findGreatest_spec (P := fun i => M i ≤ n) (Nat.zero_le n) hn
      exact this
    exact hN (ι n) n ((hMN _).trans hspec)

end GaussianLean
