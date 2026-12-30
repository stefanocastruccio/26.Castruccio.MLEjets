import Mathlib
import GaussianLean.Fourier.RegressorExpansion_52s

/-!
# The decay form of Assumption C from its value form

`ContBasisValue_52s` (the expansion `b_j = ∑_{i ≥ j} T_{ji}e_i(ω̂)|ω|^{-2β-γ_i} + O(|ω|^{-2β-γR})` for `|ω| ≥ 1`,
`b_j` bounded) gives `|b_j(ω)| ≤ C(1+|ω|)^{-2β-γ_j}` for every `ω` (`ContBasisValue_52s.b_decay`), the field
`b_decay` of `ContBasisDecay_52s`. Also the elementary `abs_le_bracket_of_far_52s`: a bounded function with
`|g(ω)| ≤ A|ω|^{-q}` for `|ω| ≥ 1` is `≤ C(1+|ω|)^{-q}` everywhere.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric

namespace GaussianLean.ContPathR52s

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A bounded function with `|g(ω)| ≤ A|ω|^{-q}` for `|ω| ≥ 1` is `≤ max(M, A) 2^q (1+|ω|)^{-q}`. -/
theorem abs_le_bracket_of_far_52s {g : V → ℝ} {M A q : ℝ} (hq : 0 ≤ q) (hM : ∀ ω, |g ω| ≤ M)
    (hA : ∀ ω : V, 1 ≤ ‖ω‖ → |g ω| ≤ A * ‖ω‖ ^ (-q)) (ω : V) :
    |g ω| ≤ max M A * 2 ^ q * (1 + ‖ω‖) ^ (-q) := by
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  have hb0 : 0 ≤ (1 + ‖ω‖) ^ (-q) := rpow_nonneg (by positivity) _
  rcases le_or_gt 1 ‖ω‖ with h | h
  · have hA0 : 0 ≤ A := by
      have := (abs_nonneg _).trans (hA ω h)
      exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos (by linarith) _)
    calc |g ω| ≤ A * ‖ω‖ ^ (-q) := hA ω h
      _ ≤ A * (2 ^ q * (1 + ‖ω‖) ^ (-q)) :=
          mul_le_mul_of_nonneg_left (norm_rpow_neg_le_bracket_52s hq h) hA0
      _ ≤ max M A * (2 ^ q * (1 + ‖ω‖) ^ (-q)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ω)
    have h1 : 1 ≤ 2 ^ q * (1 + ‖ω‖) ^ (-q) := by
      have h3 : (2 : ℝ) ^ (-q) ≤ (1 + ‖ω‖) ^ (-q) :=
        rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      calc (1 : ℝ) = 2 ^ q * 2 ^ (-q) := by rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_cancel₀ h2.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 h2.le
    calc |g ω| ≤ M := hM ω
      _ ≤ max M A := le_max_left _ _
      _ = max M A * 1 := (mul_one _).symm
      _ ≤ max M A * (2 ^ q * (1 + ‖ω‖) ^ (-q)) :=
          mul_le_mul_of_nonneg_left h1 (le_trans hM0 (le_max_left _ _))
      _ = _ := by ring

namespace ContBasisValue_52s

variable {J : ℕ} {b e : Fin (J + 1) → V → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
  (H : ContBasisValue_52s b e β γ γR)
include H

/-- **`|b_j(ω)| ≤ C(1+|ω|)^{-2β-γ_j}`** for every `ω` (the decay form of Assumption C). -/
theorem b_decay : ∃ C : ℝ, ∀ j ω, |b j ω| ≤ C * (1 + ‖ω‖) ^ (-(2 * β + γ j)) := by
  obtain ⟨T, C, hT1, hT0, hexp⟩ := H.expansion
  obtain ⟨Mb, hMb⟩ := H.b_bdd
  have hγ := H.gamma_nonneg
  have hEbd : ∀ i, ∃ M, 0 ≤ M ∧ ∀ y ∈ sphere (0 : V) 1, |e i y| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn (H.e_cont i)
    exact ⟨max M 0, le_max_right _ _, fun y hy => by
      have := hM y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩
  choose ME hME0 hME using hEbd
  have hfar : ∀ j, ∀ ω : V, 1 ≤ ‖ω‖ →
      |b j ω| ≤ (|C| + ∑ i, |T j i| * ME i) * ‖ω‖ ^ (-(2 * β + γ j)) := by
    intro j ω hω
    have hω0 : 0 < ‖ω‖ := by linarith
    have hmono : ∀ q q' : ℝ, q ≤ q' → ‖ω‖ ^ (-q') ≤ ‖ω‖ ^ (-q) := fun q q' h =>
      rpow_le_rpow_of_exponent_le hω (by linarith)
    have hsum : |∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω| ≤
        (∑ i, |T j i| * ME i) * ‖ω‖ ^ (-(2 * β + γ j)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hij : i < j
      · simp [hT0 i j hij]
      · push Not at hij
        have hγij : γ j ≤ γ i := H.gamma_mono.monotone hij
        rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hy : ‖ω‖⁻¹ • ω ∈ sphere (0 : V) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hω0),
            inv_mul_cancel₀ hω0.ne']
        simp only [homogCut_52s, ite_eq_left hω]
        rw [abs_mul, abs_of_nonneg (rpow_nonneg hω0.le _)]
        exact mul_le_mul (hME i _ hy) (hmono _ _ (by linarith)) (rpow_nonneg hω0.le _) (hME0 i)
    have hR := hexp j ω hω
    have hR' : |b j ω - ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω| ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j)) :=
      hR.trans (mul_le_mul (le_abs_self C) (hmono _ _ (by linarith [H.gammaR j])) (rpow_nonneg hω0.le _)
        (abs_nonneg _))
    calc |b j ω| = |(b j ω - ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω) +
          ∑ i, T j i * homogCut_52s (e i) (2 * β + γ i) ω| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j)) + (∑ i, |T j i| * ME i) * ‖ω‖ ^ (-(2 * β + γ j)) := add_le_add hR' hsum
      _ = _ := by ring
  set Cmax : ℝ := ∑ j, max Mb (|C| + ∑ i, |T j i| * ME i) * 2 ^ (2 * β + γ j)
  refine ⟨Cmax, fun j ω => ?_⟩
  have hq : 0 ≤ 2 * β + γ j := by linarith [H.beta_nonneg, hγ j]
  have h := abs_le_bracket_of_far_52s hq (hMb j) (hfar j) ω
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by positivity) _))
  have hnn : ∀ j' : Fin (J + 1), 0 ≤ max Mb (|C| + ∑ i, |T j' i| * ME i) * 2 ^ (2 * β + γ j') := fun j' => by
    have : 0 ≤ |C| + ∑ i, |T j' i| * ME i :=
      add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hME0 i))
    have : 0 ≤ max Mb (|C| + ∑ i, |T j' i| * ME i) := le_trans this (le_max_right _ _)
    positivity
  exact Finset.single_le_sum (f := fun j' => max Mb (|C| + ∑ i, |T j' i| * ME i) * 2 ^ (2 * β + γ j'))
    (fun j' _ => hnn j') (Finset.mem_univ j)

end ContBasisValue_52s

end GaussianLean.ContPathR52s
