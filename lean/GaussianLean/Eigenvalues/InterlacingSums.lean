import Mathlib

/-!
# From interlacing to sums of a unimodal function

If two sequences of positive numbers interlace with shift `k` (`μ̃ᵢ ≤ μᵢ₊ₖ` and `μᵢ ≤ μ̃ᵢ₊ₖ`) and `φ` takes values in `[0,1]`,
is nonincreasing on `(0,1]` and nondecreasing on `[1,∞)`, then `∑ φ(μ̃ᵢ) ≥ ∑ φ(μᵢ) - 2k`. This is how a finite-rank change of
a pair of covariance matrices (Courant–Fischer interlacing) affects divergence-type sums.
-/

namespace GaussianLean

open Finset

theorem sum_phi_interlace (m k : ℕ) (mu mt : ℕ → ℝ) (phi : ℝ → ℝ)
    (hpos : ∀ i < m, 0 < mt i)
    (h1 : ∀ i, i + k < m → mt i ≤ mu (i + k)) (h2 : ∀ i, i + k < m → mu i ≤ mt (i + k))
    (h0 : ∀ x, 0 ≤ phi x) (hle : ∀ x, phi x ≤ 1)
    (hdec : AntitoneOn phi (Set.Ioc 0 1)) (hinc : MonotoneOn phi (Set.Ici 1)) :
    ∑ i ∈ range m, phi (mu i) - 2 * k ≤ ∑ i ∈ range m, phi (mt i) := by
  classical
  set sp := (range m).filter (fun j => 1 ≤ mu j ∧ j + k < m)
  set sm := (range m).filter (fun j => mu j < 1 ∧ k ≤ j)
  set rest := (range m).filter (fun j => ¬ ((1 ≤ mu j ∧ j + k < m) ∨ (mu j < 1 ∧ k ≤ j)))
  -- images
  have injp : Set.InjOn (fun j => j + k) sp := fun a _ b _ h => by simpa using h
  have injm : Set.InjOn (fun j => j - k) sm := by
    intro a ha b hb h
    simp only [sm, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha hb
    simp only at h; omega
  have hIp : ∀ i ∈ sp.image (fun j => j + k), 1 ≤ mt i := by
    intro i hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simp only [sp, Finset.mem_filter] at hj
    exact le_trans hj.2.1 (h2 j hj.2.2)
  have hIm : ∀ i ∈ sm.image (fun j => j - k), mt i < 1 := by
    intro i hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simp only [sm, Finset.mem_filter, Finset.mem_range] at hj
    have := h1 (j - k) (by omega)
    rw [Nat.sub_add_cancel hj.2.2] at this
    linarith [hj.2.1]
  have hdisj : Disjoint (sp.image (fun j => j + k)) (sm.image (fun j => j - k)) := by
    rw [Finset.disjoint_left]; intro i hp hm
    linarith [hIp i hp, hIm i hm]
  have hsub : (sp.image (fun j => j + k)) ∪ (sm.image (fun j => j - k)) ⊆ range m := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h <;>
      simp only [sp, sm, Finset.mem_filter, Finset.mem_range] at hj ⊢ <;> omega
  -- lower bound for the `μ̃` sum
  have low : ∑ j ∈ sp, phi (mu j) + ∑ j ∈ sm, phi (mu j) ≤ ∑ i ∈ range m, phi (mt i) := by
    calc ∑ j ∈ sp, phi (mu j) + ∑ j ∈ sm, phi (mu j)
        ≤ ∑ j ∈ sp, phi (mt (j + k)) + ∑ j ∈ sm, phi (mt (j - k)) := by
          apply add_le_add
          · refine Finset.sum_le_sum fun j hj => ?_
            simp only [sp, Finset.mem_filter] at hj
            exact hinc (Set.mem_Ici.mpr hj.2.1) (Set.mem_Ici.mpr (le_trans hj.2.1 (h2 j hj.2.2))) (h2 j hj.2.2)
          · refine Finset.sum_le_sum fun j hj => ?_
            simp only [sm, Finset.mem_filter, Finset.mem_range] at hj
            have hb := h1 (j - k) (by omega)
            rw [Nat.sub_add_cancel hj.2.2] at hb
            have hp := hpos (j - k) (by omega)
            exact hdec ⟨hp, by linarith [hj.2.1]⟩ ⟨lt_of_lt_of_le hp hb, hj.2.1.le⟩ hb
      _ = ∑ i ∈ (sp.image (fun j => j + k)) ∪ (sm.image (fun j => j - k)), phi (mt i) := by
          rw [Finset.sum_union hdisj, Finset.sum_image injp, Finset.sum_image injm]
      _ ≤ ∑ i ∈ range m, phi (mt i) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => h0 _)
  -- the `μ` sum splits, and the rest has at most `2k` terms
  have split : ∑ i ∈ range m, phi (mu i) = ∑ j ∈ sp, phi (mu j) + ∑ j ∈ sm, phi (mu j) + ∑ j ∈ rest, phi (mu j) := by
    have hd : Disjoint sp sm := by
      rw [Finset.disjoint_left]; intro j a b
      simp only [sp, sm, Finset.mem_filter] at a b; linarith [a.2.1, b.2.1]
    rw [← Finset.sum_union hd]
    have hu : range m = (sp ∪ sm) ∪ rest := by
      ext j; simp only [sp, sm, rest, Finset.mem_union, Finset.mem_filter]; tauto
    have hd2 : Disjoint (sp ∪ sm) rest := by
      rw [Finset.disjoint_left]; intro j a b
      simp only [sp, sm, rest, Finset.mem_union, Finset.mem_filter] at a b; tauto
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd2]
  have restcard : (rest.card : ℝ) ≤ 2 * k := by
    have hsub2 : rest ⊆ Finset.Ico (m - k) m ∪ range k := by
      intro j hj
      simp only [rest, Finset.mem_filter, Finset.mem_range, not_or, not_and_or, not_le, not_lt] at hj
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
      rcases le_or_gt 1 (mu j) with h | h
      · have := hj.2.1; rcases this with h' | h'
        · exact absurd h (not_le.mpr h')
        · left; omega
      · have := hj.2.2; rcases this with h' | h'
        · exact absurd h (not_lt.mpr h')
        · right; omega
    have := Finset.card_le_card hsub2
    have h3 := Finset.card_union_le (Finset.Ico (m - k) m) (range k)
    simp only [Nat.card_Ico, Finset.card_range] at h3
    have : rest.card ≤ 2 * k := by omega
    exact_mod_cast this
  have restsum : ∑ j ∈ rest, phi (mu j) ≤ 2 * k := by
    calc ∑ j ∈ rest, phi (mu j) ≤ ∑ _j ∈ rest, (1 : ℝ) := Finset.sum_le_sum fun j _ => hle _
      _ = rest.card := by simp
      _ ≤ 2 * k := restcard
  linarith

end GaussianLean
