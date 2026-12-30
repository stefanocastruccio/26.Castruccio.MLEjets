import GaussianLean.Eigenvalues.SubPencil
import GaussianLean.Eigenvalues.Ostrowski

/-!
# Sum form for principal sub-pencils (`lem:lk-pencil`(iii), second case)

If sorted sequences satisfy `μᵢ ≤ μ'ᵢ ≤ μᵢ₊ₖ` (`k = m - m'`, `i < m'`), then for `φ` with values in `[0,1]`, nonincreasing on
`(0,1]` and nondecreasing on `[1,∞)`, `∑_{i<m'} φ(μ'ᵢ) ≥ ∑_{i<m} φ(μᵢ) - 2k`.
-/

namespace GaussianLean

open Finset

theorem sum_phi_sub (m m' : ℕ) (hm : m' ≤ m) (mu mt : ℕ → ℝ) (phi : ℝ → ℝ)
    (hpos : ∀ i < m', 0 < mt i)
    (h1 : ∀ i < m', mu i ≤ mt i) (h2 : ∀ i < m', mt i ≤ mu (i + (m - m')))
    (h0 : ∀ x, 0 ≤ phi x) (hle : ∀ x, phi x ≤ 1)
    (hdec : AntitoneOn phi (Set.Ioc 0 1)) (hinc : MonotoneOn phi (Set.Ici 1)) :
    ∑ i ∈ range m, phi (mu i) - 2 * (m - m' : ℕ) ≤ ∑ i ∈ range m', phi (mt i) := by
  classical
  set k := m - m'
  set sp := (range m).filter (fun j => 1 ≤ mu j ∧ j < m')
  set sm := (range m).filter (fun j => mu j < 1 ∧ k ≤ j)
  set rest := (range m).filter (fun j => ¬ ((1 ≤ mu j ∧ j < m') ∨ (mu j < 1 ∧ k ≤ j)))
  have injm : Set.InjOn (fun j => j - k) sm := by
    intro a ha b hb h
    simp only [sm, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha hb
    simp only at h; omega
  have hIp : ∀ i ∈ sp, 1 ≤ mt i := by
    intro i hi; simp only [sp, Finset.mem_filter] at hi
    exact le_trans hi.2.1 (h1 i hi.2.2)
  have hIm : ∀ i ∈ sm.image (fun j => j - k), mt i < 1 := by
    intro i hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simp only [sm, Finset.mem_filter, Finset.mem_range] at hj
    have := h2 (j - k) (by omega)
    rw [Nat.sub_add_cancel hj.2.2] at this
    linarith [hj.2.1]
  have hdisj : Disjoint sp (sm.image (fun j => j - k)) := by
    rw [Finset.disjoint_left]; intro i hp hm
    linarith [hIp i hp, hIm i hm]
  have hsub : sp ∪ (sm.image (fun j => j - k)) ⊆ range m' := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · simp only [sp, Finset.mem_filter, Finset.mem_range] at h ⊢; exact h.2.2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      simp only [sm, Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
  have low : ∑ j ∈ sp, phi (mu j) + ∑ j ∈ sm, phi (mu j) ≤ ∑ i ∈ range m', phi (mt i) := by
    calc ∑ j ∈ sp, phi (mu j) + ∑ j ∈ sm, phi (mu j)
        ≤ ∑ j ∈ sp, phi (mt j) + ∑ j ∈ sm, phi (mt (j - k)) := by
          apply add_le_add
          · refine Finset.sum_le_sum fun j hj => ?_
            simp only [sp, Finset.mem_filter] at hj
            exact hinc (Set.mem_Ici.mpr hj.2.1) (Set.mem_Ici.mpr (le_trans hj.2.1 (h1 j hj.2.2))) (h1 j hj.2.2)
          · refine Finset.sum_le_sum fun j hj => ?_
            simp only [sm, Finset.mem_filter, Finset.mem_range] at hj
            have hb := h2 (j - k) (by omega)
            rw [Nat.sub_add_cancel hj.2.2] at hb
            have hp := hpos (j - k) (by omega)
            exact hdec ⟨hp, by linarith [hj.2.1]⟩ ⟨lt_of_lt_of_le hp hb, hj.2.1.le⟩ hb
      _ = ∑ i ∈ sp ∪ (sm.image (fun j => j - k)), phi (mt i) := by
          rw [Finset.sum_union hdisj, Finset.sum_image injm]
      _ ≤ ∑ i ∈ range m', phi (mt i) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => h0 _)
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
  have restcard : (rest.card : ℝ) ≤ 2 * (k : ℕ) := by
    have hsub2 : rest ⊆ Finset.Ico m' m ∪ range k := by
      intro j hj
      simp only [rest, Finset.mem_filter, Finset.mem_range, not_or, not_and_or, not_le, not_lt] at hj
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
      rcases le_or_gt 1 (mu j) with h | h
      · rcases hj.2.1 with h' | h'
        · exact absurd h (not_le.mpr h')
        · left; omega
      · rcases hj.2.2 with h' | h'
        · exact absurd h (not_lt.mpr h')
        · right; omega
    have := Finset.card_le_card hsub2
    have h3 := Finset.card_union_le (Finset.Ico m' m) (range k)
    simp only [Nat.card_Ico, Finset.card_range] at h3
    have : rest.card ≤ 2 * k := by omega
    exact_mod_cast this
  have restsum : ∑ j ∈ rest, phi (mu j) ≤ 2 * (k : ℕ) := by
    calc ∑ j ∈ rest, phi (mu j) ≤ ∑ _j ∈ rest, (1 : ℝ) := Finset.sum_le_sum fun j _ => hle _
      _ = rest.card := by simp
      _ ≤ 2 * (k : ℕ) := restcard
  linarith


open Matrix in
open Classical in
/-- **Pencil lemma (iii), sub-pencil case**: `∑_{i<m'} φ(μ'ᵢ) ≥ ∑_{i<m} φ(μᵢ) - 2(m - m')`. -/
theorem subpencil_sum_phi {m m' : ℕ} (hm : m' ≤ m) (A₀ Ag B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B)
    (mu : Fin m → ℝ) (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu)
    (e : Fin m' → Fin m) (he : Function.Injective e)
    (B' : Matrix (Fin m') (Fin m') ℝ) (hB' : IsUnit B') (mu' : Fin m' → ℝ)
    (h₀' : B' * (selMatrix e * A₀ * (selMatrix e)ᵀ) * B'ᵀ = 1)
    (hg' : B' * (selMatrix e * Ag * (selMatrix e)ᵀ) * B'ᵀ = diagonal mu')
    (hpos : ∀ i, 0 < mu' i) (phi : ℝ → ℝ) (h0 : ∀ x, 0 ≤ phi x) (hle : ∀ x, phi x ≤ 1)
    (hdec : AntitoneOn phi (Set.Ioc 0 1)) (hinc : MonotoneOn phi (Set.Ici 1)) :
    ∑ i, phi (mu i) - 2 * (m - m' : ℕ) ≤ ∑ i, phi (mu' i) := by
  set s := sortedN mu
  set s' := sortedN mu'
  have cnt := fun t => subpencil_counts A₀ Ag B hB mu h₀ hg e he B' hB' mu' h₀' hg' t
  have a1 : ∀ i < m', s i ≤ s' i := by
    intro i hi
    apply le_of_card_ge s' (sortedN_mono mu') hi
    have hge : m - i ≤ ((range m).filter fun j => s i ≤ s j).card := by
      have hsub : Finset.Ico i m ⊆ (range m).filter fun j => s i ≤ s j := by
        intro j hj; simp only [Finset.mem_Ico] at hj
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hj.2, sortedN_mono mu (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hj.2) hj.1⟩
      have := Finset.card_le_card hsub; rwa [Nat.card_Ico] at this
    have := (cnt (s i)).2
    have e1 : (univ.filter fun j => s i ≤ mu j).card = ((range m).filter fun j => s i ≤ s j).card :=
      (card_sortedN mu (s i)).symm
    have e2 : (univ.filter fun j => s i ≤ mu' j).card = ((range m').filter fun j => s i ≤ s' j).card :=
      (card_sortedN mu' (s i)).symm
    rw [e1, e2] at this
    omega
  have a2 : ∀ i < m', s' i ≤ s (i + (m - m')) := by
    intro i hi
    apply le_of_card_ge s (sortedN_mono mu) (by omega)
    have hge : m' - i ≤ ((range m').filter fun j => s' i ≤ s' j).card := by
      have hsub : Finset.Ico i m' ⊆ (range m').filter fun j => s' i ≤ s' j := by
        intro j hj; simp only [Finset.mem_Ico] at hj
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hj.2, sortedN_mono mu' (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hj.2) hj.1⟩
      have := Finset.card_le_card hsub; rwa [Nat.card_Ico] at this
    have := (cnt (s' i)).1
    have e1 : (univ.filter fun j => s' i ≤ mu j).card = ((range m).filter fun j => s' i ≤ s j).card :=
      (card_sortedN mu (s' i)).symm
    have e2 : (univ.filter fun j => s' i ≤ mu' j).card = ((range m').filter fun j => s' i ≤ s' j).card :=
      (card_sortedN mu' (s' i)).symm
    rw [e1, e2] at this
    omega
  have hp : ∀ i < m', 0 < s' i := by
    intro i hi; simp only [s', sortedN, extN, hi, dite_true, Function.comp_apply]; exact hpos _
  have := sum_phi_sub m m' hm s s' phi hp a1 a2 h0 hle hdec hinc
  rwa [sum_sortedN, sum_sortedN] at this

end GaussianLean
