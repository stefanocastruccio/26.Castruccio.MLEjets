import GaussianLean.Eigenvalues.CourantFischer
import GaussianLean.Eigenvalues.InterlacingSums

/-!
# From counting interlacing to sorted interlacing, and the eigenvalue sum bound

If two sequences satisfy `#{s ≥ t} ≤ #{s' ≥ t} + k` for every `t`, their increasing rearrangements satisfy
`sᵢ ≤ s'ᵢ₊ₖ`. Combined with Courant–Fischer this gives: if two symmetric operators agree as quadratic forms on a subspace of
codimension `k`, then `∑ φ(λ'ᵢ) ≥ ∑ φ(λᵢ) - 2k` for every `φ` with values in `[0,1]`, nonincreasing on `(0,1]` and
nondecreasing on `[1,∞)`.
-/

namespace GaussianLean

open Finset

/-- In an increasing sequence, if at least `m - p` terms are `≥ t`, the term of index `p` is `≥ t`. -/
lemma le_of_card_ge {m p : ℕ} (s : ℕ → ℝ) (hs : MonotoneOn s (Set.Iio m)) (hp : p < m) (t : ℝ)
    (hc : m - p ≤ ((range m).filter fun j => t ≤ s j).card) : t ≤ s p := by
  by_contra h
  push Not at h
  have hsub : ((range m).filter fun j => t ≤ s j) ⊆ Finset.Ioo p m := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_Ioo]
    refine ⟨?_, hj.1⟩
    by_contra hjp; push Not at hjp
    have := hs (Set.mem_Iio.mpr (lt_of_le_of_lt hjp hp)) (Set.mem_Iio.mpr hp) hjp
    linarith [hj.2]
  have := Finset.card_le_card hsub
  rw [Nat.card_Ioo] at this
  omega

/-- Counting interlacing gives sorted interlacing. -/
lemma sorted_interlace {m k : ℕ} (s s' : ℕ → ℝ) (hs : MonotoneOn s (Set.Iio m)) (hs' : MonotoneOn s' (Set.Iio m))
    (hc : ∀ t, ((range m).filter fun j => t ≤ s j).card ≤ ((range m).filter fun j => t ≤ s' j).card + k) :
    ∀ i, i + k < m → s i ≤ s' (i + k) := by
  intro i hi
  apply le_of_card_ge s' hs' hi
  have hge : m - i ≤ ((range m).filter fun j => s i ≤ s j).card := by
    have hsub : Finset.Ico i m ⊆ (range m).filter fun j => s i ≤ s j := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hj.2, hs (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hj.2) hj.1⟩
    have := Finset.card_le_card hsub
    rwa [Nat.card_Ico] at this
  have := hc (s i)
  omega

/-- Extend a `Fin m`-indexed tuple to `ℕ` by zero. -/
noncomputable def extN {m : ℕ} (f : Fin m → ℝ) (j : ℕ) : ℝ := if h : j < m then f ⟨j, h⟩ else 0

/-- Sorted version of a tuple, indexed by `ℕ`. -/
noncomputable def sortedN {m : ℕ} (f : Fin m → ℝ) : ℕ → ℝ := extN (f ∘ Tuple.sort f)

lemma sortedN_mono {m : ℕ} (f : Fin m → ℝ) : MonotoneOn (sortedN f) (Set.Iio m) := by
  intro a ha b hb hab
  simp only [Set.mem_Iio] at ha hb
  simp only [sortedN, extN, ha, hb, dite_true]
  exact Tuple.monotone_sort f (show (⟨a, ha⟩ : Fin m) ≤ ⟨b, hb⟩ from hab)

lemma sum_sortedN {m : ℕ} (f : Fin m → ℝ) (g : ℝ → ℝ) :
    ∑ j ∈ range m, g (sortedN f j) = ∑ i, g (f i) := by
  rw [Finset.sum_range (fun j => g (sortedN f j))]
  simp only [sortedN, extN, Fin.is_lt, dite_true, Function.comp_apply]
  exact Equiv.sum_comp (Tuple.sort f) (fun i => g (f i))

lemma card_sortedN {m : ℕ} (f : Fin m → ℝ) (t : ℝ) :
    ((range m).filter fun j => t ≤ sortedN f j).card = (Finset.univ.filter fun i => t ≤ f i).card := by
  have h1 := sum_sortedN f (fun x => if t ≤ x then (1 : ℝ) else 0)
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (hn : Module.finrank ℝ E = n)

open scoped RealInnerProductSpace in
open Classical in
/-- **Eigenvalue sum bound under a change of codimension `k`.** If `T` and `T'` are symmetric, agree as quadratic forms on a
subspace of codimension at most `k`, and the eigenvalues of `T'` are positive, then `∑ φ(λ'ᵢ) ≥ ∑ φ(λᵢ) - 2k` for every `φ`
with values in `[0,1]`, nonincreasing on `(0,1]` and nondecreasing on `[1,∞)`. -/
theorem sum_phi_eigenvalues_change {T T' : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hT' : T'.IsSymmetric)
    (K : Submodule ℝ E) (k : ℕ) (hK : n ≤ Module.finrank ℝ K + k) (hTT' : ∀ x ∈ K, ⟪T x, x⟫ = ⟪T' x, x⟫)
    (hpos : ∀ i, 0 < hT'.eigenvalues hn i) (phi : ℝ → ℝ) (h0 : ∀ x, 0 ≤ phi x) (hle : ∀ x, phi x ≤ 1)
    (hdec : AntitoneOn phi (Set.Ioc 0 1)) (hinc : MonotoneOn phi (Set.Ici 1)) :
    ∑ i, phi (hT.eigenvalues hn i) - 2 * k ≤ ∑ i, phi (hT'.eigenvalues hn i) := by
  set s := sortedN (hT.eigenvalues hn)
  set s' := sortedN (hT'.eigenvalues hn)
  have c1 : ∀ t, ((range n).filter fun j => t ≤ s j).card ≤ ((range n).filter fun j => t ≤ s' j).card + k := by
    intro t; rw [card_sortedN, card_sortedN]
    exact card_eigenvalues_ge_le_add hn hT hT' K k hK hTT' t
  have c2 : ∀ t, ((range n).filter fun j => t ≤ s' j).card ≤ ((range n).filter fun j => t ≤ s j).card + k := by
    intro t; rw [card_sortedN, card_sortedN]
    exact card_eigenvalues_ge_le_add hn hT' hT K k hK (fun x hx => (hTT' x hx).symm) t
  have i1 := sorted_interlace s s' (sortedN_mono _) (sortedN_mono _) c1
  have i2 := sorted_interlace s' s (sortedN_mono _) (sortedN_mono _) c2
  have hp : ∀ i < n, 0 < s' i := by
    intro i hi; simp only [s', sortedN, extN, hi, dite_true, Function.comp_apply]; exact hpos _
  have := sum_phi_interlace n k s s' phi hp i2 i1 h0 hle hdec hinc
  rwa [sum_sortedN, sum_sortedN] at this

end GaussianLean
