import Mathlib

/-!
# Courant–Fischer in counting form

For a symmetric operator `T` on a finite-dimensional real inner product space, with eigenvalues `λᵢ`:
* every subspace on which `⟪T x, x⟫ ≥ t ‖x‖²` has dimension at most `#{i | t ≤ λᵢ}`, and the span of the corresponding
  eigenvectors attains it;
* hence, if `T` and `T'` have the same quadratic form on a subspace of codimension at most `k`, then for every `t`,
  `#{i | t ≤ λᵢ} ≤ #{i | t ≤ λ'ᵢ} + k` (interlacing, in counting form).
-/

namespace GaussianLean

open Module Submodule
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (hn : finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)

/-- Quadratic form and squared norm in the eigenbasis. -/
lemma inner_apply_self_eq_sum (x : E) :
    ⟪T x, x⟫ = ∑ i, hT.eigenvalues hn i * ((hT.eigenvectorBasis hn).repr x i) ^ 2 ∧
    ‖x‖ ^ 2 = ∑ i, ((hT.eigenvectorBasis hn).repr x i) ^ 2 := by
  set b := hT.eigenvectorBasis hn
  set c := fun i => b.repr x i
  have hx : x = ∑ i, c i • b i := (b.sum_repr x).symm
  have hTx : T x = ∑ i, (hT.eigenvalues hn i * c i) • b i := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_smul, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T (b i) = (hT.eigenvalues hn i : ℝ) • b i from hT.apply_eigenvectorBasis hn i, smul_smul, mul_comm]
  constructor
  · rw [hTx]; conv_lhs => rw [hx]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  · rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hx]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring

/-- Coordinates of a vector in the span of some eigenvectors vanish off those eigenvectors. -/
lemma repr_eq_zero_of_mem_span (S : Set (Fin n)) {x : E}
    (hx : x ∈ span ℝ (Set.range fun i : S => (hT.eigenvectorBasis hn) i)) {j : Fin n} (hj : j ∉ S) :
    (hT.eigenvectorBasis hn).repr x j = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hy
    rw [OrthonormalBasis.repr_self]
    have : i ≠ j := fun h => hj (h ▸ hi)
    simp [PiLp.single_apply, this.symm]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]

open Classical in
/-- **Courant–Fischer, counting form (upper bound).** A subspace on which `⟪T x, x⟫ ≥ t ‖x‖²` has dimension at most the
number of eigenvalues `≥ t`. -/
theorem finrank_le_card_eigenvalues_ge (t : ℝ) (W : Submodule ℝ E) (hW : ∀ x ∈ W, t * ‖x‖ ^ 2 ≤ ⟪T x, x⟫) :
    finrank ℝ W ≤ (Finset.univ.filter fun i => t ≤ hT.eigenvalues hn i).card := by
  set b := hT.eigenvectorBasis hn
  set S : Set (Fin n) := {i | hT.eigenvalues hn i < t}
  set U := span ℝ (Set.range fun i : S => b i)
  have hdisj : W ⊓ U = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    rw [mem_bot]
    obtain ⟨hxW, hxU⟩ := mem_inf.mp hx
    obtain ⟨hq, hnorm⟩ := inner_apply_self_eq_sum hn hT x
    have hz : ∀ j, t ≤ hT.eigenvalues hn j → b.repr x j = 0 := fun j hj =>
      repr_eq_zero_of_mem_span hn hT S hxU (by simp [S]; exact hj)
    have key : ∑ i, (hT.eigenvalues hn i - t) * (b.repr x i) ^ 2 ≥ 0 := by
      have := hW x hxW; rw [hq, hnorm, Finset.mul_sum] at this
      rw [← sub_nonneg] at this; simpa [Finset.sum_sub_distrib, sub_mul] using this
    have each : ∀ i, (hT.eigenvalues hn i - t) * (b.repr x i) ^ 2 ≤ 0 := by
      intro i
      by_cases hi : t ≤ hT.eigenvalues hn i
      · simp [hz i hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hi]) (sq_nonneg _)
    have zero : ∀ i, (hT.eigenvalues hn i - t) * (b.repr x i) ^ 2 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => each i)).mp (le_antisymm
        (Finset.sum_nonpos fun i _ => each i) key)
      exact fun i => this i (Finset.mem_univ _)
    have allz : ∀ i, b.repr x i = 0 := by
      intro i
      by_cases hi : t ≤ hT.eigenvalues hn i
      · exact hz i hi
      · have h := zero i
        have hne : hT.eigenvalues hn i - t ≠ 0 := by linarith [not_le.mp hi]
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_left hne)
    have : b.repr x = 0 := by ext i; simp [allz i]
    simpa using congrArg b.repr.symm this
  have hU : finrank ℝ U = (Finset.univ.filter fun i => hT.eigenvalues hn i < t).card := by
    have li : LinearIndependent ℝ (fun i : S => b i) :=
      b.orthonormal.linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card li]
    simp [S, Fintype.card_subtype]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hdisj, finrank_bot] at hsum
  have hle := Submodule.finrank_le (W ⊔ U)
  rw [hn] at hle
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => t ≤ hT.eigenvalues hn i)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  omega


/-- The span of the eigenvectors with eigenvalue `≥ t` has the quadratic form `≥ t ‖x‖²`. -/
lemma inner_ge_of_mem_high (t : ℝ) {x : E}
    (hx : x ∈ span ℝ (Set.range fun i : {i | t ≤ hT.eigenvalues hn i} => (hT.eigenvectorBasis hn) i)) :
    t * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
  obtain ⟨hq, hnorm⟩ := inner_apply_self_eq_sum hn hT x
  rw [hq, hnorm, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : t ≤ hT.eigenvalues hn i
  · nlinarith [sq_nonneg ((hT.eigenvectorBasis hn).repr x i)]
  · have := repr_eq_zero_of_mem_span hn hT {i | t ≤ hT.eigenvalues hn i} hx (j := i) (by simpa using hi)
    simp [this]

open Classical in
lemma finrank_high (t : ℝ) :
    finrank ℝ (span ℝ (Set.range fun i : {i | t ≤ hT.eigenvalues hn i} => (hT.eigenvectorBasis hn) i)) =
      (Finset.univ.filter fun i => t ≤ hT.eigenvalues hn i).card := by
  have li : LinearIndependent ℝ (fun i : {i | t ≤ hT.eigenvalues hn i} => (hT.eigenvectorBasis hn) i) :=
    (hT.eigenvectorBasis hn).orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card li]
  simp [Fintype.card_subtype]

open Classical in
/-- **Interlacing, counting form.** If two symmetric operators have the same quadratic form on a subspace `K` of
codimension at most `k`, then for every level `t`, `#{λᵢ ≥ t} ≤ #{λ'ᵢ ≥ t} + k`. -/
theorem card_eigenvalues_ge_le_add {T' : E →ₗ[ℝ] E} (hT' : T'.IsSymmetric) (K : Submodule ℝ E) (k : ℕ)
    (hK : n ≤ finrank ℝ K + k) (hTT' : ∀ x ∈ K, ⟪T x, x⟫ = ⟪T' x, x⟫) (t : ℝ) :
    (Finset.univ.filter fun i => t ≤ hT.eigenvalues hn i).card ≤
      (Finset.univ.filter fun i => t ≤ hT'.eigenvalues hn i).card + k := by
  set W := span ℝ (Set.range fun i : {i | t ≤ hT.eigenvalues hn i} => (hT.eigenvectorBasis hn) i)
  have hWK : ∀ x ∈ W ⊓ K, t * ‖x‖ ^ 2 ≤ ⟪T' x, x⟫ := by
    intro x hx
    obtain ⟨hxW, hxK⟩ := mem_inf.mp hx
    rw [← hTT' x hxK]; exact inner_ge_of_mem_high hn hT t hxW
  have h1 := finrank_le_card_eigenvalues_ge hn hT' t (W ⊓ K) hWK
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W K
  have h3 := Submodule.finrank_le (W ⊔ K)
  rw [hn] at h3
  have h4 : finrank ℝ W = (Finset.univ.filter fun i => t ≤ hT.eigenvalues hn i).card := finrank_high hn hT t
  omega

end GaussianLean
