import Mathlib

/-!
# Sylvester-type counting for diagonalized quadratic forms

If in some linear coordinates `y = e x` a quadratic form is `q(x) = ∑ dᵢ yᵢ²`, then every subspace on which `q ≥ 0` has dimension
at most `#{dᵢ ≥ 0}`, and one subspace attains it. No inner product is needed.
-/

namespace GaussianLean

open Module Submodule

variable {n : ℕ}

/-- Coordinates of a vector in the span of some standard basis vectors vanish elsewhere. -/
lemma coord_eq_zero_of_mem_span (S : Finset (Fin n)) {y : Fin n → ℝ}
    (hy : y ∈ span ℝ (Set.range fun i : S => (Pi.single (i : Fin n) (1 : ℝ) : Fin n → ℝ))) {j : Fin n} (hj : j ∉ S) :
    y j = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hz
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [Pi.single_apply, this]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

lemma finrank_span_single (S : Finset (Fin n)) :
    finrank ℝ (span ℝ (Set.range fun i : S => (Pi.single (i : Fin n) (1 : ℝ) : Fin n → ℝ))) = S.card := by
  have li0 := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp (fun i : S => (i : Fin n))
    Subtype.val_injective
  have hf : (⇑(Pi.basisFun ℝ (Fin n)) ∘ (fun i : S => (i : Fin n))) =
      fun i : S => (Pi.single (i : Fin n) (1 : ℝ) : Fin n → ℝ) := by
    funext i; simp [Pi.basisFun_apply]
  have li : LinearIndependent ℝ (fun i : S => (Pi.single (i : Fin n) (1 : ℝ) : Fin n → ℝ)) := by
    rw [← hf]; exact li0
  rw [finrank_span_eq_card li]
  simp

open Classical in
/-- **Upper bound.** If `q(x) = ∑ dᵢ (e x)ᵢ²` and `q ≥ 0` on `W`, then `dim W ≤ #{dᵢ ≥ 0}`. -/
theorem finrank_le_card_nonneg (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (d : Fin n → ℝ) (W : Submodule ℝ (Fin n → ℝ))
    (hW : ∀ x ∈ W, 0 ≤ ∑ i, d i * (e x i) ^ 2) :
    finrank ℝ W ≤ (Finset.univ.filter fun i => 0 ≤ d i).card := by
  set S : Finset (Fin n) := Finset.univ.filter fun i => d i < 0
  set U : Submodule ℝ (Fin n → ℝ) := (span ℝ (Set.range fun i : S => (Pi.single (i : Fin n) (1 : ℝ) : Fin n → ℝ))).map
    (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hdisj : W ⊓ U = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    rw [mem_bot]
    obtain ⟨hxW, hxU⟩ := mem_inf.mp hx
    obtain ⟨y, hy, hyx⟩ := mem_map.mp hxU
    have hex : e x = y := by rw [← hyx]; simp
    have hz : ∀ j, 0 ≤ d j → e x j = 0 := fun j hj => by
      rw [hex]; exact coord_eq_zero_of_mem_span S hy (by simp [S]; exact hj)
    have key := hW x hxW
    have each : ∀ i, d i * (e x i) ^ 2 ≤ 0 := by
      intro i
      by_cases hi : 0 ≤ d i
      · simp [hz i hi]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp hi]) (sq_nonneg _)
    have zero := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => each i)).mp
      (le_antisymm (Finset.sum_nonpos fun i _ => each i) key)
    have allz : ∀ i, e x i = 0 := by
      intro i
      by_cases hi : 0 ≤ d i
      · exact hz i hi
      · have h := zero i (Finset.mem_univ _)
        have hne : d i ≠ 0 := by linarith [not_le.mp hi]
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_left hne)
    have : e x = 0 := funext allz
    simpa using congrArg e.symm this
  have hU : finrank ℝ U = (Finset.univ.filter fun i => d i < 0).card := by
    simp only [U]
    rw [LinearEquiv.finrank_map_eq, finrank_span_single]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W U
  rw [hdisj, finrank_bot] at hsum
  have hle := Submodule.finrank_le (W ⊔ U)
  simp only [Module.finrank_fin_fun] at hle
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => 0 ≤ d i)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  omega

open Classical in
/-- **Attained.** The subspace `e⁻¹(span{coordinates with dᵢ ≥ 0})` has dimension `#{dᵢ ≥ 0}` and `q ≥ 0` on it. -/
theorem exists_nonneg_subspace (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (d : Fin n → ℝ) :
    ∃ W : Submodule ℝ (Fin n → ℝ), finrank ℝ W = (Finset.univ.filter fun i => 0 ≤ d i).card ∧
      ∀ x ∈ W, 0 ≤ ∑ i, d i * (e x i) ^ 2 := by
  set S : Finset (Fin n) := Finset.univ.filter fun i => 0 ≤ d i
  refine ⟨(span ℝ (Set.range fun i : S => (Pi.single (i : Fin n) (1 : ℝ) : Fin n → ℝ))).map
    (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)), ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, finrank_span_single]
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_map.mp hx
    have hex : e x = y := by rw [← hyx]; simp
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : 0 ≤ d i
    · exact mul_nonneg hi (sq_nonneg _)
    · rw [hex, coord_eq_zero_of_mem_span S hy (by simpa [S] using hi)]; simp

end GaussianLean
