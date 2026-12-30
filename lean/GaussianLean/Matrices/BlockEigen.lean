import Mathlib
import GaussianLean.PeriodogramRegression.CauchySchwarz
/-!
# Eigenvalue bounds for a matrix with one distinguished coordinate

For a real symmetric matrix `A` on `Fin q` and a coordinate `e`:

* `psd_entry_sq_le`: for `A` positive semidefinite, `A_{ij}² ≤ A_{ii}A_{jj}`;
* `psd_quad_le_of_diag_le`: for `A` positive semidefinite with `A_{ii} ≤ C`, `vᵀAv ≤ qC|v|²`;
* `block_quad_lower`: if `vᵀAv ≥ c|v|²` on `{v_e = 0}`, `A_{ee} ≥ c` and `|A_{ae}| ≤ η` with `4qη² ≤ c²`,
  then `uᵀAu ≥ (c/2)|u|²` for every `u` (the block argument behind "the jet block has eigenvalues at least
  `c` and the cross terms tend to zero, so the smallest eigenvalue is at least `c/2`").
-/

open Matrix Finset

namespace GaussianLean

variable {q : ℕ}

/-- **Entries of a positive semidefinite matrix**: `A_{ij}² ≤ A_{ii}A_{jj}`. -/
theorem psd_entry_sq_le {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosSemidef) (i j : Fin q) :
    A i j ^ 2 ≤ A i i * A j j := by
  have h := bil_sq_le hA (Pi.single i 1) (Pi.single j 1)
  have e : ∀ a b : Fin q, bil A (Pi.single a 1) (Pi.single b 1) = A a b := by
    intro a b
    simp [bil, Pi.single_apply]
  simpa [e] using h

/-- **Upper bound from the diagonal**: for `A ⪰ 0` with `A_{ii} ≤ C`, `vᵀAv ≤ qC∑v_i²`. -/
theorem psd_quad_le_of_diag_le {A : Matrix (Fin q) (Fin q) ℝ} (hA : A.PosSemidef) {C : ℝ}
    (hd : ∀ i, A i i ≤ C) (v : Fin q → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ q * C * ∑ i, v i ^ 2 := by
  have hdiag : ∀ i, 0 ≤ A i i := fun i => hA.diag_nonneg
  have hC : ∀ i, 0 ≤ C := fun i => (hdiag i).trans (hd i)
  have hent : ∀ i j, |A i j| ≤ C := by
    intro i j
    have h1 := psd_entry_sq_le hA i j
    have h2 : A i i * A j j ≤ C * C :=
      mul_le_mul (hd i) (hd j) (hdiag j) (hC i)
    have h3 : |A i j| ^ 2 ≤ C ^ 2 := by rw [sq_abs]; nlinarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (hC i) two_ne_zero).1 h3
  have e : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [e]
  have h1 : ∑ i, ∑ j, v i * A i j * v j ≤ ∑ i, ∑ j, C * (|v i| * |v j|) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc v i * A i j * v j ≤ |v i * A i j * v j| := le_abs_self _
      _ = |A i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ C * (|v i| * |v j|) := by gcongr; exact hent i j
  have h2 : ∑ i, ∑ j, C * (|v i| * |v j|) = C * (∑ i, |v i|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp [Finset.mul_sum]
  have h3 : (∑ i, |v i|) ^ 2 ≤ q * ∑ i, v i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun i => |v i|)
    simpa [sq_abs] using this
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  · have hC0 : 0 ≤ C := hC ⟨0, hq⟩
    nlinarith

/-- **Block lower bound** with one distinguished coordinate `e`: if `A` is symmetric, `vᵀAv ≥ c∑v_i²`
whenever `v_e = 0`, `A_{ee} ≥ c`, and `|A_{ae}| ≤ η` for `a ≠ e` with `4qη² ≤ c²`, then
`uᵀAu ≥ (c/2)∑u_i²` for every `u`. -/
theorem block_quad_lower {A : Matrix (Fin q) (Fin q) ℝ} (hsym : ∀ i j, A i j = A j i) (e : Fin q)
    {c η : ℝ} (hc : 0 < c)
    (hjet : ∀ v : Fin q → ℝ, v e = 0 → c * ∑ i, v i ^ 2 ≤ v ⬝ᵥ (A *ᵥ v))
    (hee : c ≤ A e e) (hcross : ∀ a, a ≠ e → |A a e| ≤ η) (hsmall : 4 * q * η ^ 2 ≤ c ^ 2)
    (u : Fin q → ℝ) : c / 2 * ∑ i, u i ^ 2 ≤ u ⬝ᵥ (A *ᵥ u) := by
  set v : Fin q → ℝ := Function.update u e 0 with hv
  set t := u e
  have hu : u = v + t • Pi.single e 1 := by
    ext i
    by_cases h : i = e
    · subst h; simp [hv, t]
    · simp [hv, h]
  have hve : v e = 0 := by simp [hv]
  -- the cross term
  set X := ∑ i, v i * A i e with hX
  have hexp : u ⬝ᵥ (A *ᵥ u) = v ⬝ᵥ (A *ᵥ v) + 2 * t * X + t ^ 2 * A e e := by
    rw [hu]
    have h1 : v ⬝ᵥ (A *ᵥ Pi.single e 1) = X := by
      simp [hX, dotProduct, mulVec, Pi.single_apply]
    have h2 : (Pi.single e (1 : ℝ)) ⬝ᵥ (A *ᵥ v) = X := by
      simp [hX, dotProduct, mulVec, Pi.single_apply, hsym e, mul_comm]
    have h3 : (Pi.single e (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single e 1) = A e e := by
      simp [dotProduct, mulVec, Pi.single_apply]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h1, h2, h3]
    ring
  have hnorm : ∑ i, u i ^ 2 = ∑ i, v i ^ 2 + t ^ 2 := by
    have : ∀ i, u i ^ 2 = v i ^ 2 + if i = e then t ^ 2 else 0 := by
      intro i
      by_cases h : i = e
      · subst h; simp [hv, t]
      · simp [hv, h]
    simp [this, Finset.sum_add_distrib]
  -- `|X| ≤ η ∑|v_i|`
  have hXle : |X| ≤ η * ∑ i, |v i| := by
    calc |X| ≤ ∑ i, |v i * A i e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, η * |v i| := by
        gcongr with i _
        by_cases h : i = e
        · subst h; simp [hve]
        · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hcross i h) (abs_nonneg _)
      _ = η * ∑ i, |v i| := by rw [Finset.mul_sum]
  set S := ∑ i, |v i|
  set V := ∑ i, v i ^ 2
  have hS : S ^ 2 ≤ q * V := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun i => |v i|)
    simpa [sq_abs, S, V] using this
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hjv := hjet v hve
  -- `2|t|ηS ≤ (c/2)(V + t²)`
  have hkey : 2 * |t| * (η * S) ≤ c / 2 * (V + t ^ 2) := by
    have h1 : 2 * |t| * (η * S) ≤ c / 2 * t ^ 2 + 2 / c * (η * S) ^ 2 := by
      have : 0 ≤ c / 2 * (|t| - 2 / c * (η * S)) ^ 2 := by positivity
      have e : c / 2 * (|t| - 2 / c * (η * S)) ^ 2 =
          c / 2 * t ^ 2 + 2 / c * (η * S) ^ 2 - 2 * |t| * (η * S) := by
        rw [← sq_abs t]; field_simp; ring
      linarith
    have h2 : 2 / c * (η * S) ^ 2 ≤ c / 2 * V := by
      rw [mul_pow, div_mul_eq_mul_div, div_le_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg η)]
    linarith
  have hcr : -(2 * |t| * (η * S)) ≤ 2 * t * X := by
    have : |2 * t * X| ≤ 2 * |t| * (η * S) := by
      rw [abs_mul, abs_mul, abs_two]; gcongr
    linarith [neg_abs_le (2 * t * X)]
  have ht2 : c * t ^ 2 ≤ t ^ 2 * A e e := by nlinarith [sq_nonneg t]
  rw [hexp, hnorm]
  nlinarith

end GaussianLean
