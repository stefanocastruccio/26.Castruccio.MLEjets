import GaussianLean.HilbertSchmidt.Diagonal
import GaussianLean.FeldmanHajek.Bridge
/-!
# Feldman–Hájek, operator form: from `𝒯 - I` to the diagonal dichotomy

Let `E` be a separable real Hilbert space and `𝒯` a bounded symmetric operator with `𝒯 ≥ c I` (`c > 0`) and
`𝒯 - I` compact (this holds when `𝒯 - I` is Hilbert–Schmidt). `feldmanHajek_operator_diagonal` produces the
eigenvalue sequence `λ' : ℕ → ℝ≥0` of `𝒯` (eigenvalues with multiplicity, padded with `1`), with
`λ'_n ∈ [min c 1, max ‖𝒯‖ 1]` and `∑ (λ'_n - 1)² = ‖𝒯 - I‖²_HS`, and feeds it to `gaussPi_dichotomy_one`:
`⊗ N(0, λ'_n)` and `⊗ N(0, 1)` are equivalent iff `𝒯 - I` is Hilbert–Schmidt, and mutually singular otherwise.

`dichotomy_of_map_equiv_isHilbertSchmidt` is the same conclusion for measures `P, Q` that become `⊗ N(0, 1)` and
`⊗ N(0, λ'_n)` in common coordinates (`FHBridge.dichotomy_of_map_equiv`). Constructing those coordinates from
Gaussian measures on `E` (Karhunen–Loève) is not done here.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal NNReal InnerProductSpace

universe v

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Feldman–Hájek, operator form (diagonal measures).** -/
theorem feldmanHajek_operator_diagonal [TopologicalSpace.SeparableSpace E] (𝒯 : E →L[ℝ] E)
    (hs : (𝒯 : E →ₗ[ℝ] E).IsSymmetric) {c : ℝ} (hc0 : 0 < c) (hc : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪𝒯 x, x⟫_ℝ)
    (hK : IsCompactOperator ((𝒯 - 1 : E →L[ℝ] E) : E → E)) :
    ∃ (ι : Type v) (b : HilbertBasis ι ℝ E) (lam : ι → ℝ) (lam' : ℕ → ℝ≥0),
      (∀ i, 𝒯 (b i) = lam i • b i) ∧ (∀ i, c ≤ lam i ∧ lam i ≤ ‖𝒯‖) ∧
      (∀ n, min c 1 ≤ (lam' n : ℝ) ∧ (lam' n : ℝ) ≤ max ‖𝒯‖ 1) ∧
      ∑' n, ENNReal.ofReal (((lam' n : ℝ) - 1) ^ 2) = hsNormSq (𝒯 - 1) ∧
      (Summable (fun n => ((lam' n : ℝ) - 1) ^ 2) ↔ IsHilbertSchmidt (𝒯 - 1)) ∧
      ((gaussPi lam' ≪ gaussPi (fun _ => 1) ∧ gaussPi (fun _ => 1) ≪ gaussPi lam') ∨
        gaussPi lam' ⟂ₘ gaussPi (fun _ => 1)) ∧
      ((gaussPi lam' ≪ gaussPi (fun _ => 1) ∧ gaussPi (fun _ => 1) ≪ gaussPi lam') ↔
        IsHilbertSchmidt (𝒯 - 1)) ∧
      (gaussPi lam' ⟂ₘ gaussPi (fun _ => 1) ↔ ¬ IsHilbertSchmidt (𝒯 - 1)) := by
  obtain ⟨ι, b, lam, hb, -, -⟩ := exists_eigenbasis_of_compact_sub_one 𝒯 hs hK
  have hbd := eigen_bounds 𝒯 hc b lam hb
  have := countable_of_hilbertBasis b
  obtain ⟨lam', hbd', htsum, hsumm⟩ := exists_nat_reindex lam hc0 hbd
  have hiff : Summable (fun n => ((lam' n : ℝ) - 1) ^ 2) ↔ IsHilbertSchmidt (𝒯 - 1) :=
    hsumm.trans (summable_iff_isHilbertSchmidt_of_eigen 𝒯 b lam hb)
  obtain ⟨h1, h2, h3⟩ := gaussPi_dichotomy_one lam' (lt_min hc0 one_pos) hbd'
  refine ⟨ι, b, lam, lam', hb, hbd, hbd', ?_, hiff, h1, h2.trans hiff, h3.trans (not_congr hiff)⟩
  rw [htsum, hsNormSq_sub_one_of_eigen 𝒯 b lam hb]

/-- **Feldman–Hájek in diagonalising coordinates, Hilbert–Schmidt form.** If in common coordinates
`e : X ≃ᵐ (ℕ → ℝ)` the measures are `P ↦ ⊗ N(0, 1)` and `Q ↦ ⊗ N(0, λ'_n)`, where `λ'` is bounded away from
`0` and `∞` and `∑ (λ'_n - 1)² < ∞ ↔ 𝒯 - I` is Hilbert–Schmidt (as produced by `feldmanHajek_operator_diagonal`),
then `P, Q` are equivalent iff `𝒯 - I` is Hilbert–Schmidt and mutually singular otherwise. -/
theorem dichotomy_of_map_equiv_isHilbertSchmidt {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ (ℕ → ℝ))
    {P Q : Measure X} (𝒯 : E →L[ℝ] E) (lam' : ℕ → ℝ≥0) {a B : ℝ} (ha : 0 < a)
    (hab : ∀ n, a ≤ (lam' n : ℝ) ∧ (lam' n : ℝ) ≤ B)
    (hiff : Summable (fun n => ((lam' n : ℝ) - 1) ^ 2) ↔ IsHilbertSchmidt (𝒯 - 1))
    (hP : P.map e = gaussPi (fun _ => 1)) (hQ : Q.map e = gaussPi lam') :
    ((Q ≪ P ∧ P ≪ Q) ∨ Q ⟂ₘ P) ∧ ((Q ≪ P ∧ P ≪ Q) ↔ IsHilbertSchmidt (𝒯 - 1)) ∧
      (Q ⟂ₘ P ↔ ¬ IsHilbertSchmidt (𝒯 - 1)) := by
  have hv : ∀ n, lam' n ≠ 0 := fun n h => by
    have := (hab n).1; rw [h] at this; simp at this; linarith
  obtain ⟨h1, h2, h3⟩ := dichotomy_of_map_equiv e (fun _ => 1) lam' (fun _ => one_ne_zero) hv B
    (by simpa using fun n => (hab n).2) hP hQ
  simp only [NNReal.coe_one, div_one] at h2 h3
  exact ⟨h1, h2.trans hiff, h3.trans (not_congr hiff)⟩

end GaussianLean
