import GaussianLean.FeldmanHajek.Dichotomy
/-!
# Feldman–Hájek after a common change of coordinates (bridge toward the operator form)

Let `P, Q` be measures on a measurable space `E` and `e : E ≃ᵐ (ℕ → ℝ)` a measurable bijection such that, in the
new coordinates, `P` and `Q` are the independent-coordinate Gaussian measures `⊗ N(0, σᵢ)` and `⊗ N(0, vᵢ)`
(`P.map e = gaussPi σ`, `Q.map e = gaussPi v`). This is the situation of two centred Gaussian measures after a
simultaneous diagonalisation of their covariances (Karhunen–Loève coordinates of `P`, eigenbasis of the
Hilbert–Schmidt perturbation `T - I`). Then `P` and `Q` are equivalent or mutually singular, and equivalent iff
`∑ (vᵢ/σᵢ - 1)² < ∞` — the Hilbert–Schmidt condition in diagonal form.

What this file does *not* provide (and Mathlib lacks): the existence of such coordinates for a general pair of
Gaussian measures on a Hilbert / function space, i.e. the spectral theorem for the compact self-adjoint operator
`T - I` on `L²(U)` and the Karhunen–Loève expansion turning the field into `ℕ → ℝ` with independent coordinates.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal NNReal

variable {E : Type*} [MeasurableSpace E]

lemma absolutelyContinuous_of_map_equiv (e : E ≃ᵐ (ℕ → ℝ)) {P Q : Measure E}
    (h : P.map e ≪ Q.map e) : P ≪ Q := by
  have := h.map e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self, Measure.map_id, Measure.map_id] at this

lemma mutuallySingular_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    (hf : Measurable f) {P Q : Measure α}
    (h : P.map f ⟂ₘ Q.map f) : P ⟂ₘ Q := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨f ⁻¹' s, hf hs, ?_, ?_⟩
  · rwa [Measure.map_apply hf hs] at h1
  · rwa [Measure.map_apply hf hs.compl] at h2

/-- **Feldman–Hájek in diagonalising coordinates.** -/
theorem dichotomy_of_map_equiv (e : E ≃ᵐ (ℕ → ℝ)) {P Q : Measure E} (σ v : ℕ → ℝ≥0)
    (hσ : ∀ i, σ i ≠ 0) (hv : ∀ i, v i ≠ 0) (B : ℝ) (hB : ∀ i, (v i : ℝ) / σ i ≤ B)
    (hP : P.map e = gaussPi σ) (hQ : Q.map e = gaussPi v) :
    ((Q ≪ P ∧ P ≪ Q) ∨ Q ⟂ₘ P) ∧
    ((Q ≪ P ∧ P ≪ Q) ↔ Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) ∧
    (Q ⟂ₘ P ↔ ¬ Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) := by
  obtain ⟨_, hiff, hsing⟩ := gaussPi_dichotomy σ v hσ hv B hB
  have hP' : P = (gaussPi σ).map e.symm := by
    rw [← hP, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hQ' : Q = (gaussPi v).map e.symm := by
    rw [← hQ, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hequiv : (Q ≪ P ∧ P ≪ Q) ↔ (gaussPi v ≪ gaussPi σ ∧ gaussPi σ ≪ gaussPi v) := by
    constructor
    · rintro ⟨h1, h2⟩
      rw [← hP, ← hQ]
      exact ⟨h1.map e.measurable, h2.map e.measurable⟩
    · rintro ⟨h1, h2⟩
      rw [hP', hQ']
      exact ⟨h1.map e.symm.measurable, h2.map e.symm.measurable⟩
  have hms : Q ⟂ₘ P ↔ gaussPi v ⟂ₘ gaussPi σ := by
    constructor
    · intro h
      rw [hP', hQ'] at h
      exact mutuallySingular_of_map e.symm.measurable h
    · intro h
      rw [← hP, ← hQ] at h
      exact mutuallySingular_of_map e.measurable h
  refine ⟨?_, hequiv.trans hiff, hms.trans hsing⟩
  by_cases hs : Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2
  · exact Or.inl ((hequiv.trans hiff).2 hs)
  · exact Or.inr ((hms.trans hsing).2 hs)

end GaussianLean
