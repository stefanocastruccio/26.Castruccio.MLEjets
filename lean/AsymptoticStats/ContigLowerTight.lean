import Mathlib

/-!
# Lower tightness transfers along contiguity (Le Cam's first lemma, lower-tightness form)

`lowerTight_of_contig`: if `μₙ ◁ νₙ` (every measurable `Aₙ` with `νₙ(Aₙ) → 0` has `μₙ(Aₙ) → 0`) and `Xₙ` is lower
tight under `νₙ` (`∀ ε > 0, ∃ K, νₙ(Xₙ < -K) ≤ ε` eventually), then `Xₙ` is lower tight under `μₙ`.

`lowerTight_logRatio_alt`: under the alternative, the log-likelihood ratio is lower tight: if `ν = μ.withDensity g`
with `μ` a probability measure and `g = e^ℓ` on `{ℓ < -K}`, then `ν(ℓ < -K) ≤ e^{-K}`.

Together (van der Vaart 1998, Lemma 6.4): if `P₀ ◁ P₁` then `log dP₁/dP₀` is lower tight under `P₀`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AsymptoticStats

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Lower tightness transfers along contiguity.** -/
theorem lowerTight_of_contig (μ ν : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (hX : ∀ n, Measurable (X n))
    (hcontig : ∀ A : ∀ n, Set (Ω n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => ν n (A n)) atTop (𝓝 0) → Tendsto (fun n => μ n (A n)) atTop (𝓝 0))
    (hν : ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop, ν n {ω | X n ω < -K} ≤ ENNReal.ofReal ε) :
    ∀ ε > 0, ∃ K : ℝ, ∀ᶠ n in atTop, μ n {ω | X n ω < -K} ≤ ENNReal.ofReal ε := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hK⟩ := hne
  -- a strictly increasing `φ` with `μ_{φ j}(X < -j) > ε`
  obtain ⟨φ, hφm, hφ⟩ := extraction_forall_of_frequently (P := fun (j k : ℕ) =>
    ENNReal.ofReal ε < μ k {ω | X k ω < -(j : ℝ)}) (fun j => hK j)
  set A : ∀ n, Set (Ω n) := fun n => ⋃ j : ℕ, {ω | φ j = n ∧ X n ω < -(j : ℝ)} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n => by
    refine MeasurableSet.iUnion fun j => ?_
    by_cases h : φ j = n
    · simpa [h] using measurableSet_lt (hX n) measurable_const
    · simp [h]
  have hAφ : ∀ j, A (φ j) = {ω | X (φ j) ω < -(j : ℝ)} := fun j => by
    ext ω
    simp only [hA, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hx⟩
      rw [hφm.injective hi] at hx; exact hx
    · intro hx; exact ⟨j, rfl, hx⟩
  have hAsub : ∀ n, ∀ J : ℕ, φ J ≤ n → ∀ ω ∈ A n, ∃ j, J ≤ j ∧ φ j = n ∧ X n ω < -(j : ℝ) := by
    intro n J hJ ω hω
    simp only [hA, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
    obtain ⟨j, hj, hx⟩ := hω
    refine ⟨j, ?_, hj, hx⟩
    by_contra hlt
    push Not at hlt
    have := hφm hlt
    omega
  -- `ν(A) → 0`
  have hνA : Tendsto (fun n => ν n (A n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨δ', hδ'0, hδ'⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' ≤ δ := by
      rcases eq_or_ne δ ⊤ with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
    obtain ⟨K, hKe⟩ := hν δ' hδ'0
    obtain ⟨N, hN⟩ := eventually_atTop.1 hKe
    obtain ⟨J, hJ⟩ := exists_nat_ge (max K N)
    filter_upwards [eventually_ge_atTop (φ J)] with n hn
    by_cases hex : ∃ j, φ j = n
    · obtain ⟨j, rfl⟩ := hex
      have hjJ : J ≤ j := by
        by_contra hlt; push Not at hlt
        have := hφm hlt; omega
      have hNJ : (N : ℝ) ≤ J := (le_max_right K N).trans hJ
      have hjN : N ≤ φ j := le_trans (by exact_mod_cast hNJ) (hjJ.trans (hφm.id_le j))
      refine le_trans (measure_mono ?_) ((hN _ hjN).trans hδ')
      intro ω hω
      rw [hAφ] at hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have : K ≤ (j : ℝ) := (le_max_left K N).trans (hJ.trans (by exact_mod_cast hjJ))
      linarith
    · push Not at hex
      have : A n = ∅ := by
        ext ω; simp only [hA, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, hj, -⟩; exact hex j hj
      simp [this]
  have hμA := hcontig A hAm hνA
  -- but `μ(A_{φ j}) > ε`
  have hsub : Tendsto (fun j => μ (φ j) (A (φ j))) atTop (𝓝 0) := hμA.comp hφm.tendsto_atTop
  have hev := (ENNReal.tendsto_nhds_zero.1 hsub) (ENNReal.ofReal ε) (by simpa using hε)
  obtain ⟨j, hj⟩ := hev.exists
  rw [hAφ] at hj
  exact absurd (hφ j) (not_lt.2 hj)

/-- **Lower tail of the log-likelihood ratio under the alternative**: if `ν = μ.withDensity g`, `μ` a probability
measure, `ℓ` measurable and `g ω ≤ e^{ℓ ω}` wherever `ℓ ω < -K`, then `ν(ℓ < -K) ≤ e^{-K}`. -/
theorem withDensity_lt_neg_le_exp {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ≥0∞} {ℓ : α → ℝ} (hℓ : Measurable ℓ) (K : ℝ)
    (hg : ∀ x, ℓ x < -K → g x ≤ ENNReal.ofReal (Real.exp (ℓ x))) :
    (μ.withDensity g) {x | ℓ x < -K} ≤ ENNReal.ofReal (Real.exp (-K)) := by
  have hs : MeasurableSet {x | ℓ x < -K} := measurableSet_lt hℓ measurable_const
  rw [withDensity_apply _ hs]
  calc ∫⁻ x in {x | ℓ x < -K}, g x ∂μ ≤ ∫⁻ _ in {x | ℓ x < -K}, ENNReal.ofReal (Real.exp (-K)) ∂μ := by
        refine setLIntegral_mono measurable_const fun x hx => (hg x hx).trans ?_
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_lt hx))
    _ = ENNReal.ofReal (Real.exp (-K)) * μ {x | ℓ x < -K} := by rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (Real.exp (-K)) * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

end AsymptoticStats
