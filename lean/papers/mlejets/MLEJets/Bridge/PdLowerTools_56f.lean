import MLEJets.Bridge.PdTrace_56f

/-!
# the noise parts and the ratios `r_{ik}` of `prop:density`(b), `eq:pd-r`

* `rho_int_56f`: `∫|H|²/ρ` against `∫|H|²` on a cube where `ρ₋ ≤ ρ ≤ (1+η)ρ₋`.
* **`noise_cube_56f`**: the noise parts in one cube from `eq:pd-AA`.
* `gram_num_56f`, `ratio_num_56f`: the two elementary comparisons (`Γ' = (1+η)³/(1-η)`; `r ≥ (1-η)(1+η)⁻²φ`).

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Matrix GaussianLean GaussianLean.Taper GaussianLean.WeightedL2 Set
open scoped ComplexConjugate InnerProductSpace

namespace MLEJets.DensityR56f

variable {d N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma rho_int_56f {χ : E → ℝ} (hχ : IsTaper χ) {a0 : Fin d → ℝ} {L : ℝ} (hsupp : tsupport χ ⊆ interior (Taper.cube a0 L)) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) {ρ : E → ℝ} (hρc : ContinuousOn ρ (Taper.cube a0 L)) {ρm η : ℝ} (hη : 0 < η) (hρm : 0 < ρm)
    (hm : ∀ y ∈ Taper.cube a0 L, ρm ≤ ρ y ∧ ρ y ≤ (1 + η) * ρm) :
    ∫ y, ‖tvComb χ L S c y‖ ^ 2 / ρ y ≤ 1 / ρm * ∫ y, ‖tvComb χ L S c y‖ ^ 2 ∧
    1 / ((1 + η) * ρm) * ∫ y, ‖tvComb χ L S c y‖ ^ 2 ≤ ∫ y, ‖tvComb χ L S c y‖ ^ 2 / ρ y := by
  have hHc := continuous_tvComb_56f hχ.smooth.continuous L S c
  have hHi := integrable_norm_sq_56f hHc (tvComb_cs_56f hχ.compact L S c)
  have hH0 : ∀ y, y ∉ Taper.cube a0 L → tvComb χ L S c y = 0 := fun y hy => by
    have : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (interior_subset (hsupp h))
    simp [tvComb, this]
  have hi : Integrable fun y => ‖tvComb χ L S c y‖ ^ 2 / ρ y := by
    have h1 : IntegrableOn (fun y => ‖tvComb χ L S c y‖ ^ 2 / ρ y) (Taper.cube a0 L) :=
      (((hHc.norm.pow 2).continuousOn).div hρc fun y hy => (hρm.trans_le (hm y hy).1).ne').integrableOn_compact (isCompact_cube a0 L)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy => ?_).1 h1
    by_contra hc'
    exact hy (by simp [hH0 y hc'])
  constructor
  · rw [← integral_const_mul]
    refine integral_mono hi (hHi.const_mul _) fun y => ?_
    show ‖tvComb χ L S c y‖ ^ 2 / ρ y ≤ 1 / ρm * ‖tvComb χ L S c y‖ ^ 2
    by_cases hy : y ∈ Taper.cube a0 L
    · rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_left (sq_nonneg _) hρm (hm y hy).1
    · simp [hH0 y hy]
  · rw [← integral_const_mul]
    refine integral_mono (hHi.const_mul _) hi fun y => ?_
    show 1 / ((1 + η) * ρm) * ‖tvComb χ L S c y‖ ^ 2 ≤ ‖tvComb χ L S c y‖ ^ 2 / ρ y
    by_cases hy : y ∈ Taper.cube a0 L
    · rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_left (sq_nonneg _) (hρm.trans_le (hm y hy).1) (hm y hy).2
    · simp [hH0 y hy]

/-- **The noise parts in one cube.** -/
theorem noise_cube_56f {χ : E → ℝ} (hχ : IsTaper χ) (h1 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {a0 : Fin d → ℝ} {L : ℝ} (hL : 0 < L)
    (hsupp : tsupport χ ⊆ interior (Taper.cube a0 L)) (S : Finset (Fin d → ℤ))
    {ρ : E → ℝ} (hρc : ContinuousOn ρ (Taper.cube a0 L)) {ρm η : ℝ} (hη : 0 < η) (hρm : 0 < ρm)
    (hm : ∀ y ∈ Taper.cube a0 L, ρm ≤ ρ y ∧ ρ y ≤ (1 + η) * ρm) (hN : 1 ≤ N) {s2 ζ : ℝ} (hs2 : 0 < s2) {u : Fin N → E → ℝ}
    (hu : ∀ j, Measurable (u j)) {b : ℝ} (hub : ∀ j x, |u j x| ≤ b)
    (hnoise : ∀ c : (Fin d → ℤ) → ℂ, |N * ∑ j, ‖lprCoef u (tvComb χ L S c) j‖ ^ 2 - ∫ y, ‖tvComb χ L S c y‖ ^ 2 / ρ y| ≤ ζ * ∑ k ∈ S, ‖c k‖ ^ 2) :
    (∀ c : (Fin d → ℤ) → ℂ, s2 * ∑ j, ‖∑ k ∈ S, c k * lprCoef u (modul (lat L k) (cplx χ)) j‖ ^ 2 ≤
      s2 / N * (L ^ d / ρm + ζ) * ∑ k ∈ S, ‖c k‖ ^ 2) ∧
    ∀ k ∈ S, s2 / N * ((∫ x, χ x ^ 2) / ((1 + η) * ρm) - ζ) ≤ s2 * ∑ j, ‖lprCoef u (modul (lat L k) (cplx χ)) j‖ ^ 2 ∧
      s2 * ∑ j, ‖lprCoef u (modul (lat L k) (cplx χ)) j‖ ^ 2 ≤ s2 / N * ((∫ x, χ x ^ 2) / ρm + ζ) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsupp0 : Function.support χ ⊆ Taper.cube a0 L := (subset_tsupport χ).trans (hsupp.trans interior_subset)
  have e0 : ∀ X : ℝ, s2 * X = s2 / N * (N * X) := fun X => by field_simp
  constructor
  · intro c
    simp_rw [← lprCoef_tvComb_56f hχ hu hub L S c]
    have h2 := (abs_le.1 (hnoise c)).2
    have h3 := (rho_int_56f hχ hsupp S c hρc hη hρm hm).1
    have h4 := tvComb_L2_56f a0 hL hχ.smooth.continuous (B := 1) (fun x => abs_le.2 ⟨by linarith [(h1 x).1], (h1 x).2⟩) hsupp0 S c
    have h5 : 1 / ρm * ∫ y, ‖tvComb χ L S c y‖ ^ 2 ≤ L ^ d / ρm * ∑ k ∈ S, ‖c k‖ ^ 2 := by
      calc _ ≤ 1 / ρm * (1 ^ 2 * (L ^ d * ∑ n ∈ S, ‖c n‖ ^ 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    rw [e0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_mul]; linarith
  · intro k hk
    set c : (Fin d → ℤ) → ℂ := Pi.single k 1 with hc
    have e1 : ∀ j, lprCoef u (tvComb χ L S c) j = lprCoef u (modul (lat L k) (cplx χ)) j := fun j => by
      rw [lprCoef_tvComb_56f hχ hu hub, Finset.sum_eq_single k (fun j _ hj => by simp [c, Pi.single_apply, hj]) (fun h' => absurd hk h')]
      simp [c]
    have e2 : ∑ k ∈ S, ‖c k‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [c, Pi.single_apply, hj]) (fun h' => absurd hk h')]; simp [c]
    have e3 : ∫ y, ‖tvComb χ L S c y‖ ^ 2 = ∫ x, χ x ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show ‖tvComb χ L S c y‖ ^ 2 = _
      rw [norm_tvComb_sq_56f, Finset.sum_eq_single k (fun j _ hj => by simp [c, Pi.single_apply, hj]) (fun h' => absurd hk h')]
      simp [c, norm_emi]
    have h2 := abs_le.1 (hnoise c)
    obtain ⟨h3, h4⟩ := rho_int_56f hχ hsupp S c hρc hη hρm hm
    simp only [e1, e2, mul_one] at h2
    rw [e3] at h3 h4
    rw [one_div, inv_mul_eq_div] at h3 h4
    rw [e0]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [h2.1]) (by positivity), mul_le_mul_of_nonneg_left (by linarith [h2.2]) (by positivity)⟩

/-- The comparison in the Gram bound. -/
lemma gram_num_56f {η ε Q p ν y X s ζ Γ2 : ℝ} (hη : 0 < η) (hη1 : η < 1) (hε : 1 ≤ (1 - ε) ^ 2 * (1 + η)) (hε1 : ε < 1) (hQ : 0 ≤ Q)
    (hpQ : (1 - ε) * Q ≤ p) (hΓ2 : Γ2 = 1 / (1 - η) + 2 * η) (hs : 0 < s) (hy : 0 < y) (hX : (1 - η) * y ≤ X)
    (hζ : ζ ≤ η * (1 - η) * y / (1 + η) ^ 2) (hν : s * (X / (1 + η) - ζ) ≤ ν) :
    Γ2 * Q ^ 2 + s * (y + ζ) ≤ (1 + η) ^ 3 / (1 - η) * (p ^ 2 + ν) := by
  have h1 : 0 < 1 - η := by linarith
  have hQp : Q ^ 2 ≤ (1 + η) * p ^ 2 := by
    have h2 : ((1 - ε) * Q) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) hQ) hpQ 2
    have h3 : 0 ≤ Q ^ 2 := sq_nonneg Q
    calc Q ^ 2 ≤ (1 - ε) ^ 2 * (1 + η) * Q ^ 2 := le_mul_of_one_le_left h3 hε
      _ = (1 + η) * ((1 - ε) * Q) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hΓ : Γ2 ≤ (1 + η) ^ 2 / (1 - η) := by
    rw [hΓ2, div_add' _ _ _ h1.ne']
    exact div_le_div_of_nonneg_right (by nlinarith) h1.le
  have h4 : Γ2 * Q ^ 2 ≤ (1 + η) ^ 3 / (1 - η) * p ^ 2 := by
    calc Γ2 * Q ^ 2 ≤ (1 + η) ^ 2 / (1 - η) * ((1 + η) * p ^ 2) := mul_le_mul hΓ hQp (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have h5 : s * (y + ζ) ≤ (1 + η) ^ 3 / (1 - η) * ν := by
    have h6 : (1 - η) * y / (1 + η) ^ 2 ≤ X / (1 + η) - ζ := by
      have h7 : (1 - η) * y / (1 + η) ≤ X / (1 + η) := div_le_div_of_nonneg_right hX (by linarith)
      have h8 : (1 - η) * y / (1 + η) - η * (1 - η) * y / (1 + η) ^ 2 = (1 - η) * y / (1 + η) ^ 2 := by field_simp; ring
      linarith
    have h9 : y + ζ ≤ (1 + η) * y := by
      have : η * (1 - η) * y / (1 + η) ^ 2 ≤ η * y := by
        rw [div_le_iff₀ (by positivity)]
        have h10 : 0 ≤ η * y := by positivity
        nlinarith [mul_nonneg h10 hη.le, mul_nonneg h10 (sq_nonneg η)]
      linarith
    calc s * (y + ζ) ≤ s * ((1 + η) * y) := mul_le_mul_of_nonneg_left h9 hs.le
      _ = (1 + η) ^ 3 / (1 - η) * (s * ((1 - η) * y / (1 + η) ^ 2)) := by field_simp
      _ ≤ (1 + η) ^ 3 / (1 - η) * ν := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h6 hs.le).trans hν) (by positivity)
  have h11 := add_le_add h4 h5
  rwa [← mul_add] at h11

/-- The comparison in `eq:pd-r`. -/
lemma ratio_num_56f {η ε Q p ν A B : ℝ} (hη : 0 < η) (hη1 : η < 1) (hε : 1 ≤ (1 - ε) ^ 2 * (1 + η)) (hε1 : ε < 1) (hQ : 0 ≤ Q)
    (hpQ : (1 - ε) * Q ≤ p) (hA : 0 < A) (hB : 0 < B) (hQA : (1 - η) * A ≤ Q ^ 2) (hν0 : 0 ≤ ν) (hν : ν ≤ (1 + η) * B) :
    (1 - η) / (1 + η) ^ 2 * (A / (A + B)) ≤ p ^ 2 / (p ^ 2 + ν) := by
  have h1 : 0 < 1 - η := by linarith
  have hQp : Q ^ 2 ≤ (1 + η) * p ^ 2 := by
    have h2 : ((1 - ε) * Q) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) hQ) hpQ 2
    calc Q ^ 2 ≤ (1 - ε) ^ 2 * (1 + η) * Q ^ 2 := le_mul_of_one_le_left (sq_nonneg Q) hε
      _ = (1 + η) * ((1 - ε) * Q) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  set π := p ^ 2 with hπ
  have h3 : (1 - η) * A ≤ (1 + η) * π := hQA.trans hQp
  have hπ0 : 0 < π := by nlinarith [mul_pos h1 hA]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (1 - η) * A * ν ≤ (1 + η) * π * ((1 + η) * B) := mul_le_mul h3 hν hν0 (by positivity)
  have h5 : (1 - η) * A * π ≤ (1 + η) ^ 2 * A * π := by
    have h6 : 1 - η ≤ (1 + η) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ A * π)
    linarith
  calc (1 - η) * A * (π + ν) = (1 - η) * A * π + (1 - η) * A * ν := by ring
    _ ≤ (1 + η) ^ 2 * A * π + (1 + η) * π * ((1 + η) * B) := add_le_add h5 h4
    _ = _ := by ring

end MLEJets.DensityR56f
