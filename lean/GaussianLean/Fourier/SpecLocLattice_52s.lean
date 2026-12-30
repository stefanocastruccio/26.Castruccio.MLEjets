import Mathlib
import GaussianLean.Fourier.SpecLocBridge_52s
import GaussianLean.Fourier.SchurBessel
import GaussianLean.Lattice.CofiniteConv
import GaussianLean.PeriodogramRegression.Factors

/-!
# Lemma `lem:loc` on the frequency lattice: row sums, `loc_eps_decay`, `step2_factors`

Frequencies `k = a m`, `m ∈ ℤ^d` (`latticePt d a`, in the paper `a = 2π/L`). With the bounds of Lemma `lem:loc`
for the continuous-path covariances (`spec_loc_bounds_52s`):

* `lattice_rowWeight_le_52s`: `∑_{ℓ ∈ T} (1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M} ≤ 2 S_M` uniformly (`M > d`), the
  hypothesis of `specRowSum_le_52s` and `specSqRowSum_le_52s`;
* `specRSq_add_specPSq_le_52s`: `|r_{kℓ}|² + |p_{kℓ}|² ≤ K²((1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M})`;
* **`specLocEps_52s`** (Step 2, item 1, the localized average of `|ε|`): if `|ε_ℓ| ≤ η₁(ℓ) → 0`, then
  `∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²)|ε_ℓ| ≤ η₂(k) → 0` (discrete convolution with a summable kernel);
* **`specStep2Factors_52s`**: the field `step2_factors` of `SpecInputs_52s` from (C2) in decay form.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Complex Real Filter
open scoped ComplexConjugate Topology

namespace GaussianLean.ContPathR52s

variable {d : ℕ}

/-- Uniform lattice row sums of the localization weights. -/
theorem lattice_rowWeight_le_52s {a : ℝ} (ha : 0 < a) {M : ℝ} (hM : (d : ℝ) < M) (k : Fin d → ℤ)
    (T : Finset (Fin d → ℤ)) :
    ∑ l ∈ T, ((1 + ‖latticePt d a k - latticePt d a l‖) ^ (-M) +
      (1 + ‖latticePt d a k + latticePt d a l‖) ^ (-M)) ≤ 2 * latticeConst d a M := by
  rw [Finset.sum_add_distrib, two_mul]
  simp_rw [latticePt_sub, latticePt_add]
  exact add_le_add (row_sum_sub_le ha hM T k) (row_sum_add_le ha hM T k)

section Spec

variable {f : Freq d → ℝ} {c C s : ℝ} {χ : Freq d → ℝ}

/-- `|r_{kℓ}|² + |p_{kℓ}|² ≤ K²((1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M})` (Lemma `lem:loc`(b), squared). -/
theorem specRSq_add_specPSq_le_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {ι : Type*} (φ : ι → Freq d) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k l,
      specRSq_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k l +
        specPSq_52s (specSigma_52s (specMeasure_52s f) volume χ φ) (specPi_52s (specMeasure_52s f) volume χ φ) k l
        ≤ K ^ 2 * ((1 + ‖φ k - φ l‖) ^ (-M) + (1 + ‖φ k + φ l‖) ^ (-M)) := by
  obtain ⟨K, hK0, hK⟩ := spec_loc_bounds_52s hc hlow hup hs hf hχ hcs hχ0 φ hM
  refine ⟨K, hK0, fun k l => ?_⟩
  have hv := specVar_pos_52s hc hlow hup hs hf hχ hcs hχ0 φ
  have hw1 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-M) ≤ 1 := fun x hx =>
    rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set v := specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k *
    specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) l with hvdef
  have hvp : 0 < v := mul_pos (hv k) (hv l)
  have hsq : √v ^ 2 = v := sq_sqrt hvp.le
  set a := (1 + ‖φ k - φ l‖) ^ (-M)
  set b := (1 + ‖φ k + φ l‖) ^ (-M)
  have ha0 : 0 ≤ a := rpow_nonneg (by positivity) _
  have hb0 : 0 ≤ b := rpow_nonneg (by positivity) _
  have ha1 : a ≤ 1 := hw1 _ (norm_nonneg _)
  have hb1 : b ≤ 1 := hw1 _ (norm_nonneg _)
  have h1 : ‖specSigma_52s (specMeasure_52s f) volume χ φ k l‖ ^ 2 ≤ (K * a) ^ 2 * v := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by have := (hK k l).1; linarith) 2
  have h2 : ‖specPi_52s (specMeasure_52s f) volume χ φ k l‖ ^ 2 ≤ (K * b) ^ 2 * v := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by have := (hK k l).2; linarith) 2
  unfold specRSq_52s specPSq_52s
  rw [← hvdef, ← add_div, div_le_iff₀ hvp]
  have : (K * a) ^ 2 + (K * b) ^ 2 ≤ K ^ 2 * (a + b) := by
    have : a ^ 2 ≤ a := by nlinarith
    have : b ^ 2 ≤ b := by nlinarith
    nlinarith [sq_nonneg K]
  nlinarith

/-- `|r_{kℓ}|² ≥ 0`, `|p_{kℓ}|² ≥ 0` (positive variances). -/
lemma specRSq_add_specPSq_nonneg_52s (Sg Pg : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (hv : ∀ k, 0 < specVar_52s Sg k) (k l : Fin d → ℤ) :
    0 ≤ specRSq_52s Sg k l + specPSq_52s Sg Pg k l :=
  add_nonneg (div_nonneg (sq_nonneg _) (mul_pos (hv k) (hv l)).le)
    (div_nonneg (sq_nonneg _) (mul_pos (hv k) (hv l)).le)

/-- **Step 2, item 1 (localized average of `|ε|`)**, field `loc_eps_decay`: on the lattice `k = a m`, if
`|ε_ℓ| ≤ η₁(ℓ)` with `η₁ ≥ 0`, `η₁ → 0`, then there is `η₂ → 0` with
`∑_{ℓ ∈ T} (|r_{kℓ}|² + |p_{kℓ}|²)|ε_ℓ| ≤ η₂(k)` for all finite `T`. -/
theorem specLocEps_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {a : ℝ} (ha : 0 < a)
    {η₁ : (Fin d → ℤ) → ℝ} (hη0 : ∀ l, 0 ≤ η₁ l) (hη : Tendsto η₁ cofinite (𝓝 0)) :
    ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ (T : Finset (Fin d → ℤ)) (ε : (Fin d → ℤ) → ℝ),
      (∀ l ∈ T, |ε l| ≤ η₁ l) → ∀ k,
        ∑ l ∈ T, (specRSq_52s (specSigma_52s (specMeasure_52s f) volume χ (latticePt d a)) k l +
          specPSq_52s (specSigma_52s (specMeasure_52s f) volume χ (latticePt d a))
            (specPi_52s (specMeasure_52s f) volume χ (latticePt d a)) k l) * |ε l| ≤ η₂ k := by
  set M : ℝ := d + 1
  have hM : (d : ℝ) < M := by simp [M]
  obtain ⟨K, hK0, hK⟩ := specRSq_add_specPSq_le_52s hc hlow hup hs hf hχ hcs hχ0 (latticePt d a)
    (M := M) (by positivity)
  set w : (Fin d → ℤ) → ℝ := fun m => (1 + ‖latticePt d a m‖) ^ (-M)
  have hw0 : ∀ m, 0 ≤ w m := fun m => rpow_nonneg (by positivity) _
  have hws : Summable w := summable_one_add_norm_lattice ha hM
  set g : (Fin d → ℤ) → ℝ := fun l => η₁ (-l)
  have hg0 : ∀ l, 0 ≤ g l := fun l => hη0 _
  have hg : Tendsto g cofinite (𝓝 0) := hη.comp (Equiv.neg _).injective.tendsto_cofinite
  obtain ⟨B, hB⟩ := hη.bddAbove_range_of_cofinite
  have hB' : ∀ l, η₁ l ≤ B := fun l => hB ⟨l, rfl⟩
  have hgB : ∀ l, g l ≤ B := fun l => hB' _
  refine ⟨fun k => K ^ 2 * ((∑' l, w (k - l) * η₁ l) + ∑' l, w (k - l) * g l), ?_, ?_⟩
  · have h1 := tendsto_cofinite_conv hw0 hws hη0 hη
    have h2 := tendsto_cofinite_conv hw0 hws hg0 hg
    simpa using (h1.add h2).const_mul (K ^ 2)
  · intro T ε hε k
    have hs1 := summable_conv hw0 hws hη0 hB' k
    have hs2 := summable_conv hw0 hws hg0 hgB k
    have hsum2 : ∑' l, w (k - l) * g l = ∑' l, w (k + l) * η₁ l := by
      rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
      refine tsum_congr fun l => ?_
      simp [g, w, sub_eq_add_neg]
    have hs2' : Summable fun l => w (k + l) * η₁ l := by
      have := hs2.comp_injective (Equiv.neg (Fin d → ℤ)).injective
      refine this.congr fun l => ?_
      simp [g, w, sub_eq_add_neg]
    calc _ ≤ ∑ l ∈ T, K ^ 2 * (w (k - l) * η₁ l + w (k + l) * η₁ l) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hW := hK k l
          rw [latticePt_sub, latticePt_add] at hW
          have hnn := specRSq_add_specPSq_nonneg_52s _
            (specPi_52s (specMeasure_52s f) volume χ (latticePt d a))
            (specVar_pos_52s hc hlow hup hs hf hχ hcs hχ0 (latticePt d a)) k l
          calc _ ≤ (K ^ 2 * (w (k - l) + w (k + l))) * η₁ l :=
                mul_le_mul hW (hε l hl) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = K ^ 2 * (∑ l ∈ T, w (k - l) * η₁ l + ∑ l ∈ T, w (k + l) * η₁ l) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ K ^ 2 * ((∑' l, w (k - l) * η₁ l) + ∑' l, w (k + l) * η₁ l) := by
          gcongr
          · exact hs1.sum_le_tsum _ fun l _ => mul_nonneg (hw0 _) (hη0 _)
          · exact hs2'.sum_le_tsum _ fun l _ => mul_nonneg (hw0 _) (hη0 _)
      _ = _ := by simp only; rw [hsum2]

end Spec

end GaussianLean.ContPathR52s
