import Mathlib
import GaussianLean.Fourier.ContPathComplete_52x
import GaussianLean.Fourier.WindowAutocorrelation
import GaussianLean.Tapers.TaperParseval

/-!
# `κ = κ_χ`: Parseval on the torus

The completion step (`step2_complete_J0_52x`) produces `κ = ∑_{m ∈ ℤ^d} |ρ_χ(2πm/L)|²` (`kappaLat_52x`). When the
support of the taper lies in a cube of side `L` (the paper's `supp χ ⊂ D` with `D` inside a cube of side `L`), Parseval
on the torus `ℝ^d/Lℤ^d` (the library's `hasSum_norm_chat_sq`) identifies it with the paper's constant
`κ_χ = L^d ∫χ⁴/(∫χ²)²`: **`kappaLat_eq_52x`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace GaussianLean.ContPathR52x

open GaussianLean.Taper GaussianLean.TaperGrid

variable {d : ℕ}

/-- **`∑_{m ∈ ℤ^d} |ρ_χ(2πm/L)|² = L^d ∫χ⁴/(∫χ²)²`** for a taper supported in a cube of side `L`. -/
theorem hasSum_rhoSq_lattice_52x {χ : Freq d → ℝ} (hχ : IsTaper χ) {L : ℝ} (hL : 0 < L) {a : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) :
    HasSum (fun m : Fin d → ℤ => rhoSq (paperFT fun t => (χ t : ℂ)) (latticePt d (2 * π / L) m))
      (L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2) := by
  have hc : Continuous χ := hχ.smooth.continuous
  have hi : Integrable χ := hc.integrable_of_hasCompactSupport hχ.compact
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hF : Integrable (paperFT fun t => (χ t : ℂ)) :=
    (paperFT_rapidDecay hχC hsC).integrable (contDiff_paperFT hχC hsC).continuous.aestronglyMeasurable
  have h := (hasSum_norm_chat_sq hχ hL hbox).div_const ((∫ x, χ x ^ 2) ^ 2)
  have hlat : ∀ n : Fin d → ℤ, lat L n = latticePt d (2 * π / L) n := fun n => rfl
  have hfun : (fun m : Fin d → ℤ => rhoSq (paperFT fun t => (χ t : ℂ)) (latticePt d (2 * π / L) m)) =
      fun n => ‖chat χ (lat L n)‖ ^ 2 / (∫ x, χ x ^ 2) ^ 2 := by
    funext m
    have hX : (∫ t, ((χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(↑⟪latticePt d (2 * π / L) m, t⟫ : ℂ) * Complex.I)) =
        chat χ (latticePt d (2 * π / L) m) := by
      unfold chat
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [real_inner_comm t, neg_mul]
    rw [rhoSq_paperFT_ofReal hc hi hF, hX, hlat]
  rw [hfun]
  exact h

/-- **`κ = κ_χ`**: the constant of the completion step is the paper's `κ_χ = L^d∫χ⁴/(∫χ²)²`. -/
theorem kappaLat_eq_52x {χ : Freq d → ℝ} (hχ : IsTaper χ) {L : ℝ} (hL : 0 < L) {a : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) :
    kappaLat_52x (paperFT fun t => (χ t : ℂ)) (2 * π / L) = L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 :=
  (hasSum_rhoSq_lattice_52x hχ hL hbox).tsum_eq

end GaussianLean.ContPathR52x
