import GaussianLean.Fourier.Christoffel
import GaussianLean.Traces.DesignMeasureBounds

/-!
# `lem:gdhs`(b)–(c) with the density bounds of `gd-lem:christ` discharged

The spectral-measure density of the design is `D = k_T F` (`F = f₀`), `k_T(ω) = sup{|p(ω)|² : ‖p‖²_F ≤ 1}` over
trigonometric polynomials with frequencies in `T` (`christDens`, measurable as `F` times a lower semicontinuous
function). `GaussianLean.Christoffel.christoffel_bound` and `christoffel_sharp_far` give `D ≤ C₀` and
`D ≤ 2|D̄|(2π)^{-d}` on `{|ω| ≥ ρ}` (`christDens_le`, `christDens_le_far`), which were hypotheses of `gdhs_b`, `gdhs_c`:

* `gdhs_b_christ`: `lem:gdhs`(b) for `μ_T = k_T f₀ λ`, `C₀` depending only on `D`, `C_f`, `M`;
* `gdhs_c_christ`: `lem:gdhs`(c) with `c₀ = 2|D̄|(2π)^{-d}`, under `ass:f`(i)–(ii); the mass bound `μ_T(ℝ^d) ≤ n`
  (`gd-lem:bessel`(a)) stays a hypothesis.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Set Module
open scoped ENNReal Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The density `k_T F` of the spectral measure: `F(ω) sup{|p(ω)|² : ∫|p|²F ≤ 1}`. -/
def christDens (F : V → ℝ) (T : Finset V) (ω : V) : ℝ≥0∞ :=
  ENNReal.ofReal (F ω) * ⨆ (a : V → ℂ) (_ : wnorm F (trigPoly T a) ≤ 1), ‖trigPoly T a ω‖ₑ ^ 2

lemma measurable_christDens {F : V → ℝ} (hFm : Measurable F) (T : Finset V) : Measurable (christDens F T) := by
  refine (ENNReal.measurable_ofReal.comp hFm).mul ?_
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun a => lowerSemicontinuous_iSup fun _ => ?_
  exact ((ENNReal.continuous_pow 2).comp (continuous_trigPoly T a).eNorm).lowerSemicontinuous

/-- A pointwise bound `F(ω)|p(ω)|² ≤ c‖p‖²_F` for all `p` bounds the density. -/
lemma christDens_le_of {F : V → ℝ} {T : Finset V} {ω : V} {c : ℝ}
    (h : ∀ a : V → ℂ, wnorm F (trigPoly T a) ≤ ENNReal.ofReal 1 → F ω * ‖trigPoly T a ω‖ ^ 2 ≤ c * 1) :
    christDens F T ω ≤ ENNReal.ofReal c := by
  unfold christDens
  rw [ENNReal.mul_iSup]
  refine iSup_le fun a => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ha => ?_
  have hF : 0 ≤ F ω ∨ F ω < 0 := le_or_gt 0 (F ω)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul' (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := h a (by simpa using ha)
  linarith

/-- **`gd-lem:christ`(1) for the density**: `k_T F ≤ C₀` everywhere, `C₀` depending only on `D`, `C_F`, `M`. -/
theorem christDens_le {D : Set V} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ ω, christDens F T ω ≤ ENNReal.ofReal C₀ := by
  obtain ⟨C₀, hC₀, h⟩ := christoffel_bound hD CF M hCF
  exact ⟨C₀, hC₀, fun F hF hFm hr T hT ω =>
    christDens_le_of fun a ha => h F hF hFm hr T hT a 1 zero_le_one ha ω⟩

/-- **`gd-lem:christ`(2) for the density**, under `ass:f`(ii): `k_T F ≤ (1+ε)|D̄|(2π)^{-d}` for `|ω| ≥ ρ`. -/
theorem christDens_le_far {D : Set V} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x) (hFm : Measurable F)
    (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ)) :
    ∀ ε > 0, ∃ ρ : ℝ, ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ ω, ρ ≤ ‖ω‖ →
      christDens F T ω ≤ ENNReal.ofReal ((1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V)) := by
  intro ε hε
  obtain ⟨ρ, hρ⟩ := christoffel_sharp_far hD hD0 CF M hCF F hF hFm hratio hslow ε hε
  exact ⟨ρ, fun T hT ω hω => christDens_le_of fun a ha => hρ ω hω T hT a 1 zero_le_one ha⟩

/-- **`lem:gdhs`(b)** for `μ_T = k_T f₀ λ`, with `k_T f₀ ≤ C₀` from `gd-lem:christ`(1). -/
theorem gdhs_b_christ {D : Set V} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → (hFm : Measurable F) →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ (G : V → ℝ≥0∞), Measurable G → ∀ (Mg : ℝ≥0∞) {A : ℝ}, 0 ≤ A →
      (∀ x ∈ Metric.closedBall (0 : V) A, G x ≤ Mg) →
      ∫⁻ x in Metric.closedBall (0 : V) A, G x ∂(volume.withDensity (christDens F T)) ≤
          ENNReal.ofReal C₀ * (ENNReal.ofReal (A ^ finrank ℝ V) * volume (Metric.closedBall (0 : V) 1)) * Mg ∧
        ∫⁻ x in {x : V | A < ‖x‖}, G x ∂(volume.withDensity (christDens F T)) ≤
          ENNReal.ofReal C₀ * ∫⁻ x in {x : V | A < ‖x‖}, G x := by
  obtain ⟨C₀, hC₀, h⟩ := christDens_le hD CF M hCF
  exact ⟨C₀, hC₀, fun F hF hFm hr T hT G hG Mg A hA hGM =>
    GaussianLean.gdhs_b volume _ G (measurable_christDens hFm T) hG _ Mg (h F hF hFm hr T hT) hA hGM⟩

/-- **`lem:gdhs`(c)** for `μ_T = k_T f₀ λ` under `ass:f`(i)–(ii), with `c₀ = 2|D̄|(2π)^{-d}`: the density bounds come
from `gd-lem:christ`; the mass bound `μ_T(ℝ^d) ≤ n` (`gd-lem:bessel`(a)) is the remaining hypothesis. -/
theorem gdhs_c_christ [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x)
    (hFm : Measurable F) (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ)) :
    ∃ (C₀ ρ : ℝ), ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ (G : V → ℝ≥0∞), Measurable G → ∀ (n Vol : ℝ≥0∞),
      n ≠ ∞ → ∫⁻ x, christDens F T x ≤ n →
      n / ENNReal.ofReal (2 * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V)) ≤ Vol →
      ∫⁻ x, G x ∂(volume.withDensity (christDens F T)) ≤
        ENNReal.ofReal C₀ * (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) +
          ENNReal.ofReal (2 * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V)) *
            bathtubSup volume {x : V | ρ ≤ ‖x‖} G Vol := by
  obtain ⟨C₀, -, h1⟩ := christDens_le hD CF M hCF
  obtain ⟨ρ, hρ⟩ := christDens_le_far hD hD0 CF M hCF F hF hFm hratio hslow 1 one_pos
  refine ⟨C₀, ρ, fun T hT G hG n Vol hn hmass hV => ?_⟩
  have hc : 0 < 2 * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V) := by positivity
  refine GaussianLean.gdhs_c volume _ G (measurable_christDens hFm T) hG _ _ n Vol
    (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hn (h1 F hF hFm hratio T hT)
    (fun x hx => ?_) hmass hV
  have := hρ T hT x hx
  rwa [show (1 : ℝ) + 1 = 2 by norm_num] at this

end GaussianLean.Christoffel
