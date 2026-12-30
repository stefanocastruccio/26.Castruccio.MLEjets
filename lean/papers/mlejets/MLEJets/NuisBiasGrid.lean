import Mathlib
import GaussianLean.Fourier.ShellEnvelope

/-!
# `prop:nuisbias`(b) on grids: the Christoffel-weighted integral with the concrete `Π*(ω,ω)`

Source: `supp/part3.tex`, proof of `prop:nuisbias`(b):
`tr(Π*R*Π*) = ∫_{C_h} r*_h Π*(ω,ω) dω`, and `∫_{C_h} r*_hΠ*(ω,ω) = c_D∫_{C_h}r*_h + o(∫_{C_h}m_{γ'}) + O(1)`,
`c_D = |D|(2π)^{-d}`.

Here `Π*(ω,ω)` is the concrete grid Christoffel density `gridChrist F h T_h (-ω)` (`lem:christoffel`), for a design
`T_h ⊂ D ∩ hℤ^d` and a family `F_h` satisfying the hypotheses of `lem:pc-facts` (periodic, ratio bound,
`GridGrad`). Derived from those hypotheses (no named input):
* `Π*(ω,ω) ≤ C₀` everywhere and `≤ c_D + ε` for `|ω| ≥ ρ₀(ε)`, `h ≤ h₀` (`lem:pc-facts`(ii), via
  `christoffel_grid_periodic`);
* the shell `C_h \ C_h^δ` and the low frequencies (`GaussianLean.ShellEnvelope.integral_weight_sub_le`,
  with `m_{γ'} ≤ (2/π)^{γ'}h^{γ'}` on the shell, `vol ≤ (2π/h)^d dδ`, `∫_{C_h}m_{γ'} ≥ ch^{γ'-d}`).
Named input remaining: the taper lower bound `hlow` (`Π*(ω,ω) ≥ c_D - ε` on `C_h^δ ∩ {|ω| ≥ ρ}`, from
`lem:taper`(1) at `k = ω` and `(∫χ)²/∫χ² ≥ |D| - ε`), and the side bound `|r*_h| ≤ C m_{γ'}` (`lem:pc-symb`(c)).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NuisBiasGrid

open MeasureTheory Set Module GaussianLean.TaperGrid GaussianLean.Christoffel GaussianLean.ShellEnvelope
open scoped Real ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma neg_mem_Ch {h : ℝ} {ω : E} (hω : ω ∈ (Ch h : Set E)) : -ω ∈ (Ch h : Set E) := fun i => by
  simpa [PiLp.neg_apply, abs_neg] using hω i

lemma neg_mem_Chd' {h δ : ℝ} {ω : E} (hω : ω ∈ (Chd h δ : Set E)) : -ω ∈ (Chd h δ : Set E) := fun i => by
  simpa [PiLp.neg_apply, abs_neg] using hω i

/-- The diagonal of the projection, `Π*(ω,ω) = F_h(-ω)k_F(-ω)` (real-valued). -/
def PiDiag (F : ℝ → E → ℝ) (T : ℝ → Finset E) (h : ℝ) (ω : E) : ℝ := (gridChrist F h (T h) (-ω)).toReal

/-- **`prop:nuisbias`(b), Christoffel-weighted form on grids.** With `Π*(ω,ω) = PiDiag F T h ω` the concrete grid
Christoffel density, `c_D = |D̄|(2π)^{-d}`, `|r_h| ≤ C_r m_{γ'}` on `C_h` and the taper lower bound `hlow`: for every
`ε > 0` there is `K` with `|∫_{C_h} r_hΠ*(ω,ω) - c_D∫_{C_h} r_h| ≤ ε∫_{C_h} m_{γ'} + K` for all small `h`. The
upper Christoffel bound, `Π* ≤ C₀`, the shell and the low-frequency estimates are derived. -/
theorem P3_nuisbias_grid {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (F : ℝ → E → ℝ) {Cg CF M : ℝ} (hCF : 0 ≤ CF)
    (hpos : ∀ h, 0 < h → ∀ ω, 0 < F h ω) (hmeas : ∀ h, Measurable (F h))
    (hper : ∀ h, 0 < h → ∀ q ω, F h (ω + dualPt h q) = F h ω)
    (hratio : ∀ h, 0 < h → h ≤ 1 → ∀ ω ζ, F h ω ≤ CF * (1 + ‖ζ‖) ^ M * F h (ω - ζ))
    (hg : GridGrad F Cg) (T : ℝ → Finset E)
    (hT : ∀ h, ∀ t ∈ T h, t ∈ D ∧ ∃ k : Fin d → ℤ, t = GaussianLean.latticePt d h k)
    {γ Cr : ℝ} (hγ : 0 ≤ γ) (hCr : 0 ≤ Cr) (r : ℝ → E → ℝ) (hrm : ∀ h, Measurable (r h))
    (hr : ∀ h, ∀ ω ∈ (Ch h : Set E), |r h ω| ≤ Cr * menv γ ω)
    (hlow : ∀ ε > 0, ∀ δ > 0, ∃ ρ₁ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ ω ∈ (Chd h δ : Set E),
      ρ₁ ≤ ‖ω‖ → (volume (closure D)).toReal / (2 * π) ^ finrank ℝ E - ε ≤ PiDiag F T h ω) :
    ∀ ε > 0, ∃ K h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      |(∫ ω in (Ch h : Set E), r h ω * PiDiag F T h ω) -
          (volume (closure D)).toReal / (2 * π) ^ finrank ℝ E * (∫ ω in (Ch h : Set E), r h ω)| ≤
        ε * (∫ ω in (Ch h : Set E), menv γ ω) + K := by
  set c := (volume (closure D)).toReal / (2 * π) ^ finrank ℝ E with hcdef
  have hc : 0 < c := div_pos hD0 (by positivity)
  obtain ⟨h1, h2⟩ := christoffel_grid_periodic hD hD0 F hCF hpos hmeas hper hratio hg
  obtain ⟨C₀, hC₀, hb⟩ := h1
  refine integral_weight_sub_le (C₀ := C₀) hγ hc.le hCr (PiDiag F T) r ?_ (fun h ω => ENNReal.toReal_nonneg) ?_ hrm hr
    ?_ hlow
  · intro h
    exact ((measurable_gridChrist (hmeas h) (T h)).comp measurable_neg).ennreal_toReal
  · intro h hh hh1 ω _
    refine ENNReal.toReal_le_of_le_ofReal hC₀ ?_
    exact gridChrist_le (hpos h hh _).le fun a N hN hN' => hb h hh hh1 (T h) (hT h) a N hN hN' _
  · intro ε hε
    obtain ⟨ρ₀, h₀, hh₀, -, hs⟩ := h2 (ε / c) (div_pos hε hc)
    refine ⟨ρ₀, h₀, hh₀, fun h hh hhh₀ ω hω hρ => ?_⟩
    have hle : (1 + ε / c) * c = c + ε := by field_simp
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← hle]
    refine gridChrist_le (hpos h hh _).le fun a N hN hN' => ?_
    have := hs h hh hhh₀ (T h) (hT h) (-ω) (neg_mem_Ch hω) (by rwa [norm_neg]) a N hN hN'
    simpa [hcdef, mul_assoc] using this

end MLEJets.NuisBiasGrid
