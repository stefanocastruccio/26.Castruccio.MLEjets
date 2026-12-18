import MLEJets.SecondOrder
import MLEJets.Bridge.Part3ElemInputs
import GaussianLean.Fourier.ChristoffelPeriodic

/-!
# `prop:secondorder` with the periodic local masses and `lem:fold`(1),(3) discharged

Round 28d wiring of `MLEJets.SecondOrder`. The named input `P2SecondOrderInputs` bundles three kinds of facts:

* the hypotheses of `lem:fold`(1),(3) on `F_h` (`pos`, `meas`, `ratio`, `grad`): these are exactly `P3PcFactsHyp`
  (`MLEJets.Bridge`), proved for `F_h = f_h` from the Euclidean bounds of Assumptions A–B by
  `MLEJets.Bridge.p3PcFactsHyp_foldE_euclid` (round 26d);
* the periodic local masses (`localMass`, case (b) of `gd-lem:christ`, radius `R < π/h`): proved for a measurable
  `Λ_h^*`-periodic `F_h` and `T_h ⊂ hℤ^d` by `GaussianLean.Christoffel.localMass_gridNorm` (round 27a), with
  `r = d + 1`, `C_d = foldOneConst 1 (d+1) d`;
* the steps that concern `I_h`, `J_h`, `Π_h`, `s_h` (`P2SecondOrderTrace` below: `G_h ⊆ D`, eq:christoffel, `Π ≥ 0`,
  `lem:fold`(3) for the score, `lem:trace`, `2J = c_D∫s²`), not touched here.

* `P2SecondOrderTrace`: the last group; `P2SecondOrderTrace.toInputs`: `P2SecondOrderInputs` from it, `P3PcFactsHyp`,
  periodicity and `T_h ⊂ hℤ^d`;
* `P2_prop_secondorder_grid`: `prop:secondorder` for a periodic `F_h` (no `localMass` input);
* `P2_prop_secondorder_foldE`: `prop:secondorder` for `F_h = f_h` (no `localMass` and no `lem:fold`(1),(3) input on
  `F_h`; the bounds `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, `s > d`, `|∇f| ≤ A(1+|ω|)^{-1}f` of Assumptions A–B instead).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Skeleton

open MeasureTheory Set Module GaussianLean GaussianLean.Christoffel GaussianLean.TaperGrid MLEJets.Bridge
open scoped ENNReal Real

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The steps of `prop:secondorder` that concern `I_h`, `J_h`, `Π_h`, `s_h`** (the fields of `P2SecondOrderInputs`
other than `lem:fold`(1),(3) on `F_h` and the local masses), together with `T_h ⊂ hℤ^d`. -/
structure P2SecondOrderTrace (D : Set E) (F : ℝ → E → ℝ) (T : ℝ → Finset E) (s Pi : ℝ → E → ℝ)
    (I J : ℝ → ℝ) (Cs : ℝ) : Prop where
  /-- `G_h ⊆ D`. -/
  sub : ∀ h, ∀ t ∈ T h, t ∈ D
  /-- `G_h ⊆ hℤ^d`. -/
  grid : ∀ h, 0 < h → ∀ t ∈ T h, ∃ k : Fin d → ℤ, t = latticePt d h k
  /-- eq:christoffel. -/
  pi_le : ∀ h, 0 < h → h ≤ 1 → ∀ ω (B : ℝ),
    (∀ (a : E → ℂ) (N₀ : ℝ), 0 ≤ N₀ → gridNorm F h (trigPoly (T h) a) ≤ ENNReal.ofReal N₀ →
      F h ω * ‖trigPoly (T h) a ω‖ ^ 2 ≤ B * N₀) → Pi h ω ≤ B
  pi_nonneg : ∀ h, 0 < h → h ≤ 1 → ∀ ω, 0 ≤ Pi h ω
  pi_meas : ∀ h, Measurable (Pi h)
  /-- `lem:fold`(3): `s_J² ≤ Cm_{d/2}²` on `C_h`. -/
  score : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ Ch h, s h ω ^ 2 ≤ Cs * (1 + ‖ω‖) ^ (-(d : ℝ))
  score_meas : ∀ h, Measurable (s h)
  /-- `lem:trace`. -/
  trace : ∀ h, 0 < h → h ≤ 1 → 2 * I h ≤ ∫ ω in Ch h, s h ω ^ 2 * Pi h ω
  /-- `2J_{h,JJ} = c_D∫_{C_h}s_J²`. -/
  whittle : ∀ h, 0 < h → h ≤ 1 →
    2 * J h = (volume (closure D)).toReal / (2 * π) ^ d * ∫ ω in Ch h, s h ω ^ 2

/-- `P2SecondOrderInputs` from `P2SecondOrderTrace`, `lem:fold`(1),(3) on `F_h` (`P3PcFactsHyp`) and periodicity: the
local masses are `localMass_gridNorm` (`r = d + 1`, `C_d = foldOneConst 1 (d+1) d`). -/
theorem P2SecondOrderTrace.toInputs {D : Set E} {F : ℝ → E → ℝ} {T : ℝ → Finset E} {s Pi : ℝ → E → ℝ}
    {I J : ℝ → ℝ} {Cs CF M Cg : ℝ} (H : P2SecondOrderTrace D F T s Pi I J Cs) (hPF : P3PcFactsHyp F CF M Cg)
    (hper : ∀ h, 0 < h → ∀ z ω, F h (ω + dualPt h z) = F h ω) :
    P2SecondOrderInputs D F T s Pi I J Cg CF M ((d : ℝ) + 1) (foldOneConst 1 ((d : ℝ) + 1) d) Cs where
  sub := H.sub
  pos := hPF.pos
  meas := hPF.meas
  ratio := hPF.ratio
  grad := hPF.grad
  localMass h hh hh1 _R _ hR :=
    localMass_gridNorm hh hh1 (hPF.meas h) (hper h hh) (H.grid h hh) hR (by linarith)
  pi_le := H.pi_le
  pi_nonneg := H.pi_nonneg
  pi_meas := H.pi_meas
  score := H.score
  score_meas := H.score_meas
  trace := H.trace
  whittle := H.whittle

/-- **`prop:secondorder` for a periodic `F_h`** (local masses discharged): under `lem:fold`(1),(3) on `F_h`
(`P3PcFactsHyp`), `Λ_h^*`-periodicity, `T_h ⊂ hℤ^d ∩ D`, the trace-side steps `P2SecondOrderTrace` and the kernels
`ScaledKernels D C_D N C` of order `2N ≥ 2(M+d+1)+2d+5`, `I_{h,JJ} ≤ J_{h,JJ} + C` for `0 < h ≤ h₀`. -/
theorem P2_prop_secondorder_grid {D : Set E} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    {F : ℝ → E → ℝ} {T : ℝ → Finset E} {s Pi : ℝ → E → ℝ} {I J : ℝ → ℝ} {Cg CF M Cs CD N Cdec : ℝ}
    (hCs : 0 ≤ Cs) (hCD : 0 ≤ CD) (hM : 0 ≤ M) (hN : 2 * (M + ((d : ℝ) + 1)) + 2 * (d : ℝ) + 5 ≤ 2 * N)
    (hker : ScaledKernels D CD N Cdec) (hPF : P3PcFactsHyp F CF M Cg)
    (hper : ∀ h, 0 < h → ∀ z ω, F h (ω + dualPt h z) = F h ω) (H : P2SecondOrderTrace D F T s Pi I J Cs) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → I h ≤ J h + C :=
  P2_prop_secondorder hD hD0 hPF.CF_nonneg (foldOneConst_nonneg zero_le_one) hCs hCD (by positivity) hN hker
    (H.toInputs hPF hper)

/-- **`prop:secondorder` for `F_h = f_h`** (local masses and `lem:fold`(1),(3) on `F_h` discharged): for a measurable,
differentiable `f` with `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, `s > d`, `|∇f| ≤ A(1+|ω|)^{-1}f` (Assumptions A–B), the
grid `T_h ⊂ hℤ^d ∩ D`, the trace-side steps `P2SecondOrderTrace` and the kernels `ScaledKernels D C_D N C` of order
`2N ≥ 2(s+d+1)+2d+5`: `I_{h,JJ} ≤ J_{h,JJ} + C` for `0 < h ≤ h₀`. -/
theorem P2_prop_secondorder_foldE {D : Set E} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {A c C s₀ : ℝ} (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s₀) ≤ f η)
    (hhi : ∀ η, f η ≤ C * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-s₀))
    (hs : (d : ℝ) < s₀) (hA : 0 ≤ A) (hmeas : Measurable f) (hf : ∀ η, HasFDerivAt f (f' η) η)
    (hf' : ∀ η, ‖f' η‖ ≤ A * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * f η)
    {T : ℝ → Finset E} {s Pi : ℝ → E → ℝ} {I J : ℝ → ℝ} {Cs CD N Cdec : ℝ}
    (hCs : 0 ≤ Cs) (hCD : 0 ≤ CD) (hN : 2 * (s₀ + ((d : ℝ) + 1)) + 2 * (d : ℝ) + 5 ≤ 2 * N)
    (hker : ScaledKernels D CD N Cdec) (H : P2SecondOrderTrace D (fun h => foldE h f) T s Pi I J Cs) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → I h ≤ J h + C :=
  P2_prop_secondorder_grid hD hD0 hCs hCD ((Nat.cast_nonneg d).trans hs.le) hN hker
    (p3PcFactsHyp_foldE_euclid hc hlo hhi hs hA hmeas hf hf') (fun h _ => foldE_add_dual h f) H

end GaussianLean.Skeleton
