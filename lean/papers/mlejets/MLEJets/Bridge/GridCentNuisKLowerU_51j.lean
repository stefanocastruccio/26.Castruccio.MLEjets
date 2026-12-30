import MLEJets.Bridge.GridCentNuisCmpTopU_51j
import MLEJets.Bridge.P3CentModelURGrad

/-!
# `hlow` (lem:pc-K lower bound) for the unclipped centred nuisance model

`cnGrid_pcKLowerFromU`: the input `hlow` of the joint reductions for `centNuisCovU`, any grid structure, on
`P3near(1, centU Θ)` for any box `Θ ⊆ U` (`U` convex), with the norming `Δ_h` of the slice at `η₀`
(`centDelta Dd (L η₀)`): the slice-level `centPcKLowerFromU` with `centRGradNearU` (44l), transported to the nuisance
model (the density at `(u,η₀)` and `Σₙ(u,η₀)` are those of the slice). No distance condition.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnKLowerU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

set_option maxHeartbeats 1600000 in
/-- **`hlow` for `centNuisCovU`** normed by `Δ_h` of `L₀ = L η₀` (any grid structure `G`). -/
theorem cnGrid_pcKLowerFromU (hUc : Convex ℝ U) {L0 : Jet p → (Fin d → ℝ) → ℝ} (hL0 : L (cnH H η0 η0) = L0)
    (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L0 x₀ (h n) a ω * centSym L0 x₀ (h n) a ω))
    (hΔ : ∀ n a, 0 < centDelta Dd L0 x₀ h n a)
    (Θ : Set (Jet p)) (hΘ : Θ ⊆ U) {Cs : ℝ} (hCs : 0 < Cs) (A : P3Atoms (p + 2) r N)
    (G : P3Grid ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel A)) :
    P3PcKLowerFrom G h (centSliceU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm η0).fuN
      (fun n u => (centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.Sig n u
        (centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.η0)
      (p3mbar ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel A).Δ
        (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd L0 x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd L0 x₀ h))) := by
  subst hL0
  have he0 := cnH_mem hH.η0_mem η0
  set S0 := centSliceU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1 hm η0
  let A0 := P3Atoms.triv (p + 2) r N
  have hgrad := centRGradNearU (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 none h m hh
    hh1 hm hΔ Θ A0 hUc htend hΘ
  have hlow0 := centPcKLowerFromU (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 none h m
    hh hh1 hm hΔ Θ A0 hUc hd htend hDm hDd hDd0 hDf hgrid hG hΘ hCs hgrad
  unfold P3PcKLowerFrom P3PcKLower at hlow0 ⊢
  intro _ hint _
  have h1 := hlow0 (hKη _ he0)
  set M0 := cgMU (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 none h m hh hh1 hm hΔ
  have eΔ0 : ((M0.toFoldCov.toCovData.toModel A0).Δ) = centDelta Dd (L (cnH H η0 η0)) x₀ h := rfl
  have eΔ1 : ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel
      A).Δ = centDelta Dd (L (cnH H η0 η0)) x₀ h := rfl
  have eU : P3near (M0.toFoldCov.toCovData.toModel A0) (iBeta p) (fun n => Real.log (1 / h n)) 1
      (centU x₀ Θ h (centDelta Dd (L (cnH H η0 η0)) x₀ h)) =
      P3near ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1 hm).toCovData.toModel
        A) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h (centDelta Dd (L (cnH H η0 η0)) x₀ h)) := by
    unfold P3near; rw [eΔ0, eΔ1]
  have eM : p3mbar (d := d) (M0.toFoldCov.toCovData.toModel A0).Δ (fun n a ω => centEnv γ (h n) a ω) Cs =
      p3mbar (d := d) ((centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1
        hm).toCovData.toModel A).Δ (fun n a ω => centEnv γ (h n) a ω) Cs := by rw [eΔ0, eΔ1]
  have eF : S0.fuN = M0.fuN := rfl
  rw [eU, eM] at h1
  rw [eF] at hint ⊢
  have h2 := h1 hint
  have h3 := h2 (hKη _ he0)
  obtain ⟨κ, hκ, hk⟩ := h3
  refine ⟨κ, hκ, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hk ε hε
  refine ⟨C, hC.mono fun n hn u hu => ?_⟩
  have h4 := hn u hu
  have hS0 : (fun n u => M0.toFoldCov.toCovData.Sig n u η0) = (fun n (u : P3Vec (p + 2)) =>
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M0.fuN n u)))) := rfl
  rw [hS0] at h4
  have h4' : κ * (p3RInt h M0.fuN n u - ε * ‖u‖ ^ 2 - C) ≤ p3TrE (N := N) (fun n (u : P3Vec (p + 2)) =>
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M0.fuN n u)))) n u := h4
  have hS1 : (fun n u => (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1
      hm).toCovData.Sig n u (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L (cnH H η0 η0)) x₀ h) none h m hΔ hh hh1
      hm).toCovData.η0) = (fun n (u : P3Vec (p + 2)) =>
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M0.fuN n u)))) := rfl
  rw [hS1]
  exact h4'

end cnKLowerU

end MLEJets.Bridge
