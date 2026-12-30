import MLEJets.Bridge.GridCentKLowerG_K51d
import MLEJets.Bridge.GridCentGlobalMLEFull

/-!
# `hlow` (`P3PcKLowerFrom`, the lower bound of `lem:pc-K`) for the centred model with nuisance

**`cnGrid_pcKLowerFrom`**: for every grid structure `G` of the centred model with nuisance (atoms `A`) and every
`Cs > 0`, `P3PcKLowerFrom G h fu Σ(·,η₀) m̄ (P3near … 1 (centU Θ))` with `fu` the density at `(u, η₀)`; from
`centPcKLowerFromG` and `centRGradNearG` on the slice at `η₀` (normed by `Δ`), Assumption K(i) at `η₀`, the envelope
system of `(centEnv, Δ)`, the grid design, `Θ` inside the domain of `centModel`. The premise `G.AssABunif` is not used.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnKLower

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

set_option maxHeartbeats 1600000 in
/-- **`hlow` for the centred model with nuisance** (see the module docstring). -/
theorem cnGrid_pcKLowerFrom (hKη0 : centAssKi (L η0) U γ) (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) (max 1 ((d : ℝ) / 2)))
    (Θ : Set (Jet p)) (hΘ : ∀ x ∈ Θ, (x ∈ U ∧ dist x x₀ < 1) ∧ |x.2.2 - x₀.2.2| < cmEps d x₀ / 2)
    {Cs : ℝ} (hCs : 0 < Cs) (A : P3Atoms (p + 2) r N)
    (G : P3Grid ((centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.toModel A)) :
    P3PcKLowerFrom G h (centSlice hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm η0).fuN
      (fun n u => (centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.Sig n u
        (centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.η0)
      (p3mbar ((centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.toModel A).Δ
        (fun n a ω => centEnv γ (h n) a ω) Cs)
      (P3near ((centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h Δ)) := by
  have he0 := cnH_mem hH.η0_mem η0
  have hK0 : centAssKi (L (cnH H η0 η0)) U γ := by rw [cnH_of_mem hH.η0_mem]; exact hKη0
  set S0 := centSlice hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm η0
  let A0 := P3Atoms.triv (p + 2) r N
  let G0 := S0.gridN A0 1 (fun _ => True) True True True True (fun _ => True) True True True
  have hgrad := centRGradNearG (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 none h m hh hh1 hm Δ hΔ
    Θ A0 hK0 htend hΘ
  have hlow0 := centPcKLowerFromG (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 none h m hh hh1 hm
    Δ hΔ Θ A0 hd htend hDm hDd hDd0 hDf hgrid hES (fun x hx => (hΘ x hx).1) hCs G0 hgrad
  unfold P3PcKLowerFrom P3PcKLower at hlow0 ⊢
  intro _ hint _
  have h1 := hlow0 trivial
  set M0 := centModel (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ none h m hΔ hh hh1 hm
  have eΔ0 : ((M0.toFoldCov.toCovData.toModel A0).Δ) = Δ := rfl
  have eΔ1 : ((centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.toModel A).Δ = Δ := rfl
  have eU : P3near (M0.toFoldCov.toCovData.toModel A0) (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h Δ) =
      P3near ((centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.toModel A)
        (iBeta p) (fun n => Real.log (1 / h n)) 1 (centU x₀ Θ h Δ) := by
    unfold P3near; rw [eΔ0, eΔ1]
  have eM : p3mbar (d := d) (M0.toFoldCov.toCovData.toModel A0).Δ (fun n a ω => centEnv γ (h n) a ω) Cs =
      p3mbar (d := d) ((centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.toModel A).Δ
        (fun n a ω => centEnv γ (h n) a ω) Cs := by rw [eΔ0, eΔ1]
  have eF : S0.fuN = M0.fuN := rfl
  rw [eU, eM] at h1
  rw [eF] at hint ⊢
  have h2 := h1 hint
  have h3 := h2 (by show True; trivial)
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
  have hS1 : (fun n u => (centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.Sig n u
      (centNuisCov hH hU hUc hx₀ N Δ none h m hΔ hh hh1 hm).toCovData.η0) = (fun n (u : P3Vec (p + 2)) =>
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator (foldE (h n) (M0.fuN n u)))) := rfl
  rw [hS1]
  exact h4'

end cnKLower

end MLEJets.Bridge
