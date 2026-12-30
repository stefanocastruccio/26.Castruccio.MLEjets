import MLEJets.Bridge.GridCentNuisAllL2_51b
import MLEJets.Bridge.P3CentNuisCond

/-!
# `P3RepMatchesL2` for the centred nuisance model with `cnRepJ`

**`cnRepJ_repMatchesL2`**: for `Cs ≥ max(C_b,1)` (`C_b` of `centModel_localM_Cs`) and any atoms whose (F2) atom
`sigD` dominates `‖Π∂_{u_a}R_{u,η}Π‖` (e.g. `(·.withL2Spec R).withL2Local R dl Sig`, and its REML version
`(·).withReml`, which changes only `Lreml`), `P3RepMatchesL2` holds for `R = cnRepJ Cs`: the whitening
`centNuisRep_whitens`, `C.IsDeriv` (`toCovData_isDeriv`), and `R.HF4` from `LocalM` of the slice representation at
`η₀` (same envelopes `cnMe Cs`, frame and radius).

Inputs: Assumption H (`AssHS`), Assumption G's envelope system, `Dd` bounded with `vol(closure Dd) > 0`, grid points
in `Dd`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- (F4) depends only on the envelopes, frame, measure and radius. -/
theorem L2Rep.hf4_of_sameBase {q : ℕ} {Nn : Type*} [NormedAddCommGroup Nn] [NormedSpace ℝ Nn] {mm : ℕ → ℕ}
    {X : Type*} [MeasurableSpace X] {R R' : L2Rep q Nn mm X} (hν : R.ν = R'.ν) (hφ : R.φ = R'.φ) (hM : R.M = R'.M)
    (hρ : R.ρ = R'.ρ) (h4 : R'.HF4) : R.HF4 := by
  unfold L2Rep.HF4 at h4 ⊢
  rw [hν, hφ, hM, hρ]
  exact h4

section cnRepM

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **(F4) of `cnRepJ Cs`** for `Cs ≥ max(C_b,1)`: `cnRepJ` has the envelopes, frame and radius of the slice
representation `cnRepS` at `η₀`, whose `LocalM` is `centModel_localM_Cs`. -/
theorem cnRepJ_hf4 {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, ∀ Cs, max Cb 1 ≤ Cs → (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF4 := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨Cb, -, hLoc⟩ := centModel_localM_Cs (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  refine ⟨Cb, fun Cs hCs => ?_⟩
  have hS : (cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).LocalM := by
    have := hLoc Cs hCs (l2RhoD h)
    unfold cnRepS centSlice cnMe
    exact this
  have hR := cnRep_localM hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hS
  rw [cnRep_eq_centNuisRep] at hR
  exact L2Rep.hf4_of_sameBase rfl rfl rfl rfl hR.2.1

/-- **`P3RepMatchesL2` for the centred nuisance model with `cnRepJ Cs`** (`Cs ≥ max(C_b,1)`), for any atoms `A` whose
`sigD` dominates `‖Π∂_{u_a}R_{u,η}Π‖` (equality for the atoms read by `withL2Local R`). -/
theorem cnRepJ_repMatchesL2 {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, ∀ Cs, max Cb 1 ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ),
      (∀ n (u : Fin (p + 2) → ℝ) η a,
        ‖l2Mat ((cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).ν n)
          ((cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).φ n)
          ((cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).dr n a u η)‖ ≤
          A.sigD n (WithLp.toLp 2 u) η a) →
      P3RepMatchesL2 ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A) nobs
        (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
        (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW := by
  obtain ⟨Cb, h4⟩ := cnRepJ_hf4 hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  refine ⟨Cb, fun Cs hCs A nobs hsig => ?_⟩
  exact
    { whitens := centNuisRep_whitens hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
      η₀_eq := rfl
      η₀_M := rfl
      deriv := (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData_isDeriv
      sigD_le := hsig
      hf4 := fun _ => h4 Cs hCs }

end cnRepM

end MLEJets.Bridge
