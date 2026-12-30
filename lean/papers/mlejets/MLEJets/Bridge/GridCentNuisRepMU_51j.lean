import MLEJets.Bridge.GridCentNuisHC1onU_51j
import MLEJets.Bridge.GridCentNuisRepM51b

/-!
# (F4) and `P3RepMatchesL2` of `cnRepJU`

Re-run of `GridCentNuisRepM51b` on `centNuisCovU` (names suffixed `U`).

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

section cnRepM

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **(F4) of `cnRepJU Cs`** for `Cs ≥ max(C_b,1)`: `cnRepJU` has the envelopes, frame and radius of the slice
representation `cnRepSU` at `η₀`, whose `LocalM` is `centModel_localM_Cs`. -/
theorem cnRepJ_hf4U {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, ∀ Cs, max Cb 1 ≤ Cs → (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF4 := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨Cb, -, hLoc⟩ := centModelU_localM_Cs (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  refine ⟨Cb, fun Cs hCs => ?_⟩
  have hS : (cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).LocalM := by
    have := hLoc Cs hCs (l2RhoD h)
    unfold cnRepSU centSliceU cnMe
    exact this
  have hR := cnRep_localMU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hS
  exact L2Rep.hf4_of_sameBase rfl rfl rfl rfl hR.2.1

/-- **`P3RepMatchesL2` for the centred nuisance model with `cnRepJU Cs`** (`Cs ≥ max(C_b,1)`), for any atoms `A` whose
`sigD` dominates `‖Π∂_{u_a}R_{u,η}Π‖` (equality for the atoms read by `withL2Local R`). -/
theorem cnRepJ_repMatchesL2U {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, ∀ Cs, max Cb 1 ≤ Cs → ∀ (A : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ),
      (∀ n (u : Fin (p + 2) → ℝ) η a,
        ‖l2Mat ((cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).ν n)
          ((cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).φ n)
          ((cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).dr n a u η)‖ ≤
          A.sigD n (WithLp.toLp 2 u) η a) →
      P3RepMatchesL2 ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A) nobs
        (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData
        (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).sqrtW := by
  obtain ⟨Cb, h4⟩ := cnRepJ_hf4U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  refine ⟨Cb, fun Cs hCs A nobs hsig => ?_⟩
  exact
    { whitens := centNuisRep_whitensU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm
      η₀_eq := rfl
      η₀_M := rfl
      deriv := (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toCovData_isDeriv
      sigD_le := hsig
      hf4 := fun _ => h4 Cs hCs }

end cnRepM

end MLEJets.Bridge
