import MLEJets.Bridge.GridCentNuisRepM51b

/-!
# `L2RemlSide` and `LocalM` for the joint representation `cnRepJ`

* `L2Rep.hf2_of_eq`, `L2Rep.reg_of_eq`: (F2) and `Reg` depend only on `ν`, `φ`, `η₀`, `r`, `Dr`, `M` (not on `D2r`).
* **`cnRepJ_localM`**: `LocalM` of `cnRepJ Cs` for `Cs ≥ C₀` ((F2) at `η₀` and (F4) from the slice representation at
  `η₀` through `cnRep`, which differs from `cnRepJ` only in the second derivative field; (E) on balls × `{η₀}` from
  `cnRepJ_HE_ball`, which uses the uniformity clause of ass:H(ii), `AssHSU`).
* **`cnRepJ_remlSide`**: `L2RemlSide (cnRepJ Cs)` for `Cs ≥ C₀` (input `hS` of
  `centNuis_jointbeta_{reml,prof}_reduce`): integrable symbols (`P3FoldCov.l2Rep_intSymb`), bounded Christoffel weight
  (`centModel_chrW`), `Reg` (`cnRep_reg'`), measurable envelopes and `u`-derivatives at `η₀`, `LocalM`.

Inputs (all in the paper): Assumption H with the uniformity clause of (ii) (`AssHSU`), the envelope system of
Assumption G, `Dd` bounded with `vol(closure Dd) > 0`, grid points in `Dd`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section congr

variable {q : ℕ} {Nn : Type*} [NormedAddCommGroup Nn] [NormedSpace ℝ Nn] {mm : ℕ → ℕ} {X : Type*}
  [MeasurableSpace X] {R R' : L2Rep q Nn mm X}

/-- (F2) depends only on `ν`, `φ`, `Dr`. -/
theorem L2Rep.hf2_of_eq (hν : R.ν = R'.ν) (hφ : R.φ = R'.φ) (hDr : R.Dr = R'.Dr) {S : Set Nn} (h2 : R'.HF2 S) :
    R.HF2 S := by
  unfold L2Rep.HF2 L2Rep.dr at h2 ⊢
  rw [hν, hφ, hDr]
  exact h2

/-- `Reg` depends only on `ν`, `φ`, `η₀`, `r`, `Dr`, `M`. -/
theorem L2Rep.reg_of_eq (hν : R.ν = R'.ν) (hφ : R.φ = R'.φ) (hη : R.η₀ = R'.η₀) (hr : R.r = R'.r)
    (hDr : R.Dr = R'.Dr) (hM : R.M = R'.M) (h : R'.Reg) : R.Reg := by
  unfold L2Rep.Reg L2Rep.dr at h ⊢
  rw [hν, hφ, hη, hr, hDr, hM]
  exact h

end congr

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnReml

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **`LocalM` of `cnRepJ Cs`** for `Cs ≥ C₀`. -/
theorem cnRepJ_localM (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ : ℝ, ∀ Cs, C₀ ≤ Cs → (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).LocalM := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨Cb, -, hLoc⟩ := centModel_localM_Cs (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  obtain ⟨Cb2, -, hball⟩ := cnRepJ_HE_ball hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) hHU hES
  refine ⟨max (max Cb 1) Cb2, fun Cs hCs => ?_⟩
  have hS : (cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).LocalM := by
    have := hLoc Cs ((le_max_left _ _).trans hCs) (l2RhoD h)
    unfold cnRepS centSlice cnMe
    exact this
  have hR := cnRep_localM hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hS
  rw [cnRep_eq_centNuisRep] at hR
  refine ⟨L2Rep.hf2_of_eq rfl rfl rfl hR.1, L2Rep.hf4_of_sameBase rfl rfl rfl rfl hR.2.1, fun T => ?_⟩
  exact (hball Cs ((le_max_right _ _).trans hCs) T).mono fun n hn u hu η hη =>
    hn u hu η ((Set.mem_singleton_iff.1 hη).symm ▸ hH.η0_mem)

/-- **`L2RemlSide` for `cnRepJ Cs`** (`Cs ≥ C₀`): the input `hS` of `centNuis_jointbeta_{reml,prof}_reduce` for
this representation. -/
theorem cnRepJ_remlSide (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ : ℝ, ∀ Cs, C₀ ≤ Cs → L2RemlSide (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) := by
  obtain ⟨C₀, hloc⟩ := cnRepJ_localM hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hHU hDd hDd0 hgrid hES
  refine ⟨C₀, fun Cs hCs => ?_⟩
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨C₁, hC₁, hchr⟩ := centModel_chrW (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid
  have hreg := cnRep_reg' hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs
  rw [cnRep_eq_centNuisRep] at hreg
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 :=
    (WithLp.measurable_ofLp _ _).comp measurable_fst
  exact
    { intR := fun n u η => by
        unfold cnRepJ centNuisRep
        exact P3FoldCov.l2Rep_intSymb n u η
      chr := ⟨C₁, Eventually.of_forall fun n x => by
        show chrW ((cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)).φ n) x ≤ C₁
        unfold cnRepS centSlice
        exact hchr _ _ _ _ n x⟩
      reg := L2Rep.reg_of_eq rfl rfl rfl rfl rfl rfl hreg
      Mm := fun n a => ((((continuous_centEnv (γ := γ) (hh n) a).measurable.comp hof).const_mul (Δ n a)).const_mul
        Cs).aestronglyMeasurable
      dm := fun n a u => (cnDr_measurable hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η0 a).aestronglyMeasurable
      loc := hloc Cs hCs }

end cnReml

end MLEJets.Bridge
