import MLEJets.Bridge.GridCentNuisRepMU_51j
import MLEJets.Bridge.GridCentNuisRemlSide51b

/-!
# `LocalM` and `L2RemlSide` of `cnRepJU`

Re-run of `GridCentNuisRemlSide51b` on `centNuisCovU` (names suffixed `U`), with `cnRepJ_HE_ballU` ((E) on balls at
`η₀`, from `cnRepJ_ept_KU` and `centModelU_ball_sub`).

No `sorry`, no `axiom`.
-/

noncomputable section

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnRemlU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- **(E) of `cnRepJU Cs` on balls × `H`** (`Cs ≥ C_b`). -/
theorem cnRepJ_HE_ballU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs, Cb ≤ Cs → ∀ T : ℝ,
      (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HE
        (fun _ => Metric.closedBall 0 T) H := by
  obtain ⟨Cb, hCb, hE⟩ := cnRepJ_ept_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm 1 zero_le_one hHU
  refine ⟨Cb, hCb, fun Cs hCs T => ?_⟩
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have he0 := cnH_mem hH.η0_mem η0
  filter_upwards [centModelU_ball_sub (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 Δ noise h
    m hΔ hh hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES) T] with n hn u hu η hη
  obtain ⟨h1, h2, h3⟩ := hn hu
  exact hE Cs hCs n u h1 h2 h3 η hη

/-- **`LocalM` of `cnRepJ Cs`** for `Cs ≥ C₀`. -/
theorem cnRepJ_localMU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ : ℝ, ∀ Cs, C₀ ≤ Cs → (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).LocalM := by
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨Cb, -, hLoc⟩ := centModelU_localM_Cs (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  obtain ⟨Cb2, -, hball⟩ := cnRepJ_HE_ballU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) hHU hES
  refine ⟨max (max Cb 1) Cb2, fun Cs hCs => ?_⟩
  have hS : (cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).LocalM := by
    have := hLoc Cs ((le_max_left _ _).trans hCs) (l2RhoD h)
    unfold cnRepSU centSliceU cnMe
    exact this
  have hR := cnRep_localMU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hS
  refine ⟨L2Rep.hf2_of_eq rfl rfl rfl hR.1, L2Rep.hf4_of_sameBase rfl rfl rfl rfl hR.2.1, fun T => ?_⟩
  exact (hball Cs ((le_max_right _ _).trans hCs) T).mono fun n hn u hu η hη =>
    hn u hu η ((Set.mem_singleton_iff.1 hη).symm ▸ hH.η0_mem)

/-- **`L2RemlSide` for `cnRepJ Cs`** (`Cs ≥ C₀`): the input `hS` of `centNuis_jointbeta_{reml,prof}_reduce` for
this representation. -/
theorem cnRepJ_remlSideU (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) {Dd : Set E}
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex) :
    ∃ C₀ : ℝ, ∀ Cs, C₀ ≤ Cs → L2RemlSide (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs) := by
  obtain ⟨C₀, hloc⟩ := cnRepJ_localMU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hHU hDd hDd0 hgrid hES
  refine ⟨C₀, fun Cs hCs => ?_⟩
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨C₁, hC₁, hchr⟩ := centModelU_chrW (hH.E _ he) (hH.F _ he) hU hx₀ (hH.logScale _ he) (hKη _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid
  have hreg := cnRep_reg'U hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs
  have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 :=
    (WithLp.measurable_ofLp _ _).comp measurable_fst
  exact
    { intR := fun n u η => by
        unfold cnRepJU centNuisRepU
        exact P3FoldCov.l2Rep_intSymb n u η
      chr := ⟨C₁, Eventually.of_forall fun n x => by
        show chrW ((cnRepSU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)).φ n) x ≤ C₁
        unfold cnRepSU centSliceU
        exact hchr _ _ _ _ n x⟩
      reg := L2Rep.reg_of_eq rfl rfl rfl rfl rfl rfl hreg
      Mm := fun n a => ((((continuous_centEnv (γ := γ) (hh n) a).measurable.comp hof).const_mul (Δ n a)).const_mul
        Cs).aestronglyMeasurable
      dm := fun n a u => (cnDr_measurableU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η0 a).aestronglyMeasurable
      loc := hloc Cs hCs }

end cnRemlU

end MLEJets.Bridge
