import MLEJets.Bridge.GridCentNuisJFU_51j
import MLEJets.Bridge.GridCentNuisBaseB50j

/-!
# (B) at every `η ∈ H` for the unclipped centred nuisance model `centNuisCovU`

Re-run of `GridCentNuisBaseB50j` on `centNuisCovU` (names suffixed `U`).

No `sorry`, no `axiom`.
-/


namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section nuisB

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- On `H` the folded density of the nuisance model does not depend on the reference nuisance. -/
lemma centNuisCov_F_rebaseU {η : P3Vec r} (hη : η ∈ H) {e : P3Vec r} (he : e ∈ H) (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u e =
      (centNuisCovU (hH.rebase hη) hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u e := by
  show (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n u e =
    (centSliceU (hH.rebase hη) hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n u e
  rw [centSlice_FU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm he,
    centSlice_FU (hH.rebase hη) hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm he]
  rfl

lemma centNuisCov_Sig_rebaseU {η : P3Vec r} (hη : η ∈ H) {e : P3Vec r} (he : e ∈ H) (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u e =
      (centNuisCovU (hH.rebase hη) hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u e := by
  unfold P3FoldCov.Sig
  rw [centNuisCov_F_rebaseU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη he n u]
  rfl

/-- **(B) at every `η ∈ H`** (`lem:pc-nuis`(ii)) for the centred nuisance model with the `L²` atoms of any
representation `R` and `Sig = Σₙ(u,η)`. -/
theorem centNuis_baseBU {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (R : L2Rep (p + 2) (P3Vec r) N (E × Fin 2)) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    {η : P3Vec r} (hη : η ∈ H) :
    ((A.withL2Spec R).withL2Local R dl
      (fun n u e => (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e)).baseB η := by
  set hHη := hH.rebase hη
  obtain ⟨Cs, hCs1, hLoc, -⟩ := centNuis_CsU hHη hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  set R' := cnRepU hHη hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)
  have hW := cnRep_whitensU hHη hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)
  refine ⟨R', (centSliceU hHη hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).sqrtW, fun n => ?_, hLoc,
    cnRep_reg'U hHη hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm Cs, fun n a => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hW n
    refine ⟨h1, ?_, fun u => ?_⟩
    · beta_reduce
      rw [centNuisCov_Sig_rebaseU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη hη]
      exact h2
    · beta_reduce
      rw [centNuisCov_Sig_rebaseU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hη hη]
      exact h3 u η
  · have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 :=
      (WithLp.measurable_ofLp _ _).comp measurable_fst
    exact ((((continuous_centEnv (γ := γ) (hh n) a).measurable.comp hof).const_mul (Δ n a)).const_mul
      Cs).aestronglyMeasurable

end nuisB

end MLEJets.Bridge
