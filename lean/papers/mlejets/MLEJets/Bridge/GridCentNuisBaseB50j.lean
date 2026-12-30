import MLEJets.Bridge.GridCentNuisJF50j
import MLEJets.Bridge.P3CentNuisCond

/-!
# (B) at every `η ∈ H` for the centred model with nuisance

Paper: `supp/part3.tex`, `lem:pc-nuis`(ii): "(B) holds at every `η ∈ H`, with constants uniform in `η`" — proved by
`thm:lk-verify` at the base point `(ϑ₀,η)` with the model at `η` (Assumption H(ii)).

* `AssHS.rebase`: Assumption H with the reference nuisance moved to `η ∈ H` (the same data; only `η₀ ∈ H` changes).
* `centNuisCov_F_rebase`, `centNuisCov_Sig_rebase`: on `H`, the covariance of the nuisance model does not depend on
  the reference nuisance.
* **`centNuis_baseB`**: for every `η ∈ H`, the (B) atom `baseB η` of the centred nuisance model with the `L²` atoms of
  any representation and `Sig = Σₙ(u,η)`: the representation `cnRep` of the rebased assumption, whitened by the
  slice at `η`, with `LocalM` (`centNuis_Cs` at `η`: Assumptions E–F at `η`, the envelope system of the centred
  envelopes), `Reg` and measurable envelopes.

Hypotheses: `AssHS` (Assumption H(i), and E–F at every `η ∈ H` — ass:H(ii)), the grid design inside a bounded `D`
with `|D̄| > 0`, and the envelope system (`GridEnvSys`) of the centred envelopes for the norming `Δ`.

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

/-- Assumption H with the reference nuisance moved to `η ∈ H`. -/
theorem AssHS.rebase (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {η : P3Vec r} (hη : η ∈ H) :
    AssHS L x₀ U γ H H' η γ' CN dηL dηpd :=
  { hH with η0_mem := hη }

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- On `H` the folded density of the nuisance model does not depend on the reference nuisance. -/
lemma centNuisCov_F_rebase {η : P3Vec r} (hη : η ∈ H) {e : P3Vec r} (he : e ∈ H) (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u e =
      (centNuisCov (hH.rebase hη) hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n u e := by
  show (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n u e =
    (centSlice (hH.rebase hη) hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.F n u e
  rw [centSlice_F hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he,
    centSlice_F (hH.rebase hη) hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he]
  rfl

lemma centNuisCov_Sig_rebase {η : P3Vec r} (hη : η ∈ H) {e : P3Vec r} (he : e ∈ H) (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u e =
      (centNuisCov (hH.rebase hη) hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u e := by
  unfold P3FoldCov.Sig
  rw [centNuisCov_F_rebase hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη he n u]
  rfl

/-- **(B) at every `η ∈ H`** (`lem:pc-nuis`(ii)) for the centred nuisance model with the `L²` atoms of any
representation `R` and `Sig = Σₙ(u,η)`. -/
theorem centNuis_baseB {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (R : L2Rep (p + 2) (P3Vec r) N (E × Fin 2)) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    {η : P3Vec r} (hη : η ∈ H) :
    ((A.withL2Spec R).withL2Local R dl
      (fun n u e => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n (WithLp.toLp 2 u) e)).baseB η := by
  set hHη := hH.rebase hη
  obtain ⟨Cs, hCs1, hLoc, -⟩ := centNuis_Cs hHη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES
  set R' := cnRep hHη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)
  have hW := cnRep_whitens hHη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)
  refine ⟨R', (centSlice hHη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η).sqrtW, fun n => ?_, hLoc,
    cnRep_reg' hHη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs, fun n a => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hW n
    refine ⟨h1, ?_, fun u => ?_⟩
    · beta_reduce
      rw [centNuisCov_Sig_rebase hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη hη]
      exact h2
    · beta_reduce
      rw [centNuisCov_Sig_rebase hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hη hη]
      exact h3 u η
  · have hof : Measurable fun x : E × Fin 2 => WithLp.ofLp x.1 :=
      (WithLp.measurable_ofLp _ _).comp measurable_fst
    exact ((((continuous_centEnv (γ := γ) (hh n) a).measurable.comp hof).const_mul (Δ n a)).const_mul
      Cs).aestronglyMeasurable

end nuisB

end MLEJets.Bridge
