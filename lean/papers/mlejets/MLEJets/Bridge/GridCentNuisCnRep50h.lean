import MLEJets.Bridge.GridCentNuisKappa50h
import MLEJets.Bridge.P3CentNuisRep

/-!
# The existing nuisance representation `cnRep` is an instance of `centNuisRep`

`cnRep Cs` (`P3CentNuisRep.lean`: the `L²(C_h)` representation of `centNuisCov` used for conditions (c), (N) at `η₀`,
with `LocalM`, `Reg`, (F5), `HW`, `RegC` already proved) is `centNuisRep` with derivative field `cnDr`, envelopes
`cnMe Cs` and radius `dist(ω,Λ_h^*)` (`cnRep_eq_centNuisRep`, definitional). Hence the 50h results apply to it:

* **`cnRep_range_near`**: (F1) range `e^{-K}c ≤ 1 + r_{u,η} ≤ e^{K}C` on the near region `|Δ_ββu_β|log(1/h) ≤ 1`,
  for all `η ∈ H` (Assumption H(i) with E, F at `η₀`);
* **`cnRep_hypF1`**: `HypF1 S H` for the centred nuisance model with the `L²`-spectral atoms of `cnRep`, for every
  `S` eventually inside the near region.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section centNuis

variable {p : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `cnRep` is `centNuisRep` with `cnDr`, the slice second derivative, `cnMe Cs` and `dist(ω,Λ_h^*)`. -/
theorem cnRep_eq_centNuisRep (Cs : ℝ) :
    cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ) =
      centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
        ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).D2rN (centD2N (L (cnH H η0 η0)) x₀ h))
        (cnMe (γ := γ) Δ h Cs) (l2RhoD h) := rfl

/-- **(F1) range for `cnRep` on the near region and all `η ∈ H`** (from the paper's assumptions). -/
theorem cnRep_range_near (Cs : ℝ) :
    ∃ c C K : ℝ, 0 < c ∧ c ≤ C ∧ 0 ≤ K ∧ ∀ n (u : Fin (p + 2) → ℝ),
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 → ∀ η ∈ H, ∀ x,
      Real.exp (-K) * c ≤ 1 + (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)).r n u η x ∧
      1 + (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)).r n u η x ≤ Real.exp K * C := by
  obtain ⟨c, C, K, hc, hcC, hK0, hr⟩ := centNuisRep_range_near hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
    (DrJ := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
    (D2rJ := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).D2rN (centD2N (L (cnH H η0 η0)) x₀ h))
    (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h)
  refine ⟨c, C, K, hc, hcC, hK0, fun n u hu η hη x => ?_⟩
  rw [cnRep_eq_centNuisRep]
  exact hr n u hu η hη x

/-- **(F1) on `S × H` for the centred nuisance model with the `L²`-spectral atoms of `cnRep`**, for `S` eventually in
the near region `|Δ_ββu_β|log(1/h) ≤ 1` (paper's assumptions only). -/
theorem cnRep_hypF1 (Cs : ℝ) (hN : ∀ n, 0 < N n) (A : P3Atoms (p + 2) r N) (dl : ℕ)
    (Sig : ∀ n, (Fin (p + 2) → ℝ) → P3Vec r → Matrix (Fin (N n)) (Fin (N n)) ℝ) (S : ℕ → Set (P3Vec (p + 2)))
    (hS : ∀ᶠ n in atTop, ∀ u ∈ S n,
      |Δ n (Fin.succ (Fin.last p)) * u.ofLp (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel
      ((A.withL2Spec (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ))).withL2Local
        (cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)) dl Sig)).HypF1 S H := by
  set R := cnRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)
  obtain ⟨c, C, K, hc, hcC, hK0, hr⟩ := cnRep_range_near hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)
  have hcC' : Real.exp (-K) * c ≤ Real.exp K * C := by
    have : Real.exp (-K) ≤ Real.exp K := Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-K) * c ≤ Real.exp K * c := mul_le_mul_of_nonneg_right this hc.le
      _ ≤ Real.exp K * C := mul_le_mul_of_nonneg_left hcC (Real.exp_pos K).le
  have hrm : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n) := fun n u η =>
    centNuisRep_r_meas hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm
      (DrJ := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
      (D2rJ := (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).D2rN (centD2N (L (cnH H η0 η0)) x₀ h))
      (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h) n u η
  obtain ⟨hspec, hnorm⟩ := R.specOn_of_range
    (𝒰 := fun n => {u | |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1})
    (H := H) hcC' hrm (Eventually.of_forall fun n u hu η hη x => hr n u hu η hη x)
  refine ⟨Real.exp (-K) * c, max (Real.exp K * C) (max (Real.exp K * C - 1) (1 - Real.exp (-K) * c)),
    mul_pos (Real.exp_pos _) hc, ?_⟩
  filter_upwards [hspec, hnorm, hS] with n hs hn hSn u hu η hη
  have : Nonempty (Fin (N n)) := ⟨⟨0, hN n⟩⟩
  have hs' := hs u.ofLp (hSn u hu) η hη
  exact ⟨le_ciInf fun i => (hs' i).1, ciSup_le fun i => (hs' i).2.trans (le_max_left _ _),
    (hn u.ofLp (hSn u hu) η hη).trans (le_max_right _ _)⟩

end centNuis

end MLEJets.Bridge
