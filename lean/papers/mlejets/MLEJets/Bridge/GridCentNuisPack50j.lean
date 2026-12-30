import MLEJets.Bridge.GridCentNuisEtaDeriv50j
import MLEJets.Bridge.GridCentNuisJF50j

/-!
# The `L²` (N)-package of `cnRepJ` on the near set × `H` (first order)

The conclusion of `P3AllMatchesL2.nuis` for the joint representation `cnRepJ Cs` on the near set
`{ϑ₀ + Δₙu ∈ Θ'ₙ, |Δ_ββu_β|log(1/h) ≤ 1}` and the nuisance set `H`, with `w' = wN γ'`:
(F5) `HF5`, the tail condition `HW`, `RegEnv`, `BddOn` and the first-order (N) bound `HN1on`
(**`cnRepJ_nuisPack`**). Paper's assumptions only (Assumption H(i), Assumptions E–F at `η₀`, grid design in a bounded
`D` with `|D̄| > 0`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Topology Filter MeasureTheory MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {r d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section nuisPack

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **`BddOn`** for the joint representation `centNuisRep` on the near region × `H`. -/
theorem centNuisRep_bddOn_near_K (Knear : ℝ) (hKnear : 0 ≤ Knear)
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)}
    (h𝒰 : ∀ n, ∀ u ∈ 𝒰 n, |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear) :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).BddOn 𝒰 H := by
  obtain ⟨c, C, K, hc, hcC, hK0, hr⟩ := centNuisRep_range_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear
    (DrJ := DrJ) (D2rJ := D2rJ) (MeJ := MeJ) (ρJ := ρJ)
  refine Eventually.of_forall fun n u hu η hη => ⟨|Real.exp K * C| + |Real.exp (-K) * c| + 1,
    ⟨centNuisRep_r_meas hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n u η, ae_of_all _ fun x => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hr n u (h𝒰 n u hu) η hη x
  rw [abs_le]
  constructor <;> cases abs_cases (Real.exp K * C) <;> cases abs_cases (Real.exp (-K) * c) <;> linarith

/-- **`BddOn`** for the joint representation `centNuisRep` on the near region × `H`. -/
theorem centNuisRep_bddOn_near
    {DrJ : ℕ → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {D2rJ : ℕ → Fin (p + 2) → (Fin (p + 2) → ℝ) → P3Vec r → E × Fin 2 → ((Fin (p + 2) → ℝ) →L[ℝ] ℝ)}
    {MeJ : ℕ → Fin (p + 2) → E × Fin 2 → ℝ} {ρJ : ℕ → E × Fin 2 → ℝ} {𝒰 : ℕ → Set (Fin (p + 2) → ℝ)}
    (h𝒰 : ∀ n, ∀ u ∈ 𝒰 n, |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1) :
    (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm DrJ D2rJ MeJ ρJ).BddOn 𝒰 H := by
  apply centNuisRep_bddOn_near_K (Knear := 1) (hKnear := zero_le_one)
  assumption

open Real Topology Filter MeasureTheory Matrix MLEJets.Partials19b GaussianLean GaussianLean.Skeleton
  GaussianLean.L2Compression GaussianLean.Poisson GaussianLean.TaperGrid GaussianLean.L2CosSin in
open scoped Matrix.Norms.L2Operator in
/-- **The (N)-package of `cnRepJ` on the near set × `H`** (the conclusion of `P3AllMatchesL2.nuis`). -/
theorem cnRepJ_nuisPack_K (Knear : ℝ) (hKnear : 0 ≤ Knear) {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs : ℝ) :
    ∃ C₀ : ℝ, (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF5 C₀ d ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HW (wN γ') ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegEnv (wN γ') ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).BddOn
        (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear}) H ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HN1on (wN γ')
        (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ Knear}) H := by
  set R := cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs
  have hν : R.ν = fun n => csMeas (volume.restrict (Ch (h n) : Set E)) := rfl
  have hρ : R.ρ = l2RhoD h := rfl
  have he := cnH_mem hH.η0_mem η0
  obtain ⟨C₁, hC₁, hchr⟩ := centModel_chrW (hH.E _ he) (hH.F _ he) hU hUc hx₀ (hH.logScale _ he) N η0 Δ noise
    h m hΔ hh hh1 hm hDd hDd0 hgrid
  obtain ⟨C₀, h5⟩ := l2Std_hF5 hh hν hρ hC₁ fun n x => by
    show chrW ((cnRepS hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Cs (γ := γ)).φ n) x ≤ C₁
    unfold cnRepS centSlice
    exact hchr _ _ _ _ n x
  have hγ2 : (d : ℝ) < 2 * γ' := by have := hH.γ'_gt; linarith
  refine ⟨C₀, h5, l2Std_hW hh hν hρ hγ2, ?_, ?_, ?_⟩
  · have hρm : ∀ n, Measurable (R.ρ n) := fun n => measurable_l2RhoD h n
    have hF := hH.F _ he
    refine ⟨hρm, fun n => ((measurable_const.add (hρm n).abs).pow_const (-γ')).aestronglyMeasurable,
      fun n a => (measurable_const.mul (measurable_const.mul ((continuous_centEnv (hh n) a).measurable.comp
        ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable,
      Eventually.of_forall fun n a => ?_⟩
    obtain ⟨B, hB⟩ := centEnv_bdd (d := d) (fun j => (hF.order j).1) (hh n) (hh1 n)
    refine ⟨|Cs| * (Δ n a * B), fun x => ?_⟩
    show Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) ≤ _
    have hΔ0 := (hΔ n a).le
    have h0 := centEnv_nonneg (γ := γ) (h n) a (WithLp.ofLp x.1)
    calc Cs * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1))
        ≤ |Cs| * (Δ n a * centEnv γ (h n) a (WithLp.ofLp x.1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hΔ0 h0)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB a _) hΔ0) (abs_nonneg _)
  · exact centNuisRep_bddOn_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear fun n u hu => hu.2
  · exact centNuisRep_HN1on_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm Knear hKnear

/-- **The (N)-package of `cnRepJ` on the near set × `H`** (the conclusion of `P3AllMatchesL2.nuis`). -/
theorem cnRepJ_nuisPack {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) (Cs : ℝ) :
    ∃ C₀ : ℝ, (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HF5 C₀ d ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HW (wN γ') ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).RegEnv (wN γ') ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).BddOn
        (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) H ∧
      (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).HN1on (wN γ')
        (fun n => {u | (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
          (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
          |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1}) H := by
  apply cnRepJ_nuisPack_K (Knear := 1) (hKnear := zero_le_one) <;> assumption

end nuisPack

end MLEJets.Bridge
