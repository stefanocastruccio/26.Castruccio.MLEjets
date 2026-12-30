import MLEJets.Bridge.GridCentNuisGammaU_51j
import MLEJets.Bridge.GridCentNuisOneStepU_51j
import MLEJets.Bridge.P3CentNuisPaper
import MLEJets.Bridge.P3CentModelULanS

/-!
# The `u = 0` ingredients of `thm:onestep` with nuisance on the unclipped model `centNuisCovU`

`centNuisS_ingredientsU`: the clauses of `centNuisS_ingredients` that the joint theorems use, for `centNuisCovU`
(parameter set `A_h⁻¹U`, K(i) at every `η ∈ H`): `Γₙ(η₀) → Γ` (`P3_thm_lanSU` for the slice at `η*`, transported by
`centNuis_Γn_eqU`), the uniform score expansion and `InfoUnif` at `η*` (`centNuis_unif_paperU`), and at every `η ∈ H`
contiguity, `Zₙ(η) - Zₙ(η₀) → 0`, `Γₙ(η) → Γ`, `Zₙ(η) ⇒ N(0,Γ)` (`centNuis_condsU`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section cnPaperU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The `u = 0` ingredients of the joint theorems on `centNuisCovU`.** Norming `Δ_h(η*)`. -/
theorem centNuisS_ingredientsU (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCovU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) ηs ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif ηs ∧
    ∀ η ∈ H, P3MutContig (fun n => P.Pn n 0 η) (fun n => P.Pn n 0 P.η0) ∧
      TendstoInMeasure (P.QM η) (fun n ω => P.Z n η ω - P.Z n P.η0 ω) atTop 0 ∧
      Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) ∧
      TendstoInDistribution (fun n => P.Z n η) atTop id (fun _ => P.QM η)
        (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro D P
  have hF := hH.F ηs hηs
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨-, hcond⟩ := centNuis_condsU hH hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m hΔpos hh hh1 hm hDd hDd0
    hgrid' hES A
  obtain ⟨hΓs', -, -⟩ := P3_thm_lanSU (hH.E ηs hηs) hF hU hx₀ (hH.logScale ηs hηs) (hKη ηs hηs) hd N ηs noise h m
    hh hh1 hm htend hDm hDd hDd0 hDf hgrid ⟨CG, hCG⟩ hG2 hΓ A
  have hΓs : Tendsto (fun n => P.Γn n ηs) atTop (𝓝 Γ) := hΓs'.congr fun n =>
    (centNuis_Γn_eqU hH hKη hU hx₀ N _ noise h m hΔpos hh hh1 hm A hηs ηs A n).symm
  obtain ⟨-, hΓd, -⟩ := hcond ηs hηs
  have hΓ0 : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := by
    have := hΓs.sub hΓd
    rw [sub_zero] at this
    exact this.congr fun n => sub_sub_cancel _ _
  obtain ⟨hsc, hinfo⟩ := centNuis_unif_paperU hH hKη hU hx₀ N _ noise h m hΔpos hh hh1 hm hDd hDd0 hgrid' hES A hηs
  refine ⟨hΓ0, hsc, hinfo, fun η hη => ?_⟩
  obtain ⟨-, hΓe, hMC, hZe, -, hLAN⟩ := hcond η hη
  have hΓη : Tendsto (fun n => P.Γn n η) atTop (𝓝 Γ) := by
    have := hΓe.add hΓ0
    rw [zero_add] at this
    exact this.congr fun n => sub_add_cancel _ _
  exact ⟨hMC, hZe, hΓη, P.clt_of_LAN hLAN hΓη⟩

end cnPaperU

end MLEJets.Bridge
