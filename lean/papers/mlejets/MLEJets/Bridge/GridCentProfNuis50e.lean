import MLEJets.Bridge.GridCentProfU50e
import MLEJets.Bridge.GridMaternClause4Nuis

/-!
# `thm:grid`, unknown smoothness, profile ML with a nuisance: transfer to every true nuisance

`centNuis_globalmle_transfer_prof`: the profile-ML counterpart of `centNuis_globalmle_transfer` (`GridMaternClause4Nuis`)
and of `centNuis_globalmle_transfer_reml`: for the profile criterion of the unclipped centred model at `η* ∈ H`
(regressors `Xₙ`, contrasts `Aₙ`), every maximiser
over `Θ` that is a statistic of the stage-`n` grid data satisfies, for every `η ∈ H`, `ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under
`P_{ϑ₀,η}` and `ûₙ ⇒ N(0,Γ⁻¹)` there (norming `Δ_h(η*)`). Proof: that of `centNuis_globalmle_transfer` with
`grid_paper_globalmle_unknown_box_prof` in place of `grid_paper_globalmle_unknown_box`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section transfer

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 3200000 in
/-- **`thm:grid` clause 4 for profile ML (unknown smoothness) with a nuisance, general model** (profile counterpart of
`centNuis_globalmle_transfer`: the profile theorem at `η*`, `grid_paper_globalmle_unknown_box_prof`, then the same
change of `Γₙ` and `cor:adaptive`(b); hypotheses of `centNuis_globalmle_transfer` plus the regressors/contrasts).
Original docstring: **`thm:grid` clause 4 (unknown smoothness, global ML) with a nuisance, general model** (`thm:globalmle` with
`H₁ = {η*}`, proof of the paper: the theorem at `η*`, the change of `Γₙ`, `cor:adaptive`(b)). Hypotheses:
Assumption H (`hH`: `ass:H`(i) on `U × H'`, E–F at every `η ∈ H`), `ass:K`(i) at `η*` (`hK`), Assumption G at `η*`
(`hG`, `hG2`, `hΓ`), `ass:K`(ii)–(iii) at `η*` on `Θ` (`hband`, `hKiii`), `Θ ⊆ U` compact convex neighbourhood of
`ϑ₀`, the grid setting. For every maximiser `ûₙ` over `Θ` of the likelihood of the model at `η*` that is a statistic
of the stage-`n` data, and every `η ∈ H`: `ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable,
`ûₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (`P` the nuisance model `centNuisCov`, norming `Δ_h(η*)`). -/
theorem centNuis_globalmle_transfer_prof (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H) (hK : centAssKi (L ηs) U γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U)
    (hband : centBandK (L ηs) x₀ Θ h) (hKiii : centKiii (L ηs) x₀ Θ h (centDelta Dd (L ηs) x₀ h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) Cs
          (A0.withReml (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
            (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData Ac
            (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))))
      let Dm := meanDataOfSpan (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1
        hm (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData X hX Ac hspan hk
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax (p3Lpr (M := Ps) Dm) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh →
        D.IsStageStat uh →
        ∀ η ∈ H, P.Expand uh η ∧ ((∀ n, AEMeasurable (fun ω : P.Ω => uh n ω) (P.QM η)) →
          TendstoInDistribution (fun n (ω : P.Ω) => uh n ω) atTop id (fun _ => P.QM η)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro D P
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  obtain ⟨Cs, hC⟩ := grid_paper_globalmle_unknown_box_prof (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀
    (hH.logScale ηs hηs) hK hd N hN ηs h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ hΘc hΘv hΘn hΘU
    hband hKiii nobs X hX Ac hspan hk
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps Dm uh eh hmax hs η hη
  have hexpS := ((hC A0).2 uh eh hmax).1
  -- the expansion of clause 4, read in the nuisance model at `η*`
  have e1 := centNuisCov_QM_eq hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hK ηs A
    (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm hΔ Cs
      (A0.withReml (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
        hΔ).toFoldCov.toCovData.toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))))
  have e2 : (fun n (ω : ∀ k, Fin (N k) → ℝ) => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) =
      fun n ω => uh n ω - P3act (Ps.Γn n Ps.η0)⁻¹ (Ps.Z n Ps.η0 ω) := by
    funext n ω
    rw [show P.Γn n ηs = Ps.Γn n Ps.η0 from centNuisCov_Γn_eq hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hK ηs A
      (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm hΔ Cs
      (A0.withReml (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
        hΔ).toFoldCov.toCovData.toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) n,
      show P.Z n ηs ω = Ps.Z n Ps.η0 ω from centNuisCov_Z_eq hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hK ηs A
      (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm hΔ Cs
      (A0.withReml (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
        hΔ).toFoldCov.toCovData.toCovData Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)))) n ω]
  have hT1 : TendstoInMeasure (α := ∀ k, Fin (N k) → ℝ) (P.QM ηs)
      (fun n ω => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) atTop 0 := by
    rw [show (P.QM ηs : Measure (∀ k, Fin (N k) → ℝ)) = Ps.QM Ps.η0 from e1, e2]
    exact hexpS
  -- change of `Γₙ(η*)⁻¹` to `Γₙ(η₀)⁻¹` (`O_P(1)` score under `P_{ϑ₀,η*}`)
  obtain ⟨hMCs, hZs, hΓs, hclts⟩ := hcondH ηs hηs
  have hOP : P3OP (P.QM ηs) (fun n => P.Z n ηs) := p3OP_of_tendstoInDistribution hclts
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hA : Tendsto (fun n => ‖P3act (P.Γn n ηs)⁻¹ - P3act (P.Γn n P.η0)⁻¹‖) atTop (𝓝 0) := by
    have h1 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓs hdet)
    have h2 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓ0 hdet)
    have := (h1.sub h2).norm
    simpa using this
  have hT2 : P.Expand uh ηs := by
    have hsum := tendstoInMeasure_add_zero hT1 (tendstoInMeasure_clm_of_OP hA hOP)
    unfold P3Model.Expand
    refine hsum.congr_left (fun n => ae_of_all _ fun ω => ?_)
    exact sub_add_sub_cancel _ _ _
  -- `cor:adaptive`(b): transfer to `P_{ϑ₀,η}`
  obtain ⟨c0, C0, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hK' : ∀ᶠ n in atTop, ∀ v, ‖P3act ((D.toModel A).Γn n D.η0)⁻¹ v‖ ≤ c0⁻¹ * ‖v‖ :=
    hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v
  obtain ⟨hMC, hZη, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand uh η := D.expand_transfer_stat_from A hMCs.1 hZs hMC.2 hZη hK' hs hT2
  exact ⟨hexp, fun hm' => P.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩



end transfer

end MLEJets.Bridge
