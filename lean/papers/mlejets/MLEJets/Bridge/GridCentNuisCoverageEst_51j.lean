import MLEJets.Bridge.GridInfoEquicontLoc_51j
import MLEJets.Bridge.GridCentNuisLocal_K51d
import MLEJets.Bridge.GridCoverageEst50f

/-!
# G5: coverage with standard errors from the information at the estimated nuisance, unknown smoothness

Paper: `thm:efficiency`(b) (last sentence: "standard errors from the Fisher information at the estimate are
asymptotically correct"), main-text `thm:grid`(c) (unknown smoothness), `thm:jointbeta` (the joint estimate
`(ϑ̂, η̂)`), on the centred grid model with nuisance `centNuisCov` (any positive norming `Δ` with the envelope system of
the centred envelopes; `Δ = Δ_h(η*)` in the applications).

* **`centNuis_infoEquicontOn_51j`**: `InfoEquicontOn H` (equicontinuity in `η ∈ H` of the normalised information
  `ΔₙIₙ(u,η)Δₙ`, uniformly in `n` large and `‖u‖ ≤ T`), for any atoms; via `infoEquicontOn_of_repN_loc` with the
  joint representation `cnRepJ Cs` (whitening `centNuisRep_whitens`; symbol bounds `centNuisRep_range_near_K` on the
  near set, which contains every ball eventually, `centModel_ball_sub`; `Reg`, (F4) from `cnRepJ_remlSide`; (E)
  `cnRepJ_HE_ball`; (N) `centNuisRep_HN1on_near_K`, `cnRepJ_HNmixOn_near_K`).
* **`centNuis_infoUnifOn_51j`**: `InfoUnifOn H` (`infoUnifOn_of_equicont` with `InfoUnif η` at every `η ∈ H`,
  `centNuis_unif_paper`).
* **`grid_paper_F_unknown_coverage_est_51j`**: for every true `η`, every estimator `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`,
  every `H`-valued nuisance estimate `η̂ₙ` and every coordinate `a`: the information at `(Tₙ, η̂ₙ)` is consistent,
  the standard error `seLoc` at `(Tₙ, η̂ₙ)` is asymptotically correct, `Tₙ,ₐ/se ⇒ N(0,1)`, nominal coverage.

Inputs: Assumption H with the paper's uniform constants (`AssHSU`), `H` convex with nonempty interior
(thm:jointbeta, l.775), Assumption G at `η*` and the grid setting (those of `centNuisS_ingredients`). Nothing else.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section covEst

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 1600000 in
/-- **Equicontinuity in `η ∈ H` of the normalised information of the centred grid model with nuisance**, any
atoms, any norming `Δ` with the envelope system of the centred envelopes. -/
theorem centNuis_infoEquicontOn_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    (A : P3Atoms (p + 2) r (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    ((centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).InfoEquicontOn H := by
  have hH := hHU.toAssHS
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have he0 := cnH_mem hH.η0_mem η0
  obtain ⟨C3, hRS⟩ := cnRepJ_remlSide hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) hHU hDd hDd0 hgrid hES
  obtain ⟨Cb, -, hHE⟩ := cnRepJ_HE_ball hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) hHU hES
  obtain ⟨Cm, hMix⟩ := cnRepJ_HNmixOn_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) 1 zero_le_one
    hHc hHi
  set Cs := max (max C3 Cb) Cm
  have rs := hRS Cs ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c, C, K, hc, hcC, hK0, hrng⟩ := centNuisRep_range_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm 1
    zero_le_one (DrJ := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
    (D2rJ := cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h)
  have hsub : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin (p + 2) → ℝ, ‖u‖ ≤ T →
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 := fun T => by
    filter_upwards [centModel_ball_sub (hH.E _ he0) (hH.F _ he0) hU hUc hx₀ (hH.logScale _ he0) N η0 Δ noise h m
      hΔ hh hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES) T] with n hn u hu
    exact hn (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hu))
  have hsubB : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) T,
      (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1 := fun T =>
    (hsub T).mono fun n hn u hu => hn u (by rw [Metric.mem_closedBall, dist_zero_right] at hu; exact hu)
  have hγ0 : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  refine infoEquicontOn_of_repN_loc
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).infoMatches
    (R := cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)
    (centNuisRep_whitens hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) hHc
    (fun n v η => centNuisRep_r_meas hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm n v η)
    (fun T => ⟨max (Real.exp K * C - 1) (1 - Real.exp (-K) * c), ?_⟩)
    (fun T => ⟨Real.exp (-K) * c, by positivity, ?_⟩)
    rs.reg rs.loc.2.1 (fun T => hHE Cs ((le_max_right _ _).trans (le_max_left _ _)) T) (w := wN γ')
    (fun t => by unfold wN; positivity)
    (fun t => by
      unfold wN
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith))
    (fun T => ?_) (Lη := cnLη hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (fun T => ?_)
  · filter_upwards [hsub T] with n hn u hu η hη x
    obtain ⟨h1, h2⟩ := hrng n u (hn u hu).2 η hη x
    have e : (cnRepJ hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n u η x =
        (centNuisRep hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm (cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
          (cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (cnMe (γ := γ) Δ h Cs) (l2RhoD h)).r n u η x := rfl
    rw [e, abs_le]; constructor
    · have := le_max_right (Real.exp K * C - 1) (1 - Real.exp (-K) * c); linarith
    · have := le_max_left (Real.exp K * C - 1) (1 - Real.exp (-K) * c); linarith
  · filter_upwards [hsub T] with n hn u hu η hη x
    exact (hrng n u (hn u hu).2 η hη x).1
  · obtain ⟨Cn, hCn⟩ := centNuisRep_HN1on_near_K hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm 1 zero_le_one
      (DrJ := cnDr hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm)
      (D2rJ := cnD2r hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h Cs)
    refine ⟨Cn, ?_⟩
    filter_upwards [hCn, hsubB T] with n hn hb u hu x
    exact hn u (hb u hu) x
  · have hm' := hMix Cs (le_max_right _ _)
    filter_upwards [hm', hsubB T] with n hn hb u hu η hη x
    obtain ⟨h1, Lm, h2, h3⟩ := hn u (hb u hu) η hη x
    exact ⟨h1, Lm, h2.mono fun v hv => hb v hv, h3⟩

/-- **`InfoUnifOn H`** for the centred grid model with nuisance: `sup_{‖u‖ ≤ T, η ∈ H}|ΔₙIₙ(u,η)Δₙ - Γₙ(η₀)| → 0`. -/
theorem centNuis_infoUnifOn_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    (A : P3Atoms (p + 2) r (centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    ((centNuisCov hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).InfoUnifOn H :=
  P3Model.infoUnifOn_of_equicont hHU.toAssHS.H_compact
    (fun e he => (centNuis_unif_paper hHU.toAssHS hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES A he).2)
    (centNuis_infoEquicontOn_51j hHU hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES hHc hHi A)

/-- **G5: main-text `thm:grid`(c), unknown smoothness, standard errors from the information at the estimate
`(Tₙ, η̂ₙ)`** (`thm:efficiency`(b), last sentence), centred coordinates, norming `Δ_h(η*)`. Hypotheses: those of
`grid_paper_F_unknown_coverage` (`centNuisS_ingredients`) with Assumption H in the paper's uniform form (`AssHSU`)
and `H` convex with nonempty interior (thm:jointbeta). For every true `η`, every estimator `Tₙ ⇒ N(0,Γ⁻¹)` under
`P_{ϑ₀,η}` (e.g. the one-step estimator of `grid_paper_F_unknown`, or the joint ML estimator of thm:jointbeta under
`P₀`), every nuisance estimate `η̂ₙ` with values in `H` (e.g. the nuisance part of the joint maximiser), and every
coordinate `a`: `P.CoverageAt Γ η T η̂ a` (consistency of `ΔₙIₙ(Tₙ,η̂ₙ)Δₙ`, `seLoc → √(Γ⁻¹)_aa`, `Tₙ,ₐ/se ⇒ N(0,1)`,
nominal coverage). -/
theorem grid_paper_F_unknown_coverage_est_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (hΓ : Γ.PosDef) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    (A : P3Atoms (p + 2) r (centNuisCov hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let P := (centNuisCov hHU.toAssHS hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.toModel A
    P.InfoUnifOn H ∧
    ∀ η (T : ℕ → P.Ω → P3Vec (p + 2)), TendstoInDistribution T atTop id (fun _ => P.QM η)
        (multivariateGaussian 0 Γ⁻¹) → ∀ (ηh : ℕ → P.Ω → P3Vec r), (∀ n ω, ηh n ω ∈ H) → ∀ a : Fin (p + 2),
      P.CoverageAt Γ η T ηh a := by
  intro P
  have hH := hHU.toAssHS
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  have hU1 := centNuis_infoUnifOn_51j hHU hU hUc hx₀ N _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES hHc hHi A
  have hΓn := (centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2
    hΓ A).1
  exact ⟨hU1, fun η T hT ηh hηh a => P3Model.coverageAt_of_est hU1 hΓ hΓn hT hηh a⟩

end covEst

end MLEJets.Bridge
