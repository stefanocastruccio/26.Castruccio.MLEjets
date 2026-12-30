import MLEJets.Bridge.GridCentNuisBoxUR_51j
import MLEJets.Bridge.GridCentNuisCoverageJoint_51j

/-!
# G5 on the unclipped centred nuisance model: coverage with SEs from the information at the estimate

Re-run of `GridCentNuisCoverageEst_51j` on `centNuisCovU` (parameter set `A_h⁻¹U`, K(i) at every `η ∈ H`):
`centNuisU_infoEquicontOn_51j`, `centNuisU_infoUnifOn_51j`, `grid_paper_F_unknown_coverage_est_U_51j` (for every
true `η`, every estimator `Tₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`, every `H`-valued `η̂ₙ`: `P.CoverageAt Γ η T η̂ a`), and
**`centNuis_jointbeta{,_reml,_prof}_box_paper_U_coverage_51j`**: coverage at the joint estimate `(ϑ̂, η̂)` of
`centNuis_jointbeta{,_reml,_prof}_box_paper_U_51j` (no `hball`; non-paper input G2 only).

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

section covEstU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 1600000 in
/-- **Equicontinuity in `η ∈ H` of the normalised information of the centred grid model with nuisance**, any
atoms, any norming `Δ` with the envelope system of the centred envelopes. -/
theorem centNuisU_infoEquicontOn_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    (A : P3Atoms (p + 2) r (centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    ((centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).InfoEquicontOn H := by
  have hH := hHU.toAssHS
  have hΔ0 : ∀ n a, 0 ≤ Δ n a := fun n a => (hΔ n a).le
  have he0 := cnH_mem hH.η0_mem η0
  obtain ⟨C3, hRS⟩ := cnRepJ_remlSideU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) hHU hDd hDd0 hgrid hES
  obtain ⟨Cb, -, hHE⟩ := cnRepJ_HE_ballU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) hHU hES
  obtain ⟨Cm, hMix⟩ := cnRepJ_HNmixOn_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) 1 zero_le_one
    hUc hHc hHi
  set Cs := max (max C3 Cb) Cm
  have rs := hRS Cs ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨c, C, K, hc, hcC, hK0, hrng⟩ := centNuisRep_range_nearU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm 1
    zero_le_one (DrJ := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
    (D2rJ := cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h Cs) (ρJ := l2RhoD h)
  have hsub : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u : Fin (p + 2) → ℝ, ‖u‖ ≤ T →
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
      (|Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1) := fun T => by
    filter_upwards [centModelU_ball_sub (hH.E _ he0) (hH.F _ he0) hU hx₀ (hH.logScale _ he0) (hKη _ he0) N η0 Δ noise h m
      hΔ hh hh1 hm (centDelta_tendsto_zero hΔ0 hES) (centDelta_log_tendsto_zero hh hh1 hΔ0 hES) T] with n hn u hu
    obtain ⟨h1, h2, h3⟩ := hn (Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hu))
    exact ⟨h1, h2, h3⟩
  have hsubB : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) T,
      (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).pt n (WithLp.toLp 2 u) ∈
        (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η0).Θ' n ∧
      (|Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| < cmEps d x₀ / 2 ∧
      |Δ n (Fin.succ (Fin.last p)) * u (Fin.succ (Fin.last p))| * Real.log (1 / h n) ≤ 1) := fun T =>
    (hsub T).mono fun n hn u hu => hn u (by rw [Metric.mem_closedBall, dist_zero_right] at hu; exact hu)
  have hγ0 : 0 ≤ γ' := by
    have := hH.γ'_gt; have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  refine infoEquicontOn_of_repN_loc
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.isCovModel_toModel A).infoMatches
    (R := cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs)
    (centNuisRep_whitensU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) hHc
    (fun n v η => centNuisRep_r_measU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n v η)
    (fun T => ⟨max (Real.exp K * C - 1) (1 - Real.exp (-K) * c), ?_⟩)
    (fun T => ⟨Real.exp (-K) * c, by positivity, ?_⟩)
    rs.reg rs.loc.2.1 (fun T => hHE Cs ((le_max_right _ _).trans (le_max_left _ _)) T) (w := wN γ')
    (fun t => by unfold wN; positivity)
    (fun t => by
      unfold wN
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith))
    (fun T => ?_) (Lη := cnLηU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (fun T => ?_)
  · filter_upwards [hsub T] with n hn u hu η hη x
    obtain ⟨h1, h2⟩ := hrng n u (hn u hu).2.1 (hn u hu).2.2 η hη x
    have e : (cnRepJU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (γ := γ) Cs).r n u η x =
        (centNuisRepU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm (cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
          (cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (cnMe (γ := γ) Δ h Cs) (l2RhoD h)).r n u η x := rfl
    rw [e, abs_le]; constructor
    · have := le_max_right (Real.exp K * C - 1) (1 - Real.exp (-K) * c); linarith
    · have := le_max_left (Real.exp K * C - 1) (1 - Real.exp (-K) * c); linarith
  · filter_upwards [hsub T] with n hn u hu η hη x
    exact (hrng n u (hn u hu).2.1 (hn u hu).2.2 η hη x).1
  · obtain ⟨Cn, hCn⟩ := centNuisRep_HN1on_near_KU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm 1 zero_le_one
      (DrJ := cnDrU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm)
      (D2rJ := cnD2rU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm) (MeJ := cnMe (γ := γ) Δ h Cs)
    refine ⟨Cn, ?_⟩
    filter_upwards [hCn, hsubB T] with n hn hb u hu x
    exact hn u (hb u hu) x
  · have hm' := hMix Cs (le_max_right _ _)
    filter_upwards [hm', hsubB T] with n hn hb u hu η hη x
    obtain ⟨h1, Lm, h2, h3⟩ := hn u (hb u hu) η hη x
    exact ⟨h1, Lm, h2.mono fun v hv => hb v hv, h3⟩

/-- **`InfoUnifOn H`** for the centred grid model with nuisance: `sup_{‖u‖ ≤ T, η ∈ H}|ΔₙIₙ(u,η)Δₙ - Γₙ(η₀)| → 0`. -/
theorem centNuisU_infoUnifOn_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))
    {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • zE (m n j) ∈ Dd) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) Aex)
    (hHc : Convex ℝ H) (hHi : (interior H).Nonempty)
    (A : P3Atoms (p + 2) r (centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N) :
    ((centNuisCovU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).InfoUnifOn H :=
  P3Model.infoUnifOn_of_equicont hHU.toAssHS.H_compact
    (fun e he => (centNuis_unif_paperU hHU.toAssHS hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES A he).2)
    (centNuisU_infoEquicontOn_51j hHU hKη hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hDd hDd0 hgrid hES hHc hHi A)

/-- **G5: main-text `thm:grid`(c), unknown smoothness, standard errors from the information at the estimate
`(Tₙ, η̂ₙ)`** (`thm:efficiency`(b), last sentence), centred coordinates, norming `Δ_h(η*)`. Hypotheses: those of
`grid_paper_F_unknown_coverage` (`centNuisS_ingredients`) with Assumption H in the paper's uniform form (`AssHSU`)
and `H` convex with nonempty interior (thm:jointbeta). For every true `η`, every estimator `Tₙ ⇒ N(0,Γ⁻¹)` under
`P_{ϑ₀,η}` (e.g. the one-step estimator of `grid_paper_F_unknown`, or the joint ML estimator of thm:jointbeta under
`P₀`), every nuisance estimate `η̂ₙ` with values in `H` (e.g. the nuisance part of the joint maximiser), and every
coordinate `a`: `P.CoverageAt Γ η T η̂ a` (consistency of `ΔₙIₙ(Tₙ,η̂ₙ)Δₙ`, `seLoc → √(Γ⁻¹)_aa`, `Tₙ,ₐ/se ⇒ N(0,1)`,
nominal coverage). -/
theorem grid_paper_F_unknown_coverage_est_U_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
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
    (A : P3Atoms (p + 2) r (centNuisCovU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hHU.toAssHS.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let P := (centNuisCovU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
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
  have hU1 := centNuisU_infoUnifOn_51j hHU hKη hU hUc hx₀ N _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES hHc hHi A
  have hΓn := (centNuisS_ingredientsU hH hKη hU hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2
    hΓ A).1
  exact ⟨hU1, fun η T hT ηh hηh a => P3Model.coverageAt_of_est hU1 hΓ hΓn hT hηh a⟩

end covEstU

section covJointU

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN C2 : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **G5 at the joint estimate `(ϑ̂, η̂)`** (maximiser of the true likelihood over `Θb × H₁`, every closed nonempty
`H₁ ⊆ H`), the paper's norming, **no `hball`**: under `P₀` the information at `(ûₙ, η̂ₙ)` is consistent, the standard
errors are asymptotically correct and the intervals have nominal coverage. Non-paper input: G2 (`hKunifEta`) only. -/
theorem centNuis_jointbeta_box_paper_U_coverage_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) r N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).toModel
      (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A0)
    let Lik := centNuisLikU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_box_paper_U_51j hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hcl hne => ?_⟩
  intro M Lik uh eh hmax hmeas a
  have hD := (hT Cr hCr A0 nobs H1 hH1 hcl hne uh eh hmax).2 hmeas
  exact (grid_paper_F_unknown_coverage_est_U_51j hHU hKη hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hHU.toAssHS.η0_mem hG0 hG2 hΓ hHc hHi _).2 _ uh hD eh (fun n ω => hH1 (hmax n ω).2.1) a

set_option maxHeartbeats 6400000 in
/-- **G5 at the joint estimate `(ϑ̂, η̂)`** (maximiser of the true REML criterion over `Θb × H₁`, every closed nonempty
`H₁ ⊆ H`), the paper's norming, **no `hball`**: under `P₀` the information at `(ûₙ, η̂ₙ)` is consistent, the standard
errors are asymptotically correct and the intervals have nominal coverage. Non-paper input: G2 (`hKunifEta`) only. -/
theorem centNuis_jointbeta_reml_box_paper_U_coverage_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLremlU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_reml_box_paper_U_51j hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hne => ?_⟩
  intro M Lik uh eh hmax hmeas a
  have hD := (hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hne uh eh hmax).2 hmeas
  exact (grid_paper_F_unknown_coverage_est_U_51j hHU hKη hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hHU.toAssHS.η0_mem hG0 hG2 hΓ hHc hHi _).2 _ uh hD eh (fun n ω => hH1 (hmax n ω).2.1) a

set_option maxHeartbeats 6400000 in
/-- **G5 at the joint estimate `(ϑ̂, η̂)`** (maximiser of the true profile criterion over `Θb × H₁`, every closed nonempty
`H₁ ⊆ H`), the paper's norming, **no `hball`**: under `P₀` the information at `(ûₙ, η̂ₙ)` is consistent, the standard
errors are asymptotically correct and the intervals have nominal coverage. Non-paper input: G2 (`hKunifEta`) only. -/
theorem centNuis_jointbeta_prof_box_paper_U_coverage_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hKunifEta : ∃ Cg : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, Partials19b.gradNorm (L e x) ω ≤ Cg * Partials19b.wEnv 1 ω)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A00 : P3Atoms (p + 2) r N)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
    (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)), H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let M := (centNuisDU hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0).remlModel (cnJAtoms_KU 2 hHU.toAssHS hKη hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHU.toAssHS.η0_mem hG0 Cr Cn A00) X hX Ac hspan hk
    let Lik := centNuisLprU hHU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m (centDelta_pos (hHU.toAssHS.F η0 hHU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm X hX Ac hspan hk
    ∀ uh eh, M.IsMax Lik (centU x₀ Θb h (centDelta Dd (L η0) x₀ h)) H1 uh eh →
      (∀ n, AEMeasurable (uh n) (M.QM M.η0)) → ∀ a : Fin (p + 2), M.CoverageAt Γ M.η0 uh eh a := by
  obtain ⟨C₀, Cn, hT⟩ := centNuis_jointbeta_prof_box_paper_U_51j hHU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hG2 hΓ hKη hKunifEta hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε
  refine ⟨C₀, Cn, fun Cr hCr A00 r₀ k X hX Ac hspan hk nobs H1 hH1 hcl hne => ?_⟩
  intro M Lik uh eh hmax hmeas a
  have hD := (hT Cr hCr A00 X hX Ac hspan hk nobs H1 hH1 hcl hne uh eh hmax).2 hmeas
  exact (grid_paper_F_unknown_coverage_est_U_51j hHU hKη hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hHU.toAssHS.η0_mem hG0 hG2 hΓ hHc hHi _).2 _ uh hD eh (fun n ω => hH1 (hmax n ω).2.1) a

end covJointU

end MLEJets.Bridge
