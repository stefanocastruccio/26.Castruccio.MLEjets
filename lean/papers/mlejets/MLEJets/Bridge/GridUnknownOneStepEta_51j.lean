import MLEJets.Bridge.GridCentNuisCoverageEst_51j
import MLEJets.Bridge.GridCentNuisPcNorm_51h

/-!
# G3 removed from the one-step and coverage clauses at `η* ≠ η₀`

The 51h clauses with the nuisance held at `η* ≠ η₀` (`grid_paper_F_unknown_onestep_norm0_51h`,
`grid_paper_F_unknown_coverage_G0_51h`) were proved in the model normed by `Δ_h(η*)` and needed `hJpos`
(`J_{h,aa}(η*) > 0` at every stage, G3). The paper states them in the norming `Δ_h = Δ_h(η₀)`; here they are proved
directly in a model normed by `Δ_h(ηs)` (`ηs = η₀` for the paper), with the nuisance argument `η*` free, so G is
needed at `ηs` only and no positivity at `η*`:

* **`grid_paper_F_unknown_onestep_eta_51j`**: the one-step estimator at any `η* ∈ H` from any `O_P(1)` pilot computed
  from the grid data, with the exact information at `(ũ, η*)`, is efficient under every `η ∈ H` (uniform score
  expansion and information at `η*`: `centNuis_unif_paper`).
* **`grid_paper_F_unknown_coverage_eta_51j`**: standard errors from the information at `(Tₙ, η*)`, every `η* ∈ H`
  (`grid_paper_F_unknown_coverage_est_51j` with the constant nuisance estimate `η*`).

* **`grid_paper_F_unknown_onestep_eta_whittle_51j`**: the same in the paper's norming `Δ_h(η₀)` with the exact OR the
  Whittle information at `(ũ, η*)` (Whittle: `whittleS_cont` for the slice at `η*`, `AssHS.whittle_eta_sub_tendsto`).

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

section oneStepEta

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid`(c)(b), unknown smoothness, one-step estimator with the nuisance at any `η* ∈ H`, norming
`Δ_h(ηs)`** (the paper's `Δ_h(η₀)` for `ηs = η₀`; then the only Assumption G input is G at `η₀`). For a pilot
`ũ = O_P(1)` under `P₀` computed from the grid data and the exact information `Î = I_h(ũ,η*)`, the one-step estimator
`T = ũ + (ΔÎΔ)⁻¹Δ∇ℓ_h(ũ,η*)` satisfies, for every `η ∈ H`, `T = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and
`T ⇒ N(0,Γ⁻¹)` (when measurable). No positivity hypothesis at `η*`. -/
theorem grid_paper_F_unknown_onestep_eta_51j (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ es ∈ H, ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      Ihat = (fun n ω => P.Info n (ut n ω) es) →
      P.IsOneStep es (centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro D P es hes ut Ihat T hpilot hstat hIh hT η hη
  obtain ⟨hΓ0, -, -, -, hballs, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG.choose_spec
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  obtain ⟨hsc, hinfo⟩ := centNuis_unif_paper hH hU hUc hx₀ N _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES A hes
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hcm := D.isCovModel_toModel A
  have hGa := hcm.toP3IsCovAt.isGaussian.toModel
  have hadm : P.AdmissibleI es ut Ihat := by
    intro i j
    subst hIh
    simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    intro ε hε; simp [hε.ne']
  have hexp0 : P.Expand T P.η0 := P3Model.p3_expand_oneStep_of_unif hGa hc0 hEig hsc hinfo hballs hpilot hadm hT
  have hTs : D.IsStageStat T := by
    intro n ω ω' hω
    have hu := hstat n ω ω' hω
    have hI : Ihat n ω = Ihat n ω' := by subst hIh; simp only [hu]
    have hs := D.isStageStat_score A (fun _ => ut n ω') es n ω ω' hω
    rw [hT n ω, hT n ω', hu, hI]
    simp only at hs
    rw [hs]
  obtain ⟨hMC, hZ, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand T η := D.expand_transfer_stat A hMC.2 hZ
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) hTs hexp0
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓ0 hΓ hm⟩

/-- **Coverage with the information at `(Tₙ, η*)`, any `η* ∈ H`, norming `Δ_h(ηs)`** (`ηs = η₀`: the paper's
norming; no positivity hypothesis at `η*`). -/
theorem grid_paper_F_unknown_coverage_eta_51j (hHU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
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
    ∀ es ∈ H, ∀ η (T : ℕ → P.Ω → P3Vec (p + 2)), TendstoInDistribution T atTop id (fun _ => P.QM η)
        (multivariateGaussian 0 Γ⁻¹) → ∀ a : Fin (p + 2), P.CoverageAt Γ η T (fun _ _ => es) a := by
  intro P es hes η T hT a
  exact (grid_paper_F_unknown_coverage_est_51j hHU hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hG hG2 hΓ hHc hHi A).2 η T hT (fun _ _ => es) (fun _ _ => hes) a

set_option maxHeartbeats 1600000 in
/-- **The one-step estimator at any `η* ∈ H`, paper's norming `Δ_h(η₀)`, exact OR Whittle information**
(`thm:onestep` with `Î ∈ {I_h(ũ,η*), J_h(ũ,η*)}`), Assumption G only at `η₀`, no positivity hypothesis at `η*`.
The Whittle information at `η*` normed by `Δ_h(η₀)` is uniformly close to `Γₙ(η₀)` on `‖u‖ ≤ T`: continuity in `u`
(`whittleS_cont` for the slice at `η*`), `Δ_h(η₀){J_h(η*) - J_h(η₀)}Δ_h(η₀) → 0` (`AssHS.whittle_eta_sub_tendsto`,
`lem:pc-norm`), and the Whittle approximation at `η₀` (`centNuisS_ingredients`). -/
theorem grid_paper_F_unknown_onestep_eta_whittle_51j (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ es (hes : es ∈ H), ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) es) ∨
        Ihat = (fun n ω => (centModel (hH.E es hes) (hH.F es hes) hU hUc hx₀ (hH.logScale es hes) N es
          (centDelta Dd (L η0) x₀ h) noise h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).JwS
            cD n (ut n ω))) →
      P.IsOneStep es (centCalU (hH.E η0 hH.η0_mem) (hH.F η0 hH.η0_mem) hU hUc hx₀ (hH.logScale η0 hH.η0_mem) N η0
        (centDelta Dd (L η0) x₀ h) noise h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD D P es hes ut Ihat T hpilot hstat hIh hT η hη
  obtain ⟨hΓ0, -, -, hJw, hballs, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ A
  have hΔ := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF (hH.F η0 hH.η0_mem) hd hh hh1 htend hΔ hcD (fun n a => rfl) hG0.choose_spec
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n (m n j)).2 ⟨j, rfl⟩
  obtain ⟨hsc, hinfo⟩ := centNuis_unif_paper hH hU hUc hx₀ N _ noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES A hes
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hcm := D.isCovModel_toModel A
  have hGa := hcm.toP3IsCovAt.isGaussian.toModel
  set Ms := centModel (hH.E es hes) (hH.F es hes) hU hUc hx₀ (hH.logScale es hes) N es
    (centDelta Dd (L η0) x₀ h) noise h m hΔ hh hh1 hm with hMs
  set M0 := centModel (hH.E η0 hH.η0_mem) (hH.F η0 hH.η0_mem) hU hUc hx₀ (hH.logScale η0 hH.η0_mem) N η0
    (centDelta Dd (L η0) x₀ h) noise h m hΔ hh hh1 hm with hM0
  -- Whittle information at `η*`: continuity in `u`
  have hW : ∀ T' ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec (p + 2), ‖u‖ ≤ T' → ∀ a b,
      |P3norm (Ms.Δ n) (Ms.JwS cD n u - Ms.JwS cD n 0) a b| ≤ ε := by
    obtain ⟨Cb, -, hLoc⟩ := centModel_localM (hH.E es hes) (hH.F es hes) hU hUc hx₀ (hH.logScale es hes) N es _
      noise h m hΔ hh hh1 hm hDd hDd0 hgrid' hES
    exact P3FoldModelN.whittleS_cont (M := Ms) (Cs := max Cb 1) (cD := cD)
      (le_max_right _ _ |>.trans' zero_le_one) hcD.le (hLoc (fun _ _ => 0))
      (fun n a => (continuous_centEnv (hh n) a).measurable) (fun n a ω => centEnv_nonneg _ a ω)
      (fun n a => (centEnv_bdd (fun j => ((hH.F es hes).order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hES
      (fun n => centModel_dθ_meas (hH.E es hes) (hH.F es hes) hU hUc hx₀ (hH.logScale es hes) N es _ noise h m _ hh
        hh1 hm n)
  -- `lem:pc-norm`: `Δ_h(η₀){J_h(η*) - J_h(η₀)}Δ_h(η₀) → 0`
  have hpc := AssHS.whittle_eta_sub_tendsto hH hU hx₀ hd hh hh1 htend hDd0 hG0 hes
  have e0s : ∀ n, Ms.JwS cD n 0 = p3JmatS h (fun n a => centSym (L es) x₀ (h n) a) cD n := fun n =>
    centModel_JwS_zero (hH.E es hes) (hH.F es hes) hU hUc hx₀ (hH.logScale es hes) N es _ noise h m hΔ hh hh1 hm cD n
  have e00 : ∀ n, M0.JwS cD n 0 = p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n := fun n =>
    centModel_JwS_zero (hH.E η0 hH.η0_mem) (hH.F η0 hH.η0_mem) hU hUc hx₀ (hH.logScale η0 hH.η0_mem) N η0 _ noise h m
      hΔ hh hh1 hm cD n
  have hcv : ∀ (f : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ), Tendsto f atTop (𝓝 0) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ i j, |f n i j| ≤ ε := fun f hf ε hε =>
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have hij : Tendsto (fun n => f n i j) atTop (𝓝 0) := by
        simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf i) j
      exact (hij.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hε)).mono fun n hn => by
        simpa [Real.dist_eq] using hn
  have hadm : P.AdmissibleI es ut Ihat := by
    intro i j
    rcases hIh with rfl | rfl
    · simp only [sub_self, P3norm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
      intro ε hε; simp [hε.ne']
    · refine P3_oP_of_OP_unif (P.QM P.η0) (fun n u => P3norm (P.Δ n) (Ms.JwS cD n u - P.Info n u es) i j)
        ut (fun T' ε hε => ?_) hpilot
      filter_upwards [hW T' (ε / 4) (by positivity), hcv _ hpc (ε / 4) (by positivity),
        hJw 0 (ε / 4) (by positivity), hinfo T' (ε / 4) (by positivity)] with n h1 h2 h3 h4 u hu
      have a1 := abs_le.1 (h1 u hu i j)
      have a2 := abs_le.1 (h2 i j)
      have a3 := abs_le.1 (h3 0 (by simp) i j)
      have a4 := abs_le.1 (h4 u hu i j)
      have e1 : P3norm (Ms.Δ n) (Ms.JwS cD n u - Ms.JwS cD n 0) i j =
          P3norm (P.Δ n) (Ms.JwS cD n u) i j - P3norm (P.Δ n) (Ms.JwS cD n 0) i j := by
        rw [P3norm_sub, Matrix.sub_apply]; rfl
      have e2 : P3norm (centDelta Dd (L η0) x₀ h n)
          (p3JmatS h (fun n a => centSym (L es) x₀ (h n) a) cD n -
            p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) cD n) i j =
          P3norm (P.Δ n) (Ms.JwS cD n 0) i j - P3norm (P.Δ n) (M0.JwS cD n 0) i j := by
        rw [e0s, e00, P3norm_sub, Matrix.sub_apply]; rfl
      rw [e1] at a1
      rw [e2] at a2
      simp only [Matrix.sub_apply] at a3 a4
      have e : P3norm (P.Δ n) (Ms.JwS cD n u - P.Info n u es) i j =
          P3norm (P.Δ n) (Ms.JwS cD n u) i j - P3norm (P.Δ n) (P.Info n u es) i j := by
        rw [P3norm_sub, Matrix.sub_apply]
      rw [e]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hexp0 : P.Expand T P.η0 := P3Model.p3_expand_oneStep_of_unif hGa hc0 hEig hsc hinfo hballs hpilot hadm hT
  have hTs : D.IsStageStat T := by
    intro n ω ω' hω
    have hu := hstat n ω ω' hω
    have hI : Ihat n ω = Ihat n ω' := by rcases hIh with rfl | rfl <;> simp only [hu]
    have hs := D.isStageStat_score A (fun _ => ut n ω') es n ω ω' hω
    rw [hT n ω, hT n ω', hu, hI]
    simp only at hs
    rw [hs]
  obtain ⟨hMC, hZ, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand T η := D.expand_transfer_stat A hMC.2 hZ
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) hTs hexp0
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓ0 hΓ hm⟩

end oneStepEta

end MLEJets.Bridge
