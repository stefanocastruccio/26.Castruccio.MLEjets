import MLEJets.Bridge.P3CentC2Cont
import MLEJets.Bridge.P3OneStepL2

/-!
# `thm:onestep` / `prop:uniform` (unknown smoothness, no nuisance): the likelihood ingredients

Paper: `supp/part3.tex`, `thm:onestep`, `prop:uniform` (Assumptions E–G, `r = 0`), proof of `prop:uniform`
(`lem:pc-local` for the centred model, then `thm:lk-main`(b)).

* `centOneStep_ingredients`: for the centred model `centModel` with the paper's norming `Δ_h = diag(J_h)^{-1/2}`
  (`centDelta`), no nuisance, any atoms: `Γₙ → Γ`, `Zₙ ⇝ N(0,Γ)` (`P3_thm_lanS`), the uniform score expansion
  `sup_{|u|≤T}|Δ∇ℓₙ(u) - Zₙ + Γₙu| → 0` (`L2Rep.scoreUnifHS` on the `L²(C_h)` representation, with `LocalM` from
  `centModel_localM_paper`, `NuisCondEigen` at `η₀` from `P3GaussCond0` via `P3IsCovModel.nuisCondEigen_of_gaussCond0`
  and `P3CovData.p3CovD_eq_Dw_toModel`, the `C²` of (E) from `centModel_D2r_contOn`) and the uniform information
  approximation `sup_{|u|≤T}|ΔIₙ(u)Δ - Γₙ| → 0` (`L2Rep.infoField_unif`);
* `P3_thm_onestepS_adm`: the one-step expansion `T = Γₙ⁻¹Zₙ + o_P(1)`, `T ⇒ N(0,Γ⁻¹)`, for any admissible `Î`
  (`P3Model.p3_expand_oneStep_of_unif`; eigenvalue bounds from `Γ ≻ 0`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The likelihood ingredients of `thm:onestep` / `prop:uniform`, unknown smoothness, no nuisance.** Hypotheses
those of `P3_thm_lanS` with `r = 0`: Assumptions E (`hE`), F (`hF`, on a convex open `U ∋ ϑ₀`), G (`hG`, `hG2`, `hΓ`),
the log-scale structure (`hLS`), `d ≥ 1`, the grid `G_h = hℤ^d ∩ D`, `0 < h ≤ 1`, `h → 0`. For the centred model
with the paper's norming and any atoms: `Γₙ → Γ`, `Zₙ ⇝ N(0,Γ)`, the uniform score expansion at `η₀` and the uniform
information approximation at `η₀`. -/
theorem centOneStep_ingredients {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) 0 (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let P := (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.toModel A
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) ∧
    AsymptoticStats.UnifScoreApprox (Ω := fun _ => P.Ω) (fun _ => P.QM P.η0)
      (fun n v ω => WithLp.ofLp (P.score n (WithLp.toLp 2 v) P.η0 ω)) (fun n ω => WithLp.ofLp (P.Z n P.η0 ω))
      (fun n => P.Γn n P.η0) ∧
    P.InfoUnif P.η0 := by
  intro P
  set M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
  obtain ⟨hΓn, -, hclt⟩ := P3_thm_lanS hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hG hG2 hΓ A
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔpos n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔpos n a).le) hES
  obtain ⟨Cb, -, hLoc⟩ := centModel_localM_paper hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hd htend hDd hDd0
    hgrid' ⟨CG, hCG⟩
  set Me : ℕ → Fin (p + 2) → E × Fin 2 → ℝ := fun n a x => max Cb 1 * (centDelta Dd L x₀ h n a *
    P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)
  set R := M.l2Rep M.DrN (M.D2rN (centD2N L x₀ h)) Me (fun _ _ => 0)
  have hLM : R.LocalM := hLoc (fun _ _ => 0)
  have hc := M.toFoldCov.toCovData.isCovModel_toModel A
  have hGa := hc.toP3IsCovAt.isGaussian.toModel
  have hR : R.Reg := M.l2Rep_reg_env (max Cb 1) (fun n a => (continuous_centEnv (hh n) a).measurable)
    (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  have hW : R.WhitensAt hc.cov.Sig M.sqrtW :=
    L2Rep.whitensAt_of_whitensCov (P3FoldCov.l2Rep_whitens (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas)
      (hW := M.sqrtW_unit) (hWW := M.sqrtW_mul))
  have hdv : hc.cov.IsDeriv := M.toFoldCov.toCovData.toCovData_isDeriv
  have h0 := M.p3PaperHyp0L2_of_localM A (max Cb 1) (fun n a => (continuous_centEnv (hh n) a).measurable)
    (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω) hLM
  have hD := P3CovData.p3CovD_eq_Dw_toModel M.toFoldCov.toCovData A
  have hη : NuisCondEigen hc.cov hc.cov.η₀ :=
    hc.nuisCondEigen_of_gaussCond0 hD (p3GaussCond0_of_repMat hc.toP3IsCovAt h0)
  have hc1 : ∀ i j, Tendsto (fun n => hc.cov.info n R.η₀ i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self (hc.cov.info n hc.cov.η₀ i j)).symm
  have hC2 := fun T => centModel_D2r_contOn hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m hΔpos hh
    hh1 hm hΔ0 hΔlog Me (fun _ _ => 0) T
  have hscore := p3ScoreCubeWithin_of_exper hc hD (ηs := P.η0)
    (L2Rep.scoreUnifHS hc.cov.isCovExper_toExper hdv hW hLM hR hC2 hη hc1).toWithin
  refine ⟨hΓn, hclt, hscore.unifScoreApprox hGa, ?_⟩
  intro T' ε hε
  filter_upwards [L2Rep.infoField_unif hdv hW hLM hR hc1 T' ε hε] with n hn u hu i j
  change |(P3norm ((M.toFoldCov.toCovData.toModel A).Δ n) ((M.toFoldCov.toCovData.toModel A).Info n u P.η0) -
    (M.toFoldCov.toCovData.toModel A).Γn n P.η0) i j| ≤ ε
  rw [hc.infoMatches n u P.η0, hc.Γn_eq_info n P.η0]
  exact hn u.ofLp ((norm_le_norm_toLp u.ofLp).trans (by simpa using hu)) i j

/-- **`thm:onestep` (unknown smoothness, no nuisance) for an admissible `Î`.** Hypotheses those of `P3_thm_lanS`
with `r = 0`. For any `𝒰ₙ` containing every ball eventually, a pilot `ũ = Δₙ⁻¹(ϑ̃^c-ϑ₀^c) = O_P(1)` under `P₀`, any
`Î` with `Δₙ(Î - Iₙ(ũ))Δₙ → 0` in probability, the one-step estimator `T = ũ + (ΔÎΔ)⁻¹Δ∇ℓₙ(ũ)` (`T = ũ` if
`ũ ∉ 𝒰ₙ` or `Î` singular) satisfies `T = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `T ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_onestepS_adm {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec 0) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) 0 (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let P := (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.toModel A
    ∀ (calU : ℕ → Set (P3Vec (p + 2))), (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec (p + 2)) T ⊆ calU n) →
      ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
        (T : ℕ → P.Ω → P3Vec (p + 2)),
        P3OP (P.QM P.η0) ut → P.AdmissibleI P.η0 ut Ihat → P.IsOneStep P.η0 calU ut Ihat T →
        P.Expand T P.η0 ∧ ((∀ n, AEMeasurable (T n) (P.QM P.η0)) →
          TendstoInDistribution T atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro P calU hballs ut Ihat T hpilot hadm hT
  obtain ⟨hΓn, hclt, hs, hinfo⟩ := centOneStep_ingredients hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hG hG2 hΓ A
  have hc := (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.isCovModel_toModel A
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto hΓn hΓ
  have hexp := P3Model.p3_expand_oneStep_of_unif hc.toP3IsCovAt.isGaussian.toModel hc0 hEig hs hinfo hballs hpilot
    hadm hT
  exact ⟨hexp, fun hmeas => P.asN_of_expand hexp hclt hΓn hΓ hmeas⟩

end MLEJets.Bridge
