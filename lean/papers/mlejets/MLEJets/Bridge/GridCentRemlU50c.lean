import MLEJets.Bridge.GridRemlFar50c
import MLEJets.Bridge.GridCentGlobalMLEU

/-!
# `thm:grid`, unknown smoothness: REML on the paper's box (centred model)

`thm:grid` says that `thm:efficiency` applies on grids, including `thm:efficiency`(c) for REML with an unknown mean
linear in known covariates; with the smoothness unknown this is in centred coordinates. Here, for the unclipped
centred grid model `cgMU` of `grid_paper_globalmle_unknown_box` (nuisance at its true value):

* `cgRU_remlSide`: `L2RemlSide` for the `L²` representation `cgRU` of the centred grid (`IntSymb`, Christoffel
  bound, `Reg`, measurability, `LocalM`), for `C_s ≥ max(C_b, 1)`.
* **`grid_paper_globalmle_unknown_box_reml`**: hypotheses of `grid_paper_globalmle_unknown_box` plus `r₀` linearly
  independent regressors `Xₙ` and contrasts `Aₙ` spanning `{v : Xₙᵀv = 0}`. For the model whose REML criterion is the
  contrast log-likelihood ratio, the criterion does not see a mean `Xₙξ`, and every maximiser of it over `centU Θ`
  satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `ûₙ ⇒ N(0, Γ⁻¹)`. Proof: `P3_thm_globalmle_reml_lan_dN` with
  the near-region inputs of `grid_paper_globalmle_unknown_box`, the `L²` links of `P3CentModelUDTriple`,
  `cgRU_remlSide`, and the REML far bound from the far link `cgFarLinkU` (`P3GridFarLinkN.farBound_reml`, through
  `cor_far_grid_a_contrast`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson GaussianLean.L2Compression MLEJets.Partials19b GaussianLean.Density

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section CentU

variable {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
  (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
  (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ)
  (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
  (hm : ∀ n, Function.Injective (m n)) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a)

/-- **`L2RemlSide` for the centred grid representation** `cgRU`, for every `C_s ≥ max(C_b, 1)`. -/
theorem cgRU_remlSide (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hgrid : ∀ n j, h n • GaussianLean.Poisson.zE (m n j) ∈ Dd)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ Cs : ℝ, max Cb 1 ≤ Cs →
      L2RemlSide (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs) := by
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨Cb, hCb, hLoc⟩ := centModelU_localM_Cs hE hF hU hx₀ hLS hK N η0 (centDelta Dd L x₀ h) noise h m hΔ hh hh1
    hm hDd hDd0 hgrid (centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔ hcD (fun n a => rfl) hCG)
  refine ⟨Cb, hCb, fun Cs hCs => ?_⟩
  set M := cgMU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ with hMdef
  set R := cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs with hRdef
  have hMm : ∀ (n : ℕ) (a : Fin (p + 2)), Measurable (fun ω : Fin d → ℝ => centEnv γ (h n) a ω) :=
    fun n a => (continuous_centEnv (hh n) a).measurable
  have hReg : R.Reg := M.l2Rep_reg_env Cs hMm (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
  obtain ⟨c0, C0, hc0, -, hb⟩ := hE.bounds
  obtain ⟨Aω, hAω, hg⟩ := hasFDerivAt_f0 hF
  have hf0 : ∀ n, M.fθ n M.ϑ0 = fun ω => Real.exp (L x₀ ω) := fun n => by
    funext ω
    show Real.exp (L (cent x₀.2.2 (h n) (ofJet x₀)) ω) = _
    rw [cent_ofJet]
  obtain ⟨C₀, hC₀, hchr⟩ := M.l2Rep_chrW_bounded hf0 hc0 (s := 2 * x₀.2.2)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).1)
    (fun η => by rw [← eNorm_eq_norm_toLp, ← neg_mul]; exact (hb η).2) (by linarith [hE.decay])
    hDd hDd0 hgrid hAω (fun η => (hg η).1) (fun η => (hg η).2.2)
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) := fun n a =>
    (measurable_const.mul (measurable_const.mul
      ((hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable
  exact
    { intR := fun n u η => P3FoldCov.l2Rep_intSymb (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas)
        (hW := M.sqrtW_unit) (hWW := M.sqrtW_mul) n u η
      chr := ⟨C₀, Eventually.of_forall fun n x => hchr _ _ _ _ n x⟩
      reg := hReg
      Mm := hMm'
      dm := fun n a u => (cgRU_Dr_meas hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs n u R.η₀
        (Pi.single a 1)).aestronglyMeasurable
      loc := hLoc Cs hCs _ }

end CentU

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, REML, on the paper's box** (`Θ ⊆ U`, no clipping; nuisance at its true value):
see the module docstring. Hypotheses: those of `grid_paper_globalmle_unknown_box`, plus regressors `Xₙ` (injective)
and contrasts `Aₙ` (`kₙ + r₀ = Nₙ`) spanning `ker Xₙᵀ`. -/
theorem grid_paper_globalmle_unknown_box_reml {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (η0 : P3Vec r) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U)
    (hband : centBandK L x₀ Θ h) (hKiii : centKiii L x₀ Θ h (centDelta Dd L x₀ h))
    (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n) :
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Mc := cgMU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG)
      let A' := A0.withReml Mc.toFoldCov.toCovData.toCovData Ac
        (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
      let P := Mc.toFoldCov.toCovData.toModel
        (cgAU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm (centDelta_pos hF hd hh hh1 hDd0 hG) Cs A')
      (∀ n u η (y : Fin (N n) → ℝ) (ξ : Fin r₀ → ℝ), A'.Lreml n u η (y + X n *ᵥ ξ) = A'.Lreml n u η y) ∧
      ∀ uh eh, P.IsMax P.Lreml (centU x₀ Θ h (centDelta Dd L x₀ h)) {P.η0} uh eh → P.Expand uh P.η0 ∧
        ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
          TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (multivariateGaussian 0 Γ⁻¹)) := by
  have hΔ : ∀ n a, 0 < centDelta Dd L x₀ h n a := centDelta_pos hF hd hh hh1 hDd0 hG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hx₀Θ : x₀ ∈ Θ := mem_of_mem_nhds hΘn
  have hDint : (interior Dd).Nonempty := interior_nonempty_of_volume hDd0 hDf
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  obtain ⟨Cb1, -, hGlob⟩ := centHypGlobalVerifU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ rfl hN hd htend
    hDd hDd0 hgrid' hG (Θ' := U) subset_rfl nobs hΓ
  obtain ⟨Cb2, -, hLoc⟩ := P3_lem_pc_local_S_CsU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ rfl hd htend
    hDd hDd0 hgrid' hG nobs hΓ
  obtain ⟨Cb3, -, hRep⟩ := cgMU_repMatchesL2 hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ hd htend hDd hDd0
    hgrid' hG
  obtain ⟨Cb4, -, hSide⟩ := cgRU_remlSide hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ hd htend hDd hDd0
    hgrid' hG
  set Cs := max (max Cb1 Cb2) (max (max Cb3 Cb4) 1) with hCsdef
  have hC1 : max Cb1 1 ≤ Cs := max_le (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC2 : max Cb2 1 ≤ Cs := max_le (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC3 : max Cb3 1 ≤ Cs := max_le (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hC4 : max Cb4 1 ≤ Cs := max_le (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCs0 : 0 ≤ Cs := zero_le_one.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Cs, fun A0 => ?_⟩
  dsimp only
  set M := cgMU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ with hMdef
  set A' := A0.withReml M.toFoldCov.toCovData.toCovData Ac hAinj with hA'def
  refine ⟨fun n u η y ξ => P3Atoms.withReml_shift A0 _ Ac hAinj X hspan n u η y ξ, ?_⟩
  set A := cgAU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Cs A' with hAdef
  -- `thm:lanS`
  obtain ⟨hΓn, -, hclt⟩ := P3_thm_lanSU hE hF hU hx₀ hLS hK hd N η0 none h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hG hG2 hΓ A
  obtain ⟨hL, hF5, -⟩ := hLoc Cs hC2 (centNuisAtomsU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ A') hΓn
  have hglob := hGlob Cs hC1 A' hΓn
  -- near-region inputs
  obtain ⟨Cb5, hCb5, hsymb⟩ := centPcSymbNearU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A htend
    (Θ' := U) subset_rfl
  have hCs' : (0 : ℝ) < max Cb5 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsymb' := P3PcSymbNear.mono hsymb (le_max_left Cb5 1)
    (fun n a ω => mul_nonneg (hΔ n a).le (centEnv_nonneg _ a ω))
  have hlow := centPcKLowerFromU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hUc hd htend hDm hDd hDd0
    hDf hgrid hG hΘU hCs' (centRGradNearU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hUc htend hΘU)
  have hc := cgMU_isCovModel hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ A
  -- the REML far bound from the far link
  set LF := cgFarLinkU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ hd htend hDd hDint hgrid Θ hΘc hΘv hx₀Θ hΘU A
    with hLF
  let D : MLEJets.MeanE.MeanData M.toFoldCov.toCovData.N (p + 2) _ r₀ :=
    { C := LF.C
      k := k
      Mx := X
      A := Ac
      AM := fun n => contrasts_kill_regressors (X n) (Ac n) (hspan n)
      A_inj := hAinj
      M_inj := hX
      card := hk }
  have hLr : ∀ n (q : P3Vec (p + 2) × P3Vec r) (ω : (M.toFoldCov.toCovData.toModel A).Ω),
      (M.toFoldCov.toCovData.toModel A).Lreml n q.1 q.2 ω =
      Real.log (mvGaussianPDFReal (D.contrastCov.Sig n (LF.φ n q).1 (LF.φ n q).2)
          (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 ((M.toFoldCov.toCovData.toModel A).data n ω))) /
        mvGaussianPDFReal (D.contrastCov.Sig n 0 D.contrastCov.η₀)
          (AsymptoticStats.matCLM (D.A n)ᵀ (WithLp.toLp 2 ((M.toFoldCov.toCovData.toModel A).data n ω)))) := by
    intro n q ω
    have h1 : M.toFoldCov.toCovData.toCovData.Sig n q.1.ofLp q.2 = LF.C.Sig n (LF.φ n q).1 (LF.φ n q).2 :=
      LF.hφ n q
    have h2 : M.toFoldCov.toCovData.toCovData.Sig n 0 M.toFoldCov.toCovData.toCovData.η₀ =
        LF.C.Sig n 0 LF.C.η₀ := LF.hbase n
    show (contrCov M.toFoldCov.toCovData.toCovData Ac hAinj).logLik n q.1.ofLp q.2 _ = _
    simp only [CovData.logLik, contrCov, MLEJets.MeanE.MeanData.contrastCov, h1, h2]
    rfl
  have hfarR := LF.farBound_reml hc.toP3IsCovAt D rfl hLr hK hband 1 le_rfl
  have hCeq : hc.cov = M.toFoldCov.toCovData.toCovData := rfl
  have hpath : P3RemlPath (M.toFoldCov.toCovData.toModel A) hc.cov Ac hAinj := by
    rw [hCeq]; intro n u η ω; rfl
  exact (P3_thm_globalmle_reml_lan_dN hc.toP3IsCovAt hc.covLik nobs
    (hRep Cs hC3 A' nobs) (cgMU_allMatchesL2 hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ htend Cs A')
    (cgMU_regMatchesL2 hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ htend hCs0 A') (hSide Cs hC4)
    Ac hAinj hk hpath (centGridU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A)
    (centU x₀ Θ h (centDelta Dd L x₀ h)) (centU x₀ U h (centDelta Dd L x₀ h))
    (centGrid_nearLinkU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hd hDd0 hG htend hΘU)
    (M.kLink_gridN A _ _ _ _ _ _ _ _ _ _) hΓn hΓ hL hF5 hclt
    (centHypPU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ A hd hDd0 hG htend hΘc hU hUc hΘU hΘn)
    hglob hsymb' hCs'.le (centEnvNear (fun j => (hF.order j).1) hh hh1 htend)
    (centRawNearU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hΘc.isBounded) hlow
    (centPcKSpecU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A htend _) hfarR hK hKiii)

end MLEJets.Bridge
