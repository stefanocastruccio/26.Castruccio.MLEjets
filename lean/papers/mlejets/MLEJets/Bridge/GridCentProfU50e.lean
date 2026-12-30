import MLEJets.Bridge.GridProfFar50e
import MLEJets.Bridge.GridCentRemlU50c

/-!
# `thm:grid`, unknown smoothness: profile ML on the paper's box (centred model)

`thm:grid` says that `thm:efficiency` applies on grids, including `thm:efficiency`(c) for the profile likelihood with an
unknown mean linear in known covariates. With the smoothness unknown (centred coordinates, unclipped centred grid model
`cgMU` of `grid_paper_globalmle_unknown_box`, nuisance at its true value):

* `cgRU_M_small`: the envelopes of the `L²` representation `cgRU` are uniformly small (`(V)`-clause `e3b` of the
  envelope system).
* **`grid_paper_globalmle_unknown_box_prof`**: hypotheses of `grid_paper_globalmle_unknown_box_reml` (those of
  `grid_paper_globalmle_unknown_box` plus regressors `Xₙ` and contrasts `Aₙ`). The profile log-likelihood ratio
  `Lpr` (`sup` over the mean `Xₙξ`) is unchanged by a mean `Xₙξ`, and every maximiser of it over `centU Θ` satisfies
  `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `ûₙ ⇒ N(0, Γ⁻¹)`. Proof: `P3_thm_globalmle_prof_lan_dN` with the
  near-region inputs of `grid_paper_globalmle_unknown_box_reml` and the profile far bound
  `P3GridFarLinkN.farBound_prof` (Loewner bound of `Dpr` by `O(log 1/h)` on the far region and
  `cor_far_grid_a_contrast` at the growing level).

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

/-- **The envelopes of `cgRU` are uniformly small**: `C_sΔ_aa M^h_a ≤ ε` eventually (clause `e3b` of the envelope
system of `centEnv`). -/
theorem cgRU_M_small (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0))
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)) (Cs : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x,
      (cgRU hE hF hU hx₀ hLS hK N η0 noise h m hh hh1 hm hΔ Cs).M n a x ≤ ε := by
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔ hcD (fun n a => rfl) hCG
  intro ε hε
  have hC : 0 < |Cs| + 1 := by positivity
  filter_upwards [eventually_all.2 fun a => (hES a).e3b (ε / (|Cs| + 1)) (div_pos hε hC)] with n hn a x
  show Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x) ≤ ε
  have e1 : centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x ≤
      ε / (|Cs| + 1) := hn a _
  have e2 : 0 ≤ centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x :=
    mul_nonneg (hΔ n a).le (centEnv_nonneg _ a _)
  calc Cs * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x)
      ≤ |Cs| * (centDelta Dd L x₀ h n a * P3FoldCov.l2EnvG (fun n a ω => centEnv γ (h n) a ω) n a x) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) e2
    _ ≤ (|Cs| + 1) * (ε / (|Cs| + 1)) := mul_le_mul (by linarith) e1 e2 hC.le
    _ = ε := by field_simp

end CentU

set_option maxHeartbeats 1600000 in
/-- **`thm:grid`, unknown smoothness, profile ML, on the paper's box** (`Θ ⊆ U`, no clipping; nuisance at its true value):
see the module docstring. Hypotheses: those of `grid_paper_globalmle_unknown_box`, plus regressors `Xₙ` (injective)
and contrasts `Aₙ` (`kₙ + r₀ = Nₙ`) spanning `ker Xₙᵀ`. -/
theorem grid_paper_globalmle_unknown_box_prof {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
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
      let Dm := meanDataOfSpan Mc.toFoldCov.toCovData.toCovData X hX Ac hspan hk
      (∀ n (u : Fin (p + 2) → ℝ) η (y : EuclideanSpace ℝ (Fin (N n))) (ξ : Fin r₀ → ℝ),
        Dm.Lpr n u η (WithLp.toLp 2 (X n *ᵥ ξ) + y) = Dm.Lpr n u η y) ∧
      ∀ uh eh, P.IsMax (p3Lpr (M := P) Dm) (centU x₀ Θ h (centDelta Dd L x₀ h)) {P.η0} uh eh →
        P.Expand uh P.η0 ∧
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
  set Dm := meanDataOfSpan M.toFoldCov.toCovData.toCovData X hX Ac hspan hk with hDmdef
  refine ⟨fun n u η y ξ => Dm.Lpr_add_mean n u η ξ y, ?_⟩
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
  have hCeq : hc.cov = M.toFoldCov.toCovData.toCovData := rfl
  have hpath : P3RemlPath (M.toFoldCov.toCovData.toModel A) Dm.C Dm.A Dm.A_inj := by
    intro n u η ω; rfl
  have hLik : ∀ n (q : P3Vec (p + 2) × P3Vec r) (ω : (M.toFoldCov.toCovData.toModel A).Ω),
      p3Lpr (M := M.toFoldCov.toCovData.toModel A) Dm n q.1 q.2 ω ≤
        (M.toFoldCov.toCovData.toModel A).Lreml n q.1 q.2 ω + D.Dpr n (LF.φ n q).1 (LF.φ n q).2 := by
    intro n q ω
    refine le_of_eq ((p3Lpr_eq (M := M.toFoldCov.toCovData.toModel A) Dm hpath n q.1 q.2 ω).trans ?_)
    have h1 : Dm.C.Sig n q.1.ofLp q.2 = D.C.Sig n (LF.φ n q).1 (LF.φ n q).2 := LF.hφ n q
    have h2 : Dm.C.Sig n 0 Dm.C.η₀ = D.C.Sig n 0 D.C.η₀ := LF.hbase n
    have hx : Dm.Mx = D.Mx := rfl
    congr 1
    unfold MLEJets.MeanE.MeanData.Dpr
    rw [h1, h2, hx]
    rfl
  have hfarP := LF.farBound_prof hc.toP3IsCovAt D rfl hLr hLik hK hband 1 le_rfl
  exact (P3_thm_globalmle_prof_lan_dN hc.toP3IsCovAt Dm hc.covLik nobs
    (hRep Cs hC3 A' nobs) (cgMU_allMatchesL2 hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ htend Cs A')
    (cgMU_regMatchesL2 hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ htend hCs0 A') (hSide Cs hC4)
    hpath (cgRU_M_small hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ hd htend hDd0 hG Cs)
    (centGridU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A)
    (centU x₀ Θ h (centDelta Dd L x₀ h)) (centU x₀ U h (centDelta Dd L x₀ h))
    (centGrid_nearLinkU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hd hDd0 hG htend hΘU)
    (M.kLink_gridN A _ _ _ _ _ _ _ _ _ _) hΓn hΓ hL hF5 hclt
    (centHypPU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ A hd hDd0 hG htend hΘc hU hUc hΘU hΘn)
    hglob hsymb' hCs'.le (centEnvNear (fun j => (hF.order j).1) hh hh1 htend)
    (centRawNearU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A hΘc.isBounded) hlow
    (centPcKSpecU hE hF hU hx₀ hLS hK N η0 none h m hh hh1 hm hΔ Θ A htend _) hfarP hK hKiii)

end MLEJets.Bridge
