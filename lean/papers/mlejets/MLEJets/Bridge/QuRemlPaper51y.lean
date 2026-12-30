import MLEJets.Bridge.ContrNuisRemPaper51y
import MLEJets.Bridge.QuRemlSplit51y

/-!
# `prop:qureml` at paper level for a general closed `H₁` (supp/part1.tex l.687-694), no named input

`NlBetaFamily.prop_qureml_paper_51y`: `prop_qureml_qu_paper_51x` with the contrast nuisance remainder
`ContrNuisRem` derived (`contrNuisRem_repQ_paper`: the 51o nuisance-remainder chain for the compressed matrices
`QE(u,η)Qᵀ`, `Q = (AᵀΣ₀A)^{-1/2}AᵀV`; `AllHyp` of the full data assembled from `nlbetaN_near_paper` and (K) at `η₀`
as in `prop_qureml_qu_paper_51x_rem`). `MLEJets.Bridge.cor_reml_partial_51y`: summary of the round.

No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

open MLEJets.MeanE MLEJets.FarBlocks

set_option maxHeartbeats 4000000 in
/-- **`prop:qureml` on quasi-uniform designs at paper level, general closed `H₁ ⊆ H`** (REML and profile maximisers
over `{u : ϑ(n,u) ∈ Θₙ} × H₁`, every `ξ`, satisfy `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`), under the hypotheses of
`prop_qureml_eta0_paper_51x` with `QuFarB` for `H₁`: those of `nlbetaN_near_paper`, `ass:F`(iii) (`QuNearF3w`), the
`C²` clause at `η₀`, `ass:nlbeta`(iii)–(iv) (`QuFarB`, `hIV`), the gradient clause of `ass:nlbeta`(i), the nuisance
clauses of `ass:scorebounds` (`QuNuisSB`) and the design/contrast data. **No non-paper input.** -/
theorem prop_qureml_paper_51y [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 1 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {Ho : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H Ho (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG) {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (Kd n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = Kd n)
    {Dm : MeanData Kd q (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
      (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))) X hX Ac hspan hk) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (Kd n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖)  := by
  have hC0p : 0 < C0 := by linarith
  have hKL := P.hK_repQ_paper_51x hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0p hHc hHcv hHi hH₁ hH₁c hH₁n Wh
    hF3 hgradAll hc4 hIV
  obtain ⟨hP, h1, h2, h3, h4, h5, hE, hN1, hN2', hB⟩ := P.nlbetaN_near_paper hd L Kd x hx Lω hCL hLd hLb γ hγ
    hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0p hHc hHcv
    hHi hH₁ hH₁c hH₁n Wh (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)
  have hΓf : (fun n => ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Γ n
      ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
        (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) =
      fun n => diagonal (P.ΔP L Kd x hx n) * P.Iβ L Kd x hx n * diagonal (P.ΔP L Kd x hx n) :=
    funext fun n => P.info_scale L Kd x hx (P.ΔP L Kd x hx) n
  rw [← hΓf] at h4
  have hAll : AllHyp ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
        (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx))
      (P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L)) (P.calU L (P.ΔP L Kd x hx) Θc (cutP (2 * C0) L)) H H₁ :=
    ⟨hP, h1, h2, h3, h4, h5, hE, hN1, hN2', hKL, hB⟩
  have hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁ := by
    subst hDm
    exact P.contrNuisRem_repQ_paper hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
      hK₂ hK hfill hcs hsep hL hK1 hN hHc hSB Wh D2ℓ hC0p _ _ _ _ H H₁ hAll
  exact P.prop_qureml_qu_paper_51x hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n hSB hD2c hFarB hMη hgradAll
    Wh hF3 hc4 hIV X hX Ac hspan hk hDm hrem

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- **`cor:reml`, tools and branches**: `cor_reml_partial_51x`; the skeleton-free reduction of the nuisance
remainder of a covariance experiment and its compressed matrix bounds; the contrast remainder for `repQ`
(pointwise, `𝒦ᴬ`- and chaos-equicontinuity, paper level); `prop:qureml` for a general closed `H₁` with no named
input. -/
theorem cor_reml_partial_51y :
    (type_of% @cor_reml_partial_51x) ∧
      (type_of% @contrNuisRem_of_pt_equi) ∧
      (type_of% @covNuisRemPt_of_mat) ∧
      (type_of% @covNuisRemEqui_of_chaos_kl) ∧
      (type_of% @contrNuisRem_of_mat_equi) ∧
      (type_of% @hs2_coiso_conj_le) ∧
      (type_of% @hs2_nuisDm'_coiso_le) ∧
      (type_of% @abs_klPart_mixed_coiso_le) ∧
      (type_of% @abs_klPart_sub_coiso_le) ∧
      (type_of% @contr_nuisDm_trace_le) ∧
      (type_of% @chaosEqui_contr_L4) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.contrNuisDm_trace_tendsto_repQ) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.contrNuisK_tendsto_repQ) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.contrKEqui_repQ) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.contrChaosEqui_repQ) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.contrNuisRem_repQ_paper) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_paper_51y_mat) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_eta0_paper_51x) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.prop_qureml_paper_51y) :=
  ⟨@cor_reml_partial_51x, @contrNuisRem_of_pt_equi, @covNuisRemPt_of_mat, @covNuisRemEqui_of_chaos_kl,
    @contrNuisRem_of_mat_equi, @hs2_coiso_conj_le, @hs2_nuisDm'_coiso_le, @abs_klPart_mixed_coiso_le,
    @abs_klPart_sub_coiso_le, @contr_nuisDm_trace_le, @chaosEqui_contr_L4,
    @MLEJets.NlBeta.NlBetaFamily.contrNuisDm_trace_tendsto_repQ, @MLEJets.NlBeta.NlBetaFamily.contrNuisK_tendsto_repQ,
    @MLEJets.NlBeta.NlBetaFamily.contrKEqui_repQ, @MLEJets.NlBeta.NlBetaFamily.contrChaosEqui_repQ,
    @MLEJets.NlBeta.NlBetaFamily.contrNuisRem_repQ_paper, @MLEJets.NlBeta.NlBetaFamily.prop_qureml_qu_paper_51y_mat,
    @MLEJets.NlBeta.NlBetaFamily.prop_qureml_eta0_paper_51x, @MLEJets.NlBeta.NlBetaFamily.prop_qureml_paper_51y⟩

end MLEJets.Bridge
