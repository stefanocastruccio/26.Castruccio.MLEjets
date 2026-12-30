import MLEJets.Bridge.QuRemlPaper51y
import MLEJets.Bridge.NoisyReml51t
import MLEJets.NlBetaQuLikThm

/-!
# `prop:qureml` limit law on quasi-uniform designs ("Hence … `N(0,Γ⁻¹)`", supp/remlbvm.tex l.16-22)

`NlBetaFamily.prop_qureml_law_paper_51aa`: under the hypotheses of `prop_qureml_paper_51y`, every REML / profile
maximiser (`MaxSel`, every `ξ`, general closed `H₁ ⊆ H`) with a measurable `ϑ`-component satisfies
`Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` under `P_ξ` along every subsequence with `Γ_{φk} → Γ` (`Γ ≻ 0` derived). Route:

* the local hypotheses (`Local`, `H = {η₀}`) of `repQ` from (F2)–(F4), (E) of `nlbetaN_near_paper` (`hypC_of_parts`;
  the representation's nuisance set does not enter (F2)–(F4), (E));
* `GaussCond0` of the centred covariance data from `nuis_gauss_of_local`, hence `AttainsAt` at `η₀`
  (`attainsAt_of_cov`) for every sequence with `Tₙ = Γₙ⁻¹Zₙ + o_P(1)`;
* `EigBdd Γₙ(η₀)` from (F4) and `info_scale`;
* `MeanData.law_of_expand_51t` applied to the expansion of `prop_qureml_paper_51y`.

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
/-- **`prop:qureml` limit law on quasi-uniform designs, general closed `H₁ ⊆ H`**: with the hypotheses of
`prop_qureml_paper_51y`, every REML / profile maximiser over `{u : ϑ(n,u) ∈ Θₙ} × H₁` with a measurable
`ϑ`-component satisfies, under every `P_ξ`, `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence with
`Γ_{φk}(η₀) → Γ`. No input beyond those of `prop_qureml_paper_51y` and the measurability of the estimator. -/
theorem prop_qureml_law_paper_51aa [MeasurableSpace (P2Vec r)] [BorelSpace (P2Vec r)]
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
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹) := by
  intro ξ G hG S hS hSm
  have hexp := P.prop_qureml_paper_51y hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n hSB hD2c hFarB hMη hgradAll
    Wh hF3 hc4 hIV X hX Ac hspan hk hDm ξ G hG S hS
  have hC0p : 0 < C0 := by linarith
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
  -- the local hypotheses at `η₀` (`H = {η₀}`) from (F2)–(F4), (E) on `𝒰ₙ × H` (`η₀ ∈ H`, balls in `𝒰ₙ`)
  have hloc := (hypC_of_parts h1 h2 h3 h4 h5 hE hN1 hB hP.2.1 hHcv hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.1).1
  have hwm : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j =>
    (measurable_const.add measurable_norm).pow_const _
  -- `Zₙ ⇒ N(0,Γ)` at `η₀`: `GaussCond0` of the centred quasi-uniform covariance data
  have g0' := (P.nuis_gauss_of_local L Kd x (P.ΔP L Kd x hx) hx Wh D2ℓ (fun j => wP (γ j)) hwm (cutP (2 * C0) L)
    RΘ CF BH Θc (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hloc).2.2.2
  have g0 : GaussCond0 Dm.C := by subst hDm; exact g0'
  have hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by subst hDm; exact h4.1
  refine MeanData.law_of_expand_51t Dm ?_ hEig ξ hexp hSm
  intro T hT
  exact attainsAt_of_cov (CovData.isCovExper_toExper _) g0.lan g0.hnorm
    (fun i j => (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (sub_self _).symm) hT

end NlBetaFamily

end MLEJets.NlBeta
