import MLEJets.Bridge.QuRemlLaw51aa
import MLEJets.Bridge.NlBetaQumleLocal51s
import MLEJets.Bridge.CoverageExper_57f

/-!
# the maximum likelihood estimator of `prop:qumle` satisfies `eq:clt`

`thm:efficiency`(c), no noise, smoothness unknown, quasi-uniform designs. The earlier rows give the expansion
`Δₙ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`; here, from the same hypotheses:

* `NlBetaFamily.prop_qumle_law_58f`: the estimator attains the bound (`AttainsAt`: regular, limit `N(0,Γ⁻¹)` under all local
  alternatives), `Γₙ` has eigenvalues in a compact subset of `(0,∞)`, and `Δₙ⁻¹(ϑ̂-ϑ₀) ⇒ N(0,Γ⁻¹)` when `Γ_{φk} → Γ`;
* `NlBetaLocal.prop_qumle_local_law_58f`: the same for the paper's local family.

No `sorry`, no new axiom.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
open scoped ENNReal
open MLEJets.MeanE

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- From the expansion to attainment and the limit law, for any covariance data with (F2)-(F4) at the truth. -/
theorem law_of_expand_58f {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (C : CovData m q N) (g0 : GaussCond0 C)
    (hEig : EigBdd (fun n => C.toExper.Γ n C.toExper.η₀)) {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N}
    (hexp : ConvP (Pb C.toExper C.toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (C.toExper.Γ n C.toExper.η₀)⁻¹ *ᵥ C.toExper.Z n C.toExper.η₀ ω‖)) :
    AttainsAt C.toExper (fun n ω => (S n ω).1) C.toExper.η₀ ∧ EigBdd (fun n => C.toExper.Γ n C.toExper.η₀) ∧
    ((∀ n, Measurable fun ω => (S n ω).1) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => C.toExper.Γ (φ k) C.toExper.η₀) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
        (fun k => Pb C.toExper C.toExper.η₀ (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  have hatt : AttainsAt C.toExper (fun n ω => (S n ω).1) C.toExper.η₀ :=
    attainsAt_of_cov (CovData.isCovExper_toExper _) g0.lan g0.hnorm
      (fun i j => (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (sub_self _).symm) hexp
  refine ⟨hatt, hEig, fun hSm φ Γ hφ hΓ => ?_⟩
  have hPr : ∀ n u, IsProbabilityMeasure (C.toExper.P n u C.toExper.η₀) := fun n u =>
    (CovData.isCovExper_toExper C).isProbabilityMeasure_all n u _
  have hP0 : ∀ n, IsProbabilityMeasure (Pb C.toExper C.toExper.η₀ n) := fun n => hPr n 0
  have hpd : Γ.PosDef := by
    obtain ⟨c, K, hc, hev⟩ := hEig
    have hs : ∀ n, (C.toExper.Γ n C.toExper.η₀).IsHermitian := fun n => (CovData.info_posSemidef C n C.η₀).isHermitian
    exact posDef_of_tendsto_coercive (A := fun k => C.toExper.Γ (φ k) C.toExper.η₀)
      (Eventually.of_forall fun k => by
        have h1 := hs (φ k)
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1) hΓ
      ⟨c, hc, hφ.tendsto_atTop.eventually (hev.mono fun n hn x => (hn x).1)⟩
  exact law_of_attains_57f (X := C.toExper) (T := fun n ω => (S n ω).1) (hatt hPr (fun n => (hSm n).aemeasurable) φ Γ hφ hΓ hpd)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

set_option maxHeartbeats 4000000 in
/-- **`prop:qumle`, efficiency** (hypotheses of `prop_qumle_paper_51o_gen_Full'`). `Cv` only names the
covariance data of the model (`hCv`): it is not an extra hypothesis. `H₁ = {η*}`: nuisance fixed; `H₁ = H`: maximised jointly. -/
theorem prop_qumle_law_58f [MeasurableSpace (P2Vec r)]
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
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {H' : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S)
    {Cv : CovData Kd q (P2Vec r)}
    (hCv : Cv = ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx)))) :
    AttainsAt Cv.toExper (fun n ω => (S n ω).1)
      Cv.toExper.η₀ ∧
    EigBdd (fun n => Cv.toExper.Γ n
      Cv.toExper.η₀) ∧
    ((∀ n, Measurable fun ω => (S n ω).1) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => Cv.toExper.Γ (φ k)
        Cv.toExper.η₀) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
        (fun k => Pb Cv.toExper
          Cv.toExper.η₀ (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  have hexp := (P.prop_qumle_paper_51o_gen_Full' hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hH₁ hH₁c hH₁n
    hSB Wh O hD2c hF3 hc4 hIV hFarB hMη hC0' hgradAll hη₁ hS).1
  obtain ⟨hP, h1, h2, h3, h4, h5, hE, hN1, hN2', hB⟩ := P.nlbetaN_near_paper hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv
    ((hH₁n.mono hH₁).intrinsicInterior hHcv) hH₁ hH₁c hH₁n Wh (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)
  have hΓf : (fun n => ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))).toExper.Γ n ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) =
      fun n => diagonal (P.ΔP L Kd x hx n) * P.Iβ L Kd x hx n * diagonal (P.ΔP L Kd x hx n) :=
    funext fun n => P.info_scale L Kd x hx (P.ΔP L Kd x hx) n
  rw [← hΓf] at h4
  have hloc := (hypC_of_parts h1 h2 h3 h4 h5 hE hN1 hB hP.2.1 hHcv hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.1).1
  have hwm : ∀ j, Measurable (fun ω : E => GaussianLean.R1.wP (γ j) ω) := fun j =>
    (measurable_const.add measurable_norm).pow_const _
  have g0 := (P.nuis_gauss_of_local L Kd x (P.ΔP L Kd x hx) hx Wh D2ℓ (fun j => wP (γ j)) hwm (cutP (2 * C0) L)
    RΘ CF BH Θc (P.klG1 L Kd x hx) (P.klG2 L Kd x hx) hloc).2.2.2
  subst hCv
  exact law_of_expand_58f _ g0 h4.1 hexp

end NlBetaFamily

namespace NlBetaLocal

variable {q r : ℕ} (L : NlBetaLocal q r d)

set_option maxHeartbeats 1600000 in
/-- **`prop:qumle`, efficiency, for the paper's local family** (hypotheses of `prop_qumle_local_51s`). -/
theorem prop_qumle_local_law_58f [MeasurableSpace (P2Vec r)] (P : NlBetaFamily q r d) {Θc : Set (Fin q → ℝ)}
    (h0 : L.ϑ0 ∈ Θc) {δ : ℝ} (hδ : 0 < δ) (hϑ : P.ϑ0 = L.ϑ0) (hη : P.η0 = L.η0) (hiτ : P.iτ = L.iτ)
    (hiβ : P.iβ = L.iβ)
    (hagree : ∀ θ : Fin q → ℝ, (∃ θ' ∈ Θc, ‖θ - θ'‖ < δ) → ∀ η ∈ L.H', ∀ ω,
      P.ℓ θ η ω = L.ℓ θ η ω ∧ P.Dℓ θ η ω = L.Dℓ θ η ω)
    (hd : 1 ≤ d) (Lc : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => L.ℓ L.ϑ0 L.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (L.sc b))
    (hsenv : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, |L.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, ‖fderiv ℝ (L.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (L.sc L.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), L.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * L.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ L.iτ → b ≠ L.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), L.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |Lc n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball L.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHH' : H ⊆ L.H') (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {H' : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU Lc (P.ΔP Lc Kd x hx) Θn (cutP C0 Lc) n,
        c4 * P.QpT Lc (P.ΔP Lc Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (L.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (L.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.L
      (Pb ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀) (fun n => {u | P.cptN Lc (P.ΔP Lc Kd x hx) n u ∈ Θn}) H₁ S)
    {Cv : CovData Kd q (P2Vec r)}
    (hCv : Cv = ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx)) (P.DrC Lc (P.ΔP Lc Kd x hx)))) :
    AttainsAt Cv.toExper (fun n ω => (S n ω).1)
      Cv.toExper.η₀ ∧
    EigBdd (fun n => Cv.toExper.Γ n
      Cv.toExper.η₀) ∧
    ((∀ n, Measurable fun ω => (S n ω).1) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => Cv.toExper.Γ (φ k)
        Cv.toExper.η₀) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
        (fun k => Pb Cv.toExper
          Cv.toExper.η₀ (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  have hℓ0 := extend_ℓ0 P h0 hδ hϑ hη hagree
  have hsc := extend_sc P h0 hδ hϑ hη hagree
  have hsig := extend_sigK P h0 hδ hϑ hη hiβ hagree
  refine P.prop_qumle_law_58f hd Lc Kd x hx Lω hCL ?_ hLb γ hγ (Ce := Ce) (Cg := Cg) (G := G) ?_ ?_ ?_ ?_ ?_ ?_
    hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ (by rw [hϑ]; exact hΘn0) hmargin hC0 hHc hHcv hH₁ hH₁c hH₁n
    hSB Wh O hD2c hF3 hc4 hIV hFarB hMη hC0' ?_ hη₁ hS hCv
  · intro ω hω; rw [hℓ0]; exact hLd ω hω
  · intro b; rw [hsc]; exact hsdiff b
  · intro b h1 h2 ω; rw [hsc]; exact hsenv b (hiτ ▸ h1) (hiβ ▸ h2) ω
  · intro b h1 h2 ω; rw [hsc]; exact hsgrad b (hiτ ▸ h1) (hiβ ▸ h2) ω
  · intro ω; rw [hiβ, hsc]; exact hβgrad ω
  · simpa only [hsig] using hgr
  · obtain ⟨cb, hcb, hev⟩ := hbl
    refine ⟨cb, hcb, hev.mono fun K' hK' b h1 h2 => ?_⟩
    rw [hsc]; exact hK' b (hiτ ▸ h1) (hiβ ▸ h2)
  · intro θ hθ η hηH
    rw [extend_ℓ P hδ hϑ hη hagree hθ (hHH' hηH)]; exact hgradAll θ hθ η hηH


end NlBetaLocal

end MLEJets.NlBeta
