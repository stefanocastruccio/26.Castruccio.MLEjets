import MLEJets.Bridge.ThmPart2CJointH_53a
import MLEJets.Bridge.QuRemlL4_51v
import MLEJets.Bridge.NoisyReml51t

/-!
# `cor:reml` clause F (unknown smoothness, measurement error) for the affine-link Matérn model: the reduction (53f)

Paper: main text `cor:reml`; `supp/remlbvm.tex` l.16–22 (REML/profile under the hypotheses of `thm:part2`(c));
`supp/tool_lik.tex` l.335–361 (REML as the likelihood of the contrasts `(V_A, Π_A)`, the profile term `D_n`);
`supp/tool_far.tex` (thm:far-U(c)).

Model: `affModelK` (affine link `a(η)`, unknown smoothness `β`, measurement error `σ_ε²`), its covariance data
`affCovK`, with regressors `Xₙ` and contrasts `Aₙ` (range `Aₙ = ker Xₙᵀ`): `Dm = meanDataOfSpan (affCovK …) X hX Ac`.

* **`affK_contr_d3_eta0_53f`**: (d3) at `η₀` of the contrast experiment, no named input
  (`L2Rep.unifQuadApproxOn_contr_base_L4` on `affL2RepNat`: whitening, `LocalM`, `RegL4`, integrable symbols, the
  `C²` of (E)).
* **`affK_remlOpCond_53f`**: `lem:remlfin` (`RemlOpCond`) for `affCovK`, no named input (`remlOpCond_of_l2_L4`).
* **`affK_nuisCondEigen_53f`**: the Gaussian LAN conditions at the truth (`NuisCondEigen`), no named input.
* **`affK_reml_red_53f`**: REML and profile maximisers over `Uₙ × H₁` (every `ξ`) expand, `H₁ ⊆ H`, from the
  contrast near-region inputs (`TailHSBody` and (K) of the contrasts, admissibility of `Dpr`, `ContrNuisRem` on
  `H₁`), contiguity at one `η₁ ∈ H₁`, `EigBdd Γₙ(η₀)` and the far-region data of the contrasts;
  (d3) at `η₀` and `RemlOpCond` are derived.
* **`affK_reml_red_eta0_53f`**: the same with `η₀ ∈ H₁` (contiguity is `Contig.refl`), and
  **`affK_reml_red_fix0_53f`**: `H₁ = {η₀}` (`ContrNuisRem` discharged).
* **`affK_reml_law_red_53f`**: the limit law `N(0, Γ⁻¹)` from the expansion (`law_of_expand_51t`,
  `attainsAt_of_cov` with `NuisCondEigen` at `η₀`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE MLEJets.FarBlocks
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 2000000 in
/-- **(d3) at `η₀` of the contrast experiment of `affCovK`** (no named input). -/
theorem affK_contr_d3_eta0_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) :
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    UnifQuadApproxOn (Pb (contrCov C A hA).toExper (contrCov C A hA).toExper.η₀)
      (fun n u η y => (contrCov C A hA).toExper.L n u η y - (contrCov C A hA).toExper.L n 0 η y)
      (fun n => (contrCov C A hA).toExper.Z n (contrCov C A hA).toExper.η₀)
      (fun n => (contrCov C A hA).toExper.Γ n (contrCov C A hA).toExper.η₀) {C.η₀} := by
  intro C
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  have hc := affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ with hRdef
  have hdv : hc.cov.IsDeriv := (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).covData_isDeriv
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hLM : R.LocalM := affL2Rep_localM_nat a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  have hR : R.RegL4 := affL2Rep_regL4 a ha hdm hmβ Wq τ0 η0 L K xd _ _ σ0sq hσ hD hxD (by linarith) le_rfl
  have hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ b x,
      ContinuousOn (fun u => R.D2r n b u R.η₀ x) (Metric.closedBall 0 T) := fun T =>
    Eventually.of_forall fun n b x => (affD2rE_continuous a η0 L _ σ0sq n b R.η₀ x).continuousOn
  have hint : ∀ n u η, R.IntSymb n (R.r n u η) := fun n u η =>
    P2CovData.l2Rep_intSymb _ _ _ _ n u η
  have hdm' : ∀ n b u, AEStronglyMeasurable (R.dr n b u R.η₀) (R.ν n) := fun n b u =>
    (measurable_affDr a η0 L _ σ0sq n u R.η₀ b).aestronglyMeasurable
  exact L2Rep.unifQuadApproxOn_contr_base_L4 (C := hc.cov) A hA hdv hW rfl hint hdm' hLM hR hC2

set_option maxHeartbeats 2000000 in
/-- **`lem:remlfin` for `affCovK`** (`RemlOpCond`, no named input): `remlOpCond_of_l2_L4` on `affL2RepNat`. -/
theorem affK_remlOpCond_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) :
    MLEJets.RemlFin.RemlOpCond (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) := by
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  have hc := affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ with hRdef
  have hdv : hc.cov.IsDeriv := (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).covData_isDeriv
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hLM : R.LocalM := affL2Rep_localM_nat a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  have hR : R.RegL4 := affL2Rep_regL4 a ha hdm hmβ Wq τ0 η0 L K xd _ _ σ0sq hσ hD hxD (by linarith) le_rfl
  exact remlOpCond_of_l2_L4 (C := hc.cov) hW rfl hdv hLM hR

set_option maxHeartbeats 2000000 in
/-- **The Gaussian LAN conditions at the truth for `affCovK`** (`NuisCondEigen` at `η₀`, no named input):
`L2Rep.nuisCondEigen_base_L4` on `affL2RepNat`. -/
theorem affK_nuisCondEigen_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) :
    NuisCondEigen (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).η₀ := by
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  have hc := affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ with hRdef
  have hdv : hc.cov.IsDeriv := (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).covData_isDeriv
  have hW : R.WhitensAt hc.cov.Sig _ :=
    L2Rep.whitensAt_of_whitensCov (affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ)
  have hLM : R.LocalM := affL2Rep_localM_nat a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  have hR : R.RegL4 := affL2Rep_regL4 a ha hdm hmβ Wq τ0 η0 L K xd _ _ σ0sq hσ hD hxD (by linarith) le_rfl
  exact L2Rep.nuisCondEigen_base_L4 hdv hW rfl hLM hR

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F for the affine-link Matérn model, reduction** (REML and profile, every `ξ`): with
`Dm = meanDataOfSpan (affCovK …) X hX Ac hspan hk` (regressors `X`, contrasts `Ac` spanning `ker Xᵀ`), every
REML or profile maximiser `S` over `Uₙ × H₁` (`H₁ ⊆ H`) satisfies `ϑ̂ = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under `P_ξ`.

Derived: (d3) at `η₀` of the contrasts (`affK_contr_d3_eta0_53f`), `lem:remlfin` (`affK_remlOpCond_53f`).
Inputs (all about the contrast experiment `AᵀΣA` or the far region): `hrem` (nuisance remainder of the contrasts on
`H₁`), `htail` (`TailHSBody` of the contrasts on `Uₙ^near × H₁`), `hklA` ((K) of the contrasts on
`Uₙ^near × H`), `hEig` (`Γₙ(η₀)` bounded above and below), contiguity at one `η₁ ∈ H₁`, admissibility of the
profile term `Dpr` on `Uₙ^near × H`, and the far-region data of the contrasts on `Aₙ ⊇ (Uₙ ∖ Uₙ^near) × H₁`
(`farDensProb` of the contrasts → 0 at level `κₙ/2`, eigenvalue bracket `[aₙ,bₙ]`,
`κₙ/2 − (r₀/2)log(bₙ/aₙ) → ∞`). -/
theorem affK_reml_red_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    {U Unear : ℕ → Set (Fin (2 + 1) → ℝ)} {H H₁ : Set (P2Vec r)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n) (hsubH : H₁ ⊆ H)
    (hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁)
    (htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear H₁)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁) (hcf : AsymptoticStats.Contig (Pb Dm.C.toExper η₁) (Pb Dm.C.toExper Dm.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ Af n) {κ an bn : ℕ → ℝ}
    (hDf : Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0))
    (han : ∀ n, 0 < an n) (hab : ∀ n, an n ≤ bn n)
    (heig : ∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H₁ S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have hbase : UnifQuadApproxOn (Pb (contrCov Dm.C Dm.A Dm.A_inj).toExper (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      (fun n u η y => (contrCov Dm.C Dm.A Dm.A_inj).toExper.L n u η y -
        (contrCov Dm.C Dm.A Dm.A_inj).toExper.L n 0 η y)
      (fun n => (contrCov Dm.C Dm.A Dm.A_inj).toExper.Z n (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      (fun n => (contrCov Dm.C Dm.A Dm.A_inj).toExper.Γ n (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      {(contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀} := by
    subst hDm
    exact affK_contr_d3_eta0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn _ _
  have hd3A := unifQuadApproxOn_of_base_rem hbase hrem
  have hop : MLEJets.RemlFin.RemlOpCond Dm.C := by
    subst hDm
    exact affK_remlOpCond_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  exact Dm.far_U_c_d3 hUball hsubH hd3A htail hklA hop hEig hη₁ hcf hdadm hsub hA hDf han hab heig heig0 hκ

set_option maxHeartbeats 4000000 in
/-- **`affK_reml_red_53f` with `η₀ ∈ H₁`**: contiguity at `η₁ = η₀` is `Contig.refl`. -/
theorem affK_reml_red_eta0_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    {U Unear : ℕ → Set (Fin (2 + 1) → ℝ)} {H H₁ : Set (P2Vec r)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n) (hsubH : H₁ ⊆ H)
    (hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁)
    (htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear H₁)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    (hη₁ : η0 ∈ H₁)
    (hdadm : ∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ Af n) {κ an bn : ℕ → ℝ}
    (hDf : Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0))
    (han : ∀ n, 0 < an n) (hab : ∀ n, an n ≤ bn n)
    (heig : ∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H₁ S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have he : Dm.C.toExper.η₀ = η0 := by subst hDm; rfl
  have hcf : AsymptoticStats.Contig (Pb Dm.C.toExper η0) (Pb Dm.C.toExper Dm.C.toExper.η₀) := by
    rw [he]; exact AsymptoticStats.Contig.refl _
  exact affK_reml_red_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hUball hsubH hrem htail hklA hEig hη₁ hcf hdadm hsub hA hDf han
    hab heig heig0 hκ

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η₀` (`H₁ = H = {η₀}`)**, reduction: `affK_reml_red_eta0_53f` with the
contrast nuisance remainder discharged (`contrNuisRem_singleton`). -/
theorem affK_reml_red_fix0_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    {U Unear : ℕ → Set (Fin (2 + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n)
    (htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear ({η0} : Set (P2Vec r)))
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ ({η0} : Set (P2Vec r)),
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear ({η0} : Set (P2Vec r)) ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)} (hA : ∀ n, (U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r)) ⊆ Af n) {κ an bn : ℕ → ℝ}
    (hDf : Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0))
    (han : ∀ n, 0 < an n) (hab : ∀ n, an n ≤ bn n)
    (heig : ∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U ({η0} : Set (P2Vec r)) S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  have he : (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀ = η0 := by subst hDm; rfl
  have hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper ({η0} : Set (P2Vec r)) := by
    have h := contrNuisRem_singleton (contrCov Dm.C Dm.A Dm.A_inj).toExper
    rwa [he] at h
  exact affK_reml_red_eta0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hUball subset_rfl hrem htail hklA hEig rfl hdadm hsub hA hDf
    han hab heig heig0 hκ

set_option maxHeartbeats 4000000 in
/-- **From the expansion to the limit law for `affCovK`** (REML/profile, every `ξ`): an estimator with a measurable
`ϑ`-component and `ϑ̂ = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under `P_ξ` has the limit `N(0, Γ⁻¹)` along every subsequence with
`Γ_{φ(k)}(η₀) → Γ` (`law_of_expand_51t`; `AttainsAt` at `η₀` from `affK_nuisCondEigen_53f`, `attainsAt_of_cov`). -/
theorem affK_reml_law_of_expand_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀)) (ξ : Fin r₀ → ℝ)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r}
    (hexp : ConvP (fun n => Dm.meanExt.Pξ n ξ)
      (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
        Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖))
    (hSm : ∀ n, Measurable fun ω => (S n ω).1) :
    ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
        (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  have hη : NuisCondEigen Dm.C Dm.C.η₀ := by
    subst hDm
    exact affK_nuisCondEigen_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  refine MeanData.law_of_expand_51t Dm ?_ hEig ξ hexp hSm
  intro T hT
  exact attainsAt_of_cov (CovData.isCovExper_toExper _) hη.lan hη.hlind
    (fun i j => (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (sub_self _).symm) hT

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F for the affine-link Matérn model, limit law, reduction**: under the hypotheses of
`affK_reml_red_53f`, every REML or profile maximiser over `Uₙ × H₁` with a measurable `ϑ`-component has the limit
`N(0, Γ⁻¹)` under every `P_ξ`. -/
theorem affK_reml_law_red_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    {U Unear : ℕ → Set (Fin (2 + 1) → ℝ)} {H H₁ : Set (P2Vec r)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n) (hsubH : H₁ ⊆ H)
    (hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁)
    (htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear H₁)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁) (hcf : AsymptoticStats.Contig (Pb Dm.C.toExper η₁) (Pb Dm.C.toExper Dm.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ Af n) {κ an bn : ℕ → ℝ}
    (hDf : Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0))
    (han : ∀ n, 0 < an n) (hab : ∀ n, an n ≤ bn n)
    (heig : ∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U H₁ S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro ξ G hG S hS hSm
  exact affK_reml_law_of_expand_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hEig ξ
    (affK_reml_red_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hUball hsubH hrem htail hklA hEig hη₁ hcf hdadm hsub hA hDf han hab heig
      heig0 hκ ξ G hG S hS) hSm

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η₀`, limit law, reduction** (hypotheses of
`affK_reml_red_fix0_53f`). -/
theorem affK_reml_law_red_fix0_53f (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk)
    {U Unear : ℕ → Set (Fin (2 + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (2 + 1) → ℝ) T ⊆ Unear n)
    (htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear ({η0} : Set (P2Vec r)))
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ ({η0} : Set (P2Vec r)),
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η)
    (hEig : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear ({η0} : Set (P2Vec r)) ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)} (hA : ∀ n, (U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r)) ⊆ Af n) {κ an bn : ℕ → ℝ}
    (hDf : Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0))
    (han : ∀ n, 0 < an n) (hab : ∀ n, an n ≤ bn n)
    (heig : ∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U ({η0} : Set (P2Vec r)) S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro ξ G hG S hS hSm
  exact affK_reml_law_of_expand_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hEig ξ
    (affK_reml_red_fix0_53f a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn X hX Ac hspan hk hDm hUball htail hklA hEig hdadm hsub hA hDf han hab heig
      heig0 hκ ξ G hG S hS) hSm

end MLEJets.NlBetaW
