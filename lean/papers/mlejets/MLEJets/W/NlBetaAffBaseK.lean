import MLEJets.NlBetaAffBaseK
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffNearK
import MLEJets.Bridge.P2NlBetaBase
import MLEJets.Bridge.P2HypKTrace
import MLEJets.Bridge.P2BoxP

/-!
# `thm:part2`(b),(c) for `affModelK` without `thm:lk-main`: the base-point inputs

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b),(c) (l. 594–629), `H = H₁ = {η₀}`. `affFamilyK_nlbeta_b_nat` and
`affFamilyK_nlbeta_c` (`MLEJets.NlBetaAffModelK`, `MLEJets.NlBetaAffNearK`) take the whole of `thm:lk-main`
(`P2LkMain`). Here the tool is replaced by what the proofs use at `η₀` (`MLEJets.Bridge.P2NlBetaBase`):

* `affAtomsK`, `affCovK`: the atoms of `affModelK` and the covariance data of the model (`P2IsCovModel.cov` of
  `P2CovData.isCovModel`);
* **`affFamilyK_nlbeta_b_base`**: part (b): `ass:infoeps`, LAN (derived, `affFamily_lan_nat`), stability in the nuisance
  (trivial on `{η₀}`) and the one-step expansion at `η* = η₀`. Named: the uniform score and information
  approximations at `η₀` (`hscore`, `hinfo'`);
* **`affFamilyK_nlbeta_c_base`**: part (c): every maximizer over `Uₙ × {η₀}` is efficient. Named: (d3) at `η₀`
  (`hd3`) and the far-region chaos bound on `P2near(2,U)` (`hfarC`) for `affCovK` (the two analytic inputs of
  `thm:lk-main`(d1) on the near region; (K) is turned into the divergence bound by `P2IsCovModel.klM_of_hypK`),
  (K) on `P2near(2,U)` (`hKid`), `cor:far`(c) at `C₀ = 2` (`hfar`), (P) and the boundedness `hcalU0`;
* **`affModelK_hypK_of_trace`**: (K) on `P2near(2,U)` from the identification bound `tr(Eₙ(u)²) ≥ c|u|² - C` for the
  compressed symbol `Eₙ(u) = ΠR_uΠ` of `affL2RepNat` (the content of `prop:nlkl` / `ass:nlbeta`(iv)); the spectrum
  bracket comes from (F1) on `P2near(4,calU)` (`affModelK_hypF1_near`, `L2Rep.sig_bracket_of_eig`) and
  `tr((Σ₀⁻¹Σᵤ - I)²) = tr(Eₙ(u)²)` (`L2Rep.trace_sig_sq_eq`), then `P2IsCovAt.hypK_of_trace`;
* **`affFamilyK_nlbeta_c_box`**: part (c) for the parameter boxes `U = P2box Δ B`, `calU = P2box Δ (2B)` ((P) and
  `hcalU0` discharged by `P2box_convex`, `P2box_ball`, `P2box_cubeHull`, given `Δₙₐ → 0`), with (K) reduced to `htr`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The atoms of `affModelK s`. -/
abbrev affAtomsK (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) : P2Atoms (2 + 1) r K :=
  (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).withL2Local
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
    (affDrE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
    (affD2rE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
    (fun n b z => Real.exp s * ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
      affEnv a η0 L σ0sq (affKap ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L
        ((2 * β0 - d) / 16)) n b z))) d

/-- `P2IsCovModel` for `affModelK s` (`P2CovData.isCovModel`). -/
theorem affModelK_isCovModel (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) :
    P2IsCovModel (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (fun n u => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n u (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).η0)
      (fun n b => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).dSig n (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).η0 b)
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig
      (fun n η b => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Δ n b •
        (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).dSig n η b) :=
  (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).isCovModel (affAtomsK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)

/-- The covariance data of `affModelK s` (`P2IsCovModel.cov`). -/
abbrev affCovK (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) :=
  (affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).cov

/-- **`thm:part2`(b) with the smoothness unknown for `affModelK s` on `H = {η₀}`, without `P2LkMain`**: LAN derived
(`affFamily_lan_nat`); named inputs: the uniform score approximation (`hscore`) and information approximation
(`hinfo'`) at `η₀` (the content of `thm:lk-main`(b) at `η* = η₀`). -/
theorem affFamilyK_nlbeta_b_base (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    (hscore : let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) M.η0 ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
        (fun n => M.Γn n M.η0))
    (hinfo' : (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).InfoUnif η0)
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    Ds.InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({η0} : Set (P2Vec r)), M.Expand T η) :=
  Ds.nlbeta_ab_base (fun n => (K n : ℝ)) (Fin.last 2)
    (affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).toP2IsCovAt.isGaussian
    (affFamily_lan_nat a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx _ hK hfill) hscore hinfo'
    (nlbeta_hypNlBetaInfo_linkFamily_nat a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx
      _ hK hfill hcK hKn Ds hCm hmenv)
    (affFamilyK_hypNlBetaLocal_nat a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn
      w Cn hw hCn Ds hCm hmenv) hb hdes

/-- **`thm:part2`(c) with the smoothness unknown for `affModelK s` on `H = H₁ = {η₀}`, without `P2LkMain`**: every
maximizer of the likelihood over `Uₙ × {η₀}` is efficient. Named analytic inputs on the near region
`P2near(2,U) × {η₀}` for the covariance data `affCovK`: (d3) at `η₀` (`hd3`) and the far-region chaos bound
(`hfarC`); (K) on `P2near(2,U)` (`hKid`); `cor:far`(c) at `C₀ = 2` (`hfar`); (P) for `calU`, `U`; `hcalU0`. -/
theorem affFamilyK_nlbeta_c_base (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {U calU : ℕ → Set (P2Vec (2 + 1))}
    (hconv : ∀ n, Convex ℝ (calU n)) (hcalU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n)
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n)
    {T0 T2 : ℝ} (hT0 : T0 + 6 ≤ s) (hT2 : T2 ≤ s + 1)
    (hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 ∧
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq| ≤ T2)
    (hKid : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).HypK
        (P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U))
    (hd3 : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
        (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
        (fun n => C.toExper.Γ n C.toExper.η₀) {η0})
    (hfarC : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    (hfar : P2HypCorFarNoise2 Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 :=
  (affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).nlbeta_c2_base_cov Ds (fun n => (K n : ℝ)) 1 L
    U calU hfar
    (affFamilyK_hypNlBetaNear2 a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
      hw hCn Ds hCm hmenv hconv hcalU hU hcub hT0 hT2 hcalU0 hKid) hd3 hfarC hb hdes

/-- **(K) on `P2near(2,U)` for `affModelK s` from the trace identification bound** (`lem:kl-main`(a), `prop:kl-ID`(a)):
the spectrum of `I + Eₙ(u)` is in `[c₁,C₁]` on `P2near(4,calU) ⊇ P2near(2,U)` ((F1), `affModelK_hypF1_near`), so
`c₁Σₙ(0) ≤ Σₙ(u) ≤ C₁Σₙ(0)`; with `tr(Eₙ(u)²) ≥ c|u|² - C` (`htr`, the identification content of `prop:nlkl`) both
divergences are `≥ c'|u|² - C'`. -/
theorem affModelK_hypK_of_trace (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    (hK : Tendsto K atTop atTop) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ)
    {U calU : ℕ → Set (P2Vec (2 + 1))} (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n) {T0 T2 : ℝ}
    (hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ calU n,
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 0 * u 0| ≤ T0 ∧
      |(linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n 2 * u 2 / σ0sq| ≤ T2)
    {c C : ℝ} (hcpos : 0 < c)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U n,
      c * ‖u‖ ^ 2 - C ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace) :
    (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).HypK
      (P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2 U) := by
  set M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hW := affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hLt := affNat_L_tendsto hd L K hL hK hβ0
  obtain ⟨c1, C1, hc1, hF1⟩ := affModelK_hypF1_near a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn hcalU0
  have hsub : ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, u ∈ P2near M 1 L (2 * 2) calU n := by
    filter_upwards [hcub, hLt.eventually_gt_atTop 0] with n hn hLn u hu
    refine ⟨hn (subset_p2CubeHull (U n) hu.1), lt_of_lt_of_le hu.2 ?_⟩
    exact div_le_div_of_nonneg_right (by norm_num) hLn.le
  have hc := affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  refine hc.toP2IsCovAt.hypK_of_trace (C₀ := C1) (C := C) hc1 ?_ hcpos ?_
  · filter_upwards [hF1, hsub] with n hn hs u hu x
    obtain ⟨hlo, hhi, -⟩ := hn u (hs u hu) η0 rfl
    have heig : ∀ i, c1 ≤ 1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n)
        (R.r n u.ofLp R.η₀)).eigenvalues i ∧
        1 + (GaussianLean.L2Compression.l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u.ofLp R.η₀)).eigenvalues i
          ≤ C1 := fun i =>
      ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
    exact R.sig_bracket_of_eig hW n u.ofLp heig x
  · filter_upwards [htr] with n hn u hu
    have := R.trace_sig_sq_eq hW n u.ofLp
    exact (hn u hu).trans_eq this.symm

/-- **`thm:part2`(c) for `affModelK s` on the parameter boxes, without `P2LkMain`**: `U = P2box Δ B` (the box
`|ϑ_a - ϑ₀,a| ≤ B_a`), `calU = P2box Δ (2B)`; (P) and the boundedness of `calU` in `τ` and the noise are discharged
(`Δₙₐ → 0`, input `hΔ0`; `s ≥ 2B₀ + 6`, `s + 1 ≥ 2B₂/σ₀²`), (K) is reduced to the identification bound `htr`. Named:
`htr` (`prop:nlkl`), (d3) `hd3` and the far-region chaos bound `hfarC` on `P2near(2,U)` (`thm:lk-main`(d1)),
`cor:far`(c) at `C₀ = 2` (`hfar`). -/
theorem affFamilyK_nlbeta_c_box (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {B : Fin (2 + 1) → ℝ} (hB : ∀ b, 0 < B b) (hB0 : 2 * B 0 + 6 ≤ s) (hB2 : 2 * B 2 / σ0sq ≤ s + 1)
    (hΔ0 : ∀ b, Tendsto (fun n => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b) atTop (𝓝 0))
    {c C : ℝ} (hcpos : 0 < c)
    (htr : ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      c * ‖u‖ ^ 2 - C ≤ ((affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp *
        (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).E n u.ofLp).trace)
    (hd3 : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
        (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
        (fun n => C.toExper.Γ n C.toExper.η₀) {η0})
    (hfarC : let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
        multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
          P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 2
            (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n},
          T < ‖u‖ ∧ ∃ η ∈ ({η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
            |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
              (C.chaosMat n u η).trace)|} ≤ ε)
    (hfar : P2HypCorFarNoise2 Ds 1 L (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B)
      {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).L
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) {η0} uh eh →
      (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).Expand uh η0 := by
  set Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
  have hB' : ∀ b, 0 < (2 • B) b := fun b => by simpa [two_mul] using add_pos (hB b) (hB b)
  have hcalU0 : ∀ᶠ n in atTop, ∀ u ∈ P2box Δ (2 • B) n, |Δ n 0 * u 0| ≤ 2 * B 0 ∧
      |Δ n 2 * u 2 / σ0sq| ≤ 2 * B 2 / σ0sq := Eventually.of_forall fun n u hu => by
    refine ⟨by simpa [two_mul] using hu 0, ?_⟩
    rw [abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (by simpa [two_mul] using hu 2) hσ.le
  exact affFamilyK_nlbeta_c_base a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn
    hw hCn Ds hCm hmenv (P2box_convex Δ (2 • B) ) (fun T => P2box_ball hB' hΔ0 T) (fun T => P2box_ball hB hΔ0 T)
    (P2box_cubeHull hB hΔ0) (by linarith) hB2 hcalU0
    (fun _ _ => affModelK_hypK_of_trace a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hK A0 w Cn (P2box_cubeHull hB hΔ0)
      hcalU0 hcpos htr) hd3 hfarC hfar hb hdes

end MLEJets.NlBetaW
