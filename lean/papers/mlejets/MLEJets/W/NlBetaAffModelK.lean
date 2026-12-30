import MLEJets.NlBetaAffModelK
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffEnvKNat

/-!
# `thm:part2`(b) for the affine-link model with the enlarged envelope (`C₀ = 2`)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b) (l. 594–610). `affModelK s` is `affModelNat` with its local
atoms read on the representation with envelopes `e^s·Δ_b·affEnv(κₙ)`, `κₙ = affKap` (`NlBetaAffEnvKNat`).

* `affModelK`;
* **`affFamilyK_hypNlBetaLocal_nat`**: `HypNlBetaLocal` on `{η₀}` (`affRepK_localM_nat`, `affFamily_hH_nat`);
* **`affFamilyK_nlbeta_b_nat`**: `ass:infoeps`, LAN, stability in the nuisance and the one-step expansion
  (`P2_prop_nlbeta_ab`). Named hypothesis: `thm:lk-main` (`P2LkMain`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The affine-link noisy model with the enlarged envelope** `e^s·Δ·affEnv(κₙ)`, natural norming, atoms
`affAtomsNat`. -/
abbrev affModelK (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) : P2Model (2 + 1) r :=
  (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toModel
    ((affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).withL2Local
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
      (affDrE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (affD2rE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (fun n b z => Real.exp s * ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affKap ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) L
          ((2 * β0 - d) / 16)) n b z))) d)

/-- **`HypNlBetaLocal` on `{η₀}` for `affModelK s`** (`prop:nlbeta`(b)): inputs are the design conditions only. -/
theorem affFamilyK_hypNlBetaLocal_nat (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) {η0} :=
  nlbeta_hypNlBetaLocal_linkFamily_rep a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx
    (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn) hK hfill hcK hKn _ _ _
    (affRepK_localM_nat a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx
      (affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn) hK hfill) {η0}
    (affFamily_hH_nat a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hw hCn) Ds hCm hmenv

/-- **`thm:part2`(b) with the smoothness unknown for `affModelK s`** (`prop:nlbeta`(a),(b)) on `H = {η₀}`. Named
hypothesis: `thm:lk-main` (`P2LkMain`, fields (a), (b), (c)). -/
theorem affFamilyK_nlbeta_b_nat (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (tool : P2LkMain (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) (fun n => (K n : ℝ)))
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    Ds.InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({η0} : Set (P2Vec r)), M.Expand T η) :=
  P2_prop_nlbeta_ab Ds _ (Fin.last 2) tool {η0}
    (nlbeta_hypNlBetaInfo_linkFamily_nat a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx
      _ hK hfill hcK hKn Ds hCm hmenv)
    (affFamilyK_hypNlBetaLocal_nat a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn
      w Cn hw hCn Ds hCm hmenv) hb hdes

end MLEJets.NlBetaW
