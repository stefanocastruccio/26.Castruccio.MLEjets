import MLEJets.NlBetaAffLan
import MLEJets.Bridge.P2L2BaseAtoms

/-!
# `prop:nlbeta`(b) / `thm:part2`(b) with the smoothness unknown: the non-local atoms, and the full (b)

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b); main text `thm:part2`(b) (LAN, stability in the nuisance,
efficiency of the one-step estimator, smoothness unknown, measurement error).

For the affine-link Matérn family with noise and the natural norming, the atoms of `HypC` that are not local
(`specLo`/`specHi` at `(0,η)`, `nuis1` on `[η₀,η]`, `baseB η`) are read on the `L²` representation `C.l2Rep` of the
noisy covariance (`P2Atoms.withL2Spec`, `withL2Nuis`, `withL2Base`), so that:

* **`affL2RepNat_whitens`, `affL2RepNat_localM`, `affL2RepNat_regL4`**: the representation whitens `Σₙ(·,η)`
  (`l2Rep_whitens`), and satisfies `LocalM` (`affL2Rep_localM_nat`) and `RegL4` (`affL2Rep_regL4`);
* **`affFamily_hH_nat`**: the input `hH` of `nlbeta_hypNlBetaLocal_affFamily_natI` on `H = {η₀}` (`P2Atoms.hH_base`);
* **`affFamily_hypNlBetaLocal_nat`**: `HypNlBetaLocal` on `H = {η₀}` for these atoms, with no input beyond the
  design conditions of the paper;
* **`affFamily_nlbeta_b_nat`**: the full conclusion of `P2_prop_nlbeta_ab` (`ass:infoeps`, LAN, stability in the
  nuisance, efficiency of the one-step estimator) on `H = {η₀}`, from `thm:lk-main` (`P2LkMain`, named hypothesis).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The noisy covariance data of the affine-link family with the natural norming. -/
abbrev affCNat (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) :=
  (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyCov L K xd
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ

/-- The base (density at the truth and whitening) of `affCNat`. -/
abbrev affBNat (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) :=
  (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyBase L K xd
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ

/-- **The `L²` representation of the affine-link family with noise, natural norming** (`C.l2Rep` with the symbol
derivatives `affDrE`, `affD2rE` and the envelopes `Δ_b·affEnv`, `εₙ = affEps Δ ((2β₀−d)/16)`). -/
abbrev affL2RepNat (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) :=
  (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).l2Rep (affBNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ)
    (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
    (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
    (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
      affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
        ((2 * β0 - d) / 16)) n b z)

/-- **The atoms of the affine-link family**: those of `A0`, with `specLo`/`specHi`/`sigR`, `nuis1` (envelope `w`,
constant `Cn`) and `baseB` read on `affL2RepNat` (`P2Atoms.withL2Spec`, `withL2Nuis`, `withL2Base`). -/
abbrev affAtomsNat (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) : P2Atoms (2 + 1) r K :=
  ((A0.withL2Spec (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ)).withL2Nuis
    (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ) w Cn).withL2Base
    (X := (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ)
    (fun n u η => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n (WithLp.toLp 2 u) η)

/-- The representation whitens `Σₙ(·,η)` by the base whitening (`l2Rep_whitens`). -/
theorem affL2RepNat_whitens (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) :
    (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).WhitensCov
      (fun n u η => (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).Sig n (WithLp.toLp 2 u) η)
      (affBNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).W :=
  (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).l2Rep_whitens _ _ _ _

/-- **The non-local input `hH` on `H = {η₀}`** for the atoms `affAtomsNat` (spectral bounds at `(0,η₀)`, (N) on
`[η₀,η₀]`, (B) at `η₀`), from the design conditions only. -/
theorem affFamily_hH_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) :
    ∀ η ∈ ({η0} : Set (P2Vec r)),
      (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop,
        c1 ≤ (affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).specLo n 0 η ∧
        (affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η,
        (affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).nuis1 n 0 η') ∧
      (affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).baseB η := by
  set P := linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0
  have hdlt : (d : ℝ) < 2 * β0 := by have := P.dim_lt; simpa [P, linkNlBeta] using this
  have hLoc := affL2Rep_localM_nat a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  have hReg := affL2Rep_regL4 a ha hdm hmβ τ0 η0 L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    hD hxD (εb := (2 * β0 - d) / 16) (by linarith) le_rfl
  exact P2Atoms.hH_base A0 _ (affL2RepNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ)
    (affL2RepNat_whitens a ha hdm hmβ τ0 η0 L K xd σ0sq hσ) hLoc hReg w Cn hw hCn
    (hK.eventually_gt_atTop 0)

/-- **`HypNlBetaLocal` on `H = {η₀}` for the affine-link family, natural norming, atoms `affAtomsNat`**
(`prop:nlbeta`(b)): `nlbeta_hypNlBetaLocal_affFamily_natI` with `hH` from `affFamily_hH_nat`. Inputs: the design
conditions of the paper only (orders, fill distance, `menv` bound). -/
theorem affFamily_hypNlBetaLocal_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toModel
        ((affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).withL2Local
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
          (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
            affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
              ((2 * β0 - d) / 16)) n b z)) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) {η0} :=
  nlbeta_hypNlBetaLocal_affFamily_natI a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx
    (affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn) hK hfill hcK hKn {η0}
    (affFamily_hH_nat a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn hw hCn) Ds hCm hmenv

/-- **`thm:part2`(b) with the smoothness unknown, affine-link Matérn family with noise, natural norming**
(`prop:nlbeta`(a),(b)): `ass:infoeps`, LAN at `η₀`, stability in the nuisance (`Γₙ(η) - Γₙ(η₀) → 0`,
`Zₙ(η) - Zₙ(η₀) → 0`) and the expansion of every admissible one-step estimator, on `H = {η₀}`. Named hypothesis:
`thm:lk-main` (`P2LkMain`, fields (a), (b), (c)); all other inputs are the design conditions of the paper. -/
theorem affFamily_nlbeta_b_nat (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toModel
        ((affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).withL2Local
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
          (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
            affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
              ((2 * β0 - d) / 16)) n b z)) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    (tool : P2LkMain ((affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toModel
        ((affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).withL2Local
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
          (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
            affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
              ((2 * β0 - d) / 16)) n b z)) d)) (fun n => (K n : ℝ)))
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := (affCNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ).toModel
        ((affAtomsNat a ha hdm hmβ τ0 η0 L K xd σ0sq hσ A0 w Cn).withL2Local
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
          (affDrE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (affD2rE a η0 L ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
          (fun n b z => (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
            affEnv a η0 L σ0sq (affEps ((linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
              ((2 * β0 - d) / 16)) n b z)) d)
    Ds.InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({η0} : Set (P2Vec r)), M.Expand T η) :=
  P2_prop_nlbeta_ab Ds _ (Fin.last 2) tool {η0}
    (nlbeta_hypNlBetaInfo_linkFamily_nat a (affLinkData hmβ) ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx
      _ hK hfill hcK hKn Ds hCm hmenv)
    (affFamily_hypNlBetaLocal_nat a ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn
      w Cn hw hCn Ds hCm hmenv) hb hdes

end MLEJets.NlBeta
