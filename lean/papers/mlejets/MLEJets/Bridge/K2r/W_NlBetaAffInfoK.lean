import MLEJets.W.NlBetaAffInfoK
import MLEJets.Bridge.K2r.W_NlBetaAffBaseK
import MLEJets.Bridge.K2r.W_NlBetaAffLan

/-! Generated (version 51m): the theorems of `W/NlBetaAffInfoK.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`InfoUnif η₀` for `affModelK s`** (no named input). -/
theorem affModelK_infoUnif_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) :
    (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).InfoUnif η0 := by
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  have hc := affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  exact hc.infoUnif_of_l2Rep_L4 (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).covData_isDeriv
    (R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ)
    (L2Rep.whitensAt_of_whitensCov (affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ)) rfl
    (affL2Rep_localM_nat_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill)
    (affL2Rep_regL4 a ha hdm hmβ Wq τ0 η0 L K xd _ _ σ0sq hσ hD hxD (by linarith) le_rfl)

end MLEJets.NlBetaW
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open scoped ENNReal Matrix
variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(b) with the smoothness unknown for `affModelK s` on `H = {η₀}`, without `P2LkMain`**:
`affFamilyK_nlbeta_b_base` with the information approximation proved (`affModelK_infoUnif`). Named input: the uniform
score approximation at `η₀` (`hscore`). -/
theorem affFamilyK_nlbeta_b_base'_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    (hscore : let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
      UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) M.η0 ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
        (fun n => M.Γn n M.η0))
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    Ds.InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({η0} : Set (P2Vec r)), M.Expand T η) :=
  affFamilyK_nlbeta_b_base_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw
    hCn Ds hCm hmenv hscore
    (affModelK_infoUnif_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn) hb hdes

end MLEJets.NlBetaW
end
