import MLEJets.W.NlBetaAffBaseK
import MLEJets.Bridge.LRc.Data
import MLEJets.Bridge.LRc.NlBetaMaternAff
import MLEJets.Bridge.LRc.W_NlBetaAffLan
import MLEJets.Bridge.LRc.W_NlBetaAffModelK

/-! Generated (version 51m): the theorems of `W/NlBetaAffBaseK.lean` used by
`thm:part2`(c) (a)(iii)+(b) (`affFamilyK_nlbeta_b`), restated on locally regular designs (`ass:nlregular`, bundled as
`NlRegData`; Construction 4 via `constr4_mixed_concrete`); names `…_LR51`. -/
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

/-- **`thm:part2`(b) with the smoothness unknown for `affModelK s` on `H = {η₀}`, without `P2LkMain`**: LAN derived
(`affFamily_lan_nat`); named inputs: the uniform score approximation (`hscore`) and information approximation
(`hinfo'`) at `η₀` (the content of `thm:lk-main`(b) at `η* = η₀`). -/
theorem affFamilyK_nlbeta_b_base_LR51 (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd)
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
    (affFamily_lan_nat_LR51 a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hxD hx _ hK hLR) hscore hinfo'
    (nlbeta_hypNlBetaInfo_linkFamily_nat_LR51 a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hxD hx
      _ hK hLR hcK hKn Ds hCm hmenv)
    (affFamilyK_hypNlBetaLocal_nat_LR51 a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hxD hx A0 hK hLR hcK hKn
      w Cn hw hCn Ds hCm hmenv) hb hdes

end MLEJets.NlBetaW
end
