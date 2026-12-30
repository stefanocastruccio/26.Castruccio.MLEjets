import MLEJets.W.NlBetaAffScoreK
import MLEJets.Bridge.K2r.W_NlBetaAffInfoK
import MLEJets.Bridge.K2r.W_NlBetaAffLan

/-! Generated (version 51m): the theorems of `W/NlBetaAffScoreK.lean` used by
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

/-- **The uniform score approximation at `η₀` for `affModelK s`** (no named input): `L2Rep.scoreUnifHS_L4` on
`affL2RepNat` (whitening, `LocalM`, `RegL4`, the `C²` of (E) `affD2rE_continuous`, `NuisCondEigen` at `η₀` by
`L2Rep.nuisCondEigen_base_L4`), moved to the skeleton by `p2ScoreCubeWithin_of_exper` and
`P2Model.ScoreCubeWithin.unifScoreApprox` (which identifies `Z`, `Γ` with `M.Z`, `M.Γn` via `M.IsGaussian`). -/
theorem affModelK_unifScoreApprox_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) M.η0 ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0) := by
  intro M
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  have hc := affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
  set R := affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ with hRdef
  have hdv : hc.cov.IsDeriv := (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).covData_isDeriv
  have hW : R.WhitensAt hc.cov.Sig _ :=
    L2Rep.whitensAt_of_whitensCov (affL2RepNat_whitens a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ)
  have hLM : R.LocalM := affL2Rep_localM_nat_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill
  have hR : R.RegL4 := affL2Rep_regL4 a ha hdm hmβ Wq τ0 η0 L K xd _ _ σ0sq hσ hD hxD (by linarith) le_rfl
  have hη : NuisCondEigen hc.cov R.η₀ := L2Rep.nuisCondEigen_base_L4 hdv hW rfl hLM hR
  have hc1 : ∀ i j, Tendsto (fun n => hc.cov.info n R.η₀ i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self (hc.cov.info n hc.cov.η₀ i j)).symm
  have hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ b x,
      ContinuousOn (fun u => R.D2r n b u R.η₀ x) (Metric.closedBall 0 T) := fun T =>
    Eventually.of_forall fun n b x => (affD2rE_continuous a η0 L _ σ0sq n b R.η₀ x).continuousOn
  exact P2Model.ScoreCubeWithin.unifScoreApprox hc.toP2IsCovAt.isGaussian
    (p2ScoreCubeWithin_of_exper hc (affModelK_p2CovD_eq a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn)
      (L2Rep.scoreUnifHS_L4 hc.cov.isCovExper_toExper hdv hW hLM hR hC2 hη hc1).toWithin)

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

/-- **`thm:part2`(b) with the smoothness unknown for `affModelK s` on `H = {η₀}`**: `ass:infoeps`, LAN, stability in
the nuisance and the one-step expansion. Inputs: the design conditions only (`affFamilyK_nlbeta_b_base'` with the
score approximation `affModelK_unifScoreApprox`). -/
theorem affFamilyK_nlbeta_b_K2r (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    Ds.InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({η0} : Set (P2Vec r)), M.Expand T η) :=
  affFamilyK_nlbeta_b_base'_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw
    hCn Ds hCm hmenv
    (affModelK_unifScoreApprox_K2r a ha hdm hmβ Wq τ0 η0 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn) hb hdes

end MLEJets.NlBetaW
end
