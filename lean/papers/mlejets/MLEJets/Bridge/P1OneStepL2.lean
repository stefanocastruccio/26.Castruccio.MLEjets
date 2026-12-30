import MLEJets.Bridge.P1ScoreMle
import MLEJets.Bridge.L2InfoUnif
import MLEJets.DeriveScoreWithin
import MLEJets.Bridge.P1ScoreModel

/-!
# Part 1: `thm:genmle`(a) (one-step estimator) on the `L²` route, without `LikThm`

`thm:lk-main`(b) (supplement `tool_lik.tex`): "Let the hypotheses of (c) hold at `η*`, let `Δ⁻¹(ϑ̃-ϑ₀) = O_P(1)` under
`P₀`, and `ϑ̂ = ϑ̃ + Î⁻¹∇_ϑℓₙ(ϑ̃,η*)`, with `Î = Iₙ(ϑ̃,η*)` or any `Î` with `Δ{Î - Iₙ(ϑ̃,η*)}Δ → 0` in `P₀`-probability.
Then `Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`, for every `η` at which the hypotheses of (c) hold."

* `onestep_of_l2RepAt` (generic, `CovData`/`L2Rep`): the one-step expansion under every `P_{ϑ₀,η}` and efficiency
  (`AttainsAt`), from an `L²` representation based at `η*` (`WhitensAt`, `LocalM`, `Reg`, `C²` of (E)), `NuisCondEigen`
  at `η₀`, `η*`, `η`, `GaussCond0` and `HypC` at `η₀`, `η*`, `η`. Route: `L2Rep.scoreUnifHS` (score), `L2Rep.infoField_unif`
  (information), `unifScoreApprox_whitened_iff`, `expandsUnder_oneStepEst_of_unif`, then (c5) `c5_of_cov_eigen` and
  `c5_attains_of_cov_eigen` — the `L²` analogue of `lkB_of_cov` (Part 3: `onestep_ingredients_noNuis`).
* `P1CovData.onestep_of_baseB`: for the Part 1 data, the representation at `η*` is the re-based one carried by (B) at
  `η*` (`BaseB`: `LocalM`, `Reg` of `(C.rebase η* …).l2Rep`), plus continuity in `u` of `∂_u∂_{u_a}r` (the `C²` of
  `ass:score`(a): "log f is twice continuously differentiable in the parameters").
* `genmle_a_P1L2`: `thm:genmle`(a) for the Part 1 model on an arbitrary design, with the hypotheses of `genlan_P1L2`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {Y : Type*} [MeasurableSpace Y]

/-- **One-step estimator, `L²` route** (`thm:lk-main`(b) with (c5)): for a Gaussian experiment `X` of covariance data
`C` with an `L²` representation `R` based at `η* = R.η₀` (whitening `V` of `Σₙ(·,η*)`, local hypotheses `LocalM`,
regularity `Reg`, continuity of `∂_u∂_{u_a}r_{u,η*}` on balls), `C.IsDeriv`, `GaussCond0`, `NuisCondEigen` and `HypC`
at `η₀`, `η*` and `η`, a pilot `T = O_P(1)` under `P₀` and an admissible `Î`: the one-step estimator
`oneStepEst X.sc Î T η*` expands under `P_{ϑ₀,η}` and attains the bound there. -/
theorem onestep_of_l2RepAt {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper X C) (hd : C.IsDeriv) {R : L2Rep q N m Y} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.Reg)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T))
    (h0 : GaussCond0 C) (hη0 : NuisCondEigen C C.η₀) (hηs : NuisCondEigen C R.η₀) (Rp : Rep q N d)
    (hH0 : HypC X Rp X.η₀) (hHs : HypC X Rp R.η₀)
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hT : BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) R.η₀ i j))
    {η : N} (hη : NuisCondEigen C η) (hHη : HypC X Rp η) :
    ExpandsUnder X (oneStepEst X.sc Ihat T R.η₀) η η ∧ AttainsAt X (oneStepEst X.sc Ihat T R.η₀) η := by
  have hc1X := c1_of_cov_eigen hX h0 hηs Rp hHs
  have hc1 : ∀ i j, Tendsto (fun n => C.info n R.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0) := by
    intro i j
    have := hc1X i j
    rwa [hX.Γ_eq, hX.η₀_eq] at this
  have hs := L2Rep.scoreUnifHS hX hd hW hL hR hC2 hηs hc1
  have hsX := unifScoreApprox_whitened_iff.1 (hs.toWithin.unifScoreApprox hX.isGaussianExper)
  have hinfo : X.InfoUnif R.η₀ := by
    intro T' ε hε
    filter_upwards [L2Rep.infoField_unif hd hW hL hR hc1 T' ε hε] with n hn u hu i j
    rw [hX.I_eq, hX.Γ_eq, hX.η₀_eq]
    exact hn u hu i j
  have hEig : EigBdd (fun n => X.Γ n X.η₀) := hHs.1.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have e0 := expandsUnder_oneStepEst_of_unif hEig hZ hsX hinfo hT hadm
  have hη0' : NuisCondEigen C X.η₀ := hX.η₀_eq ▸ hη0
  have e1 := c5_of_cov_eigen hX hη0' hη Rp hH0 hHη _ e0
  exact ⟨e1, c5_attains_of_cov_eigen hX h0 hη Rp hHη e1⟩

end Generic

/-! ### The Part 1 data: the representation at `η*` from (B) at `η*` -/

section Concrete

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1CovData

variable {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- **One-step estimator for the Part 1 data, `L²` route**: the representation based at `η*` is the re-based one of
(B) at `η*` (`BaseB`), whose `C²` side is the continuity in `u` of `∂_u∂_{u_a}r_{u,η*}` (`ass:score`(a): `log f` twice
continuously differentiable in the parameters). -/
theorem onestep_of_baseB {X : Exper (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N}
    (hX : IsCovExper X (C.toCovData hx hpos DrE)) (hd : (C.toCovData hx hpos DrE).IsDeriv) {ηs : N}
    (hB : BaseB C DrE D2rE ηs)
    (hD2c : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a ω, ContinuousOn (fun u => D2rE n a u ηs ω) (Metric.closedBall 0 T))
    (h0 : GaussCond0 (C.toCovData hx hpos DrE)) (hη0 : NuisCondEigen (C.toCovData hx hpos DrE) C.η0)
    (hηs : NuisCondEigen (C.toCovData hx hpos DrE) ηs) (Rp : Rep q N d)
    (hH0 : HypC X Rp X.η₀) (hHs : HypC X Rp ηs)
    {T : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Fin q → ℝ} (hT : BddP (Pb X X.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, ConvP (Pb X X.η₀) (fun n ω => Ihat n ω i j - X.I n (T n ω) ηs i j))
    {η : N} (hη : NuisCondEigen (C.toCovData hx hpos DrE) η) (hHη : HypC X Rp η) :
    ExpandsUnder X (oneStepEst X.sc Ihat T ηs) η η ∧ AttainsAt X (oneStepEst X.sc Ihat T ηs) η := by
  obtain ⟨fη, hF, hp, hm, Wh', Me', hL', hR'⟩ := hB
  set R := (C.rebase ηs fη hF hp hm).l2Rep Wh' (fun n => scaleD C.f0 fη (DrE n))
    (fun n a => scaleD C.f0 fη (D2rE n a)) Me'
  have hW : R.WhitensAt (C.toCovData hx hpos DrE).Sig Wh'.W :=
    L2Rep.whitensAt_of_whitensCov (l2Rep_whitens (C := C.rebase ηs fη hF hp hm) (Wh := Wh') _ _ Me')
  have hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T) :=
    fun T => (hD2c T).mono fun n hn a x => (hn a x.1).const_smul (C.f0 x.1 / fη x.1)
  exact onestep_of_l2RepAt (R := R) hX hd hW hL' hR' hC2 h0 hη0 hηs Rp hH0 hHs hT hadm hη hHη

end P1CovData

end Concrete

/-! ### `thm:genmle`(a) for the Part 1 model -/

section Main

open P1CovData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {C : P1CovData q N d} {hx : ∀ n, Function.Injective (C.x n)} {hpos : ∀ n u η ω, 0 < C.F n u η ω}
  {DrE : ℕ → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {D2rE : ℕ → Fin q → (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin d) → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Wh : C.Whitening} {m : Fin q → EuclideanSpace ℝ (Fin d) → ℝ} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)}
  {Hs : Set N} {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (C.K n))) q N d)

/-- **`thm:genmle`(a) (one-step estimator) for the Part 1 model on an arbitrary design, `L²` route, without
`LikThm`**: the hypotheses of `genlan_P1L2_wN` (no `FieldThm`, no `hFH`: not used), the continuity in `u` of
`∂_u∂_{u_a}r_{u,η*}` (`C²` of `ass:score`(a)), a pilot `Δ⁻¹(ϑ̃-ϑ₀) = O_P(1)` under `P₀` and an admissible `Î`
(`Δ(Î - Iₙ(ϑ̃,η*))Δ → 0` in `P₀`-probability). Then for every `η ∈ H₂` the one-step estimator expands under
`P_{ϑ₀,η}` and attains the bound there (`AttainsAt`). (`hypC_of_verify` with `verifyLemma_p1L2`; `HypCM`, (B),
`IsDeriv`, `hdri` derived as in `genlan_P1L2_full`/`genmle_b_P1L2_wN`; `onestep_of_baseB`.) -/
theorem genmle_a_P1L2_wN (hR : M.R = C.toRep Wh DrE D2rE M.Δ m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E (C.toCovData hx hpos DrE))
    (hdr : ∀ n a u η, Measurable fun ω => DrE n u η ω (Pi.single a 1))
    (hC2 : ∀ n u η ω, HasFDerivAt (fun v => C.F n v η ω / C.f0 ω - 1) (DrE n u η ω) u ∧
      ∀ a, HasFDerivAt (fun v => DrE n v η ω (Pi.single a 1)) (D2rE n a u η ω) u)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, C.DT n ω ≤ ENNReal.ofReal C₀)
    (hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M C DrE D2rE m Cs M.𝒰 Hc)
    (hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧ P1SymbInputs M C DrE D2rE m Cs M.𝒰θ H)
    (hdom : ∀ n η a, ∃ ε > 0, ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ ω, ∀ t ∈ Metric.ball (0 : ℝ) ε, |DrE n (t • Pi.single a 1) η ω (Pi.single a 1)| * C.f0 ω ≤ b ω)
    (hmm : ∀ a, Measurable (m a)) {γ' : ℝ} (hγ' : (d : ℝ) < 2 * γ') {H₂ Hc : Set N}
    (hN : ∀ η ∈ Hc, (C.l2Rep Wh DrE D2rE (envP1 M.Δ m Cs)).HN1seg (wN γ') η)
    (hFη : ∀ η ∈ H₂, ∀ n, C.F n 0 η = C.F 0 0 η)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    {ηs : N} (hηs : ηs ∈ H₂)
    (hD2c : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a ω, ContinuousOn (fun u => D2rE n a u ηs ω) (Metric.closedBall 0 T))
    {T : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Fin q → ℝ} (hT : BddP (Pb M.E M.E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (C.K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, ConvP (Pb M.E M.E.η₀) (fun n ω => Ihat n ω i j - M.E.I n (T n ω) ηs i j)) :
    ∀ η ∈ H₂, ExpandsUnder M.E (oneStepEst M.E.sc Ihat T ηs) η η ∧
      AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η := by
  have hnorm := info_norming M hΓ hΔ hpsd hJ hinfo
  have hη₀c : M.E.η₀ ∈ Hc := hHc.2.2.1 hη₀
  have I := hmain Hc hHc.1 hHc.2.1 hη₀c hHc.2.2.2 hel hsc hnorm
  have hC0 : C.η0 ∈ Hc := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hη₀c
  obtain ⟨C₀, hC⟩ := l2Rep_hypCM (Wh := Wh) I hC0 hdr hC2 hmm hnorm.2.1 hdens (l2Rep_HW hγ' _) hN
  have hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1) := fun n η a => hdr n a 0 η
  have hdri := integrable_dSig_of_dom DrE hdrm hdom
  have hBase : ∀ η ∈ H₂, BaseB C DrE D2rE η :=
    fun η hη => baseB_of_symb hx hpos I (hHc.2.2.1 hη) (hFη η hη) hdr hC2 hmm hnorm.2.1
  have hd : (C.toCovData hx hpos DrE).IsDeriv :=
    isDeriv_toCovData hx hpos DrE (fun n u η ω => (hC2 n u η ω).1) hdrm hdom
  have hc := hypC_of_verify M (verifyLemma_p1L2 hR hdr hC2 hdens hmain hglob) hel hsc hnorm hHc hη₀
  have hc0 := hC _ hC0
  have h0 := paperHyp0L2_of_l2Rep (hx := hx) (hpos := hpos) Wh hdrm hdri hc0.1 hc0.2.1 hC
  have g0 := gaussCond0_of_repMatL2 h0
  have hcond : ∀ η ∈ H₂, NuisCondEigen (C.toCovData hx hpos DrE) η := fun η hη =>
    nuisCondEigen_of_repMatL2 h0 (paperHypNuisL2_of_l2Rep Wh hdrm hdri (hHc.2.2.1 hη) (hBase η hη))
  have hC0' : C.η0 ∈ H₂ := by
    have := hX.η₀_eq; simp only [toCovData] at this; rw [← this]; exact hη₀
  intro η hη
  exact onestep_of_baseB hX hd (hBase ηs hηs) hD2c g0 (hcond _ hC0') (hcond ηs hηs) M.R (hc _ hη₀) (hc ηs hηs)
    hT hadm (hcond η hη) (hc η hη)

end Main

/-! ### `thm:genmle`(a) for a parametric family (`P1ScoreFamily`) -/

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **The `C²` side**: if `θ ↦ ∂_θ∂_{θ_a}log f_{θ,η}(ω)` is continuous on a set `V` (`ass:score`(a): `log f` twice
continuously differentiable on `U × H'`), then `u ↦ ∂_u∂_{u_a}r_{u,η}(ω)` is continuous on every `S` mapped into `V` by
`u ↦ ϑ₀ + Δₙu` (`ℓ`, `∂ℓ` are continuous, being differentiable). -/
theorem D2rE_continuousOn (P : P1ScoreFamily q N d) (Δ : ℕ → Fin q → ℝ) {η : N} {V : Set (Fin q → ℝ)}
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) V) (n : ℕ) (a : Fin q) (ω : EuclideanSpace ℝ (Fin d))
    {S : Set (Fin q → ℝ)} (hS : MapsTo (fun u => p3Loc P.θ0 (Δ n) u) S V) :
    ContinuousOn (fun u => P.D2rE Δ n a u η ω) S := by
  have hp : Continuous fun u : Fin q → ℝ => p3Loc P.θ0 (Δ n) u :=
    continuous_const.add (continuous_pi fun b => continuous_const.mul (continuous_apply b))
  have hℓ : Continuous fun θ => P.ℓ θ η ω :=
    continuous_iff_continuousAt.2 fun θ => (P.d1 θ η ω).continuousAt
  have hDb : ∀ b, Continuous fun θ => P.Dℓ θ η ω (Pi.single b 1) := fun b =>
    continuous_iff_continuousAt.2 fun θ => (P.d2 b θ η ω).continuousAt
  have hD : Continuous fun θ => P.Dℓ θ η ω := by
    refine continuous_clm_apply.2 fun y => ?_
    have e : (fun θ => P.Dℓ θ η ω y) = fun θ => ∑ b, y b * P.Dℓ θ η ω (Pi.single b 1) :=
      funext fun θ => clm_apply_eq_sum _ y
    rw [e]
    exact continuous_finsetSum _ fun b _ => continuous_const.mul (hDb b)
  unfold D2rE
  refine ((((Real.continuous_exp.comp (hℓ.comp hp)).div_const _).mul continuous_const).continuousOn.smul ?_)
  refine ContinuousOn.clm_comp ?_ continuousOn_const
  exact (((hDb a).comp hp).smul (hD.comp hp)).continuousOn.add ((hD2c a ω).comp hp.continuousOn hS)

/-- The `C²` side on balls, eventually (`Δₙ → 0`, `V ∈ 𝓝ϑ₀`; `balls_locSet`). -/
theorem D2rE_continuousOn_balls (P : P1ScoreFamily q N d) {Δ : ℕ → Fin q → ℝ}
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) {η : N} {V : Set (Fin q → ℝ)} (hV : V ∈ 𝓝 P.θ0)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) V) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ a ω, ContinuousOn (fun u => P.D2rE Δ n a u η ω) (Metric.closedBall 0 T) :=
  (P.balls_locSet hΔ hV T).mono fun n hn a ω => P.D2rE_continuousOn Δ hD2c n a ω fun _ hu => hn hu

end P1ScoreFamily

namespace P1ScoreFamily

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} {hx : ∀ n, Function.Injective (x n)}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (K n))) q N d)
  {Wh : (P.cov K x M.Δ).Whitening} {Cs : ℝ} {𝒰 : ℕ → Set (Fin q → ℝ)} {Hs : Set N}
  {kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

/-- **`thm:genmle`(a) for a parametric family satisfying `ass:ellip`, `ass:score`(a)** (`P1ScoreFamily`) on a design
in a bounded set: `genmle_a_P1L2_wN` with the family-side inputs derived as in `genlan_P1Score`, the `C²` side from the
continuity of `θ ↦ ∂²log f_{θ,η*}` on a neighbourhood `V` of `ϑ₀` (`D2rE_continuousOn_balls`). Pilot `Δ⁻¹(ϑ̃-ϑ₀) = O_P(1)` under `P₀`, `Î` admissible. -/
theorem genmle_a_P1Score (hR : M.R = (P.cov K x M.Δ).toRep Wh (P.DrE M.Δ) (P.D2rE M.Δ) M.Δ P.m Cs 𝒰 Hs kl₁ kl₂)
    (hX : IsCovExper M.E ((P.cov K x M.Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE M.Δ)))
    {Dset : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hR𝒰 : ∀ n, M.𝒰 n ⊆ 𝒰 n ∧ M.𝒰θ n ⊆ 𝒰 n) (hRH : M.H' ⊆ Hs) (hH' : M.H' ⊆ P.H')
    (h𝒰 : ∀ n, ∀ u ∈ M.𝒰 n, p3Loc P.θ0 (M.Δ n) u ∈ P.U) (h𝒰θ : ∀ n, ∀ u ∈ M.𝒰θ n, p3Loc P.θ0 (M.Δ n) u ∈ P.U)
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰 n)
    (hballsθ : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ M.𝒰θ n)
    (hΔ0 : ∀ n a, 0 ≤ M.Δ n a) (hCs1 : 1 ≤ Cs) (hCs : P.Cb ≤ Cs)
    (hL2 : ∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a,
      ∫⁻ ω, ENNReal.ofReal ((M.Δ n a * P.m a ω) ^ 2) ∂(volume.withDensity ((P.cov K x M.Δ).DT n)) ≤
        ENNReal.ofReal C')
    (hP : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀)
    {H₂ Hc : Set N}
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H₂)
    {ηs : N} (hηs : ηs ∈ H₂) {V : Set (Fin q → ℝ)} (hV : V ∈ 𝓝 P.θ0)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) V)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hT : BddP (Pb M.E M.E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, ConvP (Pb M.E M.E.η₀) (fun n ω => Ihat n ω i j - M.E.I n (T n ω) ηs i j)) :
    ∀ η ∈ H₂, ExpandsUnder M.E (oneStepEst M.E.sc Ihat T ηs) η η ∧
      AttainsAt M.E (oneStepEst M.E.sc Ihat T ηs) η := by
  have hdens := P.hdens K x M.Δ hD hx hxD
  have hmain : ∀ Hc : Set N, IsCompact Hc → Convex ℝ Hc → M.E.η₀ ∈ Hc → Hc ⊆ M.H' → M.Ellip → M.ScoreA →
      Norming M → P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰 Hc :=
    fun Hc _ _ _ hHcH _ _ _ => P.symbInputs M K x hΔ0 hCs1 hCs h𝒰 (hHcH.trans hH') hballs hL2
      (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).1) (hHcH.trans hRH))
  have hglob : ∀ H H₁ : Set N, IdentAss M H → H ⊆ M.H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → M.Ellip →
      M.ScoreA → Norming M → HypP M.Uθ M.𝒰θ H H₁ M.E.η₀ ∧
        P1SymbInputs M (P.cov K x M.Δ) (P.DrE M.Δ) (P.D2rE M.Δ) P.m Cs M.𝒰θ H :=
    fun H H₁ h1 h2 h3 h4 h5 h6 h7 h8 => ⟨hP H H₁ h1 h2 h3 h4 h5 h6 h7 h8,
      P.symbInputs M K x hΔ0 hCs1 hCs h𝒰θ (h2.trans hH') hballsθ hL2
        (P1ScoreFamily.nuis_base_mono hR (fun n => (hR𝒰 n).2) (h2.trans hRH))⟩
  have hN : ∀ η ∈ Hc, ((P.cov K x M.Δ).l2Rep Wh (P.DrE M.Δ) (P.D2rE M.Δ) (envP1 M.Δ P.m Cs)).HN1seg
      (wN P.γ') η := fun η hη => P.hN1seg K x M.Δ hΔ0 hCs (hH' (hHc.2.2.2 hη))
  have hFη : ∀ η ∈ H₂, ∀ n, (P.cov K x M.Δ).F n 0 η = (P.cov K x M.Δ).F 0 0 η :=
    fun η _ n => P.hFη K x M.Δ η n
  exact genmle_a_P1L2_wN (C := P.cov K x M.Δ) (hx := hx) (hpos := fun _ _ _ _ => Real.exp_pos _)
    (DrE := P.DrE M.Δ) (D2rE := P.D2rE M.Δ) (Wh := Wh) (m := P.m) (Cs := Cs) M hR hX (P.hdr M.Δ)
    (P.hC2 K x M.Δ) hdens hmain hglob (P.hdom K x M.Δ) P.measurable_m P.γ'_gt hN hFη hΓ hΔ hpsd hJ hel hsc hinfo
    hHc hη₀ hηs (P.D2rE_continuousOn_balls (info_norming M hΓ hΔ hpsd hJ hinfo).2.1 hV hD2c) hT hadm

end P1ScoreFamily

/-! ### On the family's model, and from the paper's assumptions (`P1ScoreLocal'`) -/

section OneStepModel

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **`thm:genmle`(a) for a family satisfying `ass:ellip`, `ass:score`(a), on its model**: `genmle_a_P1Score` with
the model links derived as in `genlan_P1Score_model`. Kept: `ass:info`, the `C²` of `∂²log f` at `η*` near `ϑ₀`,
the pilot and `Î`. -/
theorem genmle_a_P1Score_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {H₂ Hc : Set N} (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜))
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hη₀ : P.η0 ∈ H₂)
    {ηs : N} (hηs : ηs ∈ H₂) {V : Set (Fin q → ℝ)} (hV : V ∈ 𝓝 P.θ0)
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) V)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hT : BddP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => Ihat n ω i j - (𝓜).E.I n (T n ω) ηs i j)) :
    ∀ η ∈ H₂, ExpandsUnder (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) η η ∧
      AttainsAt (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) η := by
  have hJ : ∀ a, Tendsto (fun n => (𝓜).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜).Δ n a = 1 / √((𝓜).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜) hΓ hΔ hpsd hJ hinfo
  have hΔ0 : ∀ n a, 0 ≤ (𝓜).Δ n a := fun n a => by
    show 0 ≤ 1 / √(P.Iθ K x hx n a a); positivity
  have hUn : P.U ∈ 𝓝 P.θ0 := by
    obtain ⟨ε, hε, hU⟩ := hΘU
    exact Metric.mem_nhds_iff.2 ⟨ε, hε, fun θ' h =>
      hU P.θ0 (mem_of_mem_nhds hΘ) θ' (by rwa [Metric.mem_ball, dist_eq_norm] at h)⟩
  have hballs := P.balls_locSet hnorm.2.1 hUn
  have hL2 := P.L2_model hx hD hxD hK hnorm.2.2.1
  have hP : ∀ H H₁ : Set N, IdentAss (𝓜) H → H ⊆ (𝓜).H' → H₁ ⊆ H → IsClosed H₁ → H₁.Nonempty → (𝓜).Ellip →
      (𝓜).ScoreA → Norming (𝓜) → HypP (𝓜).Uθ (𝓜).𝒰θ H H₁ (𝓜).E.η₀ :=
    fun H H₁ hI _ h1 h2 h3 _ _ hN => ⟨P.locSet_convex _ P.U_convex, P.balls_locSet hN.2.1 hUn,
      P.balls_locSet hN.2.1 hΘ, P.cubeHull_locSet hN.2.1 hΘU, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
      h1, h2, h3⟩
  exact P.genmle_a_P1Score (𝓜) (K := K) (x := x) (hx := hx)
    (Wh := (P.cov K x (P.Δn K x hx)).sqrtWhitening hx) (Cs := P.Cs) (𝒰 := P.locSet (P.Δn K x hx) P.U)
    (Hs := P.H') (kl₁ := kl₁) (kl₂ := kl₂) rfl (CovData.isCovExper_toExper _) hD hxD
    (fun _ => ⟨subset_rfl, subset_rfl⟩) subset_rfl subset_rfl (fun _ _ hu => hu) (fun _ _ hu => hu) hballs hballs
    hΔ0 (le_max_left _ _) (le_max_right _ _) hL2 hP hΓ hΔ hpsd hJ P.ellipP P.scoreP hinfo hHc hη₀ hηs hV hD2c
    hT hadm

end OneStepModel

section OneStepF

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ} (Θ : Set (Fin q → ℝ))

local notation "𝓜" => P1ScoreFamily.model (P.toLocal.extend R hR) K x hx Θ Dset
  (P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) trE2 kl₁ kl₂

/-- **`thm:genmle`(a) (one-step estimator) from the paper's assumptions** (`sections/part1.tex` Theorem 2(b), "and
the one-step estimator attains it"; `thm:lk-main`(b)): for `P : P1ScoreLocal'` (`ass:ellip` at the truth,
`ass:score`(a) on `U × H'`), on the model of its extension, for any `Θ`; with the hypotheses of `genlan_paper_F`, the
`C²` of `ass:score`(a) at `η*` ("`log f` twice continuously differentiable in the parameters": `θ ↦ ∂²log f_{θ,η*}`
continuous on `U`), the pilot `Δ⁻¹(ϑ̃-ϑ₀) = O_P(1)` under `P₀` and `Î` with `Δ(Î - Iₙ(ϑ̃,η*))Δ → 0` in
`P₀`-probability (the paper's conditions of `thm:lk-main`(b)): for every `η ∈ H₂`,
`Δ⁻¹(ϑ̂-ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and `ϑ̂` attains the bound there. -/
theorem genmle_a_paper_F (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) {H₂ Hc : Set N}
    (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H₂ ⊆ Hc ∧ Hc ⊆ P.H') (hHcR : Hc ⊆ Metric.ball P.η0 R) (hη₀ : P.η0 ∈ H₂)
    (hinfo : InfoAss (𝓜)) {ηs : N} (hηs : ηs ∈ H₂) (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin q → ℝ} (hT : BddP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => ‖T n ω‖))
    {Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin q) (Fin q) ℝ}
    (hadm : ∀ i j, ConvP (Pb (𝓜).E (𝓜).E.η₀) (fun n ω => Ihat n ω i j - (𝓜).E.I n (T n ω) ηs i j)) :
    ∀ η ∈ H₂, ExpandsUnder (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) η η ∧
      AttainsAt (𝓜).E (oneStepEst (𝓜).E.sc Ihat T ηs) η := by
  have hr := P.toLocal.rr_pos
  have hηR : ηs ∈ P.toLocal.HR R := ⟨hHc.2.2.2 (hHc.2.2.1 hηs), hHcR (hHc.2.2.1 hηs)⟩
  have hc : ∀ a ω, ContinuousOn (fun θ => (P.toLocal.extend R hR).D2ℓ a θ ηs ω)
      (Metric.ball P.θ0 P.toLocal.rr) := fun a ω =>
    ((hD2c a ω).mono P.toLocal.ball_sub).congr fun θ hθ => P.toLocal.D2ℓe_eq R hR hθ hηR a ω
  refine genmle_a_P1Score_model (P.toLocal.extend R hR) hx (Θ := Metric.closedBall P.θ0 (P.toLocal.rr / 2))
    (O := P1ScoreFamily.fieldO (P.toLocal.extend R hR) K x hx Dset) (trE2 := trE2) (kl₁ := kl₁) (kl₂ := kl₂)
    hD hxD hK (Metric.closedBall_mem_nhds _ (by positivity))
    ⟨P.toLocal.rr / 2, by positivity, fun θ hθ θ' h => ?_⟩ hKt hγd hinfo
    ⟨hHc.1, hHc.2.1, hHc.2.2.1, fun η hη => ⟨hHc.2.2.2 hη, hHcR hη⟩⟩ hη₀ hηs
    (Metric.ball_mem_nhds _ hr) hc hT hadm
  show θ' ∈ Metric.ball P.toLocal.θ0 P.toLocal.rr
  have h2 : ‖θ - P.θ0‖ ≤ P.toLocal.rr / 2 := by rw [← dist_eq_norm]; exact hθ
  have h1 : ‖θ' - θ‖ < P.toLocal.rr / 2 := h
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖θ' - P.toLocal.θ0‖ = ‖(θ' - θ) + (θ - P.θ0)‖ := by rw [sub_add_sub_cancel]; rfl
    _ ≤ ‖θ' - θ‖ + ‖θ - P.θ0‖ := norm_add_le _ _
    _ < P.toLocal.rr := by linarith

/-- **Satisfiability of the `C²` hypothesis of `genmle_a_paper_F`** on the non-degenerate instance `instLocal`
(`log f` affine in `θ`: `∂²log f = 0`). -/
theorem instLocal_D2c {d : ℕ} (s γ₁ γ' : ℝ) (hs : (d : ℝ) < s) (hγ₁ : 0 ≤ γ₁) (hγ' : (d : ℝ) < 2 * γ') (η : ℝ)
    (a : Fin 2) (ω : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun θ => (instLocal s γ₁ γ' hs hγ₁ hγ').D2ℓ a θ η ω) (instLocal s γ₁ γ' hs hγ₁ hγ').U :=
  continuousOn_const

end OneStepF

end MLEJets.Bridge
