import MLEJets.Bridge.P2CNuisLanAff_51p
import MLEJets.Bridge.Part2CBPaper_51m
import GaussianLean.Probability.InfinitePiEvalOuter

/-!
# `thm:part2`(c): the efficient expansion of the one-step estimator under EVERY `P_{ϑ₀,η}`

Paper: `sections/part2.tex` l.33–34 (thm:part2(b): "… whatever the value of the nuisance, and the one-step estimator
attains it"), l.37 ((c): "(a)(iii) and (b) hold with the smoothness estimated"); `supp/part2.tex` l.570–571
(prop:nlbeta(b): "the conclusions of Theorem M-thm:efficiency(a), and of its part (b) on the one-step estimator,
hold, with … the stability in the nuisance on which they rest (Theorem thm:lk-main (a), (c1)–(c3))"),
`supp/part2.tex` l.71 ("(b) gives the efficiency of the one-step estimator under every `P_{ϑ₀,η}`").

The skeleton's probability space is the product `∏ₙ ℝ^{Nₙ}` of all stages; laws of the whole sequence at different
nuisance values need not be contiguous, but the paper's estimators at stage `n` are functions of the stage-`n` data.

* `P2GaussCovData.IsStageStat`, `tendsto_stage_transfer`, `convP_stage_transfer`, **`expand_transfer_stat`**: the
  Part 2 copies of the Part 3 stage-transfer lemmas (`P3CovData.expand_transfer_stat`): an efficient expansion
  `Expand T η₀` of a stage statistic transfers to `Expand T η` under contiguity of the stage-`n` laws, the score
  stability `Zₙ(η) − Zₙ(η₀) → 0` under `P_{ϑ₀,η}` and a bound on `Γₙ(η₀)⁻¹`.
* **`affFamilyK_onestep_eta_51p`**: for the model of `thm:part2`(c) on prop:nlorders designs, `d ≤ 3`: every
  one-step estimator from a pilot `O_P(1)` under `P₀` and an admissible `Î` (the hypotheses of
  `affFamilyK_nlbeta_b_nlorders_paper_51m`), computed from the stage data, satisfies
  `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` for EVERY nuisance value `η`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology GaussianLean GaussianLean.Skeleton
open AsymptoticStats (ConvP)

namespace P2GaussCovData

variable {q r : ℕ} (D : P2GaussCovData q r) (A : P2Atoms q r D.N)

/-- A sequence of events on `∏ₙ ℝ^{Nₙ}` **determined by the stage-`n` data**. -/
def IsStageSet (E : ℕ → Set D.Ω) : Prop := ∀ n (ω ω' : D.Ω), ω n = ω' n → (ω ∈ E n ↔ ω' ∈ E n)

/-- A sequence of maps on `∏ₙ ℝ^{Nₙ}` that is a **statistic of the stage-`n` data**. -/
def IsStageStat {α : Type*} (X : ℕ → D.Ω → α) : Prop := ∀ n (ω ω' : D.Ω), ω n = ω' n → X n ω = X n ω'

/-- **Transfer of `P → 0` for stage events** from `P_{ϑ₀,η₀}` to `P_{ϑ₀,η}` under contiguity of the stage laws. -/
theorem tendsto_stage_transfer {η : P2Vec r}
    (hc : P2Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η))
    {Ev : ℕ → Set D.Ω} (hE : D.IsStageSet Ev)
    (h : Tendsto (fun n => (D.toModel A).QM D.η0 (Ev n)) atTop (𝓝 0)) :
    Tendsto (fun n => (D.toModel A).QM η (Ev n)) atTop (𝓝 0) := by
  classical
  let ω₀ : D.Ω := fun _ _ => 0
  let S : ∀ n, Set (Fin (D.N n) → ℝ) := fun n => {y | Function.update ω₀ n y ∈ Ev n}
  have hES : ∀ n, Ev n = (fun ω : D.Ω => ω n) ⁻¹' S n := fun n => by
    ext ω
    exact hE n ω _ (by simp)
  simp only [hES] at h ⊢
  exact tendsto_infinitePi_eval_of_contig (X := fun n => Fin (D.N n) → ℝ) (fun n => D.law n 0 D.η0)
    (fun n => D.law n 0 η) hc S h

/-- **`ConvP` transfer for stage statistics.** -/
theorem convP_stage_transfer {η : P2Vec r}
    (hc : P2Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η))
    {X : ℕ → D.Ω → ℝ} (hX : D.IsStageStat X)
    (h : ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM D.η0) X) :
    ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η) X := fun ε hε =>
  D.tendsto_stage_transfer A hc (Ev := fun n => {ω | ε ≤ |X n ω|})
    (fun n ω ω' h => by simp only [Set.mem_ofPred_eq, hX n ω ω' h]) (h ε hε)

/-- The score of the concrete model is a stage statistic, at every `(u,η)`. -/
lemma isStageStat_score (u : ℕ → P2Vec q) (η : P2Vec r) :
    D.IsStageStat (fun n ω => (D.toModel A).score n (u n) η ω) := fun n ω ω' h => by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => D.logLikY n (u n + t • EuclideanSpace.single a 1) η
    (WithLp.toLp 2 (ω n))) 0) = WithLp.toLp 2 (fun a => deriv (fun t : ℝ => D.logLikY n (u n + t •
      EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω' n))) 0)
  rw [h]

/-- **Transfer of an efficient expansion for a stage statistic** (`Expand T η₀ → Expand T η`). -/
theorem expand_transfer_stat {η : P2Vec r}
    (hc : P2Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η))
    (hZ : TendstoInMeasure ((D.toModel A).QM η)
      (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ v, ‖P2act ((D.toModel A).Γn n D.η0)⁻¹ v‖ ≤ K * ‖v‖)
    {T : ℕ → D.Ω → P2Vec q} (hTs : D.IsStageStat T) (hT : (D.toModel A).Expand T D.η0) :
    (D.toModel A).Expand T η := by
  unfold P2Model.Expand at hT ⊢
  rw [tendstoInMeasure_zero_iff_convP_norm] at hT hZ ⊢
  have hZ0 := D.isStageStat_score A (fun _ => 0) D.η0
  have ha := D.convP_stage_transfer A hc
    (X := fun n ω => ‖T n ω - P2act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω)‖)
    (fun n ω ω' h => by
      show ‖T n ω - P2act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).score n 0 D.η0 ω)‖ =
        ‖T n ω' - P2act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).score n 0 D.η0 ω')‖
      rw [hTs n ω ω' h]
      exact congrArg (fun z => ‖T n ω' - P2act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ z‖) (hZ0 n ω ω' h)) hT
  have hY := ha.add (hZ.const_mul K)
  refine hY.of_abs_le_ae (hK.mono fun n hn => ae_of_all _ fun ω => ?_)
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  have e : T n ω - P2act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n η ω) =
      (T n ω - P2act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω)) +
        P2act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω - (D.toModel A).Z n η ω) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((hn _).trans (le_of_eq ?_)))
  rw [norm_sub_rev]; rfl

end P2GaussCovData

end MLEJets.Bridge

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c), the one-step estimator under EVERY `P_{ϑ₀,η}`, `d ≤ 3`**: on prop:nlorders designs, with
`K n ≥ c·n`, every one-step estimator `T` (pilot `O_P(1)` under `P₀`, `Î` admissible, `calU` convex containing every
ball eventually) that is computed from the stage data (`IsStageStat`) expands efficiently under `P_{ϑ₀,η}` for every
`η`: `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)`. -/
theorem affFamilyK_onestep_eta_51p (hd3 : d ≤ 3) (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI η0 ut Ihat → M.IsOneStep η0 calU ut Ihat T →
        (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat T →
        ∀ η, M.Expand T η := by
  intro M calU hcv hball ut Ihat T hut hI hT hTs η
  obtain ⟨hinfo, -, -, hone⟩ := affFamilyK_nlbeta_b_nlorders_paper_51m a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ
    hL hD hDi hxD A0 hK hfill hcK hKn w Cn hw hCn
  have hT0 : M.Expand T M.η0 := hone η0 rfl calU hcv hball ut Ihat T hut hI hT η0 rfl
  obtain ⟨-, -, hcon, -, hZ⟩ := affModelK_c_eta_51p a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi
    hxD A0 hK hfill w Cn η
  obtain ⟨-, c, C, hc, hev⟩ := hinfo
  exact (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.expand_transfer_stat _ hcon.2 hZ (K := c⁻¹)
    (hev.mono fun n hn v => P2_inv_bound hc hn.2.2 v) hTs hT0

end MLEJets.NlBetaW
