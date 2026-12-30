import MLEJets.GaussianD1Core
import MLEJets.GaussianMorreyCore
import MLEJets.GaussianEAbstract
import MLEJets.Bridge.ComposeP3
import MLEJets.RemlFin
import MLEJets.Bridge.ConditionsInputsD1KL
import MLEJets.AffineParam

/-!
# Part (d1) of the likelihood theorem for the Part 2 / Part 3 Gaussian models

The skeleton fields `P2LkMain.d1`, `P3LkMain.d1` (every asymptotic maximizer `(ûₙ, η̂ₙ)` of `Lₙ` over `Uₙ × H₁`,
`IsAsMax`, satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`) for Gaussian covariance models, mirroring the `Exper` version
(`lkD1_of_cov`, `lkD3_of_lkSupMat`, `lkRate_of_paperHyps`).

## The transfer

The Part 2/3 models live on an abstract sample space `Ω` with data `yₙ : Ω → ℝ^{Nₙ}`. Given covariance data
`C : CovData` (`Σₙ(u,η)`, `Σ'ₐ(η)`, `η₀`), the Euclidean experiment `C.toExper` carries all the matrix-level results
of `GaussianD1Core` (split from `GaussianD1Joint`, `GaussianD1Rate`); they are transported to `Ω` along the data map: if the law of `yₙ` under `μ` is
`N(0,Σₙ(0,η₀))` and the log-likelihood is **pathwise** the Gaussian formula of the data (`Lₙ(u,η)(ω) =
C.logLik n u η (yₙ(ω))` for all `(u,η)` simultaneously, off a `μ`-null set of `ω` depending only on `n`), then every
event about the likelihood field is, up to a null set, the preimage of an event about `C.logLik`, and
`μ(yₙ⁻¹A) ≤ N(0,Σₙ(0,η₀))(A)` for every set `A` (outer measures, `Measure.le_map_apply`).

The pathwise identity (`P2LikPath`, `P3LikPath`) is **proved** for the covariance data of the model
(`P2IsCovModel.likPath`, `P3IsCovModel.likPath`): the skeleton defines `Lₙ(u,η)` pathwise as the Gaussian
log-likelihood ratio of the data (`P2Model.L`, the paper's definition), for every `ω` and every `(u,η)`, which is what
suprema over `(u,η)` need.

## Main results

* `expand_of_covPath` (abstract, fixed sample space): (d1) from the pathwise identity, the law of the data, the
  score identity, `EigBdd`, the (d3) matrix condition `LkSupMatCond`, the Kullback–Leibler lower bound, the unit-cube
  condition `LkTailMatCond` (with `1 ≤ p`; the chaos moment bound is proved, `chaosMoment_of`), and contiguity
  `N(0,Σₙ(0,η₀)) ◁ N(0,Σₙ(0,η₁))` at one `η₁ ∈ H₁`.
* `covPath_inputs_of_far`: the (d1) inputs ((d3) on `Ω`, score tightness, rate of the maximizer) under the
  hypotheses of `expand_of_covPath_of_far` (also used for the REML contrast data, `MLEJets.DeriveP3Reml`).
* `expand_of_covPath_of_far` (the common core, from the (d3) conclusion and the far-region chaos bound) and
  `expand_of_covPath_D1`: the same with the first-derivative (Morrey) conditions `LkSupMatCondD1`, `LkTailMatCondD1`
  of `MLEJets.GaussianMorreyCore` (`unifQuadApproxOn_of_lkSupMatCondD1`, `far_chaos_le_D1`); `expand_of_covPath_W`:
  with the (d3) condition `LkSupMatCondWithin` for the covariance data reparametrized by the affine hull of the
  nuisance set (`MLEJets.AffineParam`, `unifQuadApproxOn_of_lkSupMatCondWithin_comp`; no interior in `ℝ^r` needed).
* `contig_of_mapContig`: contiguity on measurable sets of `ℝ^{Nₙ}` (the skeleton's `P2Contig`/`P3Contig` of the laws)
  gives contiguity on all sets of the Euclidean space.
* Part 2: `P2CovLik`, `P2LikPath`, `P2LkSupMat`, `P2LkKLMat`, `P2LkTailMat`,
  `P2IsCovModel.covLik`, `P2_expand_of_cov`, `P2_lkMain_d1_of_cov`; first-derivative forms `P2LkSupMatD1`,
  `P2LkTailMatD1`, `P2_expand_of_cov_D1`, `P2_lkMain_d1_of_cov_D1`; convex-set form (`P2LkSupMatWithin`, now in
  `MLEJets.Bridge.ConditionsInputsD1KL` with `P2IsCovModel.cov`) `P2_expand_of_cov_W`, `P2_lkMain_d1_of_cov_W` (through
  `expand_of_covPath_W`, `LkSupMatCondWithin` of `MLEJets.Bridge.MorreyWithinCond`).
* Part 3: the same with `P3`.
* `P2IsCovModel.covLik`, `P2IsCovModel.likPath` (proved), `P2IsCovModel.contig_cov` (and `P3`).
* `p2LkKLMat_of_paperHyps`, `p3LkKLMat_of_paperHyps`: `P*LkKLMat M nobs hc.cov` from `P*PaperHyp0`, `P*RepMatches` and the
  link `P*AllMatches` (`MLEJets.Bridge.ConditionsInputsD1KL`).

**Moved**: the downstream theorems `P2_thm_part2_b_paper`, `P3_thm_mle_paper`, `P3_thm_grid_b_paper` are now in the
leaf `MLEJets.DeriveP23Paper` (which imports this module and the Part 2/3 ports of the Part 1 derivations,
`MLEJets.DeriveP23Sup`, `MLEJets.DeriveP23Tail`, `MLEJets.DeriveP23Info`), with (d3), Step 1, Step 2 (Hilbert–Schmidt
form `P*LkTailHS`, consumed through `expand_of_covPath_of_far`) and the information approximation derived.

This module imports `MLEJets.GaussianD1Core`, not `GaussianD1Rate`/`Bridge/ComposeLikThm`, and is imported only by the
leaf `MLEJets.DeriveP23Paper` (and the root): Lake's traces grow with the number of import paths. Never import the
heavy Part 1 modules into it. The local score condition `P2Model.ScoreCubeWithin` reaches it through
`Bridge/ComposeP2` from `MLEJets.DeriveScoreWithinCore`, which imports only `MLEJets.GaussianMorreyB` and
`AsymptoticStats.MorreyWithin` (not the `Exper`-level `MLEJets.GaussianMorrey`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.Density
open AsymptoticStats (quadCrit UnifQuadApproxOn)
open scoped ENNReal

set_option linter.unusedSectionVars false

/-! ### Transfer along the data map -/

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Outer-measure transfer along a data map**: if, `μ`-a.e., `ω ∈ s` implies `y ω ∈ A`, then `μ s ≤ (μ.map y) A`
(no measurability of `s` or `A`). -/
lemma measure_le_map_of_ae {β : Type*} [MeasurableSpace β] {μ : Measure Ω} {y : Ω → β} (hy : AEMeasurable y μ)
    {s : Set Ω} {A : Set β} (h : ∀ᵐ ω ∂μ, ω ∈ s → y ω ∈ A) : μ s ≤ (μ.map y) A :=
  (measure_mono_ae (h.mono fun _ h hs => h hs)).trans (Measure.le_map_apply hy A)

/-- **Contiguity on all sets from contiguity of the coordinate laws on measurable sets**: for laws `Pₙ`, `Qₙ` on
`EuclideanSpace ℝ (Fin (m n))`, if `Pₙ∘ofLp⁻¹(Aₙ) → 0` implies `Qₙ∘ofLp⁻¹(Aₙ) → 0` for measurable `Aₙ ⊆ ℝ^{m n}`,
then `Q ◁ P` for all sets (measurable hulls). -/
lemma contig_of_mapContig {m : ℕ → ℕ} {P Q : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n)))}
    (h : ∀ A : ∀ n, Set (Fin (m n) → ℝ), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => (P n).map WithLp.ofLp (A n)) atTop (𝓝 0) →
      Tendsto (fun n => (Q n).map WithLp.ofLp (A n)) atTop (𝓝 0)) :
    Contig P Q := by
  intro A hA
  set A' : ∀ n, Set (EuclideanSpace ℝ (Fin (m n))) := fun n => toMeasurable (P n) (A n)
  have hm : ∀ n, MeasurableSet (WithLp.toLp 2 ⁻¹' A' n : Set (Fin (m n) → ℝ)) := fun n =>
    (measurableSet_toMeasurable _ _).preimage (PiLp.continuous_toLp 2 _).measurable
  have hmap : ∀ (R : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n)))) n,
      (R n).map WithLp.ofLp (WithLp.toLp 2 ⁻¹' A' n) = R n (A' n) := fun R n => by
    rw [Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (hm n)]
    rfl
  have h1 := h (fun n => WithLp.toLp 2 ⁻¹' A' n) hm (by
    simp only [hmap, A', measure_toMeasurable]; exact hA)
  simp only [hmap] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => measure_mono (subset_toMeasurable _ _)

/-- `O_P(1)` along measurable equivalences (copy of `bddP_map_iff` of `Bridge/ComposeLikThm`, kept local so that
this file does not import it). -/
lemma bddP_map_iff_p23 {Ω β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]
    {P : ∀ n, Measure (Ω n)} (g : ∀ n, Ω n ≃ᵐ β n) {F : ∀ n, β n → ℝ} :
    AsymptoticStats.BddP (fun n => (P n).map (g n)) F ↔ AsymptoticStats.BddP P (fun n ω => F n (g n ω)) := by
  unfold AsymptoticStats.BddP
  simp only [MeasurableEquiv.map_apply, Set.preimage_ofPred_eq]

/-- **Tightness of the score** for the Gaussian experiment of `C` (as `bddP_score_of_cov` of `Bridge/ComposeLikThm`):
if `quad Γₙ(η₀) x ≤ K xᵀx` eventually, then `‖Zₙ(η₀)‖ = O_P(1)` under `P₀`. -/
theorem bddP_score_of_cov_p23 {m : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} (hX : IsCovExper X C) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ x : Fin q → ℝ, quad (X.Γ n X.η₀) x ≤ K * (x ⬝ᵥ x)) :
    AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
  have h : AsymptoticStats.BddP (fun n => (Pb X X.η₀ n).map (C.gEquiv n))
      (fun n ω => ‖X.Z n X.η₀ ((C.gEquiv n).symm ω)‖) := bddP_score_of_gaussian hX.isGaussianExper hK
  rw [bddP_map_iff_p23] at h
  simpa using h

end Transfer

/-! ### The abstract argument on a fixed sample space -/

section Core

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ → ℕ} {q r : ℕ}

/-- **The (d1) inputs for a Gaussian covariance model on a fixed sample space** (the analysis part of
`expand_of_covPath_of_far`, under the same hypotheses): (d3) on `H₁` for `Lik` with score `Z` and information `Γ`
(transported from `C.toExper` along the data map), `Zₙ = O_P(1)` (`bddP_score_of_cov_p23`) and the rate
`ûₙ = O_P(1)` of the asymptotic maximizer (`bddP_of_maxSel_far`: Kullback–Leibler lower bound, far-region chaos bound,
feasibility at `η₁` by contiguity). Used directly for the REML criterion (`MLEJets.DeriveP3Reml`). -/
theorem covPath_inputs_of_far (C : CovData m q (EuclideanSpace ℝ (Fin r))) (μ : Measure Ω)
    (y : ∀ n, Ω → EuclideanSpace ℝ (Fin (m n))) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = multivariateGaussian 0 (C.Sig n 0 C.η₀))
    {U : ℕ → Set (EuclideanSpace ℝ (Fin q))} {H₁ : Set (EuclideanSpace ℝ (Fin r))}
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    (hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω))
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} (hZ : ∀ n, ∀ᵐ ω ∂μ, (Z n ω).ofLp = C.score n C.η₀ (y n ω))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : ∀ n, Γ n = C.info n C.η₀) (hEig : EigBdd Γ)
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0))
    (hd3E : UnifQuadApproxOn (Pb C.toExper C.toExper.η₀)
      (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) H₁)
    {c C₀ : ℝ} (hc : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η)
    (hfarE : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}, T < ‖u‖ ∧
        ∃ η ∈ H₁, c' * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
          (C.chaosMat n u η).trace)|} ≤ ε)
    {η₁ : EuclideanSpace ℝ (Fin r)} (hη₁ : η₁ ∈ H₁)
    (hcontig : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁))
      (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))) :
    UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
        (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n 0 η ω) (fun n ω => (Z n ω).ofLp) Γ H₁ ∧
      AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(Z n ω).ofLp‖) ∧
      AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(uh n ω).ofLp‖) := by
  set X := C.toExper with hXdef
  have hX : IsCovExper X C := C.isCovExper_toExper
  have hmapP : ∀ n, μ.map (y n) = Pb X X.η₀ n := hlaw
  -- the good set of `ω`
  have hgood : ∀ n, ∀ᵐ ω ∂μ, (∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω)) ∧
      (Z n ω).ofLp = C.score n C.η₀ (y n ω) := fun n => (hpath n).and (hZ n)
  -- (d3) on `Ω`
  have hd3 : UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
      (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n 0 η ω) (fun n ω => (Z n ω).ofLp) Γ H₁ := by
    have hE := hd3E
    intro T ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hE T ε hε) (fun _ => zero_le)
      fun n => ?_
    rw [← hmapP n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    obtain ⟨u, hu, η, hη, hle⟩ := hs
    refine ⟨u, hu, η, hη, ?_⟩
    simp only at hle
    rw [hω.1 _ η hη, hω.1 _ η hη, hω.2, hΓ n] at hle
    simpa [hXdef, CovData.toExper] using hle
  -- the score is `O_P(1)`
  have hZA : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(Z n ω).ofLp‖) := by
    have hEig' : EigBdd (fun n => X.Γ n X.η₀) := by
      have : (fun n => X.Γ n X.η₀) = Γ := funext fun n => (hΓ n).symm
      rw [this]; exact hEig
    obtain ⟨c', K, _, hev⟩ := hEig'
    have hB := bddP_score_of_cov_p23 hX (hev.mono fun n hn x => (hn x).2)
    intro ε hε
    obtain ⟨M, hM⟩ := hB ε hε
    refine ⟨M, hM.mono fun n hn => le_trans ?_ hn⟩
    rw [← hmapP n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    simp only [mem_ofPred_eq, hω.2] at hs ⊢
    exact hs
  -- the rate
  set U' : ℕ → Set (Fin q → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ U n} with hU'
  have hS : MaxSel (Ω := fun _ => Ω) (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω) (fun _ => μ) U' H₁
      (fun n ω => ((uh n ω).ofLp, eh n ω)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω ⟨?_, h.2.1, fun u hu η hη => ?_⟩
    · show WithLp.toLp 2 (uh n ω).ofLp ∈ U n
      simpa using h.1
    · have := h.2.2 (WithLp.toLp 2 u) hu η hη
      simpa using this
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U' n := by
    filter_upwards [hU 0] with n hn
    exact hn (by simp)
  have hfeas : BddBelowP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => Lik n (WithLp.toLp 2 0) η₁ ω) := by
    have hE : BddBelowP (Pb X X.η₀) (fun n y => X.L n 0 η₁ y) :=
      bddBelowP_of_contig hcontig (pb_logLik_lt_le hX η₁)
    intro ε hε
    obtain ⟨M, hM⟩ := hE ε hε
    refine ⟨M, hM.mono fun n hn => le_trans ?_ hn⟩
    rw [← hmapP n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    simp only [mem_ofPred_eq, WithLp.toLp_zero, hω.1 0 η₁ hη₁] at hs ⊢
    simpa [hXdef, CovData.toExper] using hs
  have hfar : ∀ (M : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
      μ {ω | ∃ u ∈ U' n, T < ‖u‖ ∧ ∃ η ∈ H₁, -M ≤ Lik n (WithLp.toLp 2 u) η ω} ≤ ε := by
    intro M ε hε
    obtain ⟨T, hT⟩ := hfarE (half_pos hc) hε
    refine ⟨max T (Real.sqrt (2 * (M + C₀) / c)), ?_⟩
    filter_upwards [hT, hkl] with n hn hkn
    refine le_trans ?_ hn
    rw [← hlaw n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hs
    refine ⟨u, hu, (le_max_left _ _).trans_lt hTu, η, hη, ?_⟩
    have hsq := (le_max_right _ _).trans_lt hTu
    have hu0 : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hsq
    have hsq' : 2 * (M + C₀) / c < ‖u‖ ^ 2 := (Real.sqrt_lt' hu0).1 hsq
    have hsq'' : 2 * (M + C₀) < c * ‖u‖ ^ 2 := by
      rw [div_lt_iff₀ hc] at hsq'; linarith
    have hL := C.logLik_eq_chaos_sub_kl n u η (y n ω)
    rw [hω.1 _ η hη, WithLp.ofLp_toLp] at hMu
    have hk := hkn _ hu η hη
    rw [WithLp.ofLp_toLp] at hk
    have hnorm : ‖u‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ := by
      simpa using GaussianLean.Skeleton.norm_ofLp_le_P2Vec (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))
    have hnorm2 : ‖u‖ ^ 2 ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  have hrate : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(uh n ω).ofLp‖) :=
    bddP_of_maxSel_far (Ω := fun _ => Ω) (G := fun n u η ω => Lik n (WithLp.toLp 2 u) η ω) (P := fun _ => μ)
      (U := U') (H₁ := H₁) (S := fun n ω => ((uh n ω).ofLp, eh n ω)) h0 hη₁ hfeas hfar hS
  exact ⟨hd3, hZA, hrate⟩

/-- **(d1) for a Gaussian covariance model on a fixed sample space, from the (d3) conclusion and the far-region chaos
bound** (the common core of `expand_of_covPath`, `expand_of_covPath_D1`): as `expand_of_covPath`, with the matrix
conditions replaced by their consequences for `C.toExper`, the (d3) conclusion `UnifQuadApproxOn` on `H₁` and the
far-region chaos bound (the conclusion of `far_chaos_le`, `far_chaos_le_D1`). -/
theorem expand_of_covPath_of_far (C : CovData m q (EuclideanSpace ℝ (Fin r))) (μ : Measure Ω)
    (y : ∀ n, Ω → EuclideanSpace ℝ (Fin (m n))) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = multivariateGaussian 0 (C.Sig n 0 C.η₀))
    {U : ℕ → Set (EuclideanSpace ℝ (Fin q))} {H₁ : Set (EuclideanSpace ℝ (Fin r))}
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    (hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω))
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} (hZ : ∀ n, ∀ᵐ ω ∂μ, (Z n ω).ofLp = C.score n C.η₀ (y n ω))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : ∀ n, Γ n = C.info n C.η₀) (hEig : EigBdd Γ)
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0))
    (hd3E : UnifQuadApproxOn (Pb C.toExper C.toExper.η₀)
      (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) H₁)
    {c C₀ : ℝ} (hc : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η)
    (hfarE : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}, T < ‖u‖ ∧
        ∃ η ∈ H₁, c' * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
          (C.chaosMat n u η).trace)|} ≤ ε)
    {η₁ : EuclideanSpace ℝ (Fin r)} (hη₁ : η₁ ∈ H₁)
    (hcontig : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁))
      (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))) :
    TendstoInMeasure μ (fun n ω => uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)) atTop 0 := by
  obtain ⟨hd3, hZA, hrate⟩ := covPath_inputs_of_far C μ y hy hlaw hU hpath hZ hΓ hEig hmax hd3E hc hkl hfarE hη₁
    hcontig
  -- the argmax step
  have hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm := Eventually.of_forall fun n => by
    rw [hΓ n, C.info_eq]
    exact AsymptoticStats.gInfo_transpose _ n
  have hd3' : UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
      (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n 0 η ω) (fun n ω => (Z n ω).ofLp) Γ H₁ := hd3
  refine MLEJets.MeanE.expand_euclid μ C.η₀ hU hmax hd3' hZA hrate hsymm hEig
    (fun i j => by simp) fun ε hε => ?_
  simp only [sub_self, WithLp.ofLp_zero, norm_zero, abs_zero]
  have : {ω : Ω | ε ≤ (0 : ℝ)} = ∅ := Set.eq_empty_of_forall_notMem fun ω h => absurd h (not_le.2 hε)
  simp [this]

/-- **(d1) for a Gaussian covariance model on a fixed sample space** (Euclidean coordinates, the form of the Part 2/3
skeletons). Data `yₙ` with law `N(0,Σₙ(0,η₀))` under `μ`; the log-likelihood `Lik` is pathwise the Gaussian formula
`C.logLik` of the data on `H₁` (one null set per `n`); the score `Zₙ` is a.e. `C.score n η₀ (yₙ)`; `Γₙ = C.info n η₀`
with `EigBdd`. Matrix inputs: (d3) on `H₁` (`LkSupMatCond`), the Kullback–Leibler lower bound
`c‖u‖² - C₀ ≤ 𝒦ₙ(u,η)` on `Uₙ × H₁`, the unit-cube condition `LkTailMatCond` with `1 ≤ p`, and contiguity
`N(0,Σₙ(0,η₀)) ◁ N(0,Σₙ(0,η₁))` at one `η₁ ∈ H₁`. Then every asymptotic maximizer of `Lik` over `Uₙ × H₁` satisfies
`ûₙ - Γₙ⁻¹Zₙ → 0` in `μ`-measure. -/
theorem expand_of_covPath (C : CovData m q (EuclideanSpace ℝ (Fin r))) (μ : Measure Ω)
    (y : ∀ n, Ω → EuclideanSpace ℝ (Fin (m n))) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = multivariateGaussian 0 (C.Sig n 0 C.η₀))
    {U : ℕ → Set (EuclideanSpace ℝ (Fin q))} {H₁ : Set (EuclideanSpace ℝ (Fin r))}
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    (hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω))
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} (hZ : ∀ n, ∀ᵐ ω ∂μ, (Z n ω).ofLp = C.score n C.η₀ (y n ω))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : ∀ n, Γ n = C.info n C.η₀) (hEig : EigBdd Γ)
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0))
    {κ : Type*} [Fintype κ] [DecidableEq κ] {φ : (κ → ℝ) → EuclideanSpace ℝ (Fin r)} {T₀ : ℝ}
    {Np : ∀ n, Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {cp : ℕ → Finset (Fin q ⊕ κ) → (Fin q ⊕ κ → ℝ) → ℝ} (hsup : LkSupMatCond C H₁ φ T₀ Np cp)
    {c C₀ : ℝ} (hc : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η)
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {φ' : (κ' → ℝ) → EuclideanSpace ℝ (Fin r)} {p : ℝ} (hp : 1 ≤ p)
    {ctr : ℕ → ℕ → Fin q → ℝ}
    {Np' : ∀ n, ℕ → Finset (Fin q ⊕ κ') → (Fin q ⊕ κ' → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (htail : LkTailMatCond C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H₁ φ' p ctr Np')
    {η₁ : EuclideanSpace ℝ (Fin r)} (hη₁ : η₁ ∈ H₁)
    (hcontig : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁))
      (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))) :
    TendstoInMeasure μ (fun n ω => uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)) atTop 0 :=
  expand_of_covPath_of_far C μ y hy hlaw hU hpath hZ hΓ hEig hmax
    (unifQuadApproxOn_of_lkSupMatCond C.isCovExper_toExper hsup) hc hkl
    (fun hc' _ hε => far_chaos_le htail (chaosMoment_of hp) hp hc' hε) hη₁ hcontig

/-- **(d1) for a Gaussian covariance model on a fixed sample space, first-derivative (Morrey) form**: as
`expand_of_covPath`, with the matrix conditions `LkSupMatCond`, `LkTailMatCond` replaced by their first-derivative
forms `LkSupMatCondD1` ((d3), `unifQuadApproxOn_of_lkSupMatCondD1`) and `LkTailMatCondD1` (Step 2,
`far_chaos_le_D1`), each with its own exponent `s > max 1 (q + |κ|)`. -/
theorem expand_of_covPath_D1 (C : CovData m q (EuclideanSpace ℝ (Fin r))) (μ : Measure Ω)
    (y : ∀ n, Ω → EuclideanSpace ℝ (Fin (m n))) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = multivariateGaussian 0 (C.Sig n 0 C.η₀))
    {U : ℕ → Set (EuclideanSpace ℝ (Fin q))} {H₁ : Set (EuclideanSpace ℝ (Fin r))}
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    (hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω))
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} (hZ : ∀ n, ∀ᵐ ω ∂μ, (Z n ω).ofLp = C.score n C.η₀ (y n ω))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : ∀ n, Γ n = C.info n C.η₀) (hEig : EigBdd Γ)
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0))
    {κ : Type*} [Fintype κ] {φ : (κ → ℝ) → EuclideanSpace ℝ (Fin r)} {T₀ s : ℝ}
    {Np : ∀ n, (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Np' : ∀ n, Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {cp : ℕ → (Fin q ⊕ κ → ℝ) → ℝ} {cp' : ℕ → Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → ℝ}
    (hsup : LkSupMatCondD1 C H₁ φ T₀ s Np Np' cp cp')
    {c C₀ : ℝ} (hc : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η)
    {κ' : Type*} [Fintype κ'] {φ' : (κ' → ℝ) → EuclideanSpace ℝ (Fin r)} {s' : ℝ} {ctr : ℕ → ℕ → Fin q → ℝ}
    {Mp : ∀ n, ℕ → (Fin q ⊕ κ' → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Mp' : ∀ n, ℕ → Fin q ⊕ κ' → (Fin q ⊕ κ' → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (htail : LkTailMatCondD1 C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H₁ φ' s' ctr Mp Mp')
    {η₁ : EuclideanSpace ℝ (Fin r)} (hη₁ : η₁ ∈ H₁)
    (hcontig : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁))
      (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))) :
    TendstoInMeasure μ (fun n ω => uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)) atTop 0 :=
  expand_of_covPath_of_far C μ y hy hlaw hU hpath hZ hΓ hEig hmax
    (unifQuadApproxOn_of_lkSupMatCondD1 C.isCovExper_toExper hsup) hc hkl
    (fun hc' _ hε => far_chaos_le_D1 htail hc' hε) hη₁ hcontig

/-- **(d1) for a Gaussian covariance model on a fixed sample space, convex-set (Morrey, derivatives within) form**: as
`expand_of_covPath_D1`, with the (d3) condition `LkSupMatCondD1` replaced by `LkSupMatCondWithin` for the covariance
data reparametrized by the affine hull of the nuisance set (`ψ(p) = Lp + η₀`, `p` in a convex compact `Hc ⊆ ℝ^{r'}`
with nonempty interior, `H₁ ⊆ ψ(H₁')`, derivatives within `[-T,T]^q × Hc`;
`unifQuadApproxOn_of_lkSupMatCondWithin_comp`). -/
theorem expand_of_covPath_W (C : CovData m q (EuclideanSpace ℝ (Fin r))) (μ : Measure Ω)
    (y : ∀ n, Ω → EuclideanSpace ℝ (Fin (m n))) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = multivariateGaussian 0 (C.Sig n 0 C.η₀))
    {U : ℕ → Set (EuclideanSpace ℝ (Fin q))} {H₁ : Set (EuclideanSpace ℝ (Fin r))}
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    (hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω))
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} (hZ : ∀ n, ∀ᵐ ω ∂μ, (Z n ω).ofLp = C.score n C.η₀ (y n ω))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : ∀ n, Γ n = C.info n C.η₀) (hEig : EigBdd Γ)
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω ≤ Lik n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0))
    {r' : ℕ} (L : EuclideanSpace ℝ (Fin r') →L[ℝ] EuclideanSpace ℝ (Fin r))
    {H₁' Hc : Set (EuclideanSpace ℝ (Fin r'))} (hH₁ : H₁ ⊆ (fun p => L p + C.η₀) '' H₁') {s : ℝ}
    {M' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r') → Fin (m n) → Fin (m n) →
      ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] ℝ}
    {c' : ℕ → (Fin q → ℝ) × EuclideanSpace ℝ (Fin r') → ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r')) →L[ℝ] ℝ}
    (hsup : LkSupMatCondWithin (C.comp (fun p => L p + C.η₀) 0) H₁' volume (stdBasis q r') Hc s M' c')
    {c C₀ : ℝ} (hc : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η)
    {κ' : Type*} [Fintype κ'] {φ' : (κ' → ℝ) → EuclideanSpace ℝ (Fin r)} {s' : ℝ} {ctr : ℕ → ℕ → Fin q → ℝ}
    {Mp : ∀ n, ℕ → (Fin q ⊕ κ' → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {Mp' : ∀ n, ℕ → Fin q ⊕ κ' → (Fin q ⊕ κ' → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (htail : LkTailMatCondD1 C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H₁ φ' s' ctr Mp Mp')
    {η₁ : EuclideanSpace ℝ (Fin r)} (hη₁ : η₁ ∈ H₁)
    (hcontig : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁))
      (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))) :
    TendstoInMeasure μ (fun n ω => uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)) atTop 0 :=
  expand_of_covPath_of_far C μ y hy hlaw hU hpath hZ hΓ hEig hmax
    (unifQuadApproxOn_of_lkSupMatCondWithin_comp C.isCovExper_toExper _ (by simp) hH₁ hsup) hc hkl
    (fun hc' _ hε => far_chaos_le_D1 htail hc' hε) hη₁ hcontig

end Core

/-! ### Part P2 -/

section PartP2

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- **The Part P2 model is the Gaussian model of the covariance data `C` at the truth** (identification at `η₀`):
`C.η₀ = η₀`, the data are a.e.-measurable under `P₀` with law `N(0,Σₙ(0,η₀))`, the score `Zₙ(η₀)` is a.e. the
Gaussian score `C.score n η₀` of the data, and `Γₙ(η₀) = C.info n η₀`. (Proved from `P2IsCovModel`,
`P2IsCovModel.covLik`.) -/
structure P2CovLik (M : P2Model q r) (C : CovData M.N q (P2Vec r)) : Prop where
  η₀_eq : C.η₀ = M.η0
  data_meas : ∀ n, AEMeasurable (M.data n) (M.QM M.η0)
  law : ∀ n, M.Pn n 0 M.η0 = (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp
  Z_eq : ∀ n, ∀ᵐ ω ∂M.QM M.η0, (M.Z n M.η0 ω).ofLp = C.score n C.η₀ (WithLp.toLp 2 (M.data n ω))
  Γ_eq : ∀ n, M.Γn n M.η0 = C.info n C.η₀

/-- **Pathwise likelihood**: `P₀`-a.s., simultaneously for all `(u,η)`, `Lₙ(u,η) = log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η₀)})` of
the data (`C.logLik`). For `C = hc.cov` it holds for every `ω` (`P2IsCovModel.likPath`), the skeleton's `L` being
defined pathwise. -/
def P2LikPath (M : P2Model q r) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ (u : P2Vec q) (η : P2Vec r),
    M.L n u η ω = C.logLik n u.ofLp η (WithLp.toLp 2 (M.data n ω))

/-- **(d3) matrix condition for Part P2** (the analogue of `LkSupMat`): under `AllHyp`, a parametrization
`φ : ℝ^k → H` with `H₁ ⊆ φ([-T₀,T₀]^k)` and mixed-partial families satisfying `LkSupMatCond C H₁` (the input of
`lem:lk-sup` on the joint cube). -/
def P2LkSupMat (M : P2Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P2Vec r) (T₀ : ℝ)
      (Np : ∀ n, Finset (Fin q ⊕ Fin k) → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (cp : ℕ → Finset (Fin q ⊕ Fin k) → (Fin q ⊕ Fin k → ℝ) → ℝ), LkSupMatCond C H1 φ T₀ Np cp

/-- **Step 1 matrix condition for Part P2** (the analogue of `LkKLMat`): under `AllHyp`, the Kullback–Leibler part
`𝒦ₙ(u,η) = KL(P₀ ‖ P_{u,η})` (`CovData.klM`) satisfies `𝒦ₙ(u,η) ≥ c‖u‖² - C₀` on `Uₙ × H`. -/
def P2LkKLMat (M : P2Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η

/-- **Step 2 matrix condition for Part P2** (the analogue of `LkTailMat`): under `AllHyp`, unit cubes covering
`Uₙ` (coordinates `u.ofLp`), `H₁ ⊆ φ([-½,½]^k)` and mixed-partial fields of the chaos matrix satisfying
`LkTailMatCond` with exponent `p`. -/
def P2LkTailMat (M : P2Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P2Vec r)) (p : ℝ) : Prop :=
  ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P2Vec r) (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np : ∀ n, ℕ → Finset (Fin q ⊕ Fin k) → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      LkTailMatCond C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H1 φ p ctr Np

/-- **(d3) matrix condition for Part P2, first-derivative (Morrey) form** (the analogue of `LkSupMatD1`; replaces
`P2LkSupMat`): under `AllHyp`, a parametrization `φ : ℝ^k → H` with `H₁ ⊆ φ([-T₀,T₀]^k)`, an exponent
`s > max 1 (q + k)` and fields with continuous first partials satisfying `LkSupMatCondD1 C H₁` (the input of
`lem:lk-sup` on the joint cube via Morrey's inequality). -/
def P2LkSupMatD1 (M : P2Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P2Vec r) (T₀ s : ℝ)
      (Np : ∀ n, (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (Np' : ∀ n, Fin q ⊕ Fin k → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (cp : ℕ → (Fin q ⊕ Fin k → ℝ) → ℝ) (cp' : ℕ → Fin q ⊕ Fin k → (Fin q ⊕ Fin k → ℝ) → ℝ),
      LkSupMatCondD1 C H1 φ T₀ s Np Np' cp cp'

/-- **Step 2 matrix condition for Part P2, first-derivative (Morrey) form** (the analogue of `LkTailMatD1`; replaces
`P2LkTailMat`): under `AllHyp`, unit cubes covering `Uₙ` (coordinates `u.ofLp`), `H₁ ⊆ φ([-½,½]^k)`, an exponent
`s > max 1 (q + k)` and chaos-matrix fields with continuous first partials satisfying `LkTailMatCondD1`. -/
def P2LkTailMatD1 (M : P2Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P2Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P2Vec r) (s : ℝ) (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np : ∀ n, ℕ → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (Np' : ∀ n, ℕ → Fin q ⊕ Fin k → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      LkTailMatCondD1 C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H1 φ s ctr Np Np'

variable {M : P2Model q r} {C : CovData M.N q (P2Vec r)}

/-- The law of the data (Euclidean coordinates) under `P₀` is `N(0,Σₙ(0,η₀))`. -/
lemma P2CovLik.map_data (h : P2CovLik M C) (n : ℕ) :
    (M.QM M.η0).map (fun ω => WithLp.toLp 2 (M.data n ω)) = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
  have hm : Measurable (WithLp.toLp 2 : (Fin (M.N n) → ℝ) → EuclideanSpace ℝ (Fin (M.N n))) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [show (fun ω => WithLp.toLp 2 (M.data n ω)) = WithLp.toLp 2 ∘ M.data n from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (h.data_meas n), M.Q_data, h.law,
    Measure.map_map hm (PiLp.continuous_ofLp 2 _).measurable]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ (Fin (M.N n)) → _) = id := funext fun _ => rfl
  rw [this, Measure.map_id]

/-- **(d1) for the Part P2 Gaussian model under a given `AllHyp`**: from `P2CovLik`, `P2LikPath`, contiguity
`P₀ ◁ P_{ϑ₀,η}` of the laws of the data for `η ∈ H₁` (`P2Contig`, measurable sets), and the matrix conditions
`P2LkSupMat`, `P2LkKLMat`, `P2LkTailMat` (`1 ≤ p`), every asymptotic maximizer of `Lₙ` over `Uₙ × H₁` satisfies
`ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`. `EigBdd` comes from (F4), the balls in `Uₙ` and `H₁ ≠ ∅` from (P). -/
theorem P2_expand_of_cov (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    {calU U : ℕ → Set (P2Vec q)} {H H1 : Set (P2Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMat M nobs C) (hkl : P2LkKLMat M nobs C) {p : ℝ} (hp : 1 ≤ p)
    (htail : P2LkTailMat M nobs C p) :
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨k, φ, T₀, Np, cp, hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  obtain ⟨k', φ', ctr, Np', ht⟩ := htail calU U H H1 hAll
  exact expand_of_covPath C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax hs hc' (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη)) hp ht hη₁
    (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P2LkMain.d1`** for the Part P2 Gaussian model (`P2_expand_of_cov` under every `AllHyp`). -/
theorem P2_lkMain_d1_of_cov (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMat M nobs C) (hkl : P2LkKLMat M nobs C) {p : ℝ} (hp : 1 ≤ p)
    (htail : P2LkTailMat M nobs C p) :
    ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P2_expand_of_cov nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl hp htail

/-- **(d1) for the Part P2 Gaussian model under a given `AllHyp`, first-derivative form**: as `P2_expand_of_cov`, with
`P2LkSupMat`, `P2LkTailMat` replaced by `P2LkSupMatD1`, `P2LkTailMatD1` (`expand_of_covPath_D1`). -/
theorem P2_expand_of_cov_D1 (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    {calU U : ℕ → Set (P2Vec q)} {H H1 : Set (P2Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMatD1 M nobs C) (hkl : P2LkKLMat M nobs C) (htail : P2LkTailMatD1 M nobs C) :
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨k, φ, T₀, s, Np, Np', cp, cp', hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  obtain ⟨k', φ', s', ctr, Mp, Mp', ht⟩ := htail calU U H H1 hAll
  exact expand_of_covPath_D1 C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax hs hc' (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη)) ht hη₁
    (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P2LkMain.d1`** for the Part P2 Gaussian model, first-derivative form (`P2_expand_of_cov_D1` under
every `AllHyp`). -/
theorem P2_lkMain_d1_of_cov_D1 (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMatD1 M nobs C) (hkl : P2LkKLMat M nobs C) (htail : P2LkTailMatD1 M nobs C) :
    ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P2_expand_of_cov_D1 nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl htail

/-- **(d1) for the Part P2 Gaussian model under a given `AllHyp`, convex-set form**: as `P2_expand_of_cov`, with
`P2LkSupMat`, `P2LkTailMat` replaced by `P2LkSupMatWithin`, `P2LkTailMatD1` (`expand_of_covPath_W`). -/
theorem P2_expand_of_cov_W (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    {calU U : ℕ → Set (P2Vec q)} {H H1 : Set (P2Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMatWithin M nobs C) (hkl : P2LkKLMat M nobs C) (htail : P2LkTailMatD1 M nobs C) :
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  obtain ⟨k', φ', s', ctr, Mp, Mp', ht⟩ := htail calU U H H1 hAll
  exact expand_of_covPath_W C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax L hH₁ hs hc' (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη)) ht hη₁
    (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P2LkMain.d1`** for the Part P2 Gaussian model, convex-set form (`P2_expand_of_cov_W` under
every `AllHyp`). -/
theorem P2_lkMain_d1_of_cov_W (nobs : ℕ → ℝ) (hC : P2CovLik M C) (hpath : P2LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P2Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P2LkSupMatWithin M nobs C) (hkl : P2LkKLMat M nobs C) (htail : P2LkTailMatD1 M nobs C) :
    ∀ (calU U : ℕ → Set (P2Vec q)) (H H1 : Set (P2Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P2_expand_of_cov_W nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl htail

end PartP2

/-! ### Part P3 -/

section PartP3

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- **The Part P3 model is the Gaussian model of the covariance data `C` at the truth** (identification at `η₀`):
`C.η₀ = η₀`, the data are a.e.-measurable under `P₀` with law `N(0,Σₙ(0,η₀))`, the score `Zₙ(η₀)` is a.e. the
Gaussian score `C.score n η₀` of the data, and `Γₙ(η₀) = C.info n η₀`. (Proved from `P3IsCovModel`,
`P3IsCovModel.covLik`.) -/
structure P3CovLik (M : P3Model q r) (C : CovData M.N q (P3Vec r)) : Prop where
  η₀_eq : C.η₀ = M.η0
  data_meas : ∀ n, AEMeasurable (M.data n) (M.QM M.η0)
  law : ∀ n, M.Pn n 0 M.η0 = (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp
  Z_eq : ∀ n, ∀ᵐ ω ∂M.QM M.η0, (M.Z n M.η0 ω).ofLp = C.score n C.η₀ (WithLp.toLp 2 (M.data n ω))
  Γ_eq : ∀ n, M.Γn n M.η0 = C.info n C.η₀

/-- **Pathwise likelihood**: `P₀`-a.s., simultaneously for all `(u,η)`, `Lₙ(u,η) = log(φ_{Σₙ(u,η)}/φ_{Σₙ(0,η₀)})` of
the data (`C.logLik`). For `C = hc.cov` it holds for every `ω` (`P3IsCovModel.likPath`), the skeleton's `L` being
defined pathwise. -/
def P3LikPath (M : P3Model q r) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ n, ∀ᵐ ω ∂M.QM M.η0, ∀ (u : P3Vec q) (η : P3Vec r),
    M.L n u η ω = C.logLik n u.ofLp η (WithLp.toLp 2 (M.data n ω))

/-- **(d3) matrix condition for Part P3** (the analogue of `LkSupMat`): under `AllHyp`, a parametrization
`φ : ℝ^k → H` with `H₁ ⊆ φ([-T₀,T₀]^k)` and mixed-partial families satisfying `LkSupMatCond C H₁` (the input of
`lem:lk-sup` on the joint cube). -/
def P3LkSupMat (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P3Vec r) (T₀ : ℝ)
      (Np : ∀ n, Finset (Fin q ⊕ Fin k) → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (cp : ℕ → Finset (Fin q ⊕ Fin k) → (Fin q ⊕ Fin k → ℝ) → ℝ), LkSupMatCond C H1 φ T₀ Np cp

/-- **Step 1 matrix condition for Part P3** (the analogue of `LkKLMat`): under `AllHyp`, the Kullback–Leibler part
`𝒦ₙ(u,η) = KL(P₀ ‖ P_{u,η})` (`CovData.klM`) satisfies `𝒦ₙ(u,η) ≥ c‖u‖² - C₀` on `Uₙ × H`. -/
def P3LkKLMat (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η

/-- **Step 2 matrix condition for Part P3** (the analogue of `LkTailMat`): under `AllHyp`, unit cubes covering
`Uₙ` (coordinates `u.ofLp`), `H₁ ⊆ φ([-½,½]^k)` and mixed-partial fields of the chaos matrix satisfying
`LkTailMatCond` with exponent `p`. -/
def P3LkTailMat (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) (p : ℝ) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P3Vec r) (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np : ∀ n, ℕ → Finset (Fin q ⊕ Fin k) → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      LkTailMatCond C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H1 φ p ctr Np

/-- **(d3) matrix condition for Part P3, first-derivative (Morrey) form** (the analogue of `LkSupMatD1`; replaces
`P3LkSupMat`): under `AllHyp`, a parametrization `φ : ℝ^k → H` with `H₁ ⊆ φ([-T₀,T₀]^k)`, an exponent
`s > max 1 (q + k)` and fields with continuous first partials satisfying `LkSupMatCondD1 C H₁` (the input of
`lem:lk-sup` on the joint cube via Morrey's inequality). -/
def P3LkSupMatD1 (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P3Vec r) (T₀ s : ℝ)
      (Np : ∀ n, (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (Np' : ∀ n, Fin q ⊕ Fin k → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (cp : ℕ → (Fin q ⊕ Fin k → ℝ) → ℝ) (cp' : ℕ → Fin q ⊕ Fin k → (Fin q ⊕ Fin k → ℝ) → ℝ),
      LkSupMatCondD1 C H1 φ T₀ s Np Np' cp cp'

/-- **Step 2 matrix condition for Part P3, first-derivative (Morrey) form** (the analogue of `LkTailMatD1`; replaces
`P3LkTailMat`): under `AllHyp`, unit cubes covering `Uₙ` (coordinates `u.ofLp`), `H₁ ⊆ φ([-½,½]^k)`, an exponent
`s > max 1 (q + k)` and chaos-matrix fields with continuous first partials satisfying `LkTailMatCondD1`. -/
def P3LkTailMatD1 (M : P3Model q r) (nobs : ℕ → ℝ) (C : CovData M.N q (P3Vec r)) : Prop :=
  ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
    ∃ (k : ℕ) (φ : (Fin k → ℝ) → P3Vec r) (s : ℝ) (ctr : ℕ → ℕ → Fin q → ℝ)
      (Np : ∀ n, ℕ → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
      (Np' : ∀ n, ℕ → Fin q ⊕ Fin k → (Fin q ⊕ Fin k → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ),
      LkTailMatCondD1 C (fun n => {u | WithLp.toLp 2 u ∈ U n}) H1 φ s ctr Np Np'

variable {M : P3Model q r} {C : CovData M.N q (P3Vec r)}

/-- The law of the data (Euclidean coordinates) under `P₀` is `N(0,Σₙ(0,η₀))`. -/
lemma P3CovLik.map_data (h : P3CovLik M C) (n : ℕ) :
    (M.QM M.η0).map (fun ω => WithLp.toLp 2 (M.data n ω)) = multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
  have hm : Measurable (WithLp.toLp 2 : (Fin (M.N n) → ℝ) → EuclideanSpace ℝ (Fin (M.N n))) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [show (fun ω => WithLp.toLp 2 (M.data n ω)) = WithLp.toLp 2 ∘ M.data n from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (h.data_meas n), M.Q_data, h.law,
    Measure.map_map hm (PiLp.continuous_ofLp 2 _).measurable]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ (Fin (M.N n)) → _) = id := funext fun _ => rfl
  rw [this, Measure.map_id]

/-- The **REML score** of the Part P3 data through contrasts `Aₙ` (`mₙ × kₙ`): the score of the contrast experiment
`N(0, AᵀΣₙA)` at `Aᵀyₙ` (`MLEJets.RemlFin.contrScore`), as a vector of `P3Vec q`. -/
noncomputable def P3RemlScore (M : P3Model q r) (C : CovData M.N q (P3Vec r)) {k : ℕ → ℕ}
    (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (n : ℕ) (ω : M.Ω) : P3Vec q :=
  WithLp.toLp 2 (MLEJets.RemlFin.contrScore C A n C.η₀ (WithLp.toLp 2 (M.data n ω)))

/-- **`Zᴬₙ - Zₙ = o_P(1)` for the Part P3 data** (`lem:remlfin`): from `P3CovLik` (law of the data, `Zₙ` the Gaussian
score), contrasts of full column rank and codimension `r₀`, and the matrix condition `RemlOpCond C`. -/
theorem P3CovLik.convP_remlScore_sub (h : P3CovLik M C) {k : ℕ → ℕ} {r₀ : ℕ}
    {A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ} (hA : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n) (hop : MLEJets.RemlFin.RemlOpCond C) :
    AsymptoticStats.ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => ‖(P3RemlScore M C A n ω - M.Z n M.η0 ω).ofLp‖) := by
  have base := MLEJets.RemlFin.convP_contrScore_sub C hA hk hop
  have hm : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 (M.data n ω)) (M.QM M.η0) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (h.data_meas n)
  have hlaw : (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀)) =
      fun n => (M.QM M.η0).map (fun ω => WithLp.toLp 2 (M.data n ω)) := funext fun n => (h.map_data n).symm
  rw [hlaw] at base
  refine (AsymptoticStats.ConvP.comp_of_map (Ω := fun _ => M.Ω) (P := fun _ => M.QM M.η0) hm base).congr_abs
    (Eventually.of_forall fun n => ?_)
  filter_upwards [h.Z_eq n] with ω hω
  simp only [P3RemlScore, WithLp.ofLp_sub, hω]

/-- **(d1) for the Part P3 Gaussian model under a given `AllHyp`**: from `P3CovLik`, `P3LikPath`, contiguity
`P₀ ◁ P_{ϑ₀,η}` of the laws of the data for `η ∈ H₁` (`P3Contig`, measurable sets), and the matrix conditions
`P3LkSupMat`, `P3LkKLMat`, `P3LkTailMat` (`1 ≤ p`), every asymptotic maximizer of `Lₙ` over `Uₙ × H₁` satisfies
`ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`. `EigBdd` comes from (F4), the balls in `Uₙ` and `H₁ ≠ ∅` from (P). -/
theorem P3_expand_of_cov (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMat M nobs C) (hkl : P3LkKLMat M nobs C) {p : ℝ} (hp : 1 ≤ p)
    (htail : P3LkTailMat M nobs C p) :
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨k, φ, T₀, Np, cp, hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  obtain ⟨k', φ', ctr, Np', ht⟩ := htail calU U H H1 hAll
  exact expand_of_covPath C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax hs hc' (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη)) hp ht hη₁
    (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P3LkMain.d1`** for the Part P3 Gaussian model (`P3_expand_of_cov` under every `AllHyp`). -/
theorem P3_lkMain_d1_of_cov (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMat M nobs C) (hkl : P3LkKLMat M nobs C) {p : ℝ} (hp : 1 ≤ p)
    (htail : P3LkTailMat M nobs C p) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P3_expand_of_cov nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl hp htail

/-- **(d1) for the Part P3 Gaussian model under a given `AllHyp`, first-derivative form**: as `P3_expand_of_cov`, with
`P3LkSupMat`, `P3LkTailMat` replaced by `P3LkSupMatD1`, `P3LkTailMatD1` (`expand_of_covPath_D1`). -/
theorem P3_expand_of_cov_D1 (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatD1 M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailMatD1 M nobs C) :
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨k, φ, T₀, s, Np, Np', cp, cp', hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  obtain ⟨k', φ', s', ctr, Mp, Mp', ht⟩ := htail calU U H H1 hAll
  exact expand_of_covPath_D1 C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax hs hc' (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη)) ht hη₁
    (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P3LkMain.d1`** for the Part P3 Gaussian model, first-derivative form (`P3_expand_of_cov_D1` under
every `AllHyp`). -/
theorem P3_lkMain_d1_of_cov_D1 (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatD1 M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailMatD1 M nobs C) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P3_expand_of_cov_D1 nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl htail

/-- **(d1) for the Part P3 Gaussian model under a given `AllHyp`, convex-set form**: as `P3_expand_of_cov`, with
`P3LkSupMat`, `P3LkTailMat` replaced by `P3LkSupMatWithin`, `P3LkTailMatD1` (`expand_of_covPath_W`). -/
theorem P3_expand_of_cov_W (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailMatD1 M nobs C) :
    ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  obtain ⟨c, K, hc, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  obtain ⟨k', φ', s', ctr, Mp, Mp', ht⟩ := htail calU U H H1 hAll
  exact expand_of_covPath_W C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax L hH₁ hs hc' (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη)) ht hη₁
    (contig_of_mapContig (hcontig η₁ hη₁))

/-- **The field `P3LkMain.d1`** for the Part P3 Gaussian model, convex-set form (`P3_expand_of_cov_W` under
every `AllHyp`). -/
theorem P3_lkMain_d1_of_cov_W (nobs : ℕ → ℝ) (hC : P3CovLik M C) (hpath : P3LikPath M C)
    (hcontig : ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
        (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailMatD1 M nobs C) :
    ∀ (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)), M.AllHyp nobs calU U H H1 →
      ∀ (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r), M.IsAsMax M.L U H1 uh eh →
        M.Expand uh M.η0 :=
  fun _ _ _ _ hAll => P3_expand_of_cov_W nobs hC hpath hAll (hcontig _ _ _ _ hAll) hsup hkl htail

end PartP3

/-! ### Part P2: the covariance data of the model (field `d1`, `MLEJets.GaussianD1P23`) -/

section P2Cov

open GaussianLean.Skeleton

variable {q r : ℕ} {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P2CovLik` is proved from `P2IsCovModel`** (law, score and information at `η₀`). -/
theorem P2IsCovModel.covLik (hc : P2IsCovModel M Sig dSig SigN dSigN) : P2CovLik M hc.cov where
  η₀_eq := rfl
  data_meas n := hc.data_measN n M.η0
  law n := by rw [hc.Pn_eqN, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero]
  Z_eq n := by
    filter_upwards [hc.scoreN0 n M.η0] with ω hω
    show (M.score n 0 M.η0 ω).ofLp = _
    rw [hω]
    funext a
    simp only [CovData.score, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero]
    rfl
  Γ_eq n := by
    rw [hc.Γn_eqN]
    ext a b
    simp only [CovData.info, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero]
    rfl

/-- **`P2LikPath` is proved from `P2IsCovModel`**: the skeleton's log-likelihood `P2Model.L` is defined pathwise as
the Gaussian log-likelihood ratio of the data, so with the link `SigN_eq` (and positive definiteness) it is
`C.logLik` of the data for every `ω` and every `(u,η)`. -/
theorem P2IsCovModel.likPath (hc : P2IsCovModel M Sig dSig SigN dSigN) : P2LikPath M hc.cov := fun n =>
  Eventually.of_forall fun ω u η => by
    have e : hc.cov.Sig n u.ofLp η = SigN n u η := rfl
    simp only [P2Model.L, P2Model.logLikY, CovData.logLik, e, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero,
      hc.SigN_eq]
    rw [Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (hc.SigN_pd n u η) _).ne'
      (GaussianLean.Density.mvGaussianPDFReal_pos (hc.SigN_pd n 0 M.η0) _).ne']

/-- The skeleton's contiguity of the laws of the data (field `c`, conjunct `P2MutContig`) in the form used by
`P2_expand_of_cov`. -/
lemma P2IsCovModel.contig_cov (hc : P2IsCovModel M Sig dSig SigN dSigN) {η : P2Vec r}
    (h : P2Contig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) :
    P2Contig (fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀)).map WithLp.ofLp) := by
  have e : ∀ η', (fun n => M.Pn n 0 η') =
      fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 η')).map WithLp.ofLp := fun η' =>
    funext fun n => by rw [hc.Pn_eqN, hc.cov_Sig_zero]
  rw [e, e] at h
  exact h

end P2Cov

/-! ### Part P3: the covariance data of the model (field `d1`, `MLEJets.GaussianD1P23`) -/

section P3Cov

open GaussianLean.Skeleton

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **`P3CovLik` is proved from `P3IsCovModel`** (law, score and information at `η₀`). -/
theorem P3IsCovModel.covLik (hc : P3IsCovModel M Sig dSig SigN dSigN) : P3CovLik M hc.cov where
  η₀_eq := rfl
  data_meas n := hc.data_measN n M.η0
  law n := by rw [hc.Pn_eqN, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero]
  Z_eq n := by
    filter_upwards [hc.scoreN0 n M.η0] with ω hω
    show (M.score n 0 M.η0 ω).ofLp = _
    rw [hω]
    funext a
    simp only [CovData.score, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero]
    rfl
  Γ_eq n := by
    rw [hc.Γn_eqN]
    ext a b
    simp only [CovData.info, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero]
    rfl

/-- **`P3LikPath` is proved from `P3IsCovModel`**: the skeleton's log-likelihood `P3Model.L` is defined pathwise as
the Gaussian log-likelihood ratio of the data, so with the link `SigN_eq` (and positive definiteness) it is
`C.logLik` of the data for every `ω` and every `(u,η)`. -/
theorem P3IsCovModel.likPath (hc : P3IsCovModel M Sig dSig SigN dSigN) : P3LikPath M hc.cov := fun n =>
  Eventually.of_forall fun ω u η => by
    have e : hc.cov.Sig n u.ofLp η = SigN n u η := rfl
    simp only [P3Model.L, P3Model.logLikY, CovData.logLik, e, show hc.cov.η₀ = M.η0 from rfl, hc.cov_Sig_zero,
      hc.SigN_eq]
    rw [Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (hc.SigN_pd n u η) _).ne'
      (GaussianLean.Density.mvGaussianPDFReal_pos (hc.SigN_pd n 0 M.η0) _).ne']

/-- The skeleton's contiguity of the laws of the data (field `c`, conjunct `P3MutContig`) in the form used by
`P3_expand_of_cov`. -/
lemma P3IsCovModel.contig_cov (hc : P3IsCovModel M Sig dSig SigN dSigN) {η : P3Vec r}
    (h : P3Contig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0)) :
    P3Contig (fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀)).map WithLp.ofLp) := by
  have e : ∀ η', (fun n => M.Pn n 0 η') =
      fun n => (multivariateGaussian 0 (hc.cov.Sig n 0 η')).map WithLp.ofLp := fun η' =>
    funext fun n => by rw [hc.Pn_eqN, hc.cov_Sig_zero]
  rw [e, e] at h
  exact h

end P3Cov

/-! ### `P2LkKLMat`, `P3LkKLMat` from the paper's hypotheses -/

section KLPaper

open GaussianLean.Skeleton

variable {q r : ℕ}

/-- **`P2LkKLMat M nobs hc.cov` from the paper's hypotheses** (Step 1 of the proof of (d), Part 2; the input `hkl` of
the former `P2_thm_part2_b_paper`): `p2LkKLMat_of_fin` (`MLEJets.Bridge.ConditionsInputsD1KL`) with the whitening
`whitensCov_of_p2RepMatches`, (F3) from `P2RepMatches.bessel` and the link `P2AllMatches`. -/
theorem p2LkKLMat_of_paperHyps {M : P2Model q r} {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P2Vec r) M.N}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}
    (hc : P2IsCovModel M Sig dSig SigN dSigN) (h0 : P2PaperHyp0 M Sig dSig F V)
    (hM : P2RepMatches M nobs SigN dSigN F V) (hA : P2AllMatches M hc.cov F) : P2LkKLMat M nobs hc.cov :=
  p2LkKLMat_of_fin nobs (whitensCov_of_p2RepMatches h0 hM fun _ _ _ => rfl) h0.η₀_eq rfl hM.bessel hA

/-- **`P3LkKLMat M nobs hc.cov` from the paper's hypotheses** (Part 3; the input `hkl` of the former
`P3_thm_grid_b_paper`): as `p2LkKLMat_of_paperHyps`. -/
theorem p3LkKLMat_of_paperHyps {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {F : FinRep q (P3Vec r) M.N}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}
    (hc : P3IsCovModel M Sig dSig SigN dSigN) (h0 : P3PaperHyp0 M Sig dSig F V)
    (hM : P3RepMatches M nobs SigN dSigN F V) (hA : P3AllMatches M hc.cov F) : P3LkKLMat M nobs hc.cov :=
  p3LkKLMat_of_fin nobs (whitensCov_of_p3RepMatches h0 hM fun _ _ _ => rfl) h0.η₀_eq rfl hM.bessel hA

end KLPaper

end MLEJets.Bridge
