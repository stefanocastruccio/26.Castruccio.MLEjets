import MLEJets.Bridge.IdentifyExper
import MLEJets.GaussianEfficiency
import MLEJets.Skeleton.Part1
import MLEJets.Skeleton.RemlSemipar

/-!
# `thm:lk-main` for the Gaussian experiment: the fields `a`, `c1`–`c4` and `c5` (transfer) derived

For an experiment `X` that **is** the Gaussian experiment of covariance data `C` (`IsCovExper X C`, file
`MLEJets.Bridge.IdentifyExper`), the fields `a`, `c1`, `c2`, `c3`, `c4` and the first conjunct of `c5` of the named
hypothesis `LikThm` (`MLEJets.Skeleton.Tools`) are *proved* from the builder's matrix conditions (in the whitened
coordinates `Σₙ(0,η₀)^{-1/2}` and `Σₙ(0,η)^{-1/2}` of `IdentifyExper`):

* `GaussCond0 C`: (H1)–(H3) for `Eₙ(u) = Σ₀^{-1/2}Σₙ(u,η₀)Σ₀^{-1/2} - I`, `Dₙₐ = Σ₀^{-1/2}Σ'ₐ(η₀)Σ₀^{-1/2}`, and
  `‖Dₙₐ‖_op → 0` (exactly the hypotheses of `likThm_a_of_gaussian`);
* `NuisCond C η`: (H1)–(H3) at `η` for `E'`, `D'` (`c4`), the contiguity condition on `Fₙ = WₙWₙᵀ - I` (`c3`), the
  score condition on `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ` (`c2`) and `tr((D'ₐ - Dₐ)²) → 0` (`c1`) — exactly the hypotheses of
  `likThm_c1_of_gaussianAt`, `likThm_c2_of_gaussianAt`, `likThm_c4_of_gaussian`, `likThm_c5_of_gaussian`, with the
  concrete `W`, `E'`, `D'`, `D` of `IdentifyExper`.

The efficiency fields `a_lam` (`LamAt X X.η₀`, `lamAt_η₀_of_cov`) and the attainment half of `c5`
(`AttainsAt X T η`, `attainsAt_of_cov`) are also derived, from `MLEJets.GaussianEfficiency` applied to the experiment
whitened at `η` (`whitenedAt`); this uses `‖D'ₙₐ‖ → 0` at `η` (`NuisCond.hlind`) and `c1`.
The remaining fields of `LikThm` are `d1` (`LkD1`, derived for Gaussian experiments from (d3) and the rate in
`MLEJets.Bridge.ComposeLikThm`, `lkD1_of_cov`), `b` (`LkB`, the concrete one-step estimator `oneStepEst`; derived in
`MLEJets.Bridge.ComposeLikThm`, `lkB_of_cov`, from named residual hypotheses), `f` (`LkF`, concrete Bernstein–von
Mises `BvMAt`) and `f_far` (`LkFFar`, `BvMAtTV`), the last two derived for Gaussian experiments in `MLEJets.GaussianF`
(`bvmAt_of_cov`, `bvmAtTV_of_cov_far`) from the named hypotheses `LkD3`, `LkD2`, `LkNuisBdd`; and
`likThm_of_gaussian : IsCovExper X C → GaussCond0 C → (∀ η, HypC X R η → NuisCond C η) → LkD1 X R → LkB X R →
LkF X R → LkFFar X R → LikThm X R O`. (The former bundle `LikThmRest` of the underived fields is empty and removed.)

The downstream theorems of the skeleton that use `LikThm` are re-derived with only the fields they still need:
`genlan_of_norming_gauss`, `genlan_gauss` (no likelihood field), `genmle_b_of_norming_gauss`, `genmle_b_gauss`
(`LkD1`), `cor_lk_near_of_d1` (`LkD1`), `mle_near_far_gauss` (`LkD1`), `semipar_gauss`
(`LkD1`, `LkB`, `LkF`).

Faithfulness: the conditions are the builder's exact matrix conditions; how they follow from the paper's (F1)–(F5), (E)
(`lem:lk-quad`, `lem:lk-bounds`) is not part of this file (they are explicit hypotheses, class 2).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (gRem)
open scoped Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-! ### The matrix conditions -/

/-- **(H1)–(H3)** of the builder (`AsymptoticStats.GaussianLAN`): for every bounded `uₙ`, (H1) `‖Eₙ(uₙ)‖_op → 0`,
(H2) `tr(Rₙ²) → 0` with `Rₙ = Eₙ(uₙ) - ∑uₐDₙₐ`; (H3) `tr(Dₙₐ²) ≤ C`. -/
structure LANCond (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0)
  h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
    Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0)
  h3 : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C

/-- **Conditions at the truth** (part (a)): (H1)–(H3) for `Eₙ(u) = Σ₀^{-1/2}Σₙ(u,η₀)Σ₀^{-1/2} - I` and
`Dₙₐ = Σ₀^{-1/2}Σ'ₐ(η₀)Σ₀^{-1/2}` (`Σ₀ = Σₙ(0,η₀)`), and `‖Dₙₐ‖_op → 0` (Lindeberg condition of the score CLT). -/
structure GaussCond0 (C : CovData m q N) : Prop where
  lan : LANCond (fun n u => C.Ew n C.η₀ u) (fun n a => C.Dw n C.η₀ a)
  hnorm : ∀ a, Tendsto (fun n => ‖C.Dw n C.η₀ a‖) atTop (𝓝 0)

/-- **Conditions at a nuisance value `η`** (part (c)), in the builder's form with `Wₙ = C.W n η`,
`E'ₙ = C.Ew n η`, `D'ₙ = C.Dw n η`, `Dₙ = C.Dw n η₀`:
`lan` (H1)–(H3) for `E'`, `D'` (c4); `hnorm`, `htrF`: `Fₙ = WₙWₙᵀ - I` has `‖Fₙ‖_op ≤ ½` and `tr(Fₙ²) ≤ C'`
eventually (c3; `WₙWₙᵀ = Σ₀^{-1/2}Σₙ(0,η)Σ₀^{-1/2}`, `CovData.W_mul_transpose`); `htrM`, `hshift`: for
`Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`, `tr(Mₙₐ²) → 0` and `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0` (c2); `hΔ`: `tr((D'ₐ - Dₐ)²) → 0` (c1);
`hlind`: `‖D'ₙₐ‖_op → 0` (Lindeberg condition of the score CLT at `η`; c5, attainment of the bound at `(ϑ₀,η)`). -/
structure NuisCond (C : CovData m q N) (η : N) : Prop where
  lan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a)
  hnorm : ∀ᶠ n in atTop, ‖C.W n η * (C.W n η)ᵀ - 1‖ ≤ 1 / 2
  htrF : ∃ C' : ℝ, ∀ᶠ n in atTop, ((C.W n η * (C.W n η)ᵀ - 1) * (C.W n η * (C.W n η)ᵀ - 1)).trace ≤ C'
  htrM : ∀ a, Tendsto (fun n => ((((C.W n η)⁻¹)ᵀ * C.Dw n η a * (C.W n η)⁻¹ - C.Dw n C.η₀ a) *
    (((C.W n η)⁻¹)ᵀ * C.Dw n η a * (C.W n η)⁻¹ - C.Dw n C.η₀ a)).trace) atTop (𝓝 0)
  hshift : ∀ a, Tendsto (fun n => (C.Dw n η a).trace - (((C.W n η)⁻¹)ᵀ * C.Dw n η a * (C.W n η)⁻¹).trace)
    atTop (𝓝 0)
  hΔ : ∀ a, Tendsto (fun n => ((C.Dw n η a - C.Dw n C.η₀ a) * (C.Dw n η a - C.Dw n C.η₀ a)).trace) atTop (𝓝 0)
  hlind : ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0)

/-! ### The fields, for an experiment that is the Gaussian experiment of `C` -/

section Fields

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **Part (a)** for the Gaussian experiment: `LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X` under `GaussCond0`. -/
theorem partA_of_cov (hX : IsCovExper X C) (h0 : GaussCond0 C) :
    LANAt X X.η₀ ∧ ScoreMoments X ∧ ScoreCLT X := by
  have hW := hX.isGaussianExper
  obtain ⟨hL, hM, hS⟩ := hW.partA h0.lan.h1 h0.lan.h2 h0.lan.h3 h0.hnorm
  refine ⟨(lanAt_experMap_iff X C.gEquiv X.η₀).1 ((lanAt_rebase_iff _ _).1 hL),
    (scoreMoments_experMap_iff X C.gEquiv).1 hM, (scoreCLT_experMap_iff X C.gEquiv).1 hS⟩

/-- **Part (c1)** for the Gaussian experiment. -/
theorem c1_of_cov (hX : IsCovExper X C) (h0 : GaussCond0 C) {η : N} (hη : NuisCond C η) (R : Rep q N d)
    (hH : HypC X R η) : ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0) :=
  likThm_c1_of_gaussianAt hX.isGaussianExper (hX.isGaussianExperAt η) hη.hΔ h0.lan.h3 R hH

/-- **Part (c2)** for the Gaussian experiment. -/
theorem c2_of_cov (hX : IsCovExper X C) {η : N} (hη : NuisCond C η) (R : Rep q N d) (hH : HypC X R η) :
    ConvP (Pb X X.η₀) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) :=
  (convP_score_sub_experMap_iff X C.gEquiv η X.η₀ X.η₀).1
    (likThm_c2_of_gaussianAt hX.isGaussianExper (hX.isGaussianExperAt η) hη.htrM hη.hshift R hH)

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **Part (c3)** for the Gaussian experiment. -/
theorem c3_of_cov (hX : IsCovExper X C) {η : N} (hη : NuisCond C η) : MutContig (Pb X X.η₀) (Pb X η) := by
  obtain ⟨C', hC'⟩ := hη.htrF
  exact mutContig_of_experMap X C.gEquiv
    ((hX.isGaussianExperAt η).mutContig hX.isGaussianExper.pb_eq hη.hnorm hC')

/-- **Part (c4)** for the Gaussian experiment. -/
theorem c4_of_cov (hX : IsCovExper X C) {η : N} (hη : NuisCond C η) (R : Rep q N d) (hH : HypC X R η) :
    LANAt X η ∧ ConvP (Pb X η) (fun n ω => ‖X.Z n η ω - X.Z n X.η₀ ω‖) := by
  obtain ⟨C', hC'⟩ := hη.htrF
  have h := likThm_c4_of_gaussian hX.isGaussianExper (hX.isGaussianExperAt η) hη.lan.h1 hη.lan.h2 hη.lan.h3
    hη.hnorm hC' hη.htrM hη.hshift R hH
  exact ⟨(lanAt_experMap_iff X C.gEquiv η).1 ((lanAt_rebase_iff _ _).1 h.1),
    (convP_score_sub_experMap_iff X C.gEquiv η X.η₀ η).1 h.2⟩

/-- **Part (c5), first conjunct** (transfer of efficient expansions) for the Gaussian experiment. -/
theorem c5_of_cov (hX : IsCovExper X C) {ηs η : N} (hηs : NuisCond C ηs) (hη : NuisCond C η) (R : Rep q N d)
    (hHs : HypC X R ηs) (hH : HypC X R η) (T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ)
    (hT : ExpandsUnder X T ηs ηs) : ExpandsUnder X T η η := by
  obtain ⟨Cs, hCs⟩ := hηs.htrF
  obtain ⟨C', hC'⟩ := hη.htrF
  have hT' := (expandsUnder_experMap_iff X C.gEquiv T ηs ηs).2 hT
  exact (expandsUnder_experMap_iff X C.gEquiv T η η).1
    (likThm_c5_of_gaussian hX.isGaussianExper (hX.isGaussianExperAt ηs) hηs.hnorm hCs hηs.htrM hηs.hshift
      (hX.isGaussianExperAt η) hη.hnorm hC' hη.htrM hη.hshift R hHs hH _ hT')

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **Minimax / convolution bound at `(ϑ₀,η)`** for the Gaussian experiment, from (H1)–(H3) and `‖D'ₙₐ‖ → 0` for the
`η`-whitened perturbations: `LamAt X η` (`lamAt_of_gaussian` for `whitenedAt X C η`, transported back). -/
theorem lamAt_of_cov (hX : IsCovExper X C) {η : N}
    (hlan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a))
    (hlind : ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0)) : LamAt X η := by
  have h := lamAt_of_gaussian (hX.isGaussianExper_whitenedAt η) hlan.h1 hlan.h2 hlan.h3 hlind
    (fun n u => C.posDef_one_add_Ew n η u)
  exact lamAt_of_experMap { X with η₀ := η } (fun n => C.gEquivAt n η) ((lamAt_rebase_iff _ η).1 h)

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **Attainment of the bound at `(ϑ₀,η)`** for the Gaussian experiment: under (H1)–(H3) and `‖D'ₙₐ‖ → 0` for the
`η`-whitened perturbations and `Γₙ(η) - Γₙ(η₀) → 0`, every `Tₙ` with `ExpandsUnder X T η η`
(`Tₙ = Γₙ(η₀)⁻¹Zₙ(η) + o_P(1)` under `P_{0,η}`) satisfies `AttainsAt X T η` (`attainsAt_of_gaussian` for
`whitenedAt X C η` with the centring matrices `Γₙ(η₀)`, transported back). -/
theorem attainsAt_of_cov (hX : IsCovExper X C) {η : N}
    (hlan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a))
    (hlind : ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0))
    (hc1 : ∀ i j, Tendsto (fun n => X.Γ n η i j - X.Γ n X.η₀ i j) atTop (𝓝 0))
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hT : ExpandsUnder X T η η) : AttainsAt X T η := by
  set g : ∀ n, EuclideanSpace ℝ (Fin (m n)) ≃ᵐ EuclideanSpace ℝ (Fin (m n)) := fun n => C.gEquivAt n η
  have hT' : AsymptoticStats.ConvP (fun n => (whitenedAt X C η).P n 0 (whitenedAt X C η).η₀)
      (fun n z => ‖T n ((g n).symm z) - (X.Γ n X.η₀)⁻¹ *ᵥ (whitenedAt X C η).Z n (whitenedAt X C η).η₀ z‖) := by
    show ConvP (fun n => (X.P n 0 η).map (g n))
      (fun n z => ‖T n ((g n).symm z) - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n η ((g n).symm z)‖)
    rw [convP_map_iff]
    simp only [MeasurableEquiv.symm_apply_apply]
    exact hT
  have hG : ∀ i j, Tendsto (fun n => X.Γ n X.η₀ i j - (whitenedAt X C η).Γ n (whitenedAt X C η).η₀ i j) atTop
      (𝓝 0) := fun i j => by
    have := (hc1 i j).neg
    simp only [neg_sub, neg_zero] at this
    exact this
  have h := attainsAt_of_gaussian (hX.isGaussianExper_whitenedAt η) hlan.h1 hlan.h2 hlan.h3 hlind
    (fun n u => C.posDef_one_add_Ew n η u) hG hT'
  exact attainsAt_of_experMap { X with η₀ := η } g ((attainsAt_rebase_iff _ _ η).1 h)

omit [NormedAddCommGroup N] [NormedSpace ℝ N] in
/-- **`LikThm.a_lam` for the Gaussian experiment**: `LamAt X X.η₀` under `GaussCond0`. -/
theorem lamAt_η₀_of_cov (hX : IsCovExper X C) (h0 : GaussCond0 C) : LamAt X X.η₀ := by
  have hlan := h0.lan
  have hlind := h0.hnorm
  rw [← hX.η₀_eq] at hlan hlind
  exact lamAt_of_cov hX hlan hlind

end Fields

/-! ### The remaining fields of `LikThm` -/

section Rest

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- Field `LikThm.b` (the one-step estimator `oneStepEst E.sc Î T η*`, `Î` admissible). -/
def LkB (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ ηs η : N, HypC E R ηs → HypC E R η → ∀ T : ∀ n, Ω n → Fin q → ℝ,
    BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) → ∀ Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ,
    (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) ηs i j)) →
    ExpandsUnder E (oneStepEst E.sc Ihat T ηs) η η

/-- Field `LikThm.d1` (maximizers). -/
def LkD1 (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => E.L n u η ω + D n u η) (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)

/-- Field `LikThm.f` (Bernstein–von Mises, full likelihood, concrete `BvMAt`; derived for Gaussian experiments by
`bvmAt_of_cov`, `MLEJets.GaussianF`). -/
def LkF [MeasurableSpace N] (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → BvMAt E U H₁

/-- Field `LikThm.f_far` (Bernstein–von Mises with a far region, concrete `BvMAtTV`; derived for Gaussian experiments
by `bvmAtTV_of_cov_far`, `MLEJets.GaussianF`). -/
def LkFFar [MeasurableSpace N] (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U Unear 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N) (t logdet : ℕ → ℝ),
    AllHyp E R Unear 𝒰 H H₁ → (∀ n, Unear n ⊆ U n) →
    Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ E.L n u η ω}) atTop (𝓝 0) →
    Tendsto (fun n => t n + logdet n) atTop atTop →
    (∀ n, MeasurableSet (U n)) → (∀ n, MeasurableSet (Unear n)) →
    (∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) → BvMAtTV E U H₁

/-- Every `LikThm` gives its field `b`. -/
theorem LikThm.lkB [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N} (h : LikThm E R O) :
    LkB E R :=
  h.b

end Rest

/-! ### The likelihood theorem for the Gaussian experiment -/

section Main

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **`LikThm` for the Gaussian experiment, from matrix conditions and the remaining fields.** If `X` is the Gaussian
experiment of `C`, `GaussCond0 C` holds, and `NuisCond C η` holds at every `η` satisfying the hypotheses of
`thm:lk-main`(c), then the fields `a`, `c1`–`c4` and the first conjunct of `c5` hold, and `LikThm X R O` follows from
the fields `d1` (`LkD1 X R`), `b` (`LkB X R`), `f` (`LkF X R`) and `f_far` (`LkFFar X R`). -/
theorem likThm_of_gaussian [MeasurableSpace N] (hX : IsCovExper X C) (h0 : GaussCond0 C) {R : Rep q N d}
    {O : Opq (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hcond : ∀ η, HypC X R η → NuisCond C η)
    (hd1 : LkD1 X R) (hb : LkB X R) (hf : LkF X R) (hfar : LkFFar X R) : LikThm X R O where
  a _ := partA_of_cov hX h0
  a_lam _ := lamAt_η₀_of_cov hX h0
  b := hb
  c1 η hH := c1_of_cov hX h0 (hcond η hH) R hH
  c2 η hH := c2_of_cov hX (hcond η hH) R hH
  c3 η hH := c3_of_cov hX (hcond η hH)
  c4 η hH := c4_of_cov hX (hcond η hH) R hH
  c5 ηs η hHs hH T hT :=
    have hT' := c5_of_cov hX (hcond ηs hHs) (hcond η hH) R hHs hH T hT
    ⟨hT', attainsAt_of_cov hX (hcond η hH).lan (hcond η hH).hlind (c1_of_cov hX h0 (hcond η hH) R hH) hT'⟩
  d1 := hd1
  f := hf
  f_far := hfar

/-- **`cor:lk-near`**, from the field `d1` alone (as `cor_lk_near`). -/
theorem cor_lk_near_of_d1 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : Exper Ω q N} {R : Rep q N d}
    (hd1 : LkD1 E R) {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R Unear 𝒰 H H₁)
    (hsub : ∀ n, Unear n ⊆ U n) {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel E.L (Pb E E.η₀) U H₁ S)
    (hin : Tendsto (fun n => Pb E E.η₀ n {ω | (S n ω).1 ∉ Unear n}) atTop (𝓝 0)) :
    ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖) := by
  refine hd1 Unear 𝒰 H H₁ hAll (fun _ _ _ => 0) (dAdm_zero _ _) S ?_
  simpa using hS.restrict hsub hin

/-- **Maximum likelihood with a near and a far region** (`prop:qumle`) for the Gaussian experiment: as
`mle_near_far`, with `c3` derived (`NuisCond` at `η₁`) and only the field `d1` assumed. -/
theorem mle_near_far_gauss {R : Rep q N d} (hX : IsCovExper X C) (hcond : ∀ η, HypC X R η → NuisCond C η)
    (hd1 : LkD1 X R)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp X R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb X X.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ X.L n u η ω})
      atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁)
    (hMarkov : ∀ n (M : ℝ), Pb X η₁ n {ω | X.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel X.L (Pb X X.η₀) U H₁ S) :
    ConvP (Pb X X.η₀) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
  have hP := hAll.1
  have hcη₁ : HypC X R η₁ := hAll.hypC (hP.2.2.2.2.2.2.2.2.1 hη₁)
  have hcontig := (c3_of_cov hX (hcond η₁ hcη₁)).2
  have hfeas : BddBelowP (Pb X X.η₀) (fun n ω => X.L n (0, η₁).1 (0, η₁).2 ω) :=
    bddBelowP_of_contig hcontig hMarkov
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hin := localize (0, η₁) hx₀ hη₁ hsub hfar hfeas hS
  exact cor_lk_near_of_d1 hd1 hAll hsub hS hin

end Main

/-! ### Part 1: `thm:genlan`, `thm:genmle`(b) for the Gaussian experiment -/

section Part1

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {C : CovData m q N}
  (M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d)

/-- **`thm:genlan` chain with `Norming` supplied** (also `thm:gdlan`(b),(c), LAN part of `thm:gdperiodic`) for the
Gaussian experiment: as `genlan_of_norming`, with `LikThm` replaced by `IsCovExper`, the matrix conditions, and the
`a_lam` derived (`lamAt_η₀_of_cov`): no remaining likelihood field. -/
theorem genlan_of_norming_gauss (hX : IsCovExper M.E C) (h0 : GaussCond0 C)
    (hcond : ∀ η, HypC M.E M.R η → NuisCond C η)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H) := by
  have hc := hypC_of_verify M hV hel hsc hnorm hHc hη₀
  have hloc : Local M.E M.R := (hc _ hη₀).1
  have hA := partA_of_cov hX h0
  refine ⟨⟨hA.1, hA.2.1, hA.2.2, lamAt_η₀_of_cov hX h0⟩,
    fun η hη => ⟨c1_of_cov hX h0 (hcond η (hc η hη)) M.R (hc η hη), c2_of_cov hX (hcond η (hc η hη)) M.R (hc η hη),
      c3_of_cov hX (hcond η (hc η hη))⟩,
    fun hd => ⟨hF.ii hd hloc, hF.iii H hd (hFH hel hsc) hc⟩⟩

/-- **`thm:genlan`** for the Gaussian experiment: as `genlan`, with `LikThm` replaced by `IsCovExper`, the matrix
conditions `GaussCond0`, `NuisCond`; no remaining likelihood field (`a_lam` derived). -/
theorem genlan_gauss (hX : IsCovExper M.E C) (h0 : GaussCond0 C)
    (hcond : ∀ η, HypC M.E M.R η → NuisCond C η)
    (hV : VerifyLemma M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H Hc : Set N} (hHc : IsCompact Hc ∧ Convex ℝ Hc ∧ H ⊆ Hc ∧ Hc ⊆ M.H') (hη₀ : M.E.η₀ ∈ H)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) :
    (LANAt M.E M.E.η₀ ∧ ScoreMoments M.E ∧ ScoreCLT M.E ∧
      LamAt M.E M.E.η₀) ∧
    (∀ η ∈ H, (∀ i j, Tendsto (fun n => M.E.Γ n η i j - M.E.Γ n M.E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖M.E.Z n η ω - M.E.Z n M.E.η₀ ω‖) ∧
      MutContig (Pb M.E M.E.η₀) (Pb M.E η)) ∧
    (M.Dense → M.O.indep ∧ M.O.expConv H) :=
  genlan_of_norming_gauss M hX h0 hcond hV hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hHc hη₀ hFH

/-- **`thm:genmle`(b) chain with `Norming` supplied** (also `thm:gdmle`, MLE part of `thm:gdperiodic`) for the
Gaussian experiment: both halves of `c5` are derived; remaining field `LkD1`. -/
theorem genmle_b_of_norming_gauss (hX : IsCovExper M.E C) (hcond : ∀ η, HypC M.E M.R η → NuisCond C η)
    (h0 : GaussCond0 C) (hd1 : LkD1 M.E M.R)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) := by
  have hη₀ : M.E.η₀ ∈ H := hid.2.2.2.1
  have hAllH := allHyp_of_verify M hV hKL hid hH' subset_rfl hid.2.1.isClosed ⟨_, hη₀⟩ hel hsc hnorm
  refine ⟨fun H₁ hH₁ S hS => ?_, fun hd S hS => hF.iv _ _ H H hd (hFH hel hsc) hAllH S hS⟩
  have hsub : H₁ ⊆ H ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    rcases hH₁ with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hηs, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨subset_rfl, hid.2.1.isClosed, ⟨_, hη₀⟩⟩
  have hAll := allHyp_of_verify M hV hKL hid hH' hsub.1 hsub.2.1 hsub.2.2 hel hsc hnorm
  have hexp := hd1 _ _ H H₁ hAll (fun _ _ _ => 0) (dAdm_zero _ _) S (by simpa using hS)
  refine ⟨hexp, fun η hη => ?_⟩
  have hc0 := hAll.hypC hη₀
  have hcη := hAll.hypC hη
  have hT := c5_of_cov hX (hcond _ hc0) (hcond η hcη) M.R hc0 hcη _ hexp
  exact ⟨hT, attainsAt_of_cov hX (hcond η hcη).lan (hcond η hcη).hlind (c1_of_cov hX h0 (hcond η hcη) M.R hcη) hT⟩

/-- **`thm:genmle`(b)** for the Gaussian experiment (remaining field `LkD1`). -/
theorem genmle_b_gauss (hX : IsCovExper M.E C) (hcond : ∀ η, HypC M.E M.R η → NuisCond C η)
    (h0 : GaussCond0 C) (hd1 : LkD1 M.E M.R)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hF : FieldThm M.E M.R M.O M.Dense M.Equiv)
    (hΓ : GammaLink M) (hΔ : ∀ n a, M.Δ n a = 1 / √(M.I n a a)) (hpsd : ∀ n, (M.I n).PosSemidef)
    (hJ : ∀ a, Tendsto (fun n => M.Jm n a) atTop atTop) (hel : M.Ellip) (hsc : M.ScoreA) (hinfo : InfoAss M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hFH : M.Ellip → M.ScoreA → M.Equiv H)
    {ηs : N} (hηs : ηs ∈ H) :
    (∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ H, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) ∧
    (M.Dense → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S → M.O.etaConv H S) :=
  genmle_b_of_norming_gauss M hX hcond h0 hd1 hV hKL hF hel hsc (info_norming M hΓ hΔ hpsd hJ hinfo) hid hH'
    hFH hηs

end Part1

/-! ### `thm:semipar` for the Gaussian (augmented) experiment -/

section Semipar

variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`thm:semipar`** for an augmented experiment that is Gaussian (`IsCovExper E C`, nuisance `N × ℝ`): as `semipar`,
with `c1`, `c2`, `a` derived from the matrix conditions; remaining fields `LkD1`, `LkB`, `LkF` (concrete
Bernstein–von Mises `BvMAt`). -/
theorem semipar_gauss [MeasurableSpace N] {E : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q (N × ℝ)} {C : CovData m q (N × ℝ)}
    {R : Rep q (N × ℝ) d}
    (hX : IsCovExper E C) (h0 : GaussCond0 C) (hcond : ∀ η, HypC E R η → NuisCond C η)
    (hd1 : LkD1 E R) (hb : LkB E R) (hf : LkF E R)
    {H : Set N} {η₀ ηs : N} (hE₀ : E.η₀ = (η₀, 1)) (hH : IsCompact H) (hHc : Convex ℝ H) (hη₀ : η₀ ∈ H)
    (hηs : ηs ∈ H) (hint : (intrinsicInterior ℝ (H ×ˢ Icc (0 : ℝ) 1)).Nonempty)
    {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    (hUsets : (∀ n, Convex ℝ (𝒰 n)) ∧ (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n) ∧
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n) ∧ (∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n))
    (hrest : HF1 R 𝒰 (H ×ˢ Icc 0 1) ∧ HF2 R (H ×ˢ Icc 0 1) ∧ HF3 R ∧ HF4 R (fun n => E.Γ n E.η₀) ∧ HF5 R ∧
      HE R 𝒰 (H ×ˢ Icc 0 1) ∧ HN1 R 𝒰 (H ×ˢ Icc 0 1) ∧ HN2 R 𝒰 (H ×ˢ Icc 0 1) ∧ HK R U ∧ HB R (H ×ˢ Icc 0 1)) :
    ((∀ i j, Tendsto (fun n => E.Γ n (ηs, 0) i j - E.Γ n E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb E E.η₀) (fun n ω => ‖E.Z n (ηs, 0) ω - E.Z n E.η₀ ω‖) ∧ LANAt E E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × (N × ℝ),
      MaxSel E.L (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
    (∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
      (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) (ηs, 0) i j)) →
      ExpandsUnder E (oneStepEst E.sc Ihat T (ηs, 0)) E.η₀ E.η₀) ∧
    (∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))), BvMAt E U H₁) := by
  obtain ⟨hcpt, hcvx, htruth, hslice, hsub0, hcl0, hne0⟩ := semipar_sets hH hHc hη₀ hηs
  obtain ⟨h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩ := hrest
  have hAll : ∀ H₁ : Set (N × ℝ), H₁ ⊆ H ×ˢ Icc 0 1 → IsClosed H₁ → H₁.Nonempty →
      AllHyp E R U 𝒰 (H ×ˢ Icc 0 1) H₁ := by
    intro H₁ hs hc hn
    refine ⟨⟨hUsets.1, hUsets.2.1, hUsets.2.2.1, hUsets.2.2.2, hcpt, hcvx, ?_, hint, hs, hc, hn⟩,
      h1, h2, h3, h4, h5, hE, hN1, hN2, hK, hB⟩
    rw [hE₀]; exact htruth
  have hH₁ : ∀ H₁ ∈ ({{(ηs, 0)}, H ×ˢ {0}} : Set (Set (N × ℝ))),
      H₁ ⊆ H ×ˢ Icc 0 1 ∧ IsClosed H₁ ∧ H₁.Nonempty := by
    intro H₁ h
    rcases h with h | h
    · rw [h]; exact ⟨singleton_subset_iff.2 hslice, isClosed_singleton, singleton_nonempty _⟩
    · rw [mem_singleton_iff.1 h]; exact ⟨hsub0, hcl0, hne0⟩
  have hAll0 := hAll _ (singleton_subset_iff.2 hslice) isClosed_singleton (singleton_nonempty _)
  have hcs : HypC E R (ηs, 0) := hAll0.hypC hslice
  have hct : HypC E R E.η₀ := hAll0.hypC (by rw [hE₀]; exact htruth)
  refine ⟨⟨c1_of_cov hX h0 (hcond _ hcs) R hcs, c2_of_cov hX (hcond _ hcs) R hcs, (partA_of_cov hX h0).1⟩,
    fun H₁ h S hS => ?_, fun T hT Ihat hI => ?_, fun H₁ h => ?_⟩
  · obtain ⟨hs, hc, hn⟩ := hH₁ H₁ h
    exact hd1 _ _ _ H₁ (hAll H₁ hs hc hn) (fun _ _ _ => 0) (dAdm_zero _ _) S (by simpa using hS)
  · exact hb _ _ hcs hct T hT Ihat hI
  · obtain ⟨hs, hc, hn⟩ := hH₁ H₁ h
    exact hf _ _ _ H₁ (hAll H₁ hs hc hn)

end Semipar

end MLEJets.Bridge
