import MLEJets.Skeleton.LikThm
import AsymptoticStats.BvM
import GaussianLean.Matrices.QuadFormBounds

/-!
# `thm:lk-main`(f): Bernstein–von Mises, concretely, for the skeleton and the Gaussian experiment

The skeleton's fields `LikThm.f` / `LikThm.f_far` conclude the concrete `BvMAt E U H₁` / `BvMAtTV E U H₁`
(`MLEJets.Skeleton.LikThm`; they replaced the former opaque `Opq.bvm`, as was done for `lam` → `LamAt`). This file
derives them, through `AsymptoticStats.BvM`, from named residual hypotheses of the likelihood analysis.

## The concrete conclusion (defined in `MLEJets.Skeleton.LikThm`)

For a log-likelihood `Lₙ(u, η, ω)` (local coordinates, relative to `P₀`), a prior density `pₙ(u)` on the local
parameter and a nuisance prior `π_H`, the unnormalized **marginal posterior density** of `u` is
`margPost L p π_H n u ω = pₙ(u) ∫ e^{Lₙ(u,η,ω)} π_H(dη)` (lower integral, real part). `BvMPrior U H₁ p π_H` is the
class of priors of `thm:lk-main`(f) in local coordinates: `pₙ → p₀ > 0` uniformly on balls
(`AsymptoticStats.PriorLocal`; from `π` continuous and positive at `ϑ₀` by
`AsymptoticStats.priorLocal_of_continuousAt`), `0 ≤ pₙ ≤ B`, `pₙ = 0` off `Uₙ`, `pₙ` integrable, `π_H` a probability
measure concentrated on `H₁`. Then
* `BvMLik P L Z Γ U H₁`: for every such prior with a proper posterior (`u ↦ margPost` and `u ↦ ‖u‖ margPost`
  integrable), `‖Πₙ(·|ω) - N(Γₙ⁻¹Zₙ, Γₙ⁻¹)‖_TV → 0` in `P`-probability (`AsymptoticStats.BvMTV`, the `L¹` distance of
  normalized densities, which bounds `sup_A |Πₙ(A|ω) - N(A)|`) and the posterior mean is `Γₙ⁻¹Zₙ + o_P(1)`
  (`AsymptoticStats.BvMMean`);
* `BvMLikTV`: the total-variation half only (the paper's far-region statement claims only this);
* `BvMAt E U H₁`, `BvMAtTV E U H₁`: these for the experiment `E` under `P₀ = Pb E E.η₀` with `Zₙ(η₀)`, `Γₙ(η₀)`
  (the full likelihood, `b = false`). The restricted-likelihood posterior (`b = true`) is `BvMLik` for the REML
  log-likelihood `X.LA` of `MeanExt` under each `X.Pξ n ξ`.

## Residual named hypotheses (paper-side analysis of (d))

* `LkD3 E R` (moved here from `Bridge.ComposeLikThm`): (d3), `sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - Qₙ(u)| = o_P(1)`;
* `LkNuisBdd E R`: the rest of (d3), `sup_{η∈H}|Lₙ(0,η)| = O_P(1)`;
* `LkD2 E R`: (d2), the quadratic tail bound `Lₙ(u,η) ≤ -c'‖u‖²` for `u ∈ Uₙ`, `‖u‖ ≥ T`, `η ∈ H`, with probability
  `≥ 1 - ε`.

## Main results

* `bvmTV_marg`, `bvmMean_marg`: Bernstein–von Mises for the marginal posterior from (d3), `sup|Lₙ(0,·)| = O_P(1)`,
  negligible tails, eigenvalue bounds and `Zₙ = O_P(1)` (via `AsymptoticStats.ratioApprox_margRatio`,
  `bvm_tv_ratio`, `bvm_mean_ratio` and scale invariance);
* `postTail_margRatio_of_d2`: tails from (d2) (`QuadTailBound`); `postTail_margRatio_of_far`: tails from (d2) on the
  near region and the far-region hypothesis of `f_far` with `tₙ + log det Δₙ → ∞`;
* `bvmLik_of_parts`, `bvmLikTV_far_of_parts`: the generic forms of (f) and of its far-region statement;
* **skeleton form**: `bvmAt_of_lk` (concrete `f`), `bvmAtTV_of_lk_far` (concrete `f_far`), for any `E`, from
  `AllHyp`, `LkD3`, `LkD2`, `LkNuisBdd`, symmetry of `Γₙ(η₀)` and `Zₙ = O_P(1)`;
* **Gaussian instance** (in `MLEJets.Bridge.ComposeLikThm`, which imports this file): `bvmAt_of_cov`,
  `bvmAtTV_of_cov_far`, `lkF_of_cov`, `lkFFar_of_cov` for `IsCovExper X C` (symmetry of `Γₙ(η₀) = gInfo` and
  tightness of the score proved, as in `lkD1_of_cov`).

This file imports only the skeleton and `AsymptoticStats.BvM`, to keep the import graph shallow (Lake's per-module
traces grow with the number of import paths).

## The skeleton fields (done)

`Skeleton/LikThm.lean` (split from `Skeleton/Tools.lean`) now has `[MeasurableSpace N]` on `LikThm` and
* `f : ∀ U 𝒰 H H₁, AllHyp E R U 𝒰 H H₁ → BvMAt E U H₁` (the restricted likelihood: the separate named hypothesis
  `LikThmMeanBvM`, `BvMLik` of `MeanExt.LA`);
* `f_far : ∀ U Unear 𝒰 H H₁ t logdet, AllHyp E R Unear 𝒰 H H₁ → (∀ n, Unear n ⊆ U n) → (far event → 0) →
  Tendsto (t + logdet) atTop atTop → (∀ n, MeasurableSet (U n)) → (∀ n, MeasurableSet (Unear n)) →
  (∃ C, ∀ᶠ n, volume (U n) ≤ ofReal (C e^{-logdet n})) → BvMAtTV E U H₁` (the last three hypotheses are faithful:
  `Uₙ = Δ⁻¹(Θ - ϑ₀)` with `Θ` bounded has volume `|Θ| / det Δ`, which is what ties `logdet` to `U`).
For Gaussian experiments: `lkF_of_cov`, `lkFFar_of_cov` (`MLEJets.Bridge.ComposeLikThm`; the fields, from `LkD3`,
`LkD2`, `LkNuisBdd`) and `likThm_of_paperHyps` (`MLEJets.Bridge.ComposePart1`; `LikThm` from the paper's hypotheses and the matrix-level / paper-analysis named hypotheses
`LkSupMat`, `LkKLMat`, `LkTailMat`, `LkD2`, `LkNuisBdd`, the residual hypotheses of `b`; the chaos moment bound is
proved, `chaosMoment_of`).

No `sorry`, no `axiom`.
-/

open MeasureTheory Filter Topology Matrix Set GaussianLean.Skeleton.LK
open scoped ENNReal

namespace MLEJets.Bridge

/-! ### From the ratio form to the marginal posterior -/

section Generic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [MeasurableSpace N]
  {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {H₁ : Set N} {πH : Measure N}

/-- The base normalizing constant `I₀ = ∫ e^{Lₙ(0,η)} π_H(dη)` (real part). -/
noncomputable def baseMass (L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (πH : Measure N) (n : ℕ) (ω : Ω n) : ℝ :=
  (∫⁻ η, ENNReal.ofReal (Real.exp (L n 0 η ω)) ∂πH).toReal

omit [∀ n, MeasurableSpace (Ω n)] in
/-- `margPost = I₀ · (margRatio · p)` when `I₀ ≠ 0`; in general `margRatio · p = margPost / I₀`. -/
lemma margRatio_mul_eq (p : ℕ → (Fin q → ℝ) → ℝ) (n : ℕ) (u : Fin q → ℝ) (ω : Ω n) :
    AsymptoticStats.margRatio L πH n u ω * p n u = margPost L p πH n u ω / baseMass L πH n ω := by
  unfold AsymptoticStats.margRatio margPost baseMass; ring

omit [∀ n, MeasurableSpace (Ω n)] in
lemma margPost_eq_mul {p : ℕ → (Fin q → ℝ) → ℝ} {n : ℕ} {ω : Ω n} (h : baseMass L πH n ω ≠ 0) :
    (fun u => margPost L p πH n u ω) =
      fun u => baseMass L πH n ω * (AsymptoticStats.margRatio L πH n u ω * p n u) := by
  ext u; rw [margRatio_mul_eq]; field_simp

omit [∀ n, MeasurableSpace (Ω n)] in
/-- Bounds on `I₀` from `sup_{H₁}|Lₙ(0,·)| ≤ M`: `e^{-M} ≤ I₀ ≤ e^M`. -/
lemma baseMass_bounds [IsProbabilityMeasure πH] (hH : πH H₁ᶜ = 0) {n : ℕ} {ω : Ω n} {M : ℝ}
    (hM : ∀ η ∈ H₁, |L n 0 η ω| ≤ M) :
    Real.exp (-M) ≤ baseMass L πH n ω ∧ baseMass L πH n ω ≤ Real.exp M := by
  have hup : ∫⁻ η, ENNReal.ofReal (Real.exp (L n 0 η ω)) ∂πH ≤ ENNReal.ofReal (Real.exp M) := by
    have := AsymptoticStats.lintegral_exp_le_of_le (f := fun η => L n 0 η ω) (g := fun _ => 0) (a := M) hH
      (fun η hη => by have := (abs_le.1 (hM η hη)).2; linarith)
    simpa using this
  have hlo : ENNReal.ofReal (Real.exp (-M)) ≤ ∫⁻ η, ENNReal.ofReal (Real.exp (L n 0 η ω)) ∂πH := by
    have := AsymptoticStats.lintegral_exp_le_of_le (f := fun _ => 0) (g := fun η => L n 0 η ω) (a := M) hH
      (fun η hη => by have := (abs_le.1 (hM η hη)).1; linarith)
    simp only [Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one] at this
    rw [show Real.exp (-M) = (Real.exp M)⁻¹ from Real.exp_neg M, ENNReal.ofReal_inv_of_pos (Real.exp_pos M),
      ENNReal.inv_le_iff_le_mul (fun _ => (ENNReal.ofReal_pos.2 (Real.exp_pos M)).ne')
        (fun h => absurd h ENNReal.ofReal_ne_top)]
    exact this
  have hne : ∫⁻ η, ENNReal.ofReal (Real.exp (L n 0 η ω)) ∂πH ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have h1 := (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 hup
  have h2 := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne).2 hlo
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1 h2
  exact ⟨h2, h1⟩

/-- `Pₙ(I₀ ≤ 0) → 0` when `sup_{H₁}|Lₙ(0,·)| = O_P(1)`. -/
lemma tendsto_baseMass_nonpos [IsProbabilityMeasure πH] (hH : πH H₁ᶜ = 0)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε) :
    Tendsto (fun n => P n {ω | baseMass L πH n ω ≤ 0}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := hnuis ε hε
  filter_upwards [hM] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := (baseMass_bounds hH hcon).1
  linarith [Real.exp_pos (-M)]

/-- `I₀⁻¹ = O_P(1)` when `sup_{H₁}|Lₙ(0,·)| = O_P(1)`. -/
lemma bddP_inv_baseMass [IsProbabilityMeasure πH] (hH : πH H₁ᶜ = 0)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε) :
    AsymptoticStats.BddP P fun n ω => (baseMass L πH n ω)⁻¹ := by
  intro ε hε
  obtain ⟨M, hM⟩ := hnuis ε hε
  refine ⟨Real.exp M, ?_⟩
  filter_upwards [hM] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, _⟩ := baseMass_bounds hH hcon
  have hpos : 0 < baseMass L πH n ω := lt_of_lt_of_le (Real.exp_pos _) h1
  rw [abs_of_pos (inv_pos.2 hpos)] at hω
  have : (baseMass L πH n ω)⁻¹ ≤ Real.exp M := by
    rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]; exact h1
  linarith

/-- `o_P(1)` transfers to a sequence that agrees with it outside events of vanishing probability. -/
lemma convP_of_eq_off {X Y : ∀ n, Ω n → ℝ} (hX : AsymptoticStats.ConvP P X) (A : ∀ n, Set (Ω n))
    (hA : Tendsto (fun n => P n (A n)) atTop (𝓝 0)) (h : ∀ n ω, ω ∉ A n → Y n ω = X n ω) :
    AsymptoticStats.ConvP P Y :=
  ConvP.of_eq_off hX A hA h

variable {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U : ℕ → Set (Fin q → ℝ)}
  {p : ℕ → (Fin q → ℝ) → ℝ}

omit [∀ n, MeasurableSpace (Ω n)] in
/-- Integrability of the ratio-form posterior density from that of the marginal posterior. -/
lemma integrable_margRatio_mul (hint : ∀ n ω, Integrable fun u => margPost L p πH n u ω) (n : ℕ) (ω : Ω n) :
    Integrable fun u => AsymptoticStats.margRatio L πH n u ω * p n u := by
  simp_rw [margRatio_mul_eq]; exact (hint n ω).div_const _

omit [∀ n, MeasurableSpace (Ω n)] in
lemma integrable_norm_margRatio_mul (hint1 : ∀ n ω, Integrable fun u => ‖u‖ * margPost L p πH n u ω)
    (n : ℕ) (ω : Ω n) : Integrable fun u => ‖u‖ * (AsymptoticStats.margRatio L πH n u ω * p n u) := by
  simp_rw [margRatio_mul_eq, ← mul_div_assoc]; exact (hint1 n ω).div_const _

/-- **Bernstein–von Mises (total variation) for the marginal posterior**, from (d3) uniformly in `η ∈ H₁`,
`sup_{H₁}|Lₙ(0,·)| = O_P(1)`, negligible tails of the ratio-form posterior, eigenvalue bounds and `Zₙ = O_P(1)`. -/
theorem bvmTV_marg (hpr : BvMPrior U H₁ p πH) (hint : ∀ n ω, Integrable fun u => margPost L p πH n u ω)
    (hd3 : AsymptoticStats.UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    (htail : AsymptoticStats.PostTail P fun n u ω => AsymptoticStats.margRatio L πH n u ω * p n u)
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : AsymptoticStats.BddP P fun n ω => ‖Z n ω‖) :
    AsymptoticStats.BvMTV P (margPost L p πH) Z Γ := by
  obtain ⟨⟨p₀, B, hPL, hpB⟩, -, -, hprob, hH⟩ := hpr
  have h := AsymptoticStats.bvm_tv_ratio (R := AsymptoticStats.margRatio L πH)
    (AsymptoticStats.margRatio_nonneg L πH) (fun n u => (hpB n u).1) (integrable_margRatio_mul hint)
    (AsymptoticStats.ratioApprox_margRatio hH hd3 hnuis) hPL htail hc hsymm hΓ hZ
  refine convP_of_eq_off h _ (tendsto_baseMass_nonpos hH hnuis) fun n ω hω => ?_
  simp only [mem_ofPred_eq, not_le] at hω
  simp only
  rw [margPost_eq_mul hω.ne', AsymptoticStats.densDist_const_mul_left _ _ hω]

/-- **Bernstein–von Mises (posterior mean) for the marginal posterior**, with first-moment tails. -/
theorem bvmMean_marg (hpr : BvMPrior U H₁ p πH) (hint : ∀ n ω, Integrable fun u => margPost L p πH n u ω)
    (hint1 : ∀ n ω, Integrable fun u => ‖u‖ * margPost L p πH n u ω)
    (hd3 : AsymptoticStats.UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    (htail : AsymptoticStats.PostTail P fun n u ω => AsymptoticStats.margRatio L πH n u ω * p n u)
    (htail1 : AsymptoticStats.PostTail P fun n u ω => ‖u‖ * (AsymptoticStats.margRatio L πH n u ω * p n u))
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : AsymptoticStats.BddP P fun n ω => ‖Z n ω‖) :
    AsymptoticStats.BvMMean P (margPost L p πH) Z Γ := by
  obtain ⟨⟨p₀, B, hPL, hpB⟩, -, -, hprob, hH⟩ := hpr
  have h := AsymptoticStats.bvm_mean_ratio (R := AsymptoticStats.margRatio L πH)
    (AsymptoticStats.margRatio_nonneg L πH) (fun n u => (hpB n u).1) (integrable_margRatio_mul hint)
    (integrable_norm_margRatio_mul hint1)
    (AsymptoticStats.ratioApprox_margRatio hH hd3 hnuis) hPL htail htail1 hc hsymm hΓ hZ
  intro i
  refine convP_of_eq_off (h i) _ (tendsto_baseMass_nonpos hH hnuis) fun n ω hω => ?_
  simp only [mem_ofPred_eq, not_le] at hω
  simp only
  rw [margPost_eq_mul hω.ne', AsymptoticStats.postMean_const_mul_left _ hω]

/-! ### Tails from (d2) and from the far region -/

omit [∀ n, MeasurableSpace (Ω n)] in
/-- On `{sup_{H₁}|Lₙ(0,·)| ≤ M}` and `{Lₙ(u,η) ≤ s ∀ η ∈ H₁}`: `margRatio(u) ≤ e^M e^s`. -/
lemma margRatio_le [IsProbabilityMeasure πH] (hH : πH H₁ᶜ = 0) {n : ℕ} {ω : Ω n} {M s : ℝ}
    (hM : ∀ η ∈ H₁, |L n 0 η ω| ≤ M) {u : Fin q → ℝ} (hs : ∀ η ∈ H₁, L n u η ω ≤ s) :
    AsymptoticStats.margRatio L πH n u ω ≤ Real.exp M * Real.exp s := by
  have hb := baseMass_bounds hH hM
  have hpos : 0 < baseMass L πH n ω := lt_of_lt_of_le (Real.exp_pos _) hb.1
  have hup : ∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH ≤ ENNReal.ofReal (Real.exp s) := by
    have := AsymptoticStats.lintegral_exp_le_of_le (f := fun η => L n u η ω) (g := fun _ => 0) (a := s) hH
      (fun η hη => by have := hs η hη; linarith)
    simpa using this
  have h1 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup)
    ENNReal.ofReal_ne_top).2 hup
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
  change (∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH).toReal / baseMass L πH n ω ≤ _
  rw [div_le_iff₀ hpos]
  have h2 : 1 ≤ Real.exp M * baseMass L πH n ω := by
    have := mul_le_mul_of_nonneg_left hb.1 (Real.exp_pos M).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  nlinarith [Real.exp_pos s, Real.exp_pos M]

/-- `-c'‖u‖² ≤ -(c'/(q+1)) uᵀu`. -/
lemma neg_mul_sq_norm_le (c' : ℝ) (hc' : 0 < c') (u : Fin q → ℝ) :
    -c' * ‖u‖ ^ 2 ≤ -(c' / (q + 1)) * (u ⬝ᵥ u) := by
  have h := AsymptoticStats.dotProduct_self_le_card_mul_sq_norm u
  have h0 := GaussianLean.dotProduct_self_nonneg' u
  have hq : (0 : ℝ) < q + 1 := by positivity
  have : c' / (q + 1) * (u ⬝ᵥ u) ≤ c' * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    nlinarith [sq_nonneg ‖u‖, Nat.cast_nonneg (α := ℝ) q]
  linarith

/-- **Quadratic tail bound from (d2)**: if `Lₙ(u,η) ≤ -c'‖u‖²` for `u ∈ Sₙ`, `‖u‖ ≥ T₀`, `η ∈ H₁` with probability
`≥ 1 - ε` (every `ε`), `sup_{H₁}|Lₙ(0,·)| = O_P(1)` and `0 ≤ pₙ ≤ B` vanishes off `Uₙ ⊆` (resp. on) the region where
(d2) holds, then the ratio-form posterior satisfies `QuadTailBound` on `Sₙ`. -/
theorem quadTailBound_margRatio [IsProbabilityMeasure πH] (hH : πH H₁ᶜ = 0) {S : ℕ → Set (Fin q → ℝ)} {B : ℝ}
    (hpB : ∀ n u, 0 ≤ p n u ∧ p n u ≤ B) (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ S n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε) :
    AsymptoticStats.QuadTailBound P (fun n u ω => AsymptoticStats.margRatio L πH n u ω * p n u) S := by
  intro ε hε
  obtain ⟨c', hc', hd2'⟩ := hd2
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨T₀, hT₀⟩ := hd2' _ hε2
  obtain ⟨M, hM⟩ := hnuis _ hε2
  refine ⟨c' / (q + 1), M + Real.log (|B| + 1), T₀, by positivity, ?_⟩
  filter_upwards [hT₀, hM] with n h1 h2
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq
    (ENNReal.add_halves ε)))
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨hall, hL0⟩ := hcon
  apply hω
  intro u hu hTu
  have hR := margRatio_le hH hL0 (hall u hu hTu)
  have hR0 := AsymptoticStats.margRatio_nonneg L πH n u ω
  have hBp : p n u ≤ |B| + 1 := (hpB n u).2.trans ((le_abs_self B).trans (by linarith))
  rw [Real.exp_add, Real.exp_log (by positivity)]
  have hq := Real.exp_le_exp.2 (neg_mul_sq_norm_le c' hc' u)
  calc AsymptoticStats.margRatio L πH n u ω * p n u
      ≤ Real.exp M * Real.exp (-c' * ‖u‖ ^ 2) * (|B| + 1) :=
        mul_le_mul hR hBp (hpB n u).1 (by positivity)
    _ ≤ Real.exp M * Real.exp (-(c' / (q + 1)) * (u ⬝ᵥ u)) * (|B| + 1) := by gcongr
    _ = Real.exp M * (|B| + 1) * Real.exp (-(c' / (q + 1)) * (u ⬝ᵥ u)) := by ring

/-- **Tails for (f)**: (d2) on `Uₙ` (where the prior lives) gives negligible tails of the ratio-form posterior and of
its first moment. -/
theorem postTail_margRatio_of_d2 (hpr : BvMPrior U H₁ p πH)
    (hint : ∀ n ω, Integrable fun u => margPost L p πH n u ω)
    (hint1 : ∀ n ω, Integrable fun u => ‖u‖ * margPost L p πH n u ω)
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε) :
    AsymptoticStats.PostTail P (fun n u ω => AsymptoticStats.margRatio L πH n u ω * p n u) ∧
      AsymptoticStats.PostTail P (fun n u ω => ‖u‖ * (AsymptoticStats.margRatio L πH n u ω * p n u)) := by
  obtain ⟨⟨p₀, B, hPL, hpB⟩, hsupp, -, hprob, hH⟩ := hpr
  -- (d2) on `U` gives (d2) on `univ` for the ratio-form density, which vanishes off `U`
  have hq : AsymptoticStats.QuadTailBound P (fun n u ω => AsymptoticStats.margRatio L πH n u ω * p n u)
      (fun _ => univ) := by
    intro ε hε
    obtain ⟨a, b, T₀, ha, hev⟩ := quadTailBound_margRatio hH hpB hd2 hnuis ε hε
    refine ⟨a, b, T₀, ha, ?_⟩
    filter_upwards [hev] with n hn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq, mem_univ, true_implies] at hω ⊢
    intro hall
    apply hω
    intro u hTu
    by_cases hu : u ∈ U n
    · exact hall u hu hTu
    · rw [hsupp n u hu, mul_zero]; positivity
  have h1 := AsymptoticStats.postTail_of_quadBound (fun _ => MeasurableSet.univ) (integrable_margRatio_mul hint) hq
  have h2 := AsymptoticStats.postTail_of_quadBound (fun _ => MeasurableSet.univ)
    (integrable_norm_margRatio_mul hint1) hq.norm_mul
  simp only [Set.indicator_univ] at h1 h2
  exact ⟨h1, h2⟩

/-- **Tails for the far-region statement of (f)**: (d2) on the measurable near regions `Uₙ^near`, the far-region
hypothesis `Pₙ(∃ u ∈ Uₙ \ Uₙ^near, ∃ η ∈ H₁, Lₙ(u,η) ≥ -tₙ) → 0`, `vol(Uₙ) ≤ C e^{-log det Δₙ}` (measurable `Uₙ`,
`Uₙ = Δ⁻¹(Θ - ϑ₀)` with `Θ` bounded) and `tₙ + log det Δₙ → ∞` give negligible tails. -/
theorem postTail_margRatio_of_far (hpr : BvMPrior U H₁ p πH)
    (hint : ∀ n ω, Integrable fun u => margPost L p πH n u ω) {Unear : ℕ → Set (Fin q → ℝ)}
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ Unear n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    {t logdet : ℕ → ℝ}
    (hfar : Tendsto (fun n => P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ L n u η ω}) atTop (𝓝 0))
    (ht : Tendsto (fun n => t n + logdet n) atTop atTop)
    (hvol : ∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) :
    AsymptoticStats.PostTail P (fun n u ω => AsymptoticStats.margRatio L πH n u ω * p n u) := by
  obtain ⟨⟨p₀, B, hPL, hpB⟩, hsupp, hpint, hprob, hH⟩ := hpr
  set w := fun n u ω => AsymptoticStats.margRatio L πH n u ω * p n u
  have hw0 : ∀ n u ω, 0 ≤ w n u ω := fun n u ω =>
    mul_nonneg (AsymptoticStats.margRatio_nonneg L πH n u ω) (hpB n u).1
  have hwi : ∀ n ω, Integrable fun u => w n u ω := integrable_margRatio_mul hint
  -- near region
  have hnear := AsymptoticStats.postTail_of_quadBound hUnm hwi (quadTailBound_margRatio hH hpB hd2 hnuis)
  -- far region
  have hY := bddP_inv_baseMass hH hnuis (P := P)
  obtain ⟨C, hC⟩ := hvol
  have hV0 : ∀ n, 0 ≤ ∫ u in (Unear n)ᶜ, p n u := fun n =>
    setIntegral_nonneg (hUnm n).compl fun u _ => (hpB n u).1
  have hVle : ∀ᶠ n in atTop, ∫ u in (Unear n)ᶜ, p n u ≤ |B| * |C| * Real.exp (-logdet n) := by
    filter_upwards [hC] with n hn
    have hfin : volume (U n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
    have hind : Integrable ((U n).indicator fun _ => |B|) :=
      (integrable_indicator_iff (hUm n)).2 (integrableOn_const hfin)
    calc ∫ u in (Unear n)ᶜ, p n u ≤ ∫ u, p n u :=
          setIntegral_le_integral (hpint n) (Eventually.of_forall fun u => (hpB n u).1)
      _ ≤ ∫ u, (U n).indicator (fun _ => |B|) u := by
          refine integral_mono (hpint n) hind fun u => ?_
          by_cases hu : u ∈ U n
          · rw [Set.indicator_of_mem hu]; exact (hpB n u).2.trans (le_abs_self B)
          · rw [Set.indicator_of_notMem hu, hsupp n u hu]
      _ = (volume (U n)).toReal * |B| := by
          rw [integral_indicator_const _ (hUm n), smul_eq_mul, Measure.real]
      _ ≤ (|C| * Real.exp (-logdet n)) * |B| := by
          refine mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity)
            (hn.trans (ENNReal.ofReal_le_ofReal ?_))) (abs_nonneg B)
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ = |B| * |C| * Real.exp (-logdet n) := by ring
  have hrate := AsymptoticStats.tendsto_exp_neg_mul_of_le hV0 hVle ht
  have hfarmass := AsymptoticStats.farMass_tendsto (F := fun n => (Unear n)ᶜ) (w := w) (p := p) (t := t)
    (Y := fun n ω => (baseMass L πH n ω)⁻¹) (fun n => (hUnm n).compl) (fun n ω => (hwi n ω).integrableOn)
    (fun n => (hpint n).integrableOn) hY hrate (by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
      obtain ⟨M, hM⟩ := hnuis _ hε2
      filter_upwards [hM, ENNReal.tendsto_nhds_zero.1 hfar _ hε2] with n h1 h2
      refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
        ((add_le_add h1 h2).trans_eq (ENNReal.add_halves ε)))
      simp only [mem_union, mem_ofPred_eq] at hω ⊢
      by_contra hcon
      push Not at hcon
      obtain ⟨hL0, hfarω⟩ := hcon
      apply hω
      intro u hu
      have hb := baseMass_bounds hH hL0
      have hpos : 0 < baseMass L πH n ω := lt_of_lt_of_le (Real.exp_pos _) hb.1
      by_cases hU : u ∈ U n
      · have hs : ∀ η ∈ H₁, L n u η ω ≤ -t n := fun η hη => (hfarω u ⟨hU, hu⟩ η hη).le
        have hup : ∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH ≤ ENNReal.ofReal (Real.exp (-t n)) := by
          have := AsymptoticStats.lintegral_exp_le_of_le (f := fun η => L n u η ω) (g := fun _ => 0)
            (a := -t n) hH (fun η hη => by have := hs η hη; linarith)
          simpa using this
        have h1 := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup)
          ENNReal.ofReal_ne_top).2 hup
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
        change (∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH).toReal / baseMass L πH n ω * p n u ≤
          Real.exp (-t n) * p n u * (baseMass L πH n ω)⁻¹
        rw [div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (inv_pos.2 hpos).le) (hpB n u).1
        linarith
      · show w n u ω ≤ _
        simp only [w, hsupp n u hU, mul_zero, zero_mul, le_refl])
  exact AsymptoticStats.postTail_of_near_far hUnm hw0 hwi hnear hfarmass

/-! ### The generic forms of (f) -/

/-- **(f), generic form**: (d3) uniformly in `η ∈ H₁`, `sup_{H₁}|Lₙ(0,·)| = O_P(1)`, (d2) on `Uₙ`, eigenvalue bounds,
symmetry and `Zₙ = O_P(1)` give `BvMLik` (total variation and posterior mean, every admissible prior). -/
theorem bvmLik_of_parts
    (hd3 : AsymptoticStats.UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : AsymptoticStats.BddP P fun n ω => ‖Z n ω‖) :
    BvMLik P L Z Γ U H₁ := by
  intro p πH hpr hint hint1
  have := hpr.2.2.2.1
  obtain ⟨ht, ht1⟩ := postTail_margRatio_of_d2 hpr hint hint1 hd2 hnuis
  exact ⟨bvmTV_marg hpr hint hd3 hnuis ht hc hsymm hΓ hZ,
    bvmMean_marg hpr hint hint1 hd3 hnuis ht ht1 hc hsymm hΓ hZ⟩

/-- **(f), far-region statement, generic form**: the hypotheses only on the near region (`(d2)` on `Uₙ^near`), the
far-region bound `Pₙ(sup_{(Uₙ \ Uₙ^near) × H₁} Lₙ ≥ -tₙ) → 0` with `tₙ + log det Δₙ → ∞`, and
`vol(Uₙ) ≤ C e^{-log det Δₙ}`, give `BvMLikTV` on `Uₙ`. -/
theorem bvmLikTV_far_of_parts {Unear : ℕ → Set (Fin q → ℝ)}
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hd3 : AsymptoticStats.UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ Unear n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    {t logdet : ℕ → ℝ}
    (hfar : Tendsto (fun n => P n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ L n u η ω}) atTop (𝓝 0))
    (ht : Tendsto (fun n => t n + logdet n) atTop atTop)
    (hvol : ∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n)))
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : AsymptoticStats.BddP P fun n ω => ‖Z n ω‖) :
    BvMLikTV P L Z Γ U H₁ := by
  intro p πH hpr hint
  have := hpr.2.2.2.1
  exact bvmTV_marg hpr hint hd3 hnuis
    (postTail_margRatio_of_far hpr hint hUm hUnm hd2 hnuis hfar ht hvol) hc hsymm hΓ hZ

end Generic

/-! ### Skeleton form: named residual hypotheses and the concrete fields `f`, `f_far` -/

section Skeleton

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [NormedAddCommGroup N]
  [NormedSpace ℝ N] [MeasurableSpace N] {d : ℕ}

/-- **Named hypothesis (d3)** (`thm:lk-main`(d3), restricted to `H₁`; paper-side analysis, Step 3 of the proof of (d)):
under `AllHyp`, the uniform expansion on compacts uniformly in the nuisance,
`sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ - ½uᵀΓₙu)| = o_P(1)` under `P₀` (`Zₙ, Γₙ` at `η₀`). Exactly the
hypothesis `hd3` of `likThm_d1_field_of_gaussian`; it can be supplied in "uniform LAN on cubes" form (mixed partials
in `u` of the remainder with a jointly measurable envelope uniform in `η ∈ H₁`) through
`AsymptoticStats.unifQuadApproxOn_of_cube_envelope`. -/
def LkD3 (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    AsymptoticStats.UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
      (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) H₁

/-- **Named hypothesis (d2)** (`thm:lk-main`(d2), tails; paper-side analysis): under `AllHyp` on `Uₙ`, there is
`c' > 0` such that for every `ε > 0` there is `T` with `P₀(Lₙ(u,η) ≤ -c'‖u‖²` for all `u ∈ Uₙ` with `‖u‖ ≥ T` and
all `η ∈ H) ≥ 1 - ε` for large `n`. -/
def LkD2 (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      Pb E E.η₀ n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H, E.L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε

/-- **Named hypothesis: the nuisance part of (d3)**: under `AllHyp`, `sup_{η∈H}|Lₙ(0,η)| = O_P(1)` under `P₀`. -/
def LkNuisBdd (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ η ∈ H, M < |E.L n 0 η ω|} ≤ ε

variable {E : Exper Ω q N} {R : Rep q N d}

omit [MeasurableSpace N] in
/-- (d2) on `H` restricts to `H₁ ⊆ H`. -/
lemma lkD2_restrict {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R U 𝒰 H H₁)
    (hd2 : LkD2 E R) : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      Pb E E.η₀ n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, E.L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
  obtain ⟨c', hc', h⟩ := hd2 U 𝒰 H H₁ hAll
  have hsub : H₁ ⊆ H := hAll.1.2.2.2.2.2.2.2.2.1
  refine ⟨c', hc', fun ε hε => ?_⟩
  obtain ⟨T₀, hT₀⟩ := h ε hε
  refine ⟨T₀, hT₀.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  simp only [mem_ofPred_eq] at hω ⊢
  exact fun hall => hω fun u hu hT η hη => hall u hu hT η (hsub hη)

omit [MeasurableSpace N] in
/-- The nuisance bound on `H` restricts to `H₁ ⊆ H`. -/
lemma lkNuisBdd_restrict {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R U 𝒰 H H₁)
    (hn : LkNuisBdd E R) : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop,
      Pb E E.η₀ n {ω | ∃ η ∈ H₁, M < |E.L n 0 η ω|} ≤ ε := by
  have hsub : H₁ ⊆ H := hAll.1.2.2.2.2.2.2.2.2.1
  intro ε hε
  obtain ⟨M, hM⟩ := hn U 𝒰 H H₁ hAll ε hε
  refine ⟨M, hM.mono fun n h => le_trans (measure_mono fun ω hω => ?_) h⟩
  simp only [mem_ofPred_eq] at hω ⊢
  obtain ⟨η, hη, h'⟩ := hω
  exact ⟨η, hsub hη, h'⟩

/-- **Concrete field `f`** (`thm:lk-main`(f), full likelihood): under all the hypotheses on `Uₙ`, the named
residual hypotheses (d3) (`LkD3`, `LkNuisBdd`) and (d2) (`LkD2`), symmetry of `Γₙ(η₀)` and `Zₙ = O_P(1)`:
`BvMAt E U H₁`. -/
theorem bvmAt_of_lk {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R U 𝒰 H H₁)
    (hd3 : LkD3 E R) (hd2 : LkD2 E R) (hnuis : LkNuisBdd E R) (hsymm : ∀ᶠ n in atTop, (E.Γ n E.η₀).IsSymm)
    (hZ : AsymptoticStats.BddP (Pb E E.η₀) fun n ω => ‖E.Z n E.η₀ ω‖) : BvMAt E U H₁ := by
  obtain ⟨c, C, hc, hev⟩ := hAll.2.2.2.2.1.1
  exact bvmLik_of_parts (hd3 U 𝒰 H H₁ hAll) (lkD2_restrict hAll hd2) (lkNuisBdd_restrict hAll hnuis) hc hsymm
    hev hZ

/-- **Concrete field `f_far`** (`thm:lk-main`(f), last statement): all the hypotheses on the near region `Uₙ^near`,
the far-region bound with `tₙ + log det Δₙ → ∞`, measurability of `Uₙ`, `Uₙ^near` and `vol(Uₙ) ≤ C/det Δₙ`, the named
residual hypotheses on the near region, symmetry of `Γₙ(η₀)` and `Zₙ = O_P(1)`: `BvMAtTV E U H₁`. -/
theorem bvmAtTV_of_lk_far {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} {t logdet : ℕ → ℝ}
    (hAll : AllHyp E R Unear 𝒰 H H₁)
    (hfar : Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ E.L n u η ω}) atTop (𝓝 0))
    (ht : Tendsto (fun n => t n + logdet n) atTop atTop)
    (hUm : ∀ n, MeasurableSet (U n)) (hUnm : ∀ n, MeasurableSet (Unear n))
    (hvol : ∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n)))
    (hd3 : LkD3 E R) (hd2 : LkD2 E R) (hnuis : LkNuisBdd E R) (hsymm : ∀ᶠ n in atTop, (E.Γ n E.η₀).IsSymm)
    (hZ : AsymptoticStats.BddP (Pb E E.η₀) fun n ω => ‖E.Z n E.η₀ ω‖) : BvMAtTV E U H₁ := by
  obtain ⟨c, C, hc, hev⟩ := hAll.2.2.2.2.1.1
  exact bvmLikTV_far_of_parts hUm hUnm (hd3 Unear 𝒰 H H₁ hAll) (lkD2_restrict hAll hd2)
    (lkNuisBdd_restrict hAll hnuis) hfar ht hvol hc hsymm hev hZ

end Skeleton



end MLEJets.Bridge
