import MLEJets.Skeleton.Tools
import AsymptoticStats.BvM

/-!
# Skeleton: the likelihood theorem `thm:lk-main` as a named hypothesis, with concrete Bernstein–von Mises

Split from `MLEJets.Skeleton.Tools` (so that only the modules using `LikThm` import `AsymptoticStats.BvM`).

* **Bernstein–von Mises** (`thm:lk-main`(f)) is concrete: `BvMAt E U H₁` / `BvMAtTV E U H₁` (the marginal posterior
  `margPost` of the local parameter, for every admissible prior `BvMPrior`, is `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` up to `o_P(1)` in total
  variation, `AsymptoticStats.BvMTV`, with posterior mean `Γₙ⁻¹Zₙ + o_P(1)`, `AsymptoticStats.BvMMean`); the nuisance
  prior needs a measurable structure on `N` (`[MeasurableSpace N]` on `LikThm`).
* `LikThm`: the named hypothesis `thm:lk-main` (a)–(d), (f); fields `f : AllHyp → BvMAt`, `f_far : … → BvMAtTV`
  (they replace the former opaque `Opq.bvm`).
* `LikThmMeanBvM`: (f) for the restricted likelihood (`b = true` of the former `Opq.bvm`), `BvMLik` of the REML
  log-likelihood `MeanExt.LA` under each `Pξ`, centred at the score of the noise `MeanExt.noise`.
* `cor_lk_near` (`cor:lk-near`, from (d1)).

Nothing here uses `sorry` or `axiom`.
-/

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set Matrix

set_option linter.unusedSectionVars false

/-! ## Concrete Bernstein–von Mises conclusions (`thm:lk-main`(f)) -/

section BvMConcrete

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [MeasurableSpace N]

/-- The unnormalized **marginal posterior density** of the local parameter:
`pₙ(u) ∫ e^{Lₙ(u,η,ω)} π_H(dη)` (lower integral, real part). -/
noncomputable def margPost (L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (p : ℕ → (Fin q → ℝ) → ℝ) (πH : Measure N) :
    ∀ n, (Fin q → ℝ) → Ω n → ℝ :=
  fun n u ω => p n u * (∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH).toReal

/-- **Admissible priors** of `thm:lk-main`(f), in local coordinates: `pₙ → p₀ > 0` uniformly on balls, `0 ≤ pₙ ≤ B`,
`pₙ = 0` off `Uₙ`, `pₙ` integrable; `π_H` a probability measure with `π_H(H₁ᶜ) = 0`. -/
def BvMPrior (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) (p : ℕ → (Fin q → ℝ) → ℝ) (πH : Measure N) : Prop :=
  (∃ p₀ B : ℝ, AsymptoticStats.PriorLocal p p₀ ∧ ∀ n u, 0 ≤ p n u ∧ p n u ≤ B) ∧
    (∀ n u, u ∉ U n → p n u = 0) ∧ (∀ n, Integrable (p n)) ∧ IsProbabilityMeasure πH ∧ πH H₁ᶜ = 0

/-- **Bernstein–von Mises, total variation**, for the log-likelihood `L` with every admissible prior and a proper
posterior. -/
def BvMLikTV (P : ∀ n, Measure (Ω n)) (L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (Z : ∀ n, Ω n → (Fin q → ℝ))
    (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) : Prop :=
  ∀ (p : ℕ → (Fin q → ℝ) → ℝ) (πH : Measure N), BvMPrior U H₁ p πH →
    (∀ n ω, Integrable fun u => margPost L p πH n u ω) → AsymptoticStats.BvMTV P (margPost L p πH) Z Γ

/-- **Bernstein–von Mises** (total variation and posterior mean) for the log-likelihood `L`, every admissible prior
and a proper posterior with a first moment. -/
def BvMLik (P : ∀ n, Measure (Ω n)) (L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (Z : ∀ n, Ω n → (Fin q → ℝ))
    (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) : Prop :=
  ∀ (p : ℕ → (Fin q → ℝ) → ℝ) (πH : Measure N), BvMPrior U H₁ p πH →
    (∀ n ω, Integrable fun u => margPost L p πH n u ω) →
    (∀ n ω, Integrable fun u => ‖u‖ * margPost L p πH n u ω) →
    AsymptoticStats.BvMTV P (margPost L p πH) Z Γ ∧ AsymptoticStats.BvMMean P (margPost L p πH) Z Γ

end BvMConcrete

section Framework

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Concrete Bernstein–von Mises** for the experiment (full likelihood, `b = false` of the former opaque
`Opq.bvm`): `BvMLik` under `P₀ = P_{ϑ₀,η₀}` with `Zₙ(η₀)`, `Γₙ(η₀)`. -/
def BvMAt [MeasurableSpace N] (E : Exper Ω q N) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) : Prop :=
  BvMLik (Pb E E.η₀) E.L (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) U H₁

/-- The total-variation half of `BvMAt` (the conclusion of `LikThm.f_far`). -/
def BvMAtTV [MeasurableSpace N] (E : Exper Ω q N) (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) : Prop :=
  BvMLikTV (Pb E E.η₀) E.L (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) U H₁

/-- **Named hypothesis `thm:lk-main` (a)–(d), (f)** (Likelihood theorem). Each field is one part, as an implication from
the hypotheses of `sec:lk-hyp` on the stated sets. Assumed: its proof needs the CLT for Gaussian quadratic forms
(Lindeberg), hypercontractivity of the second Wiener chaos (Janson, Thm 5.10), the Morrey/Sobolev supremum bound
`lem:lk-sup`, Le Cam's lemmas and the Hájek–Le Cam theory, none of which is in Mathlib. (For Gaussian experiments
`a_lam` and the attainment half of `c5` are proved in `MLEJets.GaussianEfficiency` from `AsymptoticStats.Efficiency`.) -/
structure LikThm [MeasurableSpace N] (E : Exper Ω q N) (R : Rep q N d) (O : Opq Ω q N) : Prop where
  /-- (a) local asymptotic normality, score moments and CLT. -/
  a : Local E R → LANAt E E.η₀ ∧ ScoreMoments E ∧ ScoreCLT E
  /-- (a) minimax and convolution bounds along converging subsequences (concrete: `LamAt`). -/
  a_lam : Local E R → LamAt E E.η₀
  /-- (b) one-step estimator `oneStepEst E.sc Î T̃ η*`: hypotheses of (c) at `η*` and at `η`, pilot `T̃ = O_P(1)` under
  `P₀`, `Î` admissible (`Î - Iₙ(T̃,η*) = o_P(1)` under `P₀`, entrywise, normalized). -/
  b : ∀ ηs η : N, HypC E R ηs → HypC E R η → ∀ T : ∀ n, Ω n → Fin q → ℝ,
    BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) → ∀ Ihat : ∀ n, Ω n → Matrix (Fin q) (Fin q) ℝ,
    (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) ηs i j)) →
    ExpandsUnder E (oneStepEst E.sc Ihat T ηs) η η
  /-- (c1) `Γₙ(η) - Γₙ → 0`. -/
  c1 : ∀ η, HypC E R η → ∀ i j, Tendsto (fun n => E.Γ n η i j - E.Γ n E.η₀ i j) atTop (𝓝 0)
  /-- (c2) `Zₙ(η) - Zₙ → 0` in `P₀`-probability. -/
  c2 : ∀ η, HypC E R η → ConvP (Pb E E.η₀) (fun n ω => ‖E.Z n η ω - E.Z n E.η₀ ω‖)
  /-- (c3) mutual contiguity of `P_{ϑ₀,η}` and `P₀`. -/
  c3 : ∀ η, HypC E R η → MutContig (Pb E E.η₀) (Pb E η)
  /-- (c4) (a) at the base point `(ϑ₀,η)` and `Zₙ(η) - Zₙ → 0` in `P_{ϑ₀,η}`-probability. -/
  c4 : ∀ η, HypC E R η → LANAt E η ∧ ConvP (Pb E η) (fun n ω => ‖E.Z n η ω - E.Z n E.η₀ ω‖)
  /-- (c5) transfer of efficient expansions between base points; such `T` is regular and attains the bound at `(ϑ₀,η)`
  (concrete: `AttainsAt`). -/
  c5 : ∀ ηs η : N, HypC E R ηs → HypC E R η → ∀ T : ∀ n, Ω n → Fin q → ℝ,
    ExpandsUnder E T ηs ηs → ExpandsUnder E T η η ∧ AttainsAt E T η
  /-- (d1) every maximizer of `Lₙ + Dₙ` over `Uₙ × H₁` satisfies `û = Γₙ⁻¹Zₙ + o_P(1)` under `P₀`. `H₁ ⊆ H` need not
  contain `η₀`. -/
  d1 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ →
    ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => E.L n u η ω + D n u η) (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)
  /-- (f) Bernstein–von Mises (full likelihood; concrete: `BvMAt`) under all the hypotheses, `Uₙ = Δ⁻¹(Θ - ϑ₀)`.
  (The restricted likelihood is `LikThmMeanBvM`.) -/
  f : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → BvMAt E U H₁
  /-- (f), last statement: hypotheses only on the near region `Uₙ^near ⊆ U_n`, and
  `P₀(sup_{far × H₁} Lₙ ≥ -tₙ) → 0` with `tₙ + log det Δ → ∞` (`logdet n = log det Δₙ`); conclusion the
  total-variation statement `BvMAtTV`. The last three premises are implicit in the paper: `Uₙ`, `Uₙ^near` are
  measurable and `vol(Uₙ) ≤ C e^{-log det Δₙ}` (`Uₙ = Δ⁻¹(Θ - ϑ₀)` with `Θ` bounded has volume `|Θ|/det Δ`; this is
  what ties `logdet` to `Uₙ`). -/
  f_far : ∀ (U Unear 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N) (t logdet : ℕ → ℝ),
    AllHyp E R Unear 𝒰 H H₁ → (∀ n, Unear n ⊆ U n) →
    Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -t n ≤ E.L n u η ω}) atTop (𝓝 0) →
    Tendsto (fun n => t n + logdet n) atTop atTop →
    (∀ n, MeasurableSet (U n)) → (∀ n, MeasurableSet (Unear n)) →
    (∃ C : ℝ, ∀ᶠ n in atTop, volume (U n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) → BvMAtTV E U H₁

/-- **Named hypothesis `thm:lk-main`(f) for the restricted likelihood** (`b = true` of the former opaque `Opq.bvm`):
under all the hypotheses, for every value `ξ` of the mean coefficients, Bernstein–von Mises holds for the REML
log-likelihood `X.LA` under `Pξ`, centred at `Γₙ⁻¹Zₙ` (`BvMLik`), with `Zₙ = E.Z n E.η₀ (X.noise n ξ y)` the
known-mean score of the noise `y - Mξ` (as in `LikThmMeanCentred`; the REML posterior does not depend on `ξ`, so a
centring at the score of the data `y` would be false for `ξ ≠ 0`). Assumed, separately from `LikThmMeanCentred` (its
proof is (f) for the contrast experiment and `lem:remlfin`). -/
structure LikThmMeanBvM [MeasurableSpace N] (E : Exper Ω q N) (R : Rep q N d) {r₀ : ℕ} (X : MeanExt Ω q N r₀) :
    Prop where
  f : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ ξ : Fin r₀ → ℝ,
    BvMLik (fun n => X.Pξ n ξ) X.LA (fun n ω => E.Z n E.η₀ (X.noise n ξ ω)) (fun n => E.Γ n E.η₀) U H₁

/-- **`cor:lk-near`**, second statement (class 2, from `thm:lk-main`(d1)): if all the hypotheses hold with the near
region `Uₙ^near` in place of `Uₙ`, and every maximizer over `Uₙ × H₁` lies in `Uₙ^near` with probability tending to one,
then every maximizer over `Uₙ × H₁` satisfies `û = Γₙ⁻¹Zₙ + o_P(1)`. (The first statement — (d1)–(f) on the near
region — is `LikThm` applied with `Uₙ^near`.) -/
theorem cor_lk_near [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N} (hLK : LikThm E R O)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R Unear 𝒰 H H₁)
    (hsub : ∀ n, Unear n ⊆ U n) {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel E.L (Pb E E.η₀) U H₁ S)
    (hin : Tendsto (fun n => Pb E E.η₀ n {ω | (S n ω).1 ∉ Unear n}) atTop (𝓝 0)) :
    ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖) := by
  have hD : DAdm (fun _ _ _ => (0 : ℝ)) Unear H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  refine hLK.d1 Unear 𝒰 H H₁ hAll (fun _ _ _ => 0) hD S ?_
  simpa using hS.restrict hsub hin

end Framework

end GaussianLean.Skeleton.LK
