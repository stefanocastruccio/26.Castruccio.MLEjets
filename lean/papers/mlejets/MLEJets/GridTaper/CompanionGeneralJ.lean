import MLEJets.GridTaper.CompanionLoc
import Microergodic.GIRates

/-!
# Companion Theorem 5(a) for any number of basis functions: what remains after the model

For `J ≥ 1` the companion's `GridAnalyticInputsF` has seven fields. Three are derived from the paper's model
(`GridModelPaper`) for every `J`:
* `loc_rowSum`, `loc_eps_decay` (uniform Lemma `lem:loc`, `CompanionLoc`);
* the `j = 0` case of `diag_rate` (`diag_rate_zero`).

`GridRestJ` collects what is left: `diag_rate` for `j ≥ 1`, `normGram_tendsto` (Riemann sums, `H̃_N → G_c`) and the
three Step-2 limits. `GridModelPaper.toAnalyticF_J` assembles `GridAnalyticInputsF`. **`thm_grid_a_J_model`**,
**`grid_rates_J_model`**: Theorem 5(a) and the coordinate rates from the model and `GridRestJ`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean AsymptoticStats
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **The inputs of Theorem 5(a) not derived from the model for `J ≥ 1`.** -/
structure GridRestJ (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) : Prop where
  /-- `D_{N,jj} ≥ c h^{2γ_j-d}` (`γ_j < d/2`) or `≥ c log(1/h)` (`γ_j = d/2`), for `j ≥ 1` -/
  diag_rate_pos : ∀ j, j ≠ 0 → ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- The model and `GridRestJ` give `GridAnalyticInputsF` (any `J`). -/
theorem GridModelPaper.toAnalyticF_J {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
    (A : GridRestJ D f μ e β γ) : GridAnalyticInputsF D f μ e β γ where
  diag_rate j := by
    by_cases hj : j = 0
    · subst hj; exact M.diag_rate_zero
    · exact A.diag_rate_pos j hj
  normGram_tendsto := A.normGram_tendsto
  loc_rowSum := M.loc_rowSum
  loc_eps_decay := M.loc_eps_decay
  step2_symm := A.step2_symm
  step2_complete := A.step2_complete
  step2_conj := A.step2_conj

section

variable (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]

/-- **Theorem 5(a) (`thm:grid`(a)) for any `J`** from the model and `GridRestJ`:
`D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀²κ_χ G_c⁻¹)`. -/
theorem thm_grid_a_J_model (M : GridModelPaper D f μ e β γ γR) (A : GridRestJ D f μ e β γ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_F D f μ e β γ γR M (M.toAnalyticF_J A) ξ hξ hY

/-- **The coordinate rates for any `J`** from the model and `GridRestJ`: `μ̂_j - μ_j = O_P(h^{d/2-γ_j})` for
`γ_j < d/2`, `O_P(log(1/h)^{-1/2})` for `γ_j = d/2`, and the pilot `h^{-d/2}(log μ̂_0 - log μ_0) = O_P(1)`. -/
theorem grid_rates_J_model (M : GridModelPaper D f μ e β γ γR) (A : GridRestJ D f μ e β γ)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    (∀ j, γ j < d / 2 → IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => D.h N ^ ((d : ℝ) / 2 - γ j))) ∧
    (∀ j, ¬ γ j < d / 2 → IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => (Real.sqrt (Real.log (1 / D.h N)))⁻¹)) ∧
    IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 :=
  ⟨grid_rate_interior D f μ e β γ γR M (M.toAnalyticF_J A) ξ hξ,
    grid_rate_boundary D f μ e β γ γR M (M.toAnalyticF_J A) ξ hξ,
    (grid_pilot_local D f μ e β γ γR M (M.toAnalyticF_J A) ξ hξ).1⟩

end

end Microergodic
