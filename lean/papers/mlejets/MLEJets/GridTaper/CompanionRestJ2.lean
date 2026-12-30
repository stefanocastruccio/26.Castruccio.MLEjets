import MLEJets.GridTaper.CompanionStep2J
import MLEJets.GridTaper.CompanionMaternJ1Pilot

/-!
# Companion Theorem 5(a) for any `J`: three inputs remain

`step2_complete` and `step2_conj` are now proved from the model, the lower rates and the Riemann-sum limit
(`CompanionStep2J`). `GridRestJ2` keeps what is left: `diag_rate` for `j ≥ 1`, `normGram_tendsto` and `step2_symm`.

* `GridRestJ2.toRestJ`: the model and `GridRestJ2` give `GridRestJ`;
* **`thm_grid_a_J_model2`**, **`grid_rates_J_model2`**: Theorem 5(a) and the coordinate rates;
* the two-dimensional Matérn pilots from `GridRestJ2`: **`matern_logC_pilot_J1'`**, **`matern_range_pilot_d4'`**,
  **`matern_range_pilot_d5'`**.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean AsymptoticStats
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **The inputs of Theorem 5(a) still assumed for `J ≥ 1`**: the lower rates `D_{N,jj}` for `j ≥ 1`, the
Riemann-sum limit `H̃_N → G_c` and the symmetric Step-2 term. -/
structure GridRestJ2 (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) : Prop where
  diag_rate_pos : ∀ j, j ≠ 0 → ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)

/-- The model and `GridRestJ2` give `GridRestJ` (`step2_complete`, `step2_conj` proved). -/
theorem GridRestJ2.toRestJ {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
    (A : GridRestJ2 D f μ e β γ) : GridRestJ D f μ e β γ where
  diag_rate_pos := A.diag_rate_pos
  normGram_tendsto := A.normGram_tendsto
  step2_symm := A.step2_symm
  step2_complete := M.step2_complete_J (M.diagRate_of_pos A.diag_rate_pos) A.normGram_tendsto
  step2_conj := M.step2_conj_J (M.diagRate_of_pos A.diag_rate_pos) A.normGram_tendsto

section

variable (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]

/-- **Theorem 5(a) for any `J`** from the model and `GridRestJ2`. -/
theorem thm_grid_a_J_model2 (M : GridModelPaper D f μ e β γ γR) (A : GridRestJ2 D f μ e β γ)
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
  thm_grid_a_J_model D f μ e β γ γR M (A.toRestJ M) ξ hξ hY

/-- **The coordinate rates for any `J`** from the model and `GridRestJ2`. -/
theorem grid_rates_J_model2 (M : GridModelPaper D f μ e β γ γR) (A : GridRestJ2 D f μ e β γ)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    (∀ j, γ j < d / 2 → IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => D.h N ^ ((d : ℝ) / 2 - γ j))) ∧
    (∀ j, ¬ γ j < d / 2 → IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => (Real.sqrt (Real.log (1 / D.h N)))⁻¹)) ∧
    IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 :=
  grid_rates_J_model D f μ e β γ γR M (A.toRestJ M) ξ hξ

end

end Microergodic

namespace MLEJets.Bridge.MaternGrid

open Real MLEJets.Bridge Microergodic GaussianLean.Poisson

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
  {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]

/-- **The `log C` pilot** with two basis functions, from `GridRestJ2`. -/
theorem matern_logC_pilot_J1' (hd4 : 4 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ2 (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.h N ^ ((d : ℝ) / 2))⁻¹ *
      ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).1 - P.ϑ0.ofLp 0)) 1 :=
  P.matern_logC_pilot_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (A.toRestJ (P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid)) ξ hξ

/-- **The range pilot for `d = 4`**, from `GridRestJ2`: `α̂² - α₀² = O_P(log(1/h)^{-1/2})`. -/
theorem matern_range_pilot_d4' (hd : d = 4)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ2 (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => (Real.sqrt (Real.log (1 / P.h N)))⁻¹) :=
  P.matern_range_pilot_d4 hd hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (A.toRestJ (P.gridModel_matern_J1 (by omega) (by omega) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid))
    ξ hξ

/-- **The range pilot for `5 ≤ d ≤ 7`**, from `GridRestJ2`: `α̂² - α₀² = O_P(h^{d/2-2})`. -/
theorem matern_range_pilot_d5' (hd5 : 5 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ2 (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => P.h N ^ ((d : ℝ) / 2 - 2)) :=
  P.matern_range_pilot_d5 hd5 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (A.toRestJ (P.gridModel_matern_J1 (by omega) hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid)) ξ hξ

end MaternParams

end MLEJets.Bridge.MaternGrid
