import MLEJets.GridTaper.CompanionMaternJ1
import MLEJets.GridTaper.CompanionGeneralJ
import AsymptoticStats.Rates.RatioRate

/-!
# The two-dimensional companion pilot on the Matérn grid model (`J = 1`, `4 ≤ d ≤ 7`)

With the two-function basis of `CompanionMaternJ1` the companion estimator `μ̂ = (μ̂₀, μ̂₁)` gives a pilot of the
MLE-jets two-parameter coordinates `ϑ = (log(C_νφ), α²)`:

  `ϑ̂₁ = log μ̂₀`, `α̂² = α_r² - μ̂₁/(p μ̂₀)`   (`α₀² = α_r² - μ₁/(pμ₀)`, `range_eq_mu`).

From the model (`gridModel_matern_J1`) and the remaining inputs `GridRestJ` of Theorem 5(a) for `J = 1`:
* **`matern_thm_grid_a_J1`**: Theorem 5(a) on the Matérn grid model with two basis functions;
* **`matern_logC_pilot_J1`**: `h^{-d/2}(log μ̂₀ - ϑ₀) = O_P(1)`;
* `matern_range_pilot_of`: `α̂² - α₀² = O_P(s)` whenever `μ̂₁ - μ₁ = O_P(s)` and `h^{d/2} ≤ |s|` (ratio transfer,
  `isBigOP_div_sub`);
* **`matern_range_pilot_d4`**: `d = 4` (`γ₁ = d/2`): `α̂² - α₀² = O_P(log(1/h)^{-1/2})`;
* **`matern_range_pilot_d5`**: `5 ≤ d ≤ 7` (`γ₁ < d/2`): `α̂² - α₀² = O_P(h^{d/2-2})`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory GaussianLean.Poisson AsymptoticStats
open MLEJets.Bridge Microergodic

noncomputable section

namespace MLEJets.Bridge.MaternGrid

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
  {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]

/-- The two-dimensional pilot `(log μ̂₀, α_r² - μ̂₁/(pμ̂₀))` of `(ϑ₀, α₀²)`. -/
def pilot2 (μh : Fin 2 → ℝ) : ℝ × ℝ := (Real.log (μh 0), P.a' ^ 2 - μh 1 / (P.pw * μh 0))

lemma pw_pos : 0 < P.pw := by unfold pw; have := P.ν_pos; positivity

/-- **Theorem 5(a) on the Matérn grid model with two basis functions** (`4 ≤ d ≤ 7`), from `GridRestJ`. -/
theorem matern_thm_grid_a_J1 (hd4 : 4 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (gridGc (eJ1 (d := d)) P.pw γJ1 c)⁻¹)) P') :
    (gridGc (eJ1 (d := d)) P.pw γJ1 c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N))
        (WithLp.toLp 2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp) - WithLp.toLp 2 P.μJ1))
      atTop Y Pr P' :=
  thm_grid_a_J_model _ _ _ _ _ _ _
    (P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid) A ξ hξ hY

/-- **The `log C` pilot** with two basis functions: `h^{-d/2}(log μ̂₀ - ϑ₀) = O_P(1)`. -/
theorem matern_logC_pilot_J1 (hd4 : 4 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.h N ^ ((d : ℝ) / 2))⁻¹ *
      ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).1 - P.ϑ0.ofLp 0)) 1 := by
  have h := (grid_rates_J_model _ _ _ _ _ _ _
    (P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid) A ξ hξ).2.2
  have e : Real.log (P.μJ1 0) = P.ϑ0.ofLp 0 := by simp [μJ1]
  rw [e] at h
  exact h

/-- **Ratio transfer to the range**: if `μ̂₁ - μ₁ = O_P(s)` and `h^{d/2} ≤ |s|` eventually, then
`α̂² - α₀² = O_P(s)`. -/
theorem matern_range_pilot_of (hd4 : 4 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {s : ℕ → ℝ} (hs : IsBigOP Pr atTop (fun N ω => (P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp 1 - P.μJ1 1) s)
    (hhs : ∀ᶠ N in atTop, |P.h N ^ ((d : ℝ) / 2)| ≤ |s N|) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2) s := by
  have M := P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have hd4R : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by linarith
  have hγ0 : γJ1 0 = 0 := by simp [γJ1]
  have h0 := (grid_rates_J_model _ _ _ _ _ _ _ M A ξ hξ).1 0 (by rw [hγ0]; exact hd2)
  rw [hγ0, sub_zero] at h0
  have hp := P.pw_pos
  have hμ0 : 0 < P.μJ1 0 := by simp only [μJ1, Matrix.cons_val_zero]; exact exp_pos _
  have hX : IsBigOP Pr atTop (fun N ω => P.pw * (P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp 0 - P.pw * P.μJ1 0)
      (fun N => P.h N ^ ((d : ℝ) / 2)) :=
    h0.of_norm_le P.pw (Eventually.of_forall fun N ω => by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg hp.le])
  have hr : Tendsto (fun N => P.h N ^ ((d : ℝ) / 2)) atTop (𝓝 0) :=
    tendsto_h_rpow (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4 M hd2
  have H := isBigOP_div_sub (mul_pos hp hμ0) hr hhs hX hs
  refine H.congr_norm (Eventually.of_forall fun N ω => ?_)
  rw [P.range_eq_mu hp]
  simp only [pilot2, Real.norm_eq_abs]
  rw [← abs_neg]
  congr 1
  ring

/-- **The range pilot for `d = 4`** (`γ₁ = 2 = d/2`): `α̂² - α₀² = O_P(log(1/h)^{-1/2})`. -/
theorem matern_range_pilot_d4 (hd : d = 4)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => (Real.sqrt (Real.log (1 / P.h N)))⁻¹) := by
  have hd4 : 4 ≤ d := by omega
  have hd7 : d ≤ 7 := by omega
  have M := P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have hdR : (d : ℝ) = 4 := by exact_mod_cast hd
  have hγ1 : ¬ γJ1 1 < (d : ℝ) / 2 := by simp [γJ1, hdR]; norm_num
  have hs := (grid_rates_J_model _ _ _ _ _ _ _ M A ξ hξ).2.1 1 hγ1
  refine P.matern_range_pilot_of hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid A ξ hξ hs ?_
  filter_upwards [M.h_eventually_le (h₁ := 1 / 2) (by norm_num)] with N hN
  have hh := P.hh N
  have hN' : P.h N ≤ 1 / 2 := hN
  have hdiv : (2 : ℝ) ≤ 1 / P.h N := by rw [le_div_iff₀ hh]; linarith
  have hlog : 0 < Real.log (1 / P.h N) := Real.log_pos (by linarith)
  have hlog_le : Real.log (1 / P.h N) ≤ 1 / P.h N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 / P.h N); linarith
  have hsq : Real.sqrt (Real.log (1 / P.h N)) ≤ 1 / P.h N := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsq0 : 0 < Real.sqrt (Real.log (1 / P.h N)) := Real.sqrt_pos.2 hlog
  rw [show (d : ℝ) / 2 = 2 by rw [hdR]; norm_num, abs_of_pos (Real.rpow_pos_of_pos hh _),
    abs_of_pos (inv_pos.2 hsq0), Real.rpow_two, le_inv_comm₀ (by positivity) hsq0]
  refine hsq.trans ?_
  rw [div_le_iff₀ hh]
  have h1 : P.h N ≤ 1 := P.hh1 N
  have : (P.h N ^ 2)⁻¹ * P.h N = (P.h N)⁻¹ := by field_simp
  rw [this, ← one_div, le_div_iff₀ hh]; nlinarith

/-- **The range pilot for `5 ≤ d ≤ 7`** (`γ₁ = 2 < d/2`): `α̂² - α₀² = O_P(h^{d/2-2})`. -/
theorem matern_range_pilot_d5 (hd5 : 5 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (A : GridRestJ (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => P.h N ^ ((d : ℝ) / 2 - 2)) := by
  have hd4 : 4 ≤ d := by omega
  have M := P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  have hγ1 : γJ1 1 < (d : ℝ) / 2 := by simp [γJ1]; linarith
  have hs := (grid_rates_J_model _ _ _ _ _ _ _ M A ξ hξ).1 1 hγ1
  have e : γJ1 1 = 2 := by simp [γJ1]
  rw [e] at hs
  refine P.matern_range_pilot_of hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid A ξ hξ hs
    (Eventually.of_forall fun N => ?_)
  have hh := P.hh N
  rw [abs_of_pos (Real.rpow_pos_of_pos hh _), abs_of_pos (Real.rpow_pos_of_pos hh _)]
  exact Real.rpow_le_rpow_of_exponent_ge hh (P.hh1 N) (by linarith)

end MaternParams

end MLEJets.Bridge.MaternGrid
