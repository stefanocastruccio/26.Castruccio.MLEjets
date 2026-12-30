import Mathlib
import Microergodic.GIC1C3
import AsymptoticStats.Rates.CoordinateRates
import AsymptoticStats.Rates.LogRate
import AsymptoticStats.Rates.Slutsky

/-!
# Rates of the gridded spectral-moment estimator, and the pilot condition of the one-step estimators
(paper: `results.tex`, Theorem `thm:grid`(a), "`D_{N,jj} ≍ h^{2γ_j-d}` for `γ_j < d/2` and `D_{N,JJ} ∼ … log(1/h)`";
used as the pilot of the one-step estimators of the companion MLE-jets paper, `thm:grid`(d), `cor:closedform`,
`cor:matern`: a pilot `θ̃` with `Δ_h⁻¹(θ̃ - θ₀) = O_P(1)`, `Δ_h ≍ h^{d/2}`)

From `thm_grid_a_F` (Theorem `thm:grid`(a) on the paper's model, (C1) and (C3) derived) and the lower rates
`diag_rate`:
* `grid_sqrtD_isBigOP`: `D_N^{1/2}(μ̂^h_N - μ) = O_P(1)` (tightness of a convergent sequence);
* `grid_rate_interior`: `μ̂^h_{N,j} - μ_j = O_P(h^{d/2-γ_j})` for `γ_j < d/2`;
* `grid_rate_boundary`: `μ̂^h_{N,j} - μ_j = O_P((log(1/h))^{-1/2})` for `γ_j = d/2`;
* `grid_pilot_mu0`: `μ̂^h_{N,0} - μ_0 = O_P(h^{d/2})` and `log μ̂^h_{N,0} - log μ_0 = O_P(h^{d/2})`, i.e. the pilot
  condition `Δ_h⁻¹(θ̃ - θ₀) = O_P(1)` with `Δ_h = h^{d/2}` for the leading (microergodic) coefficient and for its
  logarithm (`grid_pilot_local`). For the Matérn family `μ_0 = C_ν σ²α^{2ν}` and `ϑ = log μ_0`, which is the
  parametrization of the MLE-jets one-step results.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean AsymptoticStats
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **Scaling a rate to `O_P(1)`**: `X_N = O_P(r_N)`, `r_N ≠ 0`, gives `r_N⁻¹X_N = O_P(1)`. -/
lemma isBigOP_inv_mul {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {X : ∀ N, Ω N → ℝ} {r : ℕ → ℝ} (hr : ∀ N, r N ≠ 0) (h : IsBigOP P atTop X r) :
    IsBigOP P atTop (fun N ω => (r N)⁻¹ * X N ω) 1 := by
  intro δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨K, hK.mono fun N hN => le_trans (measure_mono fun ω hω => ?_) hN⟩
  simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_inv] at hω ⊢
  have hrN : 0 < |r N| := abs_pos.2 (hr N)
  rw [lt_inv_mul_iff₀ hrN] at hω
  linarith [mul_comm K (|r N|)]

section

variable (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]

/-- **`D_N^{1/2}(μ̂^h_N - μ) = O_P(1)`** on the paper's grid model. -/
theorem grid_sqrtD_isBigOP (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsF D f μ e β γ)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    IsBigOP P atTop (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
      (WithLp.toLp 2 (D.est N (ξ N ω).ofLp - μ))) 1 := by
  have h := (thm_grid_a_F D f μ e β γ γR M A ξ hξ (Y := id)
    (P' := multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) HasLaw.id).2
  have := AsymptoticStats.TendstoInDistribution.isBigOP_one h
  simpa only [WithLp.toLp_sub] using this

/-- **Rates for `γ_j < d/2`**: `μ̂^h_{N,j} - μ_j = O_P(h^{d/2-γ_j})`. -/
theorem grid_rate_interior (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsF D f μ e β γ)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (j : Fin (J + 1)) (hj : γ j < d / 2) :
    IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j) (fun N => D.h N ^ ((d : ℝ) / 2 - γ j)) := by
  obtain ⟨c, hc, hev⟩ := A.diag_rate j
  simp only [hj, ite_true] at hev
  have h := coord_isBigOP_of_sqrtD (v := fun N ω => D.est N (ξ N ω).ofLp - μ)
    (grid_sqrtD_isBigOP D f μ e β γ γR M A ξ hξ) j hc
    (Eventually.of_forall fun N => Real.rpow_pos_of_pos (M.design.h_pos N) _) hev
  have e : (fun N => (Real.sqrt (D.h N ^ (2 * γ j - d)))⁻¹) = fun N => D.h N ^ ((d : ℝ) / 2 - γ j) := by
    funext N
    have hN := M.design.h_pos N
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le]
    ring_nf
  rw [e] at h
  exact h

/-- **Rate at a boundary coordinate `γ_j = d/2`**: `μ̂^h_{N,j} - μ_j = O_P((log(1/h))^{-1/2})`. -/
theorem grid_rate_boundary (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsF D f μ e β γ)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (j : Fin (J + 1)) (hj : ¬ γ j < d / 2) :
    IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => (Real.sqrt (Real.log (1 / D.h N)))⁻¹) := by
  obtain ⟨c, hc, hev⟩ := A.diag_rate j
  simp only [hj, ite_false] at hev
  have hlog : ∀ᶠ N in atTop, 0 < Real.log (1 / D.h N) := by
    filter_upwards [M.h_eventually_le (h₁ := 1 / 2) (by norm_num)] with N hN
    have hN0 := M.design.h_pos N
    exact Real.log_pos (by rw [lt_div_iff₀ hN0]; linarith)
  exact coord_isBigOP_of_sqrtD (v := fun N ω => D.est N (ξ N ω).ofLp - μ)
    (grid_sqrtD_isBigOP D f μ e β γ γR M A ξ hξ) j hc hlog hev

lemma tendsto_h_rpow (M : GridModelPaper D f μ e β γ γR) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => D.h N ^ a) atTop (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp M.design.h_tendsto
  rwa [Real.zero_rpow ha.ne'] at this

/-- **The pilot for the leading coefficient**: `μ̂^h_{N,0} - μ_0 = O_P(h^{d/2})` and
`log μ̂^h_{N,0} - log μ_0 = O_P(h^{d/2})`. -/
theorem grid_pilot_mu0 (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsF D f μ e β γ)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp 0 - μ 0) (fun N => D.h N ^ ((d : ℝ) / 2)) ∧
    IsBigOP P atTop (fun N ω => Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))
      (fun N => D.h N ^ ((d : ℝ) / 2)) := by
  have hd : (0 : ℝ) < d / 2 := by have := M.d_pos; positivity
  have h0 : γ 0 < d / 2 := by rw [M.gamma_zero]; exact hd
  have h := grid_rate_interior D f μ e β γ γR M A ξ hξ 0 h0
  rw [M.gamma_zero, sub_zero] at h
  exact ⟨h, isBigOP_log_sub M.density.mu0_pos (tendsto_h_rpow D f μ e β γ γR M hd) h⟩

/-- **The pilot condition in the local scale `Δ_h = h^{d/2}`**: `Δ_h⁻¹(log μ̂^h_{N,0} - log μ_0) = O_P(1)` (the form
`P3OP (Δ⁻¹(θ̃ - θ₀))` of the one-step results of the MLE-jets paper, for `θ = log μ_0`, here on the companion's
data spaces). -/
theorem grid_pilot_local (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsF D f μ e β γ)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 ∧
    ∀ ε > 0, ∃ K : ℝ, ∀ᶠ N in atTop, P N {ω | K < ‖(D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))‖} ≤ ENNReal.ofReal ε := by
  have h := isBigOP_inv_mul (fun N => (Real.rpow_pos_of_pos (M.design.h_pos N) _).ne')
    (grid_pilot_mu0 D f μ e β γ γR M A ξ hξ).2
  refine ⟨h, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  exact ⟨K, hK.mono fun N hN => by simpa using hN⟩

end

end Microergodic
