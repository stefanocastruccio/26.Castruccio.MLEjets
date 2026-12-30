import MLEJets.LowerHilbertMatern
import MLEJets.LowerConcrete

/-!
# Matérn instances of the hypotheses of `gd_thm_lower_P1_concrete` / `gd_cor_universal_P1_concrete`

* `maternBoundaryDensity`: the Matérn spectral density shape `f(ω) = (α + |ω|²)^{-ν}` (`α > 0`) satisfies the
  density part of `gd-ass:boundary` (`BoundaryDensityAss d f ν`) whenever `d < 2ν`: the two-sided power bound
  `c(1+|ω|)^{-2ν} ≤ f ≤ C(1+|ω|)^{-2ν}` and `ass:tr-density`(ii) (`f(ω)/f(ω+ζ) → 1` uniformly in `|ζ| ≤ R`).
* `maternScore_even`: the Matérn score symbols `(-β/(α+|ω|²), 1)` are even.
With `maternBoundaryScore` (`d = 4`, `A = β²`, `γ = (2, 0)`), these are all the analytic hypotheses of the concrete
theorems for the Matérn model with `d = 4` (`f₀ ∝ (α + |ω|²)^{-ν}`, `ν > 2`); `f₀` is even.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean

/-- The Matérn spectral density shape `(α + |ω|²)^{-ν}`. -/
def maternDens {d : ℕ} (α ν : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ := (α + ‖ω‖ ^ 2) ^ (-ν)

lemma maternDens_even {d : ℕ} (α ν : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    maternDens α ν (-ω) = maternDens α ν ω := by simp [maternDens]

lemma maternScore_even (α β : ℝ) (b : Fin 2) (ω : EuclideanSpace ℝ (Fin 4)) :
    maternScore α β b (-ω) = maternScore α β b ω := by
  fin_cases b <;> simp [maternScore]

/-- **Matérn instance of `gd-ass:boundary` (density part)**: `(α + |ω|²)^{-ν}` with `α > 0`, `d < 2ν`. -/
theorem maternBoundaryDensity {d : ℕ} {α ν : ℝ} (hα : 0 < α) (hν : (d : ℝ) < 2 * ν) :
    BoundaryDensityAss d (maternDens α ν) ν where
  two_beta := hν
  bounds := by
    have hν0 : 0 ≤ ν := by have : (0 : ℝ) ≤ d := by positivity
                           linarith
    set a := min α 1
    set A := max α 1
    have ha : 0 < a := lt_min hα one_pos
    have hA : 0 < A := lt_max_of_lt_right one_pos
    refine ⟨A ^ (-ν), (a / 2) ^ (-ν), by positivity, fun ω => ?_⟩
    set x := ‖ω‖
    have hx : 0 ≤ x := norm_nonneg _
    have e : (1 + x) ^ (-(2 * ν)) = ((1 + x) ^ 2) ^ (-ν) := by
      rw [show -(2 * ν) = 2 * (-ν) by ring, Real.rpow_mul (by positivity), Real.rpow_two]
    have hlo : a / 2 * (1 + x) ^ 2 ≤ α + x ^ 2 := by
      have h1 : a ≤ α := min_le_left _ _
      have h2 : a ≤ 1 := min_le_right _ _
      nlinarith [sq_nonneg (1 - x), mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
    have hup : α + x ^ 2 ≤ A * (1 + x) ^ 2 := by
      have h1 : α ≤ A := le_max_left _ _
      have h2 : 1 ≤ A := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x), mul_nonneg hA.le hx]
    simp only [maternDens, e]
    constructor
    · rw [← Real.mul_rpow hA.le (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hup (by linarith)
    · rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
  slow := by
    intro R hR ε hε
    have hν0 : 0 ≤ ν := by have : (0 : ℝ) ≤ d := by positivity
                           linarith
    have hcont : ContinuousAt (fun t : ℝ => (1 + t) ^ ν) 0 :=
      ((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hν0).continuousAt
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont ε hε
    set c := 2 * R + R ^ 2
    have hc : 0 < c := by positivity
    refine ⟨max 1 (2 * c / δ), fun ω ζ hω hζ => ?_⟩
    set x := ‖ω‖
    set y := ‖ω + ζ‖
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hω
    have hx0 : 0 < x := by linarith
    have hy : y ≤ x + R := (norm_add_le _ _).trans (by linarith)
    have hy0 : 0 ≤ y := norm_nonneg _
    have hP : 0 < α + x ^ 2 := by positivity
    have hQ : 0 < α + y ^ 2 := by positivity
    have hratio : maternDens α ν ω / maternDens α ν (ω + ζ) = ((α + y ^ 2) / (α + x ^ 2)) ^ ν := by
      show (α + x ^ 2) ^ (-ν) / (α + y ^ 2) ^ (-ν) = _
      rw [Real.rpow_neg hP.le, Real.rpow_neg hQ.le, inv_div_inv, Real.div_rpow hQ.le hP.le]
    rw [hratio]
    have hr : (α + y ^ 2) / (α + x ^ 2) ≤ 1 + c / x := by
      rw [div_le_iff₀ hP]
      have hcx : c * x ≤ c / x * (α + x ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hx0]; nlinarith
      have : y ^ 2 ≤ (x + R) ^ 2 := pow_le_pow_left₀ hy0 hy 2
      nlinarith
    have hcxδ : c / x < δ := by
      rw [div_lt_iff₀ hx0]
      have h2 : 2 * c / δ ≤ x := le_trans (le_max_right _ _) hω
      rw [div_le_iff₀ hδ] at h2
      nlinarith
    have hcx0 : 0 ≤ c / x := by positivity
    have h3 := hδc (x := c / x) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hcx0]; exact hcxδ)
    simp only [add_zero, Real.one_rpow, Real.dist_eq] at h3
    have h4 : ((α + y ^ 2) / (α + x ^ 2)) ^ ν ≤ (1 + c / x) ^ ν :=
      Real.rpow_le_rpow (by positivity) hr hν0
    linarith [(abs_lt.1 h3).2]

/-- **`gd-cor:universal` for the Matérn model, `d = 4`** (non-vacuity of `gd_cor_universal_P1_concrete`): spectral
density `f₀ = (α + |ω|²)^{-ν}` (`ν > 2`), score symbols `(-β/(α+|ω|²), 1)` for `(θ_J, θ_2)` with `θ_J` the boundary
coordinate (`A = β²`), `D ⊆ ℝ⁴` bounded with `|∂D| = 0` and `|D̄| > 0`, `n` distinct design points in `D` with
`ass:design`. -/
theorem gd_cor_universal_matern {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {α β ν : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hν : 2 < ν) (C : Bridge.P1CovData 2 N 4) (hf0 : C.f0 = maternDens α ν)
    (hx : ∀ n, Function.Injective (C.x n)) (hpos : ∀ n u η ω, 0 < C.F n u η ω)
    {DrE : ℕ → (Fin 2 → ℝ) → N → EuclideanSpace ℝ (Fin 4) → ((Fin 2 → ℝ) →L[ℝ] ℝ)}
    (hdrm : ∀ n η a, Measurable fun ω => DrE n 0 η ω (Pi.single a 1))
    (hdri : ∀ n η a, Integrable fun ω => DrE n 0 η ω (Pi.single a 1) * C.f0 ω)
    (hDs : ∀ n b ω, DrE n 0 C.η0 ω (Pi.single b 1) = maternScore α β b ω)
    {D : Set (EuclideanSpace ℝ (Fin 4))} (hD : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hKn : ∀ n, C.K n = n) (hxD : ∀ n j, C.x n j ∈ D)
    (hdes : AssDesign D C.x) :
    Tendsto (fun n : ℕ => (C.toCovData hx hpos DrE).info n C.η0 0 0 / Real.log n) atTop
        (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ 4) * (β ^ 2 * Vd 4) / 4)) ∧
      Tendsto (fun n : ℕ => GaussianLean.Skeleton.P2effInfo ((C.toCovData hx hpos DrE).info n C.η0) 0 /
        Real.log n) atTop (𝓝 ((volume (closure D)).toReal / (2 * (2 * Real.pi) ^ 4) * (β ^ 2 * Vd 4) / 4)) := by
  have hDen : BoundaryDensityAss 4 C.f0 ν := by
    rw [hf0]; exact maternBoundaryDensity hα (by push_cast; linarith)
  have heven : ∀ ω, C.f0 (-ω) = C.f0 ω := fun ω => by rw [hf0]; exact maternDens_even α ν ω
  have H := gd_cor_universal_P1_concrete (by norm_num) 0 (maternBoundaryScore hα hβ) (by positivity)
    (maternScore_even α β) C hDen heven hx hpos hdrm hdri hDs hD hfr hvol hKn hxD hdes
  simpa using H

end MLEJets.Part1Lower
