import Mathlib
import GaussianLean.Fourier.ContPathCLTInterior_52s

/-!
# Companion `thm:clt` (continuous path) with one basis function (`J = 0`): two inputs remain

With `J = 0` the regressor is `a₀ = B₀/B₀ ≡ 1`, so the weights `u_t(k)` do not depend on `k`: the symmetrization term
of Step 2 vanishes identically (`step2_symm_J0_52s`), and `G = (1)` is positive definite (`GcCont_J0_52s`). What remains
of `thm:clt` for `J = 0` (the leading coefficient `μ₀`, e.g. `τ = log μ₀` in `cor:quad`(a) without the boundary
coefficient) is Step 2, items 3 (completion, `∑_ℓ |r_{kℓ}|² → κ_χ` on average) and 4 (conjugate terms):
`ContPathStep2J0_52s`, **`thm_clt_contPath_J0_52s`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Real Metric
open scoped Topology

namespace GaussianLean.ContPathR52s

variable {d : ℕ}

/-- With one basis function the regressor is identically `1`. -/
lemma contReg_J0_52s {b : Fin 1 → Freq d → ℝ} {χ : Freq d → ℝ} {a : ℝ}
    (hB0 : ∀ m, contB0_52s (b 0) χ a m ≠ 0) (m : Fin d → ℤ) : contReg_52s b χ a m = fun _ => 1 := by
  funext j
  rw [Fin.fin_one_eq_zero j]
  exact div_self (hB0 m)

/-- For `J = 0`, `G = 1`. -/
lemma GcCont_J0_52s {e : Fin 1 → Freq d → ℝ} {γ : Fin 1 → ℝ}
    (hI : 0 < ∫ v in closedBall (0 : Freq d) 1, profC_52s e γ 0 v * profC_52s e γ 0 v) :
    GcCont_52s e γ = 1 := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, GcCont_52s, sqrt_mul_self hI.le, div_self hI.ne']
  rfl

/-- For `J = 0` the symmetrization term of Step 2 vanishes. -/
lemma step2_symm_J0_52s {b : Fin 1 → Freq d → ℝ} {χ : Freq d → ℝ} {a : ℝ}
    (hB0 : ∀ m, contB0_52s (b 0) χ a m ≠ 0) (K : Finset (Fin d → ℤ)) (r : (Fin d → ℤ) → (Fin d → ℤ) → ℝ)
    (t : Fin 1 → ℝ) :
    ∑ k ∈ K, ∑ l ∈ K, r k l * (uW K (contReg_52s b χ a) t k - uW K (contReg_52s b χ a) t l) ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
  simp only [uW, contReg_J0_52s hB0, sub_self]
  ring

/-- **What remains of `thm:clt` for `J = 0`**: Step 2, items 3 and 4. -/
structure ContPathStep2J0_52s (f χ : Freq d → ℝ) (L K₀ : ℝ) (b : Fin 1 → Freq d → ℝ) (κ : ℝ) : Prop where
  kappa_nonneg : 0 ≤ κ
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N,
      uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k ^ 2 *
      |∑ l ∈ KN_52s d L K₀ N, specRSq_52s (sgL_52s f χ (2 * π / L)) k l - κ|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N, ∑ l ∈ KN_52s d L K₀ N,
      |uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k| *
      |uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t l| *
      specPSq_52s (sgL_52s f χ (2 * π / L)) (pgL_52s f χ (2 * π / L)) k l) atTop (𝓝 0)

/-- **Companion Theorem `thm:clt` (continuous path) with one basis function**, reduced to Step 2, items 3–4:
`D_N^{1/2}(μ̂_N - μ₀) ⇒ N(0, μ₀²κ)`. -/
theorem thm_clt_contPath_J0_52s {f χ : Freq d → ℝ} {b e : Fin 1 → Freq d → ℝ}
    {μ : Fin 1 → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} {L K₀ κ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (hγR : (d : ℝ) < 2 * γR)
    (heven : ∀ ω, f (-ω) = f ω) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    (R : ContPathStep2J0_52s f χ L K₀ b κ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * κ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hγ0 : γ 0 < d / 2 := by rw [HV.gamma_zero]; positivity
  have hint : ∀ j, γ j < d / 2 := fun j => by rw [Fin.fin_one_eq_zero j]; exact hγ0
  have hI := integral_profC_sq_pos_52s HV he_even hd 0 (by linarith) (hne 0)
  have hG := GcCont_J0_52s (e := e) (γ := γ) hI
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨c0, hc0, hB0⟩ := HD.B0_lower hA hAc hχ0
  have hB0ne : ∀ m, contB0_52s (b 0) χ (2 * π / L) m ≠ 0 := fun m =>
    (lt_of_lt_of_le (mul_pos hc0 (rpow_pos_of_pos (by positivity) _)) (hB0 _)).ne'
  have R' : ContPathStep2Rest_52s f χ L K₀ b e γ κ :=
    { kappa_nonneg := R.kappa_nonneg
      gram_posDef := by rw [hG]; exact PosDef.one
      step2_symm := fun t => by
        simp only [step2_symm_J0_52s hB0ne]
        exact tendsto_const_nhds
      step2_complete := R.step2_complete
      step2_conj := R.step2_conj }
  have hY' : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * κ) • (GcCont_52s e γ)⁻¹)) P' := by
    rw [hG, inv_one]; exact hY
  exact thm_clt_contPath_interior_52s HD HV hd hγR hint heven he_even hne hχ hcs hχ0 hL hK hcont hm hmod R' hY'

end GaussianLean.ContPathR52s
