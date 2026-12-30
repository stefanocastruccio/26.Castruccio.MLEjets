import Mathlib
import GaussianLean.Fourier.ContPathGram_52s

/-!
# Companion `thm:clt` (continuous path), interior case: only Step 2, items 2–4 remain

Combines everything proved in the Gaussian law of the coefficients (`ContPathCLT_52s`), Lemma `lem:loc`
(`SpecLoc*_52s`), (C1)-boundedness, (C2), (C3) (`ContPathRegressors_52s`), (C1) (`RegressorExpansion_52s`) and
Lemma `lem:G` in the interior case (`ContPathGram_52s`). For a basis with every `γ_j < d/2` (no boundary
coordinate), the continuous-path CLT holds with `G = GcCont_52s e γ` given:

* `ContPathStep2Rest_52s`: Step 2, items 2–4 (symmetrization, completion `∑_ℓ|r_{kℓ}|² → κ_χ`, conjugate terms) and
  the positive definiteness of `G` (the paper: Schur product of `Υ` and a Cauchy matrix).

**`thm_clt_contPath_interior_52s`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Real Metric
open scoped Topology

namespace GaussianLean.ContPathR52s

variable {d J : ℕ}

/-- The frequency sets `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ N + 1}`, `Λ = (2π/L)ℤ^d`. -/
noncomputable abbrev KN_52s (d : ℕ) (L K₀ : ℝ) (N : ℕ) : Finset (Fin d → ℤ) := freqSet d L K₀ ((N : ℝ) + 1)

/-- **What remains of companion `thm:clt` in the interior case**: Step 2, items 2–4, and `G ≻ 0`. -/
structure ContPathStep2Rest_52s (f χ : Freq d → ℝ) (L K₀ : ℝ) (b e : Fin (J + 1) → Freq d → ℝ)
    (γ : Fin (J + 1) → ℝ) (κ : ℝ) : Prop where
  kappa_nonneg : 0 ≤ κ
  gram_posDef : (GcCont_52s e γ).PosDef
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N, ∑ l ∈ KN_52s d L K₀ N,
      specRSq_52s (sgL_52s f χ (2 * π / L)) k l *
      (uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k -
        uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N,
      uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k ^ 2 *
      |∑ l ∈ KN_52s d L K₀ N, specRSq_52s (sgL_52s f χ (2 * π / L)) k l - κ|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ KN_52s d L K₀ N, ∑ l ∈ KN_52s d L K₀ N,
      |uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t k| *
      |uW (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) t l| *
      specPSq_52s (sgL_52s f χ (2 * π / L)) (pgL_52s f χ (2 * π / L)) k l) atTop (𝓝 0)

/-- **Companion Theorem `thm:clt` (continuous path), interior case, reduced to Step 2, items 2–4.**
Hypotheses: the decay form (`ContBasisDecay_52s`) and the value form (`ContBasisValue_52s`) of Assumptions A–C for
the even density `f`, the basis `b`, the estimand `μ` and the direction functions `e` (even, not identically zero),
every `γ_j < d/2 < γ_{J+1}`; a continuous modification `Y'` of the field; a real taper `χ ∈ C_c^∞`, `χ̂ ≢ 0`;
`Λ = (2π/L)ℤ^d`, `K₀ > 0`, `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ N+1}`. Then
`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀²κ G⁻¹)` with `G = GcCont_52s e γ`. -/
theorem thm_clt_contPath_interior_52s {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} {L K₀ κ : ℝ}
    [IsFiniteMeasure (specMeasure_52s f)]
    (HD : ContBasisDecay_52s f b μ β γ γR) (HV : ContBasisValue_52s b e β γ γR)
    (hd : 0 < d) (hγR : (d : ℝ) < 2 * γR) (hint : ∀ j, γ j < d / 2)
    (heven : ∀ ω, f (-ω) = f ω) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    (R : ContPathStep2Rest_52s f χ L K₀ b e γ κ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * κ) • (GcCont_52s e γ)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)))
        (toLp 2 (contEst_52s (KN_52s d L K₀ N) (contReg_52s b χ (2 * π / L)) (contB0_52s (b 0) χ (2 * π / L))
          (fun k => pathCoeff_52s volume χ Y' (freqPt L k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have R' : ContPathGramStep2_52s f χ (2 * π / L) b (KN_52s d L K₀) κ (GcCont_52s e γ) :=
    { kappa_nonneg := R.kappa_nonneg
      gram_posDef := R.gram_posDef
      diag_tendsto := fun j => diag_tendsto_interior_52s HV he_even hχ hcs hχ0 hd hL hK j (hint j) (hne j)
      normGram_tendsto := normGram_tendsto_interior_52s HV he_even hχ hcs hχ0 hd hL hK hne hint
      step2_symm := R.step2_symm
      step2_complete := R.step2_complete
      step2_conj := R.step2_conj }
  exact thm_clt_contPath_model_52s HD hγR heven hχ hcs hχ0 (by positivity) hcont hm hmod R' hY

end GaussianLean.ContPathR52s
