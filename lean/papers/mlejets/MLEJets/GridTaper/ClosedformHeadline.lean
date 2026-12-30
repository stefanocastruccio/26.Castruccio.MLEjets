import MLEJets.GridTaper.ClosedformABundle
import MLEJets.GridTaper.ClosedformBMatern

/-!
# `cor:closedform`, headline: same rate as ML, efficiency at most one (below one unless the taper is flat)

The headline sentence of `cor:closedform` ("converges at the same rate as maximum likelihood, but its efficiency (the
bound divided by its asymptotic variance) is below one"), for the two settings formalised:

* **`closedform_headline_a`** (Matérn range, `d = 4`): the estimator `α̂²` has a Gaussian limit at the rate
  `√D_{N,11}`, and `bound_N/var_N → eff ∈ (0, 1]` (hence `var_N/bound_N → 1/eff`: same rate as ML), `eff < 1` for a
  non-flat taper. For a flat taper `eff = eff_tap` may equal one, so the paper's "below one" needs the non-flat
  qualifier here (as the paper's clause (a) states: "equal to one only for a flat taper").
* **`closedform_headline_b`** (Matérn leading term, `ν` known, `1 ≤ d ≤ 3`, frequencies in the ball of radius
  `cπ/h`): the companion CLT for `μ̂₀`, and `bound_N/var_N → eff ∈ (0, 1)`, with no condition on the taper.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic Metric
open GaussianLean.Poisson

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

/-- **Headline, clause (a)** (Matérn range, `d = 4`). -/
theorem closedform_headline_a (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (Pr N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (Q : MaternRange.RangeParams 4) (hQh : ∀ n, Q.h n = P.h n) (hpw : Q.pw = P.pw)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (gridGc (eJ1 (d := 4)) P.pw γJ1 c)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P') ∧
    ∃ eff : ℝ, 0 < eff ∧ eff ≤ 1 ∧
      Tendsto (fun n => (Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 /
        (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
        atTop (𝓝 eff) ∧
      Tendsto (fun n => (kappaChi χ L / P.pw ^ 2 /
          gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1) /
        ((Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1))
        atTop (𝓝 eff⁻¹) ∧
      ((¬ ∀ᵐ x ∂(volume.restrict Dd), χ x ^ 2 = (∫ y, χ y ^ 2) / volume.real Dd) → eff < 1) := by
  obtain ⟨hclt, hlim, hpos, hle, hlt⟩ := P.closedform_a_d4_bundle Q hQh hpw hL hK₀ hc0 hc1 hh0 hχs hχc hcube
    hχD hχ0 hD hDf hgrid ξ hξ hY
  refine ⟨hclt, _, hpos, hle, hlim, ?_, hlt⟩
  exact (hlim.inv₀ hpos.ne').congr fun n => inv_div _ _

/-- **Headline, clause (b)** (Matérn leading term, `ν` known, `1 ≤ d ≤ 3`). -/
theorem closedform_headline_b {d : ℕ} (P : MaternParams d) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (Pr N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign L K₀ c χ P.bM).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign L K₀ c χ P.bM).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μM 0 ^ 2 * kappaChi χ L) •
      (gridGc (eM (d := d)) P.pw (fun _ => (0 : ℝ)) c)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((P.compDesign L K₀ c χ P.bM).K N) ((P.compDesign L K₀ c χ P.bM).a N))
        (WithLp.toLp 2 ((P.compDesign L K₀ c χ P.bM).est N (ξ N ω).ofLp) - WithLp.toLp 2 P.μM))
      atTop Y Pr P' ∧
    ∃ eff : ℝ, 0 < eff ∧ eff < 1 ∧
      Tendsto (fun n => (P.μM 0 ^ 2 * (P.model.toAB.withJNorm (volume.real Dd / (2 * π) ^ d)).Δ n 0 ^ 2) /
        (P.μM 0 ^ 2 * kappaChi χ L * (gridGc (eM (d := d)) P.pw (fun _ => (0 : ℝ)) c)⁻¹ 0 0 /
          gramDiag ((P.compDesign L K₀ c χ P.bM).K n) ((P.compDesign L K₀ c χ P.bM).a n) 0)) atTop (𝓝 eff) ∧
      Tendsto (fun n => (P.μM 0 ^ 2 * kappaChi χ L * (gridGc (eM (d := d)) P.pw (fun _ => (0 : ℝ)) c)⁻¹ 0 0 /
          gramDiag ((P.compDesign L K₀ c χ P.bM).K n) ((P.compDesign L K₀ c χ P.bM).a n) 0) /
        (P.μM 0 ^ 2 * (P.model.toAB.withJNorm (volume.real Dd / (2 * π) ^ d)).Δ n 0 ^ 2)) atTop (𝓝 eff⁻¹) := by
  obtain ⟨hclt, -, -, hlim, -, hlt⟩ := P.closedform_b_matern hd hd3 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hD
    hDf hgrid ξ hξ hY
  obtain ⟨-, -, -, hp2, hp4, hV⟩ := MLEJets.ClosedformBMatern.taper_facts_d hχs hχc hχD hχ0 hDf
  have heff : 0 < TaperEff.effTap volume χ Dd := by unfold TaperEff.effTap; positivity
  have hB : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hpos : 0 < TaperEff.effTap volume χ Dd *
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d / (2 * π) ^ d) := by positivity
  refine ⟨hclt, _, hpos, hlt, hlim, ?_⟩
  exact (hlim.inv₀ hpos.ne').congr fun n => inv_div _ _

end MaternParams

end MLEJets.Bridge.MaternGrid
