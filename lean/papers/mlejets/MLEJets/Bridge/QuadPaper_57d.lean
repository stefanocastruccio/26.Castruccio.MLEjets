import Mathlib
import MLEJets.Bridge.QuadPropBInfo_57d
import MLEJets.Bridge.QuadPropCBoundary_57d
import MLEJets.Bridge.QuadPropD_57d

/-!
# `prop:quad`, all parts

| part of the proposition | declaration |
|---|---|
| (a) the limit, also conditionally on the design; `V_j` for `γ_j < d/2` and `γ_J = d/2` | `quad_a_paper_57d` (this file) |
| (b) products `I^eff V`, efficiency of maximum likelihood, `J = 1` | `CorQuadR53q.cor_quad_paper_53q` (`cor_quad_paper_linked_53q`) |
| (b) `J = 0`, with `I^eff_n(τ) = n/2` | `CorQuadR53q.cor_quad_paper_tau_53q` |
| (b) `I^eff_n(τ) = (n/2){1+o(1)}`, `I^eff_n(θ₁) = κ₁ log n{1+o(1)}`, `n/N^d` | `quad_b_info_paper_57d` |
| (c) `γ_j < d/2`, both designs | `CorQuadR53t.cor_quad_paper_b_53t` (`cor_quad_paper_b_linked_53t`) |
| (c) `γ_J = d/2` | `quad_c_boundary_paper_57d` |
| (d) | `quad_d_paper_57d` |

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics Set
open scoped Topology NNReal

namespace MLEJets.QuadR57d

open GaussianLean GaussianLean.Skeleton.LK MLEJets.Bridge MLEJets.StratInfoR53i AsymptoticStats.RandomDesign
open GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.CorQuadR53q MLEJets.CorQuadR53s MLEJets.CorQuadR53t

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 8000000 in
/-- **`prop:quad`(a)**, any jet (`0 = γ₀ < ⋯ < γ_J ≤ d/2`), any continuous version `Y'`, `0 < a < a_iid` on design (I),
`0 < a < a_strat` on design (II): `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ N(0, κ_χG⁻¹)`; conditionally on the design, in probability (the
coupling, and the conditional expectations of every bounded Lipschitz `g`); and for `V_j = κ_χ(G⁻¹)_{jj}/D_{N,jj}` on both
designs, `V_j ∼ 2(d-2γ_j)(2π)^d(G⁻¹)_{jj}/(|D|eff(χ)‖ẽ_j‖²N^{d-2γ_j})` if `γ_j < d/2`,
`V_J ∼ 2(2π)^d/(|D|eff(χ)‖ẽ_J‖²a log(1/h))` if `γ_J = d/2`. -/
theorem quad_a_paper_57d {J : ℕ} {f χ : E → ℝ} {b e : Fin (J + 1) → E → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    -- the field (Theorem 3, known smoothness)
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {D : Set E} (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) (hsupp : tsupport χ ⊆ interior D)
    {ρ : Measure E} [IsProbabilityMeasure ρ] {p : E → ℝ≥0} {p₀ : ℝ} (hD : DesignI volume ρ p χ p₀)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ m, 0 < h m)
    -- any continuous modification `Y'` of the field (M6: `∀` continuous modification, not `∃`)
    (Y' : E → (E → ℝ) → ℝ) (hYc : ∀ ω, Continuous fun t => Y' t ω) (hYm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {aI aII : ℝ} (haI0 : 0 < aI) (haI : aI < MLEJets.Quad.aIid β d) (haII0 : 0 < aII)
    (haII : aII < MLEJets.Quad.aStrat β d) :
    let S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
    let eff := MLEJets.TaperEff.effTap volume χ D
    let VI : Fin (J + 1) → ℕ → ℝ := fun j n => kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) j
    let VII : Fin (J + 1) → ℕ → ℝ := fun j m => kappaChi_53b L χ * ((GcContBd_52y e γ)⁻¹) j j /
      contD_53b b χ L K₀ (cutoff_53b aII (h m)) j
    -- the limit and the conditional limit, both designs
    (TendstoInDistribution (fun (n : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ))
      (multivariateGaussian 0 S) ∧
      HasLaw (fun ω : EuclideanSpace ℝ (Fin (J + 1)) => (μ 0)⁻¹ • ω)
        (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) (multivariateGaussian 0 S)) ∧
    (TendstoInDistribution (fun m ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • ω) (fun _ => (gaussianField (specMeasure_52s f)).prod (stratLaw_53i D h))
      (multivariateGaussian 0 S)) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffI_53e b χ L K₀ Y' p aI n (y, Θ)‖}).toReal) 0) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ((gaussianField (specMeasure_52s f))
        {y | ε ≤ ‖quadDiffII_53i b χ L K₀ Y' D h aII m (y, Θ)‖}).toReal) 0) ∧
    -- D2: conditional weak convergence given the design, (I) and (II), every bounded Lipschitz `g`
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
        (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
          (contD_53b b χ L K₀ (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
            (cutoff_53b aI ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
            ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    (∀ (g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ) (Kg : ℝ≥0) (Mg : ℝ), LipschitzWith Kg g → (∀ x, |g x| ≤ Mg) →
      AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
        (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b aII (h m)))
          (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
            (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b aII (h m)) (y, Θ)) -
            MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
        (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 S))) ∧
    -- the asymptotic variances
    (∀ j, γ j < d / 2 →
      VI j ~[atTop] (fun n : ℕ => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) *
        (((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-aI)) ^ (-((d : ℝ) - 2 * γ j))) ∧
      VII j ~[atTop] fun m => 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * ((GcContBd_52y e γ)⁻¹) j j /
        ((volume (closure D)).toReal * eff * sphNormSq_53e e j) * (h m ^ (-aII)) ^ (-((d : ℝ) - 2 * γ j))) ∧
    (∀ j, γ j = d / 2 →
      VI j ~[atTop] (fun n : ℕ => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff * sphNormSq_53e e j *
        (aI * Real.log (1 / (n : ℝ) ^ (-(1 / (d : ℝ))))))) ∧
      VII j ~[atTop] fun m => 2 * (2 * π) ^ (d : ℝ) / ((volume (closure D)).toReal * eff * sphNormSq_53e e j *
        (aII * Real.log (1 / h m)))) := by
  intro S eff VI VII
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := HasLaw.id
  refine ⟨
    quad_limit_designI_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm hmod hD hZ haI0 haI,
    (quad_limit_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm hmod hDb hsupp hh hhpos
      hZ haII0 haII).1,
    cor_quad_conditional_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYc hYm hmod hD haI0 haI,
    cor_quad_conditional_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYc hYm hmod hDb hsupp hh
      hhpos haII0 haII,
    fun g Kg Mg hg hgb => cond_limit_designI_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hD haI0 haI hg hgb,
    fun g Kg Mg hg hgb => cond_limit_strat_53q HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK hYc hYm
      hmod hDb hsupp hh hhpos haII0 haII hg hgb,
    fun j hj => ⟨?_, ?_⟩, fun j hj => ⟨?_, ?_⟩⟩
  · exact V_clause_interior_paper_53t HC hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK hfr hvol haI0 (tendsto_hIid_53e hd) j hj
      fun _ => rfl
  · exact V_clause_interior_paper_53t HC hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK hfr hvol haII0 hh j hj fun _ => rfl
  · have h1 := V_clause_boundary_53q HC HAB hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK j hj hfr hvol haI0
      (tendsto_hIid_53e hd) (V := VI j) fun _ => rfl
    rwa [ginv_boundary_57d HC hd hβd hγ0 hmono hγle hγR j hj, mul_one] at h1
  · have h1 := V_clause_boundary_53q HC HAB hd hβd hγ0 hmono hγle hγR hχ hχ0 hL hK j hj hfr hvol haII0 hh (V := VII j)
      fun _ => rfl
    rwa [ginv_boundary_57d HC hd hβd hγ0 hmono hγle hγR j hj, mul_one] at h1

end MLEJets.QuadR57d

