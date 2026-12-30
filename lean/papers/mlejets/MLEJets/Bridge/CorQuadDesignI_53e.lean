import Mathlib
import MLEJets.Bridge.QuadleakIIntegrable_53e
import MLEJets.Bridge.SchurField_53e

/-!
# `cor:quad`(a) on design (I), fully concrete on the design side

Main-text Corollary `cor:quad`(a), design (I) (independent points with density `p`, `w_t = 1/(np(t))`,
`h = n^{-1/d}`), for the quadrature estimator `μ̂^T` of the concrete continuous-path estimator, with `J = 1`,
`γ₁ = d/2` (e.g. Matérn `d = 4`). The design is the i.i.d. sequence `t₁, t₂, … ∼ ρ = p dt` (`ρ^{⊗ℕ}`, independent of
the field); the `n`-point design is `t₁, …, t_n`. Index: the sample size `n ∈ ℕ`, `n → ∞`.

Every input of `lem:quadcoup` and `lem:quadleak` (I) is discharged: `hcoup` (`hcoup_contPath_53e`), measurability
(`measurable_quadErrI_53e`), `E|E_k|² < ∞` and `E|X_kE_k|² < ∞` (`QuadleakIIntegrable_53e`),
`e_k² ≤ n⁻¹σ_Y²∫χ²/p = Ch^d` (`integral_quadErrI_sq_le_53e`), the cross-term bound with
`η_n = 3σ_Y²G n⁻¹∫χ²/p = Ch^d` (`quadErrI_cross_53e`, `schur_pathCoeff_53e`). The constants are the paper's
(`|B₁|`, `‖ẽ₁‖²`), and `log(1/h)/log n = 1/d`.

* **`cor_quad_a_designI_53e`**.

Remaining hypothesis beyond the paper's assumptions: the input of `thm:gdlan`(a), `Δ_n I_n Δ_n → 1` (`hΓ`), with
`Δ_n = diag((n/2)^{-1/2}, (κ₁ log n)^{-1/2})`, from which `I^eff_n(τ) ∼ n/2`, `I^eff_n(θ₁) ∼ κ₁ log n` follow
(`info_equiv_of_gdlan_53e`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology ComplexConjugate NNReal

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e

variable {d : ℕ}

/-- `h_n = n^{-1/d} → 0⁺`. -/
lemma tendsto_hIid_53e (hd : 0 < d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / (d : ℝ)))) atTop (𝓝[>] 0) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact rpow_pos_of_pos (by exact_mod_cast hN) _

/-- `n = h_n^{-d}` for `h_n = n^{-1/d}`. -/
lemma n_eq_hIid_53e (hd : 0 < d) (N : ℕ) :
    (N : ℝ) = ((N : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-(d : ℝ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← rpow_mul (Nat.cast_nonneg N), show -(1 / (d : ℝ)) * -(d : ℝ) = 1 by field_simp, rpow_one]

/-- `h_n^d = n⁻¹`. -/
lemma hIid_pow_53e (hd : 0 < d) (N : ℕ) :
    ((N : ℝ) ^ (-(1 / (d : ℝ)))) ^ (d : ℝ) = (N : ℝ)⁻¹ := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← rpow_mul (Nat.cast_nonneg N), show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, rpow_neg_one]

/-- **`cor:quad`(a), design (I), concrete on the design side** (`J = 1`, `γ₁ = d/2`): with `h = n^{-1/d}`,
`N = h^{-a}`, `0 < a < a_iid`, the quadrature estimator `μ̂^T` computed from `n` i.i.d. points with density `p`
satisfies `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹Z ~ N(0, κ_χ G⁻¹)`, `I^eff_n(τ)V_τ ∼ (2π)^d/(|D| eff χ |B₁|)·n/N^d` and
`I^eff_n(θ₁)V₁ → 1/(a eff χ)`. -/
theorem cor_quad_a_designI_53e {f χ : Freq d → ℝ} {b e : Fin 2 → Freq d → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    -- design (I): i.i.d. points with law `ρ = p dt`, `p ≥ p₀ > 0` where `χ ≠ 0`
    {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0} {p₀ : ℝ}
    (hD : DesignI volume ρ p χ p₀)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d)
    {V0 V1 : ℕ → ℝ} {Dvol eff : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff)
    (hV0 : ∀ N : ℕ, V0 N = L ^ (d : ℝ) / (Dvol * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a ((N : ℝ) ^ (-(1 / (d : ℝ))))) 0)
    (hV1 : ∀ N : ℕ, V1 N = L ^ (d : ℝ) / (Dvol * eff) * 1 /
      contD_53b b χ L K₀ (cutoff_53b a ((N : ℝ) ^ (-(1 / (d : ℝ))))) 1)
    {I : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ : ℕ → Fin 2 → ℝ} (hδ : ∀ N a, 0 < δ N a)
    (hΓ : Tendsto (fun N => diagonal (δ N) * I N * diagonal (δ N)) atTop (𝓝 1))
    (hδ0 : ∀ᶠ N : ℕ in atTop, δ N 0 ^ 2 = ((N : ℝ) / 2)⁻¹)
    (hδ1 : ∀ᶠ N : ℕ in atTop, δ N 1 ^ 2 =
      (Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) * Real.log N)⁻¹) :
    (TendstoInDistribution (fun (N : ℕ) ω => MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b a ((N : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e N p Y' χ (freqPt L k))
          (cutoff_53b a ((N : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) atTop
      (fun ω => (μ 0)⁻¹ • Z ω)
      (fun _ => (gaussianField (specMeasure_52s f)).prod (Measure.infinitePi fun _ : ℕ => ρ)) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    (fun N => 1 / (I N)⁻¹ 0 0 * V0 N) ~[atTop]
      (fun N : ℕ => (2 * π) ^ (d : ℝ) / (Dvol * eff * (volume : Measure (Freq d)).real (ball 0 1)) *
        ((N : ℝ) / (((N : ℝ) ^ (-(1 / (d : ℝ)))) ^ (-a)) ^ (d : ℝ))) ∧
    Tendsto (fun N => 1 / (I N)⁻¹ 1 1 * V1 N) atTop (𝓝 (1 / (a * eff))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hχc : Continuous χ := hχ.smooth.continuous
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχ.compact
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  obtain ⟨cf, Cf, hcf, hfb⟩ := HAB.asymp
  obtain ⟨G, hG0, hG⟩ := schur_pathCoeff_53e hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hβ HAB.meas heven
    hχC hsC hχ0' hχi hχc.measurable hYcont hm hmod hL
  set σ2 := spectralCov (specMeasure_52s f) 0
  have hσ : 0 ≤ σ2 := by
    simp only [σ2, spectralCov, inner_zero_right, Real.cos_zero]
    exact integral_nonneg fun _ => zero_le_one
  have hw : 0 ≤ ∫ t, χ t ^ 2 / p t := integral_nonneg fun t => div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _)
  set h : ℕ → ℝ := fun N => (N : ℝ) ^ (-(1 / (d : ℝ)))
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  exact cor_quad_a_iid_quad_53e HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod
    (Measure.infinitePi fun _ : ℕ => ρ) hZ ha0 ha (tendsto_hIid_53e hd)
    (fun N k => quadErrI_53e N p Y' χ (freqPt L k))
    (fun N => 3 * σ2 * G * (N : ℝ)⁻¹ * ∫ t, χ t ^ 2 / p t)
    (fun N k _ => (measurable_quadErrI_53e hYcont hm hD.meas hχc.measurable N (freqPt L k)).aestronglyMeasurable)
    (hpos.mono fun N hN k _ => integrable_quadErrI_sq_53e hD hN hYcont hm hmod (freqPt L k))
    (hpos.mono fun N hN k _ => integrable_pathCoeff_mul_quadErrI_sq_53e hD hN hYcont hm hmod (freqPt L k))
    (fun N => by positivity)
    (hpos.mono fun N hN c => quadErrI_cross_53e hD hN hYcont hm hmod hL _ c hG0 (hG _))
    ⟨σ2 * ∫ t, χ t ^ 2 / p t, hpos.mono fun N hN k _ => by
      rw [hIid_pow_53e hd N]
      have := integral_quadErrI_sq_le_53e hD hN hYcont hm hmod (freqPt L k)
      linarith⟩
    ⟨3 * σ2 * G * ∫ t, χ t ^ 2 / p t, hpos.mono fun N hN => by
      rw [hIid_pow_53e hd N]
      exact le_of_eq (by ring)⟩
    hDvol heff hV0 hV1 (fun N => n_eq_hIid_53e hd N) hδ hΓ hδ0 hδ1

end MLEJets.QuadCoupR53e
