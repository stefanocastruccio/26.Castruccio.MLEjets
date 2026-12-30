import Mathlib
import MLEJets.Bridge.PolarConst_53e
import MLEJets.QuadProp

/-!
# `cor:quad`(a)/(b) for the concrete estimator with the paper's constants; information asymptotics

 proved `cor:quad`(a) (design (I)) and `cor:quad`(b) for the concrete continuous-path estimator with
the constants written as ball integrals, and with the information asymptotics `hIτ`, `hIθ`, `hlog` as
hypotheses. Here:

* the constants are the paper's: `|B₁|` and `‖ẽ₁‖²` in (a), `‖ẽ_j‖²` in (b) (P16, `PolarConst_53e.lean`);
* `hlog` and `hnpos` are discharged for design (I) from `1/n = h^d` (`log_ratio_iid_53e`);
* `hIτ`, `hIθ` are reduced to the single input of `thm:gdlan`(a), `Δ_n I_n Δ_n → 1` with
  `Δ_n = diag((n/2)^{-1/2}, (κ₁ log n)^{-1/2})`, `κ₁ = |D|‖ẽ₁‖²/(2d(2π)^d)`, through `eff_info_equiv`
  (`info_equiv_of_gdlan_53e`); `I^eff_n(a) = 1/(I_n⁻¹)_{aa}` as in the paper.
* `kappa1_isotropic_53e`: in the isotropic case `ẽ₁² ≡ A₁` (Matérn), `κ₁` equals the boundary constant
  `|D|/(2(2π)^d)·A₁ Vd/d` of the information side (`designs_paper_F5`), so that `σ₁ = ẽ₁` holds in the form the
  library's information theorem uses.

Main results: **`cor_quad_a_iid_paper_53e`**, **`cor_quad_b_paper_53e`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology

namespace MLEJets.PolarR53e

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b

variable {d : ℕ}

/-- `x·y⁻¹ → 1` gives `x ∼ y`. -/
lemma isEquivalent_of_mul_inv_53e {ι : Type*} {l : Filter ι} {x y : ι → ℝ}
    (h : Tendsto (fun i => x i * (y i)⁻¹) l (𝓝 1)) : x ~[l] y :=
  isEquivalent_of_tendsto_one (h.congr fun i => by simp only [Pi.div_apply, div_eq_mul_inv])

/-- **Information asymptotics from `thm:gdlan`(a)**: if `Δ_n I_n Δ_n → 1` with `Δ_n = diag(δ_n)`,
`δ_{n,a}² = c_a(n)⁻¹` eventually, then `I^eff_n(a) = 1/(I_n⁻¹)_{aa} ∼ c_a(n)`. -/
theorem info_equiv_of_gdlan_53e {ι : Type*} {l : Filter ι} {q : ℕ} {I : ι → Matrix (Fin q) (Fin q) ℝ}
    {δ : ι → Fin q → ℝ} (hδ : ∀ i a, 0 < δ i a)
    (hΓ : Tendsto (fun i => diagonal (δ i) * I i * diagonal (δ i)) l (𝓝 1)) (a : Fin q) {c : ι → ℝ}
    (hc : ∀ᶠ i in l, δ i a ^ 2 = (c i)⁻¹) :
    (fun i => 1 / (I i)⁻¹ a a) ~[l] c :=
  isEquivalent_of_mul_inv_53e ((MLEJets.Quad.eff_info_equiv hδ hΓ a).congr' (hc.mono fun i hi => by rw [hi]))

/-- **Design (I), `1/n = h^d`**: `log(1/h)/log n → 1/d` and `log n > 0` eventually. -/
theorem log_ratio_iid_53e {ι : Type*} {l : Filter ι} {h n : ι → ℝ} (hd : 0 < d)
    (hh : Tendsto h l (𝓝[>] 0)) (hn : ∀ i, n i = h i ^ (-(d : ℝ))) :
    Tendsto (fun i => Real.log (1 / h i) / Real.log (n i)) l (𝓝 (1 / (d : ℝ))) ∧
      ∀ᶠ i in l, 0 < Real.log (n i) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : ∀ᶠ i in l, 0 < h i ∧ h i < 1 := hh (Ioo_mem_nhdsGT one_pos)
  have hlogn : ∀ᶠ i in l, Real.log (n i) = -(d : ℝ) * Real.log (h i) ∧ Real.log (h i) < 0 ∧ 0 < h i :=
    hb.mono fun i hi => ⟨by rw [hn, Real.log_rpow hi.1], Real.log_neg hi.1 hi.2, hi.1⟩
  refine ⟨tendsto_const_nhds.congr' (hlogn.mono fun i hi => ?_), hlogn.mono fun i hi => ?_⟩
  · show _ = Real.log (1 / h i) / Real.log (n i)
    rw [hi.1, Real.log_div one_ne_zero hi.2.2.ne', Real.log_one, zero_sub]
    have := hi.2.1.ne
    field_simp
  · rw [hi.1]; nlinarith [hi.2.1]

/-- `κ₁` in the isotropic case equals the boundary constant of the information side: if `ẽ₁² ≡ A₁` on the sphere,
`|D|‖ẽ₁‖²/(2d(2π)^d) = |D|/(2(2π)^d)·(A₁ Vd)/d` with `Vd = d|B₁|` (the limit in `designs_paper_F5`). -/
theorem kappa1_isotropic_53e {e : Fin 2 → Freq d → ℝ} {A : ℝ} (hd : 0 < d)
    (hA : ∀ y ∈ sphere (0 : Freq d) 1, (e 1 y / e 0 y) ^ 2 = A) (Dvol : ℝ) :
    Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) =
      Dvol / (2 * (2 * π) ^ d) * (A * (d * (volume : Measure (Freq d)).real (ball 0 1))) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sphNormSq_isotropic_53e 1 hA, rpow_natCast]
  have : (0 : ℝ) < (2 * π) ^ d := by positivity
  field_simp

/-- **`hIθ` from the boundary information limit** (`designs_paper_F5`, isotropic `ẽ₁`): if
`I^eff_n(θ₁)/log n → |D|/(2(2π)^d)·(A₁Vd)/d` then `I^eff_n(θ₁) ∼ κ₁ log n`, `κ₁ = |D|‖ẽ₁‖²/(2d(2π)^d)`. -/
theorem hItheta_of_designs_53e {e : Fin 2 → Freq d → ℝ} {A Dvol : ℝ} (hd : 0 < d) (hDvol : 0 < Dvol)
    (hA0 : 0 < A) (hA : ∀ y ∈ sphere (0 : Freq d) 1, (e 1 y / e 0 y) ^ 2 = A) {Ieff : ℕ → ℝ}
    (hT : Tendsto (fun n : ℕ => Ieff n / Real.log n) atTop
      (𝓝 (Dvol / (2 * (2 * π) ^ d) * (A * (d * (volume : Measure (Freq d)).real (ball 0 1))) / d))) :
    Ieff ~[atTop] fun n => Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) * Real.log n := by
  have := nontrivial_freq_53e hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hB : 0 < (volume : Measure (Freq d)).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set κ := Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) with hκ
  have hκpos : 0 < κ := by
    rw [hκ, kappa1_isotropic_53e hd hA]; positivity
  rw [← kappa1_isotropic_53e hd hA, ← hκ] at hT
  refine isEquivalent_of_mul_inv_53e ?_
  have h2 := hT.mul_const κ⁻¹
  rw [mul_inv_cancel₀ hκpos.ne'] at h2
  refine h2.congr' ((eventually_gt_atTop 1).mono fun n hn => ?_)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  field_simp


/-- **`cor:quad`(a), design (I), concrete continuous-path estimator, with the paper's constants**
(`J = 1`, `γ₁ = d/2`): the limit `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹Z ~ N(0, κ_χ G⁻¹)`,
`I^eff_n(τ)V_τ ∼ (2π)^d/(|D| eff χ |B₁|)·n/N^d` and `I^eff_n(θ₁)V₁ → 1/(a eff χ)`, where
`I^eff_n(a) = 1/(I_n⁻¹)_{aa}`. Compared with `cor_quad_a_iid_contPath_53b`: `B₁ = |B₁|` and `e₁ = ‖ẽ₁‖²`
(P16); `hlog`, `hnpos` discharged from `1/n = h^d`; `hIτ`, `hIθ` replaced by the input of `thm:gdlan`(a)
(`hΓ`: `Δ_n I_n Δ_n → 1`, `Δ_n = diag((n/2)^{-1/2}, (κ₁ log n)^{-1/2})`, `κ₁ = |D|‖ẽ₁‖²/(2d(2π)^d)`).
Remaining hypotheses beyond the paper's: `hcoup` (design side, `lem:quadcoup`/`lem:quadleak`), `hΓ`. -/
theorem cor_quad_a_iid_paper_53e {f χ : Freq d → ℝ} {b e : Fin 2 → Freq d → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
    {γ : Fin 2 → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγ1 : γ 1 = d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {Ωd : Type*} [MeasurableSpace Ωd] (ν : Measure Ωd) [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μT : ι → (Freq d → ℝ) × Ωd → EuclideanSpace ℝ (Fin 2)}
    (hmT : ∀ i, AEMeasurable (μT i) ((gaussianField (specMeasure_52s f)).prod ν))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (e2 : ι → (Fin d → ℤ) → ℝ)
    (he0 : ∀ i, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), e2 i k ≤ C * h i ^ (d : ℝ))
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i) (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ))
    (hcoup : (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      AsymptoticStats.TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod ν) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (μT i ω - contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0)
    {V0 V1 n : ι → ℝ} {Dvol eff : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff)
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 0)
    (hV1 : ∀ i, V1 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 1)
    (hn : ∀ i, n i = h i ^ (-(d : ℝ)))
    {I : ι → Matrix (Fin 2) (Fin 2) ℝ} {δ : ι → Fin 2 → ℝ} (hδ : ∀ i a, 0 < δ i a)
    (hΓ : Tendsto (fun i => diagonal (δ i) * I i * diagonal (δ i)) l (𝓝 1))
    (hδ0 : ∀ᶠ i in l, δ i 0 ^ 2 = (n i / 2)⁻¹)
    (hδ1 : ∀ᶠ i in l, δ i 1 ^ 2 =
      (Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) * Real.log (n i))⁻¹) :
    (TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (μT i ω) - MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    (fun i => 1 / (I i)⁻¹ 0 0 * V0 i) ~[l]
      (fun i => (2 * π) ^ (d : ℝ) / (Dvol * eff * (volume : Measure (Freq d)).real (ball 0 1)) *
        (n i / (h i ^ (-a)) ^ (d : ℝ))) ∧
    Tendsto (fun i => 1 / (I i)⁻¹ 1 1 * V1 i) l (𝓝 (1 / (a * eff))) := by
  obtain ⟨hlog, hnpos⟩ := log_ratio_iid_53e hd hh hn
  have hIτ := info_equiv_of_gdlan_53e hδ hΓ 0 hδ0
  have hIθ := info_equiv_of_gdlan_53e hδ hΓ 1 (c := fun i =>
    Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) * Real.log (n i)) hδ1
  rw [← e1Const_eq_53e hd hL] at hIθ
  have H := cor_quad_a_iid_contPath_53b HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod ν
    hmT hZ ha0 ha hh e2 he0 he η hη0 hη hcoup hDvol heff hV0 hV1 hIτ hIθ hlog hnpos
  rwa [ballConst_eq_53e hd HC.e0_pos hγ0, volReal_closedBall_eq_ball_53e hd] at H

/-- **`cor:quad`(b) for the concrete estimator, with the paper's constant** `K = 2(d-2γ_j)(2π)^d G_j/(|D| eff χ
‖ẽ_j‖²)` (P16): `(I_n)_{jj}V_j ≤ C₁(2K)(n/N^d)^{1-2γ_j/d}` and `I^eff_n V_j ≥ c'(n/N^d)^{1-2γ_j/d}`. -/
theorem cor_quad_b_paper_53e {J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
    {γR L K₀ : ℝ} {χ : Freq d → ℝ} (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    (hne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀)
    {ι : Type*} {l : Filter ι} {a : ℝ} (ha0 : 0 < a) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (j : Fin (J + 1)) (hj : γ j < d / 2) {Dvol eff Gj : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff) (hGj : 0 < Gj)
    {V : ι → ℝ}
    (hV : ∀ i, V i = L ^ (d : ℝ) / (Dvol * eff) * Gj / contD_53b b χ L K₀ (cutoff_53b a (h i)) j)
    {q : ℕ} {n : ι → ℝ} {I : ι → Matrix (Fin q) (Fin q) ℝ} {Jn : ι → Fin q → ℝ} {C₁ c C cJ : ℝ} (j' : Fin q)
    (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hC : 0 < C) (hcJ : 0 < cJ) (hn : ∀ᶠ i in l, 0 < n i)
    (hIup : ∀ᶠ i in l, I i j' j' ≤ C₁ * n i ^ (1 - 2 * γ j / d))
    (hJ : ∀ i a, 0 < Jn i a)
    (hlow : ∀ i v, c * ∑ a, v a ^ 2 * Jn i a ≤ GaussianLean.Skeleton.LK.quad (I i) v)
    (hdiag : ∀ i a, I i a a ≤ C * Jn i a)
    (hJj : ∀ᶠ i in l, cJ * n i ^ (1 - 2 * γ j / d) ≤ Jn i j') :
    let K := 2 * ((d : ℝ) - 2 * γ j) * (2 * π) ^ (d : ℝ) * Gj / (Dvol * eff * sphNormSq_53e e j)
    (∀ᶠ i in l, I i j' j' * V i ≤ C₁ * (2 * K) * (n i / (h i ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d)) ∧
    (∀ᶠ i in l, c / C * (c * cJ) * (K / 2) * (n i / (h i ^ (-a)) ^ (d : ℝ)) ^ (1 - 2 * γ j / d) ≤
      1 / (I i)⁻¹ j' j' * V i) := by
  intro K
  have H := cor_quad_b_contPath_53b HV he_even hne hχ hcs hχ0 hd hL hK ha0 hh j hj hDvol heff hGj hV j' hC₁ hc hC
    hcJ hn hIup hJ hlow hdiag hJj
  simp only [ejConst_eq_53e hd j hj] at H
  exact H

end MLEJets.PolarR53e
