import Mathlib
import MLEJets.Bridge.CorQuadPaperConst_53e

/-!
# `cor:quad`(a) on design (II) (stratified points), concrete estimator, paper's constants

 proved `prop:quad`(a) for the concrete estimator on design (II) (`prop_quad_a_strat_contPath_53b`) but did
not assemble `cor:quad`(a) there. Here: the limit, `I^eff_n(τ)V_τ ∼ (2π)^d/(|D| eff χ |B₁|)·n/N^d` and
`I^eff_n(θ₁)V₁ → 1/(a eff χ)` on design (II), with the constants `|B₁|`, `‖ẽ₁‖²` (P16),
`log(1/h)/log n → 1/d` from `n ∼ |D|h^{-d}` (`log_inv_h_div_log_n`), and the information asymptotics from the
input of `thm:gdlan`(a) (`hΓ`, for every realization of the design in the paper).

* **`cor_quad_a_strat_paper_53e`**.

Hypotheses beyond the paper's: the design side of `lem:quadcoup`/`lem:quadleak` (II) (`hcoup`, `e2`, `η`, `δ`) and
`hΓ`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology

namespace MLEJets.PolarR53e

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b

variable {d : ℕ}

/-- **`cor:quad`(a), design (II), concrete estimator, paper's constants** (`J = 1`, `γ₁ = d/2`). -/
theorem cor_quad_a_strat_paper_53e {f χ : Freq d → ℝ} {b e : Fin 2 → Freq d → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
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
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d) {h δ : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ : ∃ C, ∀ᶠ i in l, δ i ≤ C * h i ^ MLEJets.Quad.sQ β d *
      (1 + Real.log (1 / h i)) ^ (if 2 * β - d = 2 then 1 else 0))
    (e2 : ι → (Fin d → ℤ) → ℝ) (he0 : ∀ i, ∀ k ∈ KNh_53b d L K₀ a (h i), 0 ≤ e2 i k)
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KNh_53b d L K₀ a (h i),
      e2 i k ≤ C * h i ^ (d : ℝ) * (min 1 (h i ^ 2 * ‖freqPt L k‖ ^ 2) + h i ^ 2 + δ i))
    (η : ι → ℝ) (hη0 : ∀ i, 0 ≤ η i)
    (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ) * (h i ^ 2 * (h i ^ (-a)) ^ 2 + h i ^ 2 + δ i))
    (hcoup : (∀ j, Tendsto (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) j ^ (-(1 / 2 : ℝ)) *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - γ j) * e2 i k) l (𝓝 0) ∧
        Tendsto (fun i => η i * (contD_53b b χ L K₀ (cutoff_53b a (h i)) j)⁻¹ *
          ∑ k ∈ KNh_53b d L K₀ a (h i), ‖freqPt L k‖ ^ (2 * β - 2 * γ j)) l (𝓝 0)) →
      AsymptoticStats.TendstoInProb (fun _ => (gaussianField (specMeasure_52s f)).prod ν) l
        (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
          (μT i ω - contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h i)) ω.1)) 0)
    {V0 V1 n : ι → ℝ} {Dvol eff : ℝ} (hDvol : 0 < Dvol) (heff : 0 < eff)
    (hV0 : ∀ i, V0 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 0)
    (hV1 : ∀ i, V1 i = L ^ (d : ℝ) / (Dvol * eff) * 1 / contD_53b b χ L K₀ (cutoff_53b a (h i)) 1)
    (hn : Tendsto n l atTop) (hnh : Tendsto (fun i => h i ^ (-(d : ℝ)) / (n i / Dvol)) l (𝓝 1))
    {I : ι → Matrix (Fin 2) (Fin 2) ℝ} {δI : ι → Fin 2 → ℝ} (hδI : ∀ i a, 0 < δI i a)
    (hΓ : Tendsto (fun i => diagonal (δI i) * I i * diagonal (δI i)) l (𝓝 1))
    (hδ0' : ∀ᶠ i in l, δI i 0 ^ 2 = (n i / 2)⁻¹)
    (hδ1' : ∀ᶠ i in l, δI i 1 ^ 2 =
      (Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) * Real.log (n i))⁻¹) :
    (TendstoInDistribution (fun i ω => MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h i)))
        (MLEJets.Quad.vartheta (μT i ω) - MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    (fun i => 1 / (I i)⁻¹ 0 0 * V0 i) ~[l]
      (fun i => (2 * π) ^ (d : ℝ) / (Dvol * eff * (volume : Measure (Freq d)).real (ball 0 1)) *
        (n i / (h i ^ (-a)) ^ (d : ℝ))) ∧
    Tendsto (fun i => 1 / (I i)⁻¹ 1 1 * V1 i) l (𝓝 (1 / (a * eff))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 ≤ β := by linarith
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    linarith
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hlimit := prop_quad_a_strat_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK
    hYcont hm hmod ν hmT hZ ha0 ha hh hδ0 hδ e2 he0 he η hη0 hη hcoup
  have hB1 : 0 < ballConst_53b e γ :=
    integral_profC_sq_pos_52s HV HC.e_even hd 0 (by rw [hγ0]; linarith) (HC.e_ne 0)
  have hX : 0 < (L / (2 * π)) ^ (d : ℝ) := by positivity
  have hC1 := bdConst_pos_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK (K₀ := K₀) HC.e_ne 1 hγ1
  have he1 : 0 < e1Const_53b d L e := by unfold e1Const_53b; positivity
  have hhb : ∀ᶠ i in l, 0 < h i ∧ h i < 1 := hh (Ioo_mem_nhdsGT one_pos)
  have hD0 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 0) ~[l] fun i =>
      1 / 2 * ((d : ℝ) * ballConst_53b e γ) * (L / (2 * π)) ^ (d : ℝ) * (h i ^ (-a)) ^ ((d : ℝ) - 2 * 0) /
        ((d : ℝ) - 2 * 0) :=
    (contD_zero_equiv_53b HV HC.e_even HC.e_ne hχC hsC hχ0' hd hL hK (b := b) (K₀ := K₀) ha0
      hh).congr_right (Eventually.of_forall fun i => by simp only [rpow_natCast, ballConst_53b])
  have hD1 : (fun i => contD_53b b χ L K₀ (cutoff_53b a (h i)) 1) ~[l] fun i =>
      1 / 2 * e1Const_53b d L e * (L / (2 * π)) ^ (d : ℝ) * Real.log (h i ^ (-a)) :=
    (contD_boundary_equiv_53b HD HV HC.e_even hχC hsC hχ0' hd hL hK HC.e_ne 1 hγ1 ha0
      hh).congr_right (Eventually.of_forall fun i => by
        unfold e1Const_53b
        field_simp)
  have hIτ := info_equiv_of_gdlan_53e hδI hΓ 0 hδ0'
  have hIθ := info_equiv_of_gdlan_53e hδI hΓ 1 (c := fun i =>
    Dvol * sphNormSq_53e e 1 / (2 * d * (2 * π) ^ (d : ℝ)) * Real.log (n i)) hδ1'
  rw [← e1Const_eq_53e hd hL] at hIθ
  have hlog := MLEJets.Quad.log_inv_h_div_log_n hdR hDvol (hhb.mono fun i hi => hi.1) hn hnh
  have hnpos : ∀ᶠ i in l, 0 < Real.log (n i) :=
    (Real.tendsto_log_atTop.comp hn).eventually_gt_atTop 0
  have H := MLEJets.Quad.cor_quad_a hlimit hdR ha0 hB1 he1 hL hDvol heff hhb (fun i => rfl) hD0 hD1 hV0 hV1
    hIτ hIθ hlog hnpos
  rwa [ballConst_eq_53e hd HC.e0_pos hγ0, volReal_closedBall_eq_ball_53e hd] at H

end MLEJets.PolarR53e
