import Mathlib
import MLEJets.Bridge.HcoupContPath_53e
import MLEJets.Bridge.CorQuadPaperConst_53e

/-!
# `cor:quad`(a), design (I), for the quadrature estimator `μ̂^T` itself

`cor_quad_a_iid_paper_53e` holds for any `μT` satisfying `hcoup`. Here `μT` is the **quadrature estimator**
`μ̂^T_N = quadMuHat_53e` built from errors `E_k = X^T_k - X_k` on `field × design`, and `hcoup` is discharged by
`hcoup_contPath_53e` (all estimator-side inputs proved). The remaining hypotheses are:

* the **design-side inputs** of `lem:quadleak` (I): measurability of `E_k`, square integrability of `E_k` and
  `X_kE_k`, the cross-term bound `E|Σ_k c_k conj(X_k)E_k|² ≤ η_N Σ_k|c_k|²v_k`, and the orders
  `e_k² = E|E_k|² ≤ Ch^d`, `η_N ≤ Ch^d` (`he`, `hη`);
* the input of `thm:gdlan`(a), `Δ_n I_n Δ_n → 1` (`hΓ`).

* **`cor_quad_a_iid_quad_53e`**.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology ComplexConjugate

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e

variable {d : ℕ}

/-- The quadrature estimator is measurable on `field × design` when the errors are. -/
lemma aemeasurable_quadMuHat_53e {J : ℕ} {b : Fin (J + 1) → Freq d → ℝ} {χ : Freq d → ℝ} {L K₀ : ℝ}
    {Y' : Freq d → (Freq d → ℝ) → ℝ} {Ωd : Type*} [MeasurableSpace Ωd] {P : Measure ((Freq d → ℝ) × Ωd)}
    (Ek : (Fin d → ℤ) → (Freq d → ℝ) × Ωd → ℂ) (N : ℕ)
    (hX : ∀ k, AEStronglyMeasurable (fun ω : (Freq d → ℝ) × Ωd => pathCoeff_52s volume χ Y' (freqPt L k) ω.1) P)
    (hE : ∀ k ∈ KN_52s d L K₀ N, AEStronglyMeasurable (Ek k) P) :
    AEMeasurable (quadMuHat_53e b χ L K₀ Y' Ek N) P := by
  have hsum : AEStronglyMeasurable (fun ω => ∑ k ∈ KN_52s d L K₀ N,
      (Complex.normSq (pathCoeff_52s volume χ Y' (freqPt L k) ω.1 + Ek k ω) / contB0_52s (b 0) χ (2 * π / L) k) •
        contReg_52s b χ (2 * π / L) k) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
      ((Complex.continuous_normSq.div_const _).smul continuous_const).comp_aestronglyMeasurable
        ((hX k).add (hE k hk))
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec continuous_id)).comp_aestronglyMeasurable
    hsum |>.aemeasurable

/-- **`cor:quad`(a), design (I), for the quadrature estimator** (`J = 1`, `γ₁ = d/2`), paper's constants:
`D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹Z ~ N(0, κ_χ G⁻¹)`, `I^eff_n(τ)V_τ ∼ (2π)^d/(|D| eff χ |B₁|)·n/N^d`,
`I^eff_n(θ₁)V₁ → 1/(a eff χ)`, for `ϑ̂^T` computed from `μ̂^T = quadMuHat_53e`. Hypotheses beyond the paper's:
the design-side inputs of `lem:quadleak` (I) and the input `hΓ` of `thm:gdlan`(a). -/
theorem cor_quad_a_iid_quad_53e {f χ : Freq d → ℝ} {b e : Fin 2 → Freq d → ℝ} {μ : Fin 2 → ℝ} {β : ℝ}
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
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹)) P')
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d) {h : ι → ℝ} (hh : Tendsto h l (𝓝[>] 0))
    -- the quadrature errors `E_k = X^T_k - X_k` and the design-side inputs of `lem:quadleak` (I)
    (E : ι → (Fin d → ℤ) → (Freq d → ℝ) × Ωd → ℂ) (η : ι → ℝ)
    (hEm : ∀ i, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
      AEStronglyMeasurable (E i k) ((gaussianField (specMeasure_52s f)).prod ν))
    (hEi : ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
      Integrable (fun ω => ‖E i k ω‖ ^ 2) ((gaussianField (specMeasure_52s f)).prod ν))
    (hXEi : ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
      Integrable (fun ω => ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1 * E i k ω‖ ^ 2)
        ((gaussianField (specMeasure_52s f)).prod ν))
    (hη0 : ∀ i, 0 ≤ η i)
    (hcross : ∀ᶠ i in l, ∀ c : (Fin d → ℤ) → ℂ,
      ∫ ω, ‖∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
        c k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω.1) * E i k ω‖ ^ 2
          ∂((gaussianField (specMeasure_52s f)).prod ν) ≤
      η i * ∑ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)), ‖c k‖ ^ 2 *
        ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω.1‖ ^ 2 ∂((gaussianField (specMeasure_52s f)).prod ν))
    (he : ∃ C, ∀ᶠ i in l, ∀ k ∈ KN_52s d L K₀ (cutoff_53b a (h i)),
      ∫ ω, ‖E i k ω‖ ^ 2 ∂((gaussianField (specMeasure_52s f)).prod ν) ≤ C * h i ^ (d : ℝ))
    (hη : ∃ C, ∀ᶠ i in l, η i ≤ C * h i ^ (d : ℝ))
    -- variances, sample size, information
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
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (E i) (cutoff_53b a (h i)) ω) -
          MLEJets.Quad.vartheta (toLp 2 μ))) l
      (fun ω => (μ 0)⁻¹ • Z ω) (fun _ => (gaussianField (specMeasure_52s f)).prod ν) P' ∧
      HasLaw (fun ω => (μ 0)⁻¹ • Z ω) (multivariateGaussian 0 (kappaChi_53b L χ • (GcContBd_52y e γ)⁻¹)) P') ∧
    (fun i => 1 / (I i)⁻¹ 0 0 * V0 i) ~[l]
      (fun i => (2 * π) ^ (d : ℝ) / (Dvol * eff * (volume : Measure (Freq d)).real (ball 0 1)) *
        (n i / (h i ^ (-a)) ^ (d : ℝ))) ∧
    Tendsto (fun i => 1 / (I i)⁻¹ 1 1 * V1 i) l (𝓝 (1 / (a * eff))) := by
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hmono : StrictMono γ := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, hγ0, hγ1]
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hγle : ∀ j, γ j ≤ d / 2 := fun j => by
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hγ0]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    · simp only [Fin.mk_one, Fin.isValue, hγ1]; exact le_rfl
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have hχc : Continuous χ := hχ.smooth.continuous
  have hχi : Integrable χ volume := hχc.integrable_of_hasCompactSupport hχ.compact
  have hX : ∀ k, AEStronglyMeasurable
      (fun ω : (Freq d → ℝ) × Ωd => pathCoeff_52s volume χ Y' (freqPt L k) ω.1)
      ((gaussianField (specMeasure_52s f)).prod ν) := fun k =>
    ((stronglyMeasurable_pathCoeff_53e hYcont hm hχc.measurable (freqPt L k)).comp_measurable
      measurable_fst).aestronglyMeasurable
  obtain ⟨Ce, hCe⟩ := he
  have hcoup := hcoup_contPath_53e HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hχi hχc.measurable hL hK heven
    hYcont hm hmod ν ha0 hh E η (Eventually.of_forall hEm) hEi hXEi (Eventually.of_forall hη0) hcross
    (fun i k => ∫ ω, ‖E i k ω‖ ^ 2 ∂((gaussianField (specMeasure_52s f)).prod ν)) (fun _ _ => rfl)
  exact cor_quad_a_iid_paper_53e HC HAB hd hβd hγ0 hγ1 hγR heven hχ hχ0 hbox hL hK hYcont hm hmod ν
    (fun i => aemeasurable_quadMuHat_53e (E i) _ hX (hEm i)) hZ ha0 ha hh
    (fun i k => ∫ ω, ‖E i k ω‖ ^ 2 ∂((gaussianField (specMeasure_52s f)).prod ν))
    (fun i k _ => integral_nonneg fun _ => sq_nonneg _) ⟨Ce, hCe⟩ η hη0 hη hcoup hDvol heff hV0 hV1 hn hδ hΓ
    hδ0 hδ1

end MLEJets.QuadCoupR53e
