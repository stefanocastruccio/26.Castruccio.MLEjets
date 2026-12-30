import MLEJets.Bridge.P3InfoFoldedEnv
import MLEJets.Bridge.P3InfoS
import MLEJets.Bridge.P1CorVerifyGridEnv

/-!
# `thm:nugget`: the folded density with noise

Paper: `supp/part2.tex` l.12 (`sec:pb-grid`). The grid data with measurement error have the folded density
`g_h = f_h + σ_ε²(h/2π)^d` on `C_h`.

* `specCov_white_56d`: `Σ[(h/2π)^d1_{C_h}] = I` at the points of a grid of mesh `h`;
* `gridHyp_add_56d`, `gridGrad_add_56d`: `g_h` satisfies (i)–(iv) of `sec:taper` and the hypotheses of `lem:pc-facts`;
* `info_sym_56d`: `lem:pc-info` for a periodic density `F_h` and symbols `s_a`, information written as a trace.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel
open scoped RealInnerProductSpace

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `(h/2π)^d`, the folded density of white noise of variance `1`. -/
def kap_56d (d : ℕ) (h : ℝ) : ℝ := (h / (2 * π)) ^ d

lemma kap_pos_56d {h : ℝ} (hh : 0 < h) : 0 < kap_56d d h := by unfold kap_56d; positivity

lemma vol_ccell_56d {h : ℝ} (hh : 0 < h) : volume.real (Ch h : Set E) = (2 * π / h) ^ d := by
  have h1 := setIntegral_Ch_eq_ccell (d := d) h (fun _ => (1 : ℝ))
  rw [setIntegral_const, setIntegral_const] at h1
  simp only [smul_eq_mul, mul_one] at h1
  rw [h1, measureReal_def, show (ccell h : Set (Fin d → ℝ)) = gridCube h 0 from ?_, volume_gridCube (by simp; positivity)]
  · congr 1; ring
  · ext y
    rw [mem_gridCube (by simp; positivity)]
    simp only [sub_zero, one_mul]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    rfl

/-- `∫_{C_h}cos⟨ω, hz⟩dω = 0` for `z ∈ ℤ^d`, `z ≠ 0`. -/
lemma cell_cos_56d {h : ℝ} (hh : 0 < h) {z : Fin d → ℤ} (hz : z ≠ 0) :
    ∫ ω in (Ch h : Set E), Real.cos (∑ k, ω k * (h * z k)) = 0 := by
  rw [setIntegral_Ch_eq_ccell (d := d) h (fun ω : E => Real.cos (∑ k, ω k * (h * z k)))]
  have hset : (ccell h : Set (Fin d → ℝ)) = Set.pi univ fun _ => Icc (-(π / h)) (π / h) := by
    ext y; simp only [ccell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    exact ⟨fun hy i => abs_le.1 (hy i), fun hy i => abs_le.2 (hy i)⟩
  have hre : ∀ y : Fin d → ℝ, Real.cos (∑ k, (WithLp.toLp 2 y : E) k * (h * z k)) =
      (∏ k, Complex.exp (((h * z k * y k : ℝ) : ℂ) * Complex.I)).re := fun y => by
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re]
    congr 1; exact Finset.sum_congr rfl fun k _ => by simp only []; ring
  simp only [hre]
  rw [hset]
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (Set.pi univ fun _ => Icc (-(π / h)) (π / h)) =
      Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc (-(π / h)) (π / h)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hmeas]
  have hint : Integrable (fun y : Fin d → ℝ => ∏ k, Complex.exp (((h * z k * y k : ℝ) : ℂ) * Complex.I))
      (Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc (-(π / h)) (π / h))) := by
    refine Integrable.fintype_prod (f := fun k t => Complex.exp (((h * z k * t : ℝ) : ℂ) * Complex.I)) fun k => ?_
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have h2 := integral_re hint
  simp only [RCLike.re_eq_complex_re] at h2
  rw [h2, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun k t => Complex.exp (((h * z k * t : ℝ) : ℂ) * Complex.I))]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
  have hk' : (z k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hzero : ∫ t in Icc (-(π / h)) (π / h), Complex.exp (((h * z k * t : ℝ) : ℂ) * Complex.I) = 0 := by
    have hc : (((h * z k : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast mul_ne_zero hh.ne' hk') Complex.I_ne_zero
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by have : 0 < π / h := by positivity
                                                                            linarith)]
    have e : ∀ t : ℝ, Complex.exp (((h * z k * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((h * z k : ℝ) : ℂ) * Complex.I) * t) := fun t => by congr 1; push_cast; ring
    simp only [e]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    have e1 : (((h * z k : ℝ) : ℂ) * Complex.I) * ((π / h : ℝ) : ℂ) =
        (((h * z k : ℝ) : ℂ) * Complex.I) * ((-(π / h) : ℝ) : ℂ) + (z k : ℂ) * (2 * π * Complex.I) := by
      have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      push_cast; field_simp; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
  rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero]; simp

/-- **`Σ[(h/2π)^d1_{C_h}] = I`** at distinct points of a grid of mesh `h`. -/
theorem specCov_white_56d {n : ℕ} {h : ℝ} (hh : 0 < h) {m : Fin n → Fin d → ℤ} (hm : Function.Injective m) :
    specCov volume (fun i => h • zE (m i)) ((Ch h : Set E).indicator fun _ => kap_56d d h) = 1 := by
  ext i j
  have e : ∀ ω : E, Real.cos ⟪ω, h • zE (m i) - h • zE (m j)⟫ * (Ch h : Set E).indicator (fun _ => kap_56d d h) ω =
      (Ch h : Set E).indicator (fun ω => kap_56d d h * Real.cos (∑ k, ω k * (h * ((m i - m j) k : ℤ)))) ω := fun ω => by
    have e1 : ⟪ω, h • zE (m i) - h • zE (m j)⟫ = ∑ k, ω k * (h * ((m i - m j) k : ℤ)) := by
      rw [inner_sub_right, inner_smul_zE, inner_smul_zE, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [intVec]; ring
    by_cases hω : ω ∈ (Ch h : Set E)
    · rw [indicator_of_mem hω, indicator_of_mem hω, e1, mul_comm]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  simp only [specCov, of_apply, e]
  rw [integral_indicator (measurableSet_Ch h), integral_const_mul]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, Real.cos_zero, one_apply_eq]
    rw [setIntegral_const, vol_ccell_56d hh, smul_eq_mul, mul_one, kap_56d, ← mul_pow]
    rw [show h / (2 * π) * (2 * π / h) = 1 by field_simp, one_pow]
  · rw [cell_cos_56d hh (sub_ne_zero.2 fun h' => hij (hm h')), mul_zero, one_apply_ne hij]

/-- **`g_h` satisfies (i)–(iv) of `sec:taper`.** -/
theorem gridHyp_add_56d {F : ℝ → E → ℝ} {β Cf c0 CI : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hint : ∀ h, 0 < h → h ≤ 1 → IntegrableOn (F h) (Ch h)) {σ : ℝ} (hσ : 0 < σ) :
    GridHyp (fun h ω => F h ω + σ * kap_56d d |h|) β Cf c0 (CI + σ) := by
  have hC1 := (hF.ratio 1 one_pos le_rfl).one_le_Cf
  refine ⟨hF.beta_nonneg, fun h hh hh1 => ?_, hF.c0_pos, fun h hh hh1 ω hω => ?_, fun h hh hh1 => ?_⟩
  · have hk := kap_pos_56d (d := d) hh
    have hr := hF.ratio h hh hh1
    rw [abs_of_pos hh]
    refine ⟨fun ω => by have := hr.pos ω; positivity, hr.meas.add_const _, hr.Mf_nonneg, fun ω ξ => ?_⟩
    have h1 := hr.ratio ω ξ
    have h2 : 1 ≤ Cf * (1 + ‖ω - ξ‖) ^ (2 * β) := by
      have : 1 ≤ (1 + ‖ω - ξ‖) ^ (2 * β) :=
        Real.one_le_rpow (by linarith [norm_nonneg (ω - ξ)]) (by linarith [hF.beta_nonneg])
      nlinarith
    have h3 : σ * kap_56d d h ≤ Cf * (1 + ‖ω - ξ‖) ^ (2 * β) * (σ * kap_56d d h) := le_mul_of_one_le_left (by positivity) h2
    rw [mul_add]; linarith
  · have hk := kap_pos_56d (d := d) hh
    rw [abs_of_pos hh]
    have := hF.lower h hh hh1 ω hω
    have : 0 < σ * kap_56d d h := by positivity
    linarith
  · rw [abs_of_pos hh]
    have hfin : volume (Ch h : Set E) ≠ ⊤ := by
      intro h0
      have := vol_ccell_56d (d := d) hh
      rw [measureReal_def, h0] at this
      simp at this
      have : 0 < (2 * π / h) ^ d := by positivity
      simp_all
    rw [integral_add (hint h hh hh1) (integrableOn_const hfin), setIntegral_const, vol_ccell_56d hh, smul_eq_mul]
    have e : (2 * π / h) ^ d * (σ * kap_56d d h) = σ := by
      rw [kap_56d, mul_left_comm, ← mul_pow, show 2 * π / h * (h / (2 * π)) = 1 by field_simp, one_pow, mul_one]
    rw [e]; linarith [hF.intC h hh hh1]

/-- **`g_h` satisfies the hypotheses of `lem:pc-facts`**, `∇log g_h = (f_h/g_h)∇log f_h`. -/
theorem pcFacts_add_56d {F : ℝ → E → ℝ} {CF Mx Cg : ℝ} (hF : P3PcFactsHyp F CF Mx Cg) (hCF : 1 ≤ CF) (hMx : 0 ≤ Mx)
    {σ : ℝ} (hσ : 0 < σ) : P3PcFactsHyp (fun h ω => F h ω + σ * kap_56d d |h|) CF Mx Cg := by
  have hk : ∀ h : ℝ, 0 < h → 0 < σ * kap_56d d |h| := fun h hh => mul_pos hσ (kap_pos_56d (abs_pos.2 hh.ne'))
  refine ⟨hF.CF_nonneg, fun h hh ω => add_pos (hF.pos h hh ω) (hk h hh), fun h => (hF.meas h).add_const _,
    fun h hh hh1 ω ζ => ?_, ⟨fun h hh => (hF.grad.diff h hh).add_const _, fun h hh ω => ?_⟩⟩
  · have h1 := hF.ratio h hh hh1 ω ζ
    have h2 : 1 ≤ CF * (1 + ‖ζ‖) ^ Mx := by
      have : 1 ≤ (1 + ‖ζ‖) ^ Mx := Real.one_le_rpow (by linarith [norm_nonneg ζ]) hMx
      nlinarith
    have h3 := le_mul_of_one_le_left (hk h hh).le h2
    rw [mul_add]; linarith
  · have hp := hF.pos h hh ω
    have hd := (hF.grad.diff h hh ω).hasFDerivAt
    have hg := hF.grad.grad h hh ω
    have e1 : fderiv ℝ (fun x => Real.log (F h x)) ω = (F h ω)⁻¹ • fderiv ℝ (F h) ω := (hd.log hp.ne').fderiv
    have e2 : fderiv ℝ (fun x => Real.log (F h x + σ * kap_56d d |h|)) ω =
        (F h ω + σ * kap_56d d |h|)⁻¹ • fderiv ℝ (F h) ω :=
      ((hd.add_const _).log (add_pos hp (hk h hh)).ne').fderiv
    rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg hp.le] at hg
    rw [e2, norm_smul, norm_inv, Real.norm_of_nonneg (add_pos hp (hk h hh)).le]
    refine le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hp ?_) (norm_nonneg _)) hg
    linarith [hk h hh]

end MLEJets.Bridge
end
