import Mathlib
import GaussianLean.Traces.GramLoewner
import GaussianLean.Lattice.FoldingCells
import GaussianLean.Poisson.Torus

/-!
# Grid covariance matrices are ordered by their folded densities

For points `t_i` on the grid `hℤ^d` (more generally, whenever `⟨(2π/h)q, t_i⟩ ∈ 2πℤ` for all `q ∈ ℤ^d`), the
quadratic form `bᵀΣ[g]b = ∫ g |b̂|²` only sees the folded density `g_h = ∑_q g(· + 2πq/h)`, since `|b̂|²` is
`(2π/h)ℤ^d`-periodic (the identity `eq:form` of the MLE-jets paper, `bᵀΣ[g]b = ∫_{C_h} g_h |b̂|²`). We prove the
consequence used in `lem:far-brackets`(ii):

* `lintegral_comp_smul_eq_cube`: unfolding `∫ G(a x) dx = ∫_{[0,1]^d} ∑_q G(a(x + q)) dx` for nonnegative `G`
  (from `Poisson.lintegral_eq_tsum_cube`);
* `integral_mul_periodic_le_of_foldSum_le`: if `g_{1,h} ≤ c g_{2,h}` pointwise and `F ≥ 0` is bounded, measurable and
  `(2π/h)ℤ^d`-periodic, then `∫ g₁F ≤ c ∫ g₂F`;
* `covMat_posSemidef_of_foldSum_le`: hence `c Σ[g₂] - Σ[g₁] ≥ 0` for every design on the grid;
* `summable_fold_of_le`: the folded series of `0 ≤ g ≤ C(1+|η|_∞)^{-s}`, `s > d`, converges at every `ω`;
* `grid_pairing_mem`: grid points `t_i = h m_i` satisfy the periodicity hypothesis for the dot product.
-/

open MeasureTheory Real Finset Matrix
open scoped InnerProductSpace

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

lemma zvec_eq_intVec (q : Fin d → ℤ) : Poisson.zvec q = intVec q := rfl

lemma finrank_fin_fun_real : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ

/-- `∫ G = a^d ∫ G(a x) dx` on `ℝ^d`, `a > 0`. -/
lemma integral_eq_pow_mul_integral_comp_smul {G : (Fin d → ℝ) → ℝ} {a : ℝ} (ha : 0 < a) :
    ∫ ω, G ω = a ^ d * ∫ x, G (a • x) := by
  rw [Measure.integral_comp_smul (μ := volume) G a, finrank_fin_fun_real, smul_eq_mul, ← mul_assoc,
    abs_of_pos (inv_pos.2 (pow_pos ha d)), mul_inv_cancel₀ (pow_pos ha d).ne', one_mul]

/-- **Unfolding** a nonnegative integrand over the lattice `aℤ^d`. -/
theorem lintegral_comp_smul_eq_cube {a : ℝ} {g F : (Fin d → ℝ) → ℝ} (hg : Measurable g) (hF : Measurable F)
    (hg0 : ∀ ω, 0 ≤ g ω) (hF0 : ∀ ω, 0 ≤ F ω)
    (hper : ∀ ω (q : Fin d → ℤ), F (ω + a • intVec q) = F ω)
    (hsum : ∀ ω, Summable fun q : Fin d → ℤ => g (ω + a • intVec q)) :
    ∫⁻ x, ENNReal.ofReal (g (a • x) * F (a • x)) =
      ∫⁻ x in Poisson.cube01 (Fin d),
        ENNReal.ofReal ((∑' q : Fin d → ℤ, g (a • x + a • intVec q)) * F (a • x)) := by
  rw [Poisson.lintegral_eq_tsum_cube (fun x => ENNReal.ofReal (g (a • x) * F (a • x)))]
  have hT := lintegral_tsum (μ := volume.restrict (Poisson.cube01 (Fin d)))
    (f := fun (q : Fin d → ℤ) (x : Fin d → ℝ) =>
      ENNReal.ofReal (g (a • (Poisson.zvec q + x)) * F (a • (Poisson.zvec q + x))))
    fun q => (ENNReal.measurable_ofReal.comp
      ((hg.comp (by fun_prop)).mul (hF.comp (by fun_prop)))).aemeasurable
  rw [← hT]
  refine setLIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (hg0 _) (hF0 _))
    ((hsum _).mul_right _)]
  refine tsum_congr fun q => ?_
  have e : a • (Poisson.zvec q + x) = a • x + a • intVec q := by
    rw [smul_add, add_comm, zvec_eq_intVec]
  rw [e, hper]

/-- **Folded order gives order of periodic integrals**: if `g_{1,h} ≤ c g_{2,h}` pointwise, then
`∫ g₁F ≤ c ∫ g₂F` for every bounded measurable `(2π/h)ℤ^d`-periodic `F ≥ 0`. -/
theorem integral_mul_periodic_le_of_foldSum_le {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    {g₁ g₂ F : (Fin d → ℝ) → ℝ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) (hg₁0 : ∀ ω, 0 ≤ g₁ ω) (hg₂0 : ∀ ω, 0 ≤ g₂ ω)
    (hF : Measurable F) {K : ℝ} (hFK : ∀ ω, |F ω| ≤ K) (hF0 : ∀ ω, 0 ≤ F ω)
    (hper : ∀ ω (q : Fin d → ℤ), F (ω + (2 * π / h) • intVec q) = F ω)
    (hsum₁ : ∀ ω, Summable fun q : Fin d → ℤ => g₁ (ω + (2 * π / h) • intVec q))
    (hsum₂ : ∀ ω, Summable fun q : Fin d → ℤ => g₂ (ω + (2 * π / h) • intVec q))
    (hfold : ∀ ω, foldSum h g₁ ω ≤ c * foldSum h g₂ ω) :
    ∫ ω, g₁ ω * F ω ≤ c * ∫ ω, g₂ ω * F ω := by
  set a := 2 * π / h
  have ha : 0 < a := by positivity
  have hint : ∀ {g : (Fin d → ℝ) → ℝ}, Integrable g → Integrable fun x : Fin d → ℝ => g (a • x) * F (a • x) :=
    fun hg => ((hg.mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hFK ω)).comp_smul ha.ne')
  have hnn : ∀ {g : (Fin d → ℝ) → ℝ}, (∀ ω, 0 ≤ g ω) →
      0 ≤ᵐ[volume] fun x : Fin d → ℝ => g (a • x) * F (a • x) :=
    fun hg0 => Filter.Eventually.of_forall fun x => mul_nonneg (hg0 _) (hF0 _)
  rw [integral_eq_pow_mul_integral_comp_smul (G := fun ω => g₁ ω * F ω) ha,
    integral_eq_pow_mul_integral_comp_smul (G := fun ω => g₂ ω * F ω) ha]
  have key : ∫ x, g₁ (a • x) * F (a • x) ≤ c * ∫ x, g₂ (a • x) * F (a • x) := by
    have i₂ : 0 ≤ ∫ x, g₂ (a • x) * F (a • x) := integral_nonneg fun x => mul_nonneg (hg₂0 _) (hF0 _)
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc i₂), ENNReal.ofReal_mul hc,
      ofReal_integral_eq_lintegral_ofReal (hint hg₁) (hnn hg₁0),
      ofReal_integral_eq_lintegral_ofReal (hint hg₂) (hnn hg₂0),
      lintegral_comp_smul_eq_cube hm₁ hF hg₁0 hF0 hper hsum₁,
      lintegral_comp_smul_eq_cube hm₂ hF hg₂0 hF0 hper hsum₂,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun x _ => ?_
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hfold (a • x)
    simp only [foldSum] at h1
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (hF0 _)
  have hpow : 0 ≤ a ^ d := by positivity
  calc a ^ d * ∫ x, g₁ (a • x) * F (a • x) ≤ a ^ d * (c * ∫ x, g₂ (a • x) * F (a • x)) :=
        mul_le_mul_of_nonneg_left key hpow
    _ = c * (a ^ d * ∫ x, g₂ (a • x) * F (a • x)) := by ring

section Gram

variable (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) {ι : Type*} [Fintype ι] (t : ι → Fin d → ℝ)

/-- `|b̂|²` is periodic under the dual lattice of the design. -/
lemma bhatSq_periodic {h : ℝ}
    (hB : ∀ i (q : Fin d → ℤ), ∃ k : ℤ, B ((2 * π / h) • intVec q) (t i) = k * (2 * π))
    (b : ι → ℝ) (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    bhatSq B t b (ω + (2 * π / h) • intVec q) = bhatSq B t b ω := by
  have hc : ∀ i, cos (B (ω + (2 * π / h) • intVec q) (t i)) = cos (B ω (t i)) := fun i => by
    obtain ⟨k, hk⟩ := hB i q
    rw [map_add]
    show cos (B ω (t i) + B ((2 * π / h) • intVec q) (t i)) = _
    rw [hk, Real.cos_add_int_mul_two_pi]
  have hs : ∀ i, sin (B (ω + (2 * π / h) • intVec q) (t i)) = sin (B ω (t i)) := fun i => by
    obtain ⟨k, hk⟩ := hB i q
    rw [map_add]
    show sin (B ω (t i) + B ((2 * π / h) • intVec q) (t i)) = _
    rw [hk, Real.sin_add_int_mul_two_pi]
  simp only [bhatSq, hc, hs]

/-- **Grid covariance matrices are ordered by their folded densities**: for a design with
`⟨(2π/h)q, t_i⟩ ∈ 2πℤ` (e.g. `t_i ∈ hℤ^d`), `g_{1,h} ≤ c g_{2,h}` gives `c Σ[g₂] - Σ[g₁] ≥ 0`. -/
theorem covMat_posSemidef_of_foldSum_le {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (hB : ∀ i (q : Fin d → ℤ), ∃ k : ℤ, B ((2 * π / h) • intVec q) (t i) = k * (2 * π))
    {g₁ g₂ : (Fin d → ℝ) → ℝ} (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) (hg₁0 : ∀ ω, 0 ≤ g₁ ω) (hg₂0 : ∀ ω, 0 ≤ g₂ ω)
    (hsum₁ : ∀ ω, Summable fun q : Fin d → ℤ => g₁ (ω + (2 * π / h) • intVec q))
    (hsum₂ : ∀ ω, Summable fun q : Fin d → ℤ => g₂ (ω + (2 * π / h) • intVec q))
    (hfold : ∀ ω, foldSum h g₁ ω ≤ c * foldSum h g₂ ω) :
    (c • covMat volume B t g₂ - covMat volume B t g₁).PosSemidef :=
  covMat_posSemidef_of_form_le volume B t hg₁ hg₂ c fun b =>
    integral_mul_periodic_le_of_foldSum_le hh hc hg₁ hg₂ hm₁ hm₂ hg₁0 hg₂0
      (continuous_bhatSq B t b).measurable (fun ω => by
        rw [abs_of_nonneg (bhatSq_nonneg B t b ω)]; exact bhatSq_le B t b ω)
      (bhatSq_nonneg B t b) (bhatSq_periodic B t hB b) hsum₁ hsum₂ hfold

/-- Grid points `t_i = h m_i` satisfy the periodicity hypothesis for the dot product. -/
lemma grid_pairing_mem {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    (m : ι → Fin d → ℤ) (ht : ∀ i, t i = h • intVec (m i)) (i : ι) (q : Fin d → ℤ) :
    ∃ k : ℤ, B ((2 * π / h) • intVec q) (t i) = k * (2 * π) := by
  refine ⟨∑ j, q j * m i j, ?_⟩
  rw [hBdot, ht]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, intVec]
  field_simp

end Gram

/-- The folded series of `0 ≤ g ≤ C(1+|η|_∞)^{-s}`, `s > d`, converges at every `ω`. -/
lemma summable_fold_of_le {h C s : ℝ} (hh : 0 < h) (hs : (d : ℝ) < s) {g : (Fin d → ℝ) → ℝ}
    (hg0 : ∀ η, 0 ≤ g η) (hgC : ∀ η, g η ≤ C * (1 + ‖η‖) ^ (-s)) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hC : 0 ≤ C := by
    have := (hg0 0).trans (hgC 0); simp at this; linarith
  obtain ⟨p, hp⟩ := exists_rep_cell hh ω
  set ω' := ω - (2 * π / h) • intVec p
  have h1 : Summable fun q : Fin d → ℤ => g (ω' + (2 * π / h) • intVec q) :=
    Summable.of_nonneg_of_le (fun q => hg0 _) (le_foldMajorant_all hs0 hC hh hgC hp)
      (summable_foldMajorant hs)
  have e : ∀ q : Fin d → ℤ, ω + (2 * π / h) • intVec q = ω' + (2 * π / h) • intVec (q + p) := by
    intro q; simp only [ω', intVec_add, smul_add]; abel
  simp_rw [e]
  exact (Equiv.addRight p).summable_iff.2 h1

end GaussianLean
