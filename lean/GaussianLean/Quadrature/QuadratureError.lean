import Mathlib
import GaussianLean.Moments.GaussianProductBound
import GaussianLean.SamplePaths.Pathwise
import GaussianLean.SamplePaths.CoeffIsserlis
/-!
# `lem:quadleak`: the quadrature error on random designs

Section `sec:quad` of the MLE-jets paper. The field is the coordinate process of `P = gaussianField μ`
(`μ` a finite spectral measure, `K = spectralCov μ`, `σ² = K(0)`), observed through a **continuous modification**
`Y : E → Ω → ℝ` (`IsContMod`); the coefficients are the pathwise integrals
`X_k(ω) = ∫ χ(t) e^{-i⟪k,t⟫} Y(t, ω) dν(t)` (`pathX`). A design is a random vector of points `θ`, independent of the
field: the expectation over the design is the integral over `θ` under a product measure, and conditioning on the
field is fixing `ω` (the product structure); `E` over field and design is the iterated integral
`∫ ω, ∫ θ, · ∂Q ∂P`.

* Generic: `integral_normSq_sum_pi` (`E|Σ_i Z_i(θ_i)|² = Σ_i E|Z_i|²` for independent centred coordinates),
  `integral_normSq_mean_sub` (variance of an i.i.d. mean), `integral_le_of_integral_le` (Tonelli bound).
* Design (I) (i.i.d. points with density `p ≥ p₀` on `{χ ≠ 0}`, weights `1/(np)`):
  `quadleakI_unbiased` (`E(E_k | Y) = 0`), `quadleakI_condVar`, `quadleakI_ek2`
  (`e_k² = n⁻¹(σ² ∫χ²/p - v_k)`), `quadleakI_cross` (cross-term bound with `η = 3σ²G n⁻¹∫χ²/p`, where `G` bounds
  the operator norm of `Γ` in the weighted form `hΓ`).
* Design (II) (one uniform point per cell; cells disjoint, of volume `vol = h^d`, diameter `≤ r = √d h`, covering
  `{χ ≠ 0}`; `χ` `L`-Lipschitz, `|χ| ≤ M`): `quadleakII_unbiased`, `quadleakII_ek2_le`
  (`e_k² ≤ vol²·#cells·(2(Lr + M min(2,|k|r))² σ² + 2M²δ)`), `quadleakII_cross`
  (`η = vol²·#cells·6G(M²σ²N²r² + 2L²r²σ² + 2M²δ)`), where `δ` bounds `E(Y(x)-Y(y))²` for `|x-y| ≤ r`;
  `delta_le_spectral`: `δ = ∫ min(4, r²|ω|²) dμ` is admissible.
* Lower bound of (II): only its self-contained ingredient, the sinc inequality `sinc_prod_lower`
  (`1 - ∏ sinc²(x_i) ≥ (c₁/d) min(1, |x|²)`), is formalized; the averaging over cubes and Assumption A are not.
  Not formalized either: the rate `∫ min(4, r²|ω|²) f ≤ C r^s (1 + log(1/r))^{1{2β-d=2}}` for
  `f ≤ C(1+|ω|)^{-2β}` (a radial-integral computation).
-/

open MeasureTheory ProbabilityTheory Complex GaussianLean
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

/-! ### Generic: second moments of sums of independent centred terms -/

section Generic

variable {X : Type*} [MeasurableSpace X]

lemma integral_comp_eval {ι : Type*} [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F}
    (hg : AEStronglyMeasurable g (μ i)) :
    ∫ θ, g (θ i) ∂(Measure.pi μ) = ∫ x, g x ∂μ i := by
  have h := measurePreserving_eval μ i
  rw [← h.map_eq] at hg
  rw [← integral_map (measurable_pi_apply i).aemeasurable hg, h.map_eq]

lemma memLp_comp_eval {ι : Type*} [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {F : Type*} [NormedAddCommGroup F] {g : X → F} {p : ℝ≥0∞} (hg : MemLp g p (μ i)) :
    MemLp (fun θ : ι → X => g (θ i)) p (Measure.pi μ) :=
  hg.comp_measurePreserving (measurePreserving_eval μ i)

/-- `E|Σ_i Z_i(θ_i)|² = Σ_i E|Z_i|²` for independent coordinates `θ_i ∼ μ_i` and centred square-integrable
`Z_i`. -/
theorem integral_normSq_sum_pi {ι : Type*} [Fintype ι] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : ι → X → ℂ) (hZ : ∀ i, MemLp (Z i) 2 (μ i)) (hZ0 : ∀ i, ∫ x, Z i x ∂μ i = 0) :
    ∫ θ, ‖∑ i, Z i (θ i)‖ ^ 2 ∂(Measure.pi μ) = ∑ i, ∫ x, ‖Z i x‖ ^ 2 ∂μ i := by
  classical
  have hm : ∀ i, MemLp (fun θ : ι → X => Z i (θ i)) 2 (Measure.pi μ) := fun i => memLp_comp_eval μ i (hZ i)
  have hmc : ∀ i, MemLp (fun θ : ι → X => conj (Z i (θ i))) 2 (Measure.pi μ) := fun i => by
    exact (hm i).congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable (hm i).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ => by simp)
  have hprod : ∀ i j, Integrable (fun θ : ι → X => Z i (θ i) * conj (Z j (θ j))) (Measure.pi μ) :=
    fun i j => (hm i).integrable_mul (hmc j)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  have hpt : ∀ θ : ι → X, ((‖∑ i, Z i (θ i)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, Z i (θ i) * conj (Z j (θ j)) := by
    intro θ
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hprod i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hprod i j, Finset.sum_eq_single i]
  · have h1 : (fun θ : ι → X => Z i (θ i) * conj (Z i (θ i))) = fun θ => (((‖Z i (θ i)‖ ^ 2 : ℝ)) : ℂ) := by
      funext θ; rw [Complex.mul_conj, Complex.sq_norm]
    rw [h1, integral_complex_ofReal,
      integral_comp_eval μ i (g := fun x => ‖Z i x‖ ^ 2) ((hZ i).aestronglyMeasurable.norm.pow 2)]
  · intro j _ hji
    let f : ι → X → ℂ := fun l x => if l = i then Z i x else if l = j then conj (Z j x) else 1
    have hpt2 : ∀ θ : ι → X, Z i (θ i) * conj (Z j (θ j)) = ∏ l, f l (θ l) := by
      intro θ
      rw [Finset.prod_eq_mul i j (Ne.symm hji)]
      · simp [f, hji]
      · intro l _ hl; simp [f, hl.1, hl.2]
      · simp
      · simp
    simp_rw [hpt2]
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hZ0 i])
  · simp

/-- `∫ |G - c|² = ∫ |G|² - 2 Re(∫G · conj c) + |c|²` under a probability measure. -/
lemma integral_normSq_sub_const (ρ : Measure X) [IsProbabilityMeasure ρ] {G : X → ℂ} (hG : MemLp G 2 ρ)
    (c : ℂ) :
    ∫ x, ‖G x - c‖ ^ 2 ∂ρ = ∫ x, ‖G x‖ ^ 2 ∂ρ - 2 * ((∫ x, G x ∂ρ) * conj c).re + ‖c‖ ^ 2 := by
  have hGi : Integrable G ρ := hG.integrable one_le_two
  have hG2 : Integrable (fun x => ‖G x‖ ^ 2) ρ := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hpt : ∀ x, ‖G x - c‖ ^ 2 = ‖G x‖ ^ 2 - 2 * (G x * conj c).re + ‖c‖ ^ 2 := by
    intro x; rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]; ring
  simp_rw [hpt]
  have hre : Integrable (fun x => 2 * (G x * conj c).re) ρ := ((hGi.mul_const _).re).const_mul 2
  have h1 : Integrable (fun x => ‖G x‖ ^ 2 - 2 * (G x * conj c).re) ρ := hG2.sub hre
  rw [integral_add h1 (integrable_const _), integral_sub hG2 hre, integral_const_mul,
    integral_const]
  have hr : ∫ x, (G x * conj c).re ∂ρ = ((∫ x, G x ∂ρ) * conj c).re := by
    rw [← integral_mul_const]; exact integral_re (hGi.mul_const _)
  rw [hr]; simp

lemma integral_normSq_sub_mean (ρ : Measure X) [IsProbabilityMeasure ρ] {G : X → ℂ} (hG : MemLp G 2 ρ) :
    ∫ x, ‖G x - ∫ y, G y ∂ρ‖ ^ 2 ∂ρ = ∫ x, ‖G x‖ ^ 2 ∂ρ - ‖∫ y, G y ∂ρ‖ ^ 2 := by
  rw [integral_normSq_sub_const ρ hG, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; ring

lemma integral_normSq_sub_mean_le (ρ : Measure X) [IsProbabilityMeasure ρ] {G : X → ℂ} (hG : MemLp G 2 ρ)
    (c : ℂ) : ∫ x, ‖G x - ∫ y, G y ∂ρ‖ ^ 2 ∂ρ ≤ ∫ x, ‖G x - c‖ ^ 2 ∂ρ := by
  rw [integral_normSq_sub_mean ρ hG, integral_normSq_sub_const ρ hG]
  set m := ∫ y, G y ∂ρ
  have h : 0 ≤ ‖m - c‖ ^ 2 := sq_nonneg _
  rw [Complex.sq_norm, Complex.normSq_sub] at h
  rw [Complex.sq_norm, Complex.sq_norm]
  linarith

/-- **Variance of an i.i.d. mean**: for `θ_1, …, θ_n` i.i.d. `ρ`,
`E|n⁻¹ Σ_i g(θ_i) - E g|² = n⁻¹ (E|g|² - |E g|²)`. -/
theorem integral_normSq_mean_sub (ρ : Measure X) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 0 < n) {g : X → ℂ}
    (hg : MemLp g 2 ρ) :
    ∫ θ, ‖(n : ℂ)⁻¹ * ∑ i, g (θ i) - ∫ x, g x ∂ρ‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ρ) =
      (n : ℝ)⁻¹ * (∫ x, ‖g x‖ ^ 2 ∂ρ - ‖∫ x, g x ∂ρ‖ ^ 2) := by
  set m := ∫ x, g x ∂ρ
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hpt : ∀ θ : Fin n → X, (n : ℂ)⁻¹ * ∑ i, g (θ i) - m = ∑ i, (n : ℂ)⁻¹ * (g (θ i) - m) := by
    intro θ
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  simp_rw [hpt]
  have hZ : MemLp (fun x => (n : ℂ)⁻¹ * (g x - m)) 2 ρ := (hg.sub (memLp_const m)).const_mul _
  rw [integral_normSq_sum_pi (fun _ => ρ) (fun _ x => (n : ℂ)⁻¹ * (g x - m)) (fun _ => hZ) (fun _ => by
    rw [integral_const_mul, integral_sub (hg.integrable one_le_two) (integrable_const _), integral_const]
    simp [m])]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [norm_mul, mul_pow]
  rw [integral_const_mul, integral_normSq_sub_mean ρ hg, norm_inv, Complex.norm_natCast]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [show (∫ y, g y ∂ρ) = m from rfl]
  field_simp

lemma ofReal_integral_le_lintegral {Y : Type*} [MeasurableSpace Y] (m : Measure Y) (f : Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) : ENNReal.ofReal (∫ y, f y ∂m) ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂m := by
  by_cases hi : Integrable f m
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

/-- **Tonelli bound**: if `0 ≤ φ(ω) ≤ ∫ F(ω, x) dU(x)` and `E_ω F(ω, x) ≤ b(x)` for a.e. `x`, then
`E φ ≤ ∫ b dU`. -/
theorem integral_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Measure X)
    [SFinite P] [SFinite U] {φ : Ω → ℝ} {F : Ω → X → ℝ} (hφ0 : ∀ ω, 0 ≤ φ ω)
    (hφ : ∀ ω, φ ω ≤ ∫ x, F ω x ∂U) (hF0 : ∀ ω x, 0 ≤ F ω x) (hFm : AEMeasurable (Function.uncurry F) (P.prod U))
    (hFi : ∀ᵐ x ∂U, Integrable (fun ω => F ω x) P) {b : X → ℝ} (hb : Integrable b U)
    (hB : ∀ᵐ x ∂U, ∫ ω, F ω x ∂P ≤ b x) : ∫ ω, φ ω ∂P ≤ ∫ x, b x ∂U := by
  have hb0 : 0 ≤ᵐ[U] b := by
    filter_upwards [hB] with x hx using le_trans (integral_nonneg fun ω => hF0 ω x) hx
  have key : ENNReal.ofReal (∫ ω, φ ω ∂P) ≤ ENNReal.ofReal (∫ x, b x ∂U) := by
    calc ENNReal.ofReal (∫ ω, φ ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (φ ω) ∂P := ofReal_integral_le_lintegral P φ hφ0
      _ ≤ ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (F ω x) ∂U ∂P :=
          lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal (hφ ω)).trans (ofReal_integral_le_lintegral U _ (hF0 ω))
      _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (F ω x) ∂P ∂U :=
          lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp_aemeasurable hFm)
      _ ≤ ∫⁻ x, ENNReal.ofReal (b x) ∂U := by
          refine lintegral_mono_ae ?_
          filter_upwards [hFi, hB] with x hi hx
          rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω => hF0 ω x)]
          exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal (∫ x, b x ∂U) := (ofReal_integral_eq_lintegral_ofReal hb hb0).symm
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hb0)).1 key

end Generic

/-! ### The field: a continuous modification of the stationary Gaussian field -/

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ]

/-- `Y` is a continuous modification of the coordinate process of `P = gaussianField μ`: continuous paths,
measurable coordinates, `Y(t) = ω(t)` a.s. for each `t`. -/
structure IsContMod (Y : E → (E → ℝ) → ℝ) : Prop where
  cont : ∀ ω, Continuous fun t => Y t ω
  meas : ∀ t, Measurable (Y t)
  mod : ∀ t, Y t =ᵐ[gaussianField μ] fun ω => ω t

/-- `e^{-i⟪k,t⟫}`. -/
noncomputable def ew (k t : E) : ℂ := Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I)

lemma norm_ew (k t : E) : ‖ew k t‖ = 1 := by
  rw [ew, show -(⟪k, t⟫_ℝ : ℂ) = ((-⟪k, t⟫_ℝ : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma continuous_ew (k : E) : Continuous (ew k) := by
  unfold ew; fun_prop

/-- The pathwise coefficient `X_k(ω) = ∫ χ(t) e^{-i⟪k,t⟫} Y(t, ω) dν(t)`. -/
noncomputable def pathX (ν : Measure E) (Y : E → (E → ℝ) → ℝ) (χ : E → ℝ) (k : E) (ω : E → ℝ) : ℂ :=
  ∫ t, (χ t : ℂ) * ew k t * (Y t ω : ℂ) ∂ν

/-- `v_k = E|X_k|²`. -/
noncomputable def coeffVar (ν : Measure E) (Y : E → (E → ℝ) → ℝ) (χ : E → ℝ) (k : E) : ℝ :=
  ∫ ω, ‖pathX ν Y χ k ω‖ ^ 2 ∂(gaussianField μ)

/-- A complex random variable whose real and imaginary parts lie in the Gaussian space `H(E)`. -/
def GaussC (z : (E → ℝ) → ℂ) : Prop :=
  InGaussSpace (gaussianSpace μ Set.univ) (fun ω => (z ω).re) ∧
    InGaussSpace (gaussianSpace μ Set.univ) (fun ω => (z ω).im)

variable {μ}

lemma hS_gauss : ∀ X ∈ gaussianSpace μ Set.univ, IsCenteredGaussianL2 X :=
  fun _ hX => isCenteredGaussianL2_of_mem_gaussianSpace μ hX

namespace GaussC

lemma add {z w : (E → ℝ) → ℂ} (hz : GaussC μ z) (hw : GaussC μ w) : GaussC μ (fun ω => z ω + w ω) :=
  ⟨by simpa using hz.1.add hw.1, by simpa using hz.2.add hw.2⟩

lemma const_mul {z : (E → ℝ) → ℂ} (hz : GaussC μ z) (c : ℂ) : GaussC μ (fun ω => c * z ω) := by
  refine ⟨?_, ?_⟩
  · simpa [Complex.mul_re] using (hz.1.const_mul c.re).sub (hz.2.const_mul c.im)
  · simpa [Complex.mul_im] using (hz.2.const_mul c.re).add (hz.1.const_mul c.im)

lemma conj' {z : (E → ℝ) → ℂ} (hz : GaussC μ z) : GaussC μ (fun ω => conj (z ω)) :=
  ⟨by simpa using hz.1, by simpa using hz.2.neg⟩

lemma sub {z w : (E → ℝ) → ℂ} (hz : GaussC μ z) (hw : GaussC μ w) : GaussC μ (fun ω => z ω - w ω) := by
  simpa [sub_eq_add_neg] using hz.add (hw.const_mul (-1))

lemma ofReal {x : (E → ℝ) → ℝ} (hx : InGaussSpace (gaussianSpace μ Set.univ) x) :
    GaussC μ (fun ω => (x ω : ℂ)) :=
  ⟨by simpa using hx, by simpa using (InGaussSpace.zero (S := gaussianSpace μ Set.univ))⟩

lemma sum {ι : Type*} (s : Finset ι) {z : ι → (E → ℝ) → ℂ} (hz : ∀ i ∈ s, GaussC μ (z i)) :
    GaussC μ (fun ω => ∑ i ∈ s, z i ω) :=
  ⟨by simpa [Complex.re_sum] using InGaussSpace.sum s fun i hi => (hz i hi).1,
    by simpa [Complex.im_sum] using InGaussSpace.sum s fun i hi => (hz i hi).2⟩

lemma integrable_normSq {z : (E → ℝ) → ℂ} (hz : GaussC μ z) :
    Integrable (fun ω => ‖z ω‖ ^ 2) (gaussianField μ) :=
  GaussianLean.integrable_normSq hS_gauss hz.1 hz.2

end GaussC

variable {Y : E → (E → ℝ) → ℝ} (hY : IsContMod μ Y)
include hY

lemma IsContMod.inGauss (t : E) : InGaussSpace (gaussianSpace μ Set.univ) (Y t) :=
  ⟨fieldL2 μ t, fieldL2_mem_gaussianSpace μ (Set.mem_univ t), (hY.mod t).trans (fieldL2_ae μ t).symm⟩

lemma IsContMod.integral_sq (t : E) : ∫ ω, Y t ω ^ 2 ∂(gaussianField μ) = spectralCov μ 0 := by
  rw [InGaussSpace.integral_sq hS_gauss ((hY.mod t).trans (fieldL2_ae μ t).symm), norm_fieldL2_sq]

lemma IsContMod.integral_sub_sq (x y : E) :
    ∫ ω, (Y x ω - Y y ω) ^ 2 ∂(gaussianField μ) = 2 * (spectralCov μ 0 - spectralCov μ (x - y)) := by
  have h : (fun ω => Y x ω - Y y ω) =ᵐ[gaussianField μ] (fieldL2 μ x - fieldL2 μ y : Lp ℝ 2 _) := by
    filter_upwards [(hY.mod x).trans (fieldL2_ae μ x).symm, (hY.mod y).trans (fieldL2_ae μ y).symm,
      Lp.coeFn_sub (fieldL2 μ x) (fieldL2 μ y)] with ω h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2]
  rw [InGaussSpace.integral_sq hS_gauss h, norm_fieldL2_sub_sq]

lemma IsContMod.measurable_uncurry : Measurable (fun q : (E → ℝ) × E => Y q.2 q.1) :=
  (stronglyMeasurable_uncurry_of_continuous hY.cont hY.meas).measurable.comp measurable_swap

variable {ν : Measure E} [SFinite ν]

lemma IsContMod.measurable_pathX {χ : E → ℝ} (hχ : Measurable χ) (k : E) :
    Measurable (pathX ν Y χ k) := by
  have hm : Measurable (fun q : (E → ℝ) × E => (χ q.2 : ℂ) * ew k q.2 * (Y q.2 q.1 : ℂ)) := by
    have h1 := hY.measurable_uncurry
    have h2 := (continuous_ew k).measurable
    have h3 : Measurable fun q : (E → ℝ) × E => χ q.2 := hχ.comp measurable_snd
    have h4 : Measurable fun q : (E → ℝ) × E => ew k q.2 := h2.comp measurable_snd
    exact ((Complex.measurable_ofReal.comp h3).mul h4).mul (Complex.measurable_ofReal.comp h1)
  exact (StronglyMeasurable.integral_prod_right (f := fun ω t => (χ t : ℂ) * ew k t * (Y t ω : ℂ))
    hm.stronglyMeasurable).measurable

lemma IsContMod.gaussC_pathX {χ : E → ℝ} (hχ : Integrable χ ν) (k : E) : GaussC μ (pathX ν Y χ k) := by
  have h : pathX ν Y χ k =ᵐ[gaussianField μ] (fourierCoeff μ ν χ k : (E → ℝ) → ℂ) :=
    pathIntegral_ae_eq_fourierCoeff_of_continuous μ ν hY.cont hY.meas hY.mod hχ k
  have hm := fourierCoeff_re_im_mem_gaussianSpace μ ν (D := Set.univ) hχ (fun t ht => absurd trivial ht) k
  refine ⟨⟨_, hm.1, ?_⟩, ⟨_, hm.2, ?_⟩⟩
  · filter_upwards [h, reCLM.coeFn_compLp (fourierCoeff μ ν χ k)] with ω h1 h2
    rw [h2, reCLM_apply, h1]
  · filter_upwards [h, imCLM.coeFn_compLp (fourierCoeff μ ν χ k)] with ω h1 h2
    rw [h2, imCLM_apply, h1]

/-- `S(ω) = Σ_k w_k conj(X_k(ω))` is jointly Gaussian with the field. -/
lemma IsContMod.gaussC_sum {χ : E → ℝ} (hχ : Integrable χ ν) (Ks : Finset E) (w : E → ℂ) :
    GaussC μ (fun ω => ∑ k ∈ Ks, w k * conj (pathX ν Y χ k ω)) :=
  GaussC.sum Ks fun k _ => ((hY.gaussC_pathX hχ k).conj').const_mul (w k)

end Field

/-! ### Design (I): independent points with density `p` -/

section DesignI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E]

/-- The quadrature coefficient of design (I): `X^T_k = n⁻¹ Σ_i χ(t_i) e^{-i⟪k,t_i⟫} Y(t_i) / p(t_i)`. -/
noncomputable def quadCoeffI (n : ℕ) (p : E → ℝ≥0) (Y : E → (E → ℝ) → ℝ) (χ : E → ℝ) (k : E) (ω : E → ℝ)
    (θ : Fin n → E) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, ((χ (θ i) / p (θ i) : ℝ) : ℂ) * ew k (θ i) * (Y (θ i) ω : ℂ)

variable {ν : Measure E} [IsFiniteMeasureOnCompacts ν] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {p : E → ℝ≥0} {χ : E → ℝ} {p₀ : ℝ}

/-- Standing hypotheses of design (I): `χ` continuous with compact support, `ρ = p dν`, `p ≥ p₀ > 0` where
`χ ≠ 0`. -/
structure DesignI (ν ρ : Measure E) (p : E → ℝ≥0) (χ : E → ℝ) (p₀ : ℝ) : Prop where
  cont : Continuous χ
  supp : HasCompactSupport χ
  meas : Measurable p
  dens : ρ = ν.withDensity fun t => (p t : ℝ≥0∞)
  pos : 0 < p₀
  lower : ∀ t, χ t ≠ 0 → p₀ ≤ p t

variable (hD : DesignI ν ρ p χ p₀)
include hD

lemma DesignI.hcs (g : E → ℝ) : HasCompactSupport (fun t => χ t * g t) := hD.supp.mul_right

lemma DesignI.mul_div_p (t : E) : (p t : ℝ) * (χ t / p t) = χ t := by
  by_cases h : χ t = 0
  · simp [h]
  · have : (0 : ℝ) < p t := lt_of_lt_of_le hD.pos (hD.lower t h)
    field_simp

lemma DesignI.mul_div_p_sq (t : E) (a : ℝ) : (p t : ℝ) * ((χ t / p t) ^ 2 * a) = χ t ^ 2 * a / p t := by
  by_cases h : (p t : ℝ) = 0
  · simp [h]
  · field_simp

lemma DesignI.div_p_le (t : E) (a : ℝ) (ha : 0 ≤ a) : χ t ^ 2 * a / p t ≤ χ t ^ 2 * a / p₀ := by
  by_cases h : χ t = 0
  · simp [h]
  · exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) ha) hD.pos (hD.lower t h)

lemma DesignI.measurable_p : Measurable fun t => (p t : ℝ) := hD.meas.coe_nnreal_real

lemma DesignI.integrable_weight : Integrable (fun t => χ t ^ 2 / p t) ν := by
  have hb : Integrable (fun t => χ t * (χ t / p₀)) ν :=
    (hD.cont.mul (hD.cont.div_const _)).integrable_of_hasCompactSupport (hD.hcs _)
  refine hb.mono' ((hD.cont.measurable.pow_const 2).div hD.measurable_p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))]
  have := hD.div_p_le t 1 zero_le_one
  simp only [mul_one] at this
  calc χ t ^ 2 / p t ≤ χ t ^ 2 / p₀ := this
    _ = χ t * (χ t / p₀) := by ring

variable {h : E → ℂ} (hh : Continuous h)
include hh

lemma DesignI.memLp : MemLp (fun t => ((χ t / p t : ℝ) : ℂ) * h t) 2 ρ := by
  have hm : Measurable (fun t => ((χ t / p t : ℝ) : ℂ) * h t) :=
    (Complex.measurable_ofReal.comp (hD.cont.measurable.div hD.measurable_p)).mul hh.measurable
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  rw [hD.dens, integrable_withDensity_iff_integrable_smul hD.meas]
  have hb : Integrable (fun t => χ t * (χ t * ‖h t‖ ^ 2 / p₀)) ν :=
    (hD.cont.mul ((hD.cont.mul (hh.norm.pow 2)).div_const _)).integrable_of_hasCompactSupport (hD.hcs _)
  simp only [NNReal.smul_def, smul_eq_mul]
  refine hb.mono' (hD.measurable_p.mul (hm.norm.pow_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, hD.mul_div_p_sq]
  calc χ t ^ 2 * ‖h t‖ ^ 2 / p t ≤ χ t ^ 2 * ‖h t‖ ^ 2 / p₀ := hD.div_p_le t _ (sq_nonneg _)
    _ = _ := by ring

lemma DesignI.integral_sq :
    ∫ t, ‖((χ t / p t : ℝ) : ℂ) * h t‖ ^ 2 ∂ρ = ∫ t, χ t ^ 2 * ‖h t‖ ^ 2 / p t ∂ν := by
  rw [hD.dens, integral_withDensity_eq_integral_smul hD.meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact hD.mul_div_p_sq t _

lemma DesignI.integral : ∫ t, ((χ t / p t : ℝ) : ℂ) * h t ∂ρ = ∫ t, (χ t : ℂ) * h t ∂ν := by
  rw [hD.dens, integral_withDensity_eq_integral_smul hD.meas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [NNReal.smul_def, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hD.mul_div_p]

/-- Variance of the i.i.d. quadrature `n⁻¹ Σ_i χ(t_i) h(t_i) / p(t_i)` of `∫ χ h dν`. -/
lemma DesignI.var {n : ℕ} (hn : 0 < n) :
    ∫ θ, ‖(n : ℂ)⁻¹ * ∑ i, ((χ (θ i) / p (θ i) : ℝ) : ℂ) * h (θ i) - ∫ t, (χ t : ℂ) * h t ∂ν‖ ^ 2
        ∂(Measure.pi fun _ : Fin n => ρ) =
      (n : ℝ)⁻¹ * (∫ t, χ t ^ 2 * ‖h t‖ ^ 2 / p t ∂ν - ‖∫ t, (χ t : ℂ) * h t ∂ν‖ ^ 2) := by
  rw [← hD.integral hh, ← hD.integral_sq hh]
  exact integral_normSq_mean_sub ρ hn (g := fun t => ((χ t / p t : ℝ) : ℂ) * h t) (hD.memLp hh)

lemma DesignI.mean {n : ℕ} (hn : 0 < n) :
    ∫ θ, (n : ℂ)⁻¹ * ∑ i, ((χ (θ i) / p (θ i) : ℝ) : ℂ) * h (θ i) ∂(Measure.pi fun _ : Fin n => ρ) =
      ∫ t, (χ t : ℂ) * h t ∂ν := by
  have hm := hD.memLp hh
  rw [integral_const_mul, integral_finsetSum _ fun i _ =>
    (memLp_comp_eval (fun _ : Fin n => ρ) i hm).integrable one_le_two]
  simp_rw [integral_comp_eval (fun _ : Fin n => ρ) _ hm.aestronglyMeasurable]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul, hD.integral hh]

end DesignI

/-! ### Field expectations -/

section FieldExp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasure μ]
  {Y : E → (E → ℝ) → ℝ} (hY : IsContMod μ Y) {ν : Measure E} [SFinite ν]
include hY

/-- Fubini for `∫ w(t) Y(t)² dν(t)`: it is integrable in `ω`, with mean `K(0) ∫ w`. -/
lemma IsContMod.integral_weight {w : E → ℝ} (hw : Integrable w ν) (hwm : Measurable w) :
    Integrable (fun ω => ∫ t, w t * Y t ω ^ 2 ∂ν) (gaussianField μ) ∧
      ∫ ω, ∫ t, w t * Y t ω ^ 2 ∂ν ∂(gaussianField μ) = spectralCov μ 0 * ∫ t, w t ∂ν := by
  have hmeas : Measurable (fun q : (E → ℝ) × E => w q.2 * Y q.2 q.1 ^ 2) :=
    (hwm.comp measurable_snd).mul (hY.measurable_uncurry.pow_const 2)
  have hF : Integrable (Function.uncurry fun (ω : E → ℝ) (t : E) => w t * Y t ω ^ 2)
      ((gaussianField μ).prod ν) := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun t =>
      ((hY.inGauss t).integrable_sq hS_gauss).const_mul (w t), ?_⟩
    refine (hw.norm.mul_const (spectralCov μ 0)).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
    rw [integral_const_mul, hY.integral_sq]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  simp_rw [integral_const_mul, hY.integral_sq]
  rw [integral_mul_const]; ring

end FieldExp

/-! ### Lemma `lem:quadleak`, design (I) -/

section QuadleakI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasure μ]
  {Y : E → (E → ℝ) → ℝ} (hY : IsContMod μ Y)
  {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [SFinite ν] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {p : E → ℝ≥0} {χ : E → ℝ} {p₀ : ℝ} (hD : DesignI ν ρ p χ p₀) {n : ℕ} (hn : 0 < n)
include hY hD hn

lemma quadCoeffI_eq (k : E) (ω : E → ℝ) : quadCoeffI n p Y χ k ω = fun θ =>
    (n : ℂ)⁻¹ * ∑ i, ((χ (θ i) / p (θ i) : ℝ) : ℂ) * (ew k (θ i) * (Y (θ i) ω : ℂ)) := by
  funext θ; simp only [quadCoeffI, mul_assoc]

lemma pathX_eq (k : E) (ω : E → ℝ) : pathX ν Y χ k ω = ∫ t, (χ t : ℂ) * (ew k t * (Y t ω : ℂ)) ∂ν := by
  simp only [pathX, mul_assoc]

/-- **`lem:quadleak` (I), centring**: for every field path, the design expectation of `X^T_k` is `X_k`, i.e.
`E(E_k | Y) = 0`. -/
theorem quadleakI_unbiased (k : E) (ω : E → ℝ) :
    ∫ θ, quadCoeffI n p Y χ k ω θ ∂(Measure.pi fun _ : Fin n => ρ) = pathX ν Y χ k ω := by
  have hh : Continuous fun t => ew k t * (Y t ω : ℂ) :=
    (continuous_ew k).mul (Complex.continuous_ofReal.comp (hY.cont ω))
  rw [quadCoeffI_eq hY hD hn, hD.mean hh hn, pathX_eq hY hD hn]

/-- **`lem:quadleak` (I), conditional variance**: `E(|E_k|² | Y) = n⁻¹ (∫ χ² Y²/p - |X_k|²)`. -/
theorem quadleakI_condVar (k : E) (ω : E → ℝ) :
    ∫ θ, ‖quadCoeffI n p Y χ k ω θ - pathX ν Y χ k ω‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ρ) =
      (n : ℝ)⁻¹ * (∫ t, χ t ^ 2 * Y t ω ^ 2 / p t ∂ν - ‖pathX ν Y χ k ω‖ ^ 2) := by
  have hh : Continuous fun t => ew k t * (Y t ω : ℂ) :=
    (continuous_ew k).mul (Complex.continuous_ofReal.comp (hY.cont ω))
  rw [quadCoeffI_eq hY hD hn, pathX_eq hY hD hn, hD.var hh hn]
  congr 3
  funext t
  rw [norm_mul, norm_ew, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **`lem:quadleak` (I), the exact formula** `e_k² = n⁻¹ (σ_Y² ∫ χ²/p - v_k)` (expectation over field and
design, as the iterated integral). -/
theorem quadleakI_ek2 (k : E) :
    ∫ ω, ∫ θ, ‖quadCoeffI n p Y χ k ω θ - pathX ν Y χ k ω‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ρ)
        ∂(gaussianField μ) =
      (n : ℝ)⁻¹ * (spectralCov μ 0 * ∫ t, χ t ^ 2 / p t ∂ν - coeffVar μ ν Y χ k) := by
  simp_rw [quadleakI_condVar hY hD hn k]
  have hpt : ∀ ω, (fun t => χ t ^ 2 * Y t ω ^ 2 / p t) = fun t => χ t ^ 2 / p t * Y t ω ^ 2 := by
    intro ω; funext t; ring
  simp_rw [hpt]
  have hw := hY.integral_weight (ν := ν) hD.integrable_weight
    ((hD.cont.measurable.pow_const 2).div hD.measurable_p)
  have hB := (hY.gaussC_pathX (ν := ν) (hD.cont.integrable_of_hasCompactSupport hD.supp) k).integrable_normSq
  rw [integral_const_mul, integral_sub hw.1 hB, hw.2, coeffVar]

/-- **`lem:quadleak` (I), the cross term**: for all complex `c`,
`E|Σ_k c_k conj(X_k) E_k|² ≤ η Σ_k |c_k|² v_k` with `η = 3 σ_Y² G n⁻¹ ∫ χ²/p`, where `G` bounds the operator norm
of `Γ` in the weighted form `hΓ` (`E|Σ_k w_k conj X_k|² ≤ G Σ_k |w_k|² v_k`, i.e. `‖Γ‖ ≤ G`). -/
theorem quadleakI_cross (Ks : Finset E) (c : E → ℂ) {G : ℝ} (hG : 0 ≤ G)
    (hΓ : ∀ w : E → ℂ, ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathX ν Y χ k ω)‖ ^ 2 ∂(gaussianField μ) ≤
      G * ∑ k ∈ Ks, ‖w k‖ ^ 2 * coeffVar μ ν Y χ k) :
    ∫ ω, ∫ θ, ‖∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) * (quadCoeffI n p Y χ k ω θ - pathX ν Y χ k ω)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n => ρ) ∂(gaussianField μ) ≤
      3 * spectralCov μ 0 * G * (n : ℝ)⁻¹ * (∫ t, χ t ^ 2 / p t ∂ν) *
        ∑ k ∈ Ks, ‖c k‖ ^ 2 * coeffVar μ ν Y χ k := by
  have hχi : Integrable χ ν := hD.cont.integrable_of_hasCompactSupport hD.supp
  set σ2 := spectralCov μ 0
  set V := ∑ k ∈ Ks, ‖c k‖ ^ 2 * coeffVar μ ν Y χ k
  let S : (E → ℝ) → E → ℂ := fun ω t => ∑ k ∈ Ks, (c k * ew k t) * conj (pathX ν Y χ k ω)
  let h : (E → ℝ) → E → ℂ := fun ω t => (Y t ω : ℂ) * S ω t
  have hhc : ∀ ω, Continuous (h ω) := fun ω =>
    (Complex.continuous_ofReal.comp (hY.cont ω)).mul
      (continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_ew k)).mul continuous_const)
  have hcsC : ∀ g : E → ℂ, Continuous g → Integrable (fun t => (χ t : ℂ) * g t) ν := fun g hg =>
    ((Complex.continuous_ofReal.comp hD.cont).mul hg).integrable_of_hasCompactSupport
      ((hD.supp.comp_left Complex.ofReal_zero).mul_right)
  -- the cross term is a centred i.i.d. mean
  have hθ : ∀ ω θ, ∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) * (quadCoeffI n p Y χ k ω θ - pathX ν Y χ k ω) =
      (n : ℂ)⁻¹ * ∑ i, ((χ (θ i) / p (θ i) : ℝ) : ℂ) * h ω (θ i) - ∫ t, (χ t : ℂ) * h ω t ∂ν := by
    intro ω θ
    have hint : ∫ t, (χ t : ℂ) * h ω t ∂ν = ∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) * pathX ν Y χ k ω := by
      have hpt : (fun t => (χ t : ℂ) * h ω t) = fun t => ∑ k ∈ Ks,
          c k * conj (pathX ν Y χ k ω) * ((χ t : ℂ) * ew k t * (Y t ω : ℂ)) := by
        funext t; simp only [h, S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      rw [hpt, integral_finsetSum _ fun k _ => ?_]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, pathX]
      · refine (hcsC (fun t => ew k t * (Y t ω : ℂ))
          ((continuous_ew k).mul (Complex.continuous_ofReal.comp (hY.cont ω)))).const_mul
          (c k * conj (pathX ν Y χ k ω)) |>.congr ?_
        exact Filter.Eventually.of_forall fun t => by simp only; ring
    rw [hint]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [quadCoeffI, h, S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  -- pointwise in `ω`: the conditional second moment
  have hφ : ∀ ω, ∫ θ, ‖∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) *
      (quadCoeffI n p Y χ k ω θ - pathX ν Y χ k ω)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => ρ) ≤
      ∫ t, (n : ℝ)⁻¹ * (χ t ^ 2 / p t) * (Y t ω ^ 2 * ‖S ω t‖ ^ 2) ∂ν := by
    intro ω
    simp_rw [hθ ω]
    rw [hD.var (hhc ω) hn]
    have hpt : ∀ t, χ t ^ 2 * ‖h ω t‖ ^ 2 / p t = χ t ^ 2 / p t * (Y t ω ^ 2 * ‖S ω t‖ ^ 2) := by
      intro t; simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    simp_rw [hpt, mul_assoc]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    linarith [sq_nonneg ‖∫ t, (χ t : ℂ) * h ω t ∂ν‖]
  -- measurability
  have hSm : Measurable (fun q : (E → ℝ) × E => S q.1 q.2) :=
    Finset.measurable_sum _ fun k _ => (measurable_const.mul ((continuous_ew k).measurable.comp measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp ((hY.measurable_pathX hD.cont.measurable k).comp measurable_fst))
  have hFm : Measurable (fun q : (E → ℝ) × E =>
      (n : ℝ)⁻¹ * (χ q.2 ^ 2 / p q.2) * (Y q.2 q.1 ^ 2 * ‖S q.1 q.2‖ ^ 2)) :=
    (measurable_const.mul (((hD.cont.measurable.comp measurable_snd).pow_const 2).div
      (hD.measurable_p.comp measurable_snd))).mul ((hY.measurable_uncurry.pow_const 2).mul (hSm.norm.pow_const 2))
  have hw0 : ∀ t, 0 ≤ (n : ℝ)⁻¹ * (χ t ^ 2 / p t) := fun t =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (div_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))
  have hSg : ∀ t, GaussC μ (fun ω => S ω t) := fun t => hY.gaussC_sum hχi Ks (fun k => c k * ew k t)
  have key := integral_le_of_integral_le (gaussianField μ) ν
    (F := fun ω t => (n : ℝ)⁻¹ * (χ t ^ 2 / p t) * (Y t ω ^ 2 * ‖S ω t‖ ^ 2))
    (b := fun t => (n : ℝ)⁻¹ * (χ t ^ 2 / p t) * (3 * σ2 * (G * V)))
    (fun ω => integral_nonneg fun θ => sq_nonneg _) hφ
    (fun ω t => mul_nonneg (hw0 t) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hFm.aemeasurable
    (Filter.Eventually.of_forall fun t =>
      (integrable_sq_mul_normSq hS_gauss (hY.inGauss t) (hSg t).1 (hSg t).2).const_mul _)
    ((hD.integrable_weight.const_mul _).mul_const _) (Filter.Eventually.of_forall fun t => ?_)
  · refine key.trans_eq ?_
    rw [integral_mul_const, integral_const_mul]; ring
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 t)
    refine (integral_sq_mul_normSq_le hS_gauss (hY.inGauss t) (hSg t).1 (hSg t).2).trans ?_
    rw [hY.integral_sq t]
    have hσ : 0 ≤ spectralCov μ 0 := by rw [← hY.integral_sq t]; exact integral_nonneg fun _ => sq_nonneg _
    have hV : ∫ ω, ‖S ω t‖ ^ 2 ∂(gaussianField μ) ≤ G * V := by
      refine (hΓ _).trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_ew, mul_one]
    calc 3 * (spectralCov μ 0 * ∫ ω, ‖S ω t‖ ^ 2 ∂(gaussianField μ))
        ≤ 3 * (spectralCov μ 0 * (G * V)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hσ) (by norm_num)
      _ = 3 * σ2 * (G * V) := by ring

end QuadleakI

/-! ### Design (II): stratified points -/

section DesignII

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E]

lemma norm_ew_sub_le (k x y : E) : ‖ew k x - ew k y‖ ≤ ‖k‖ * dist x y := by
  have h : ew k x = ew k y * Complex.exp (I * ((-⟪k, x - y⟫_ℝ : ℝ) : ℂ)) := by
    rw [ew, ew, ← Complex.exp_add]; congr 1; rw [inner_sub_right]; push_cast; ring
  rw [h, ← mul_sub_one, norm_mul, norm_ew, one_mul, dist_eq_norm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_neg]
  exact abs_real_inner_le_norm k (x - y)

lemma norm_ew_sub_le_two (k x y : E) : ‖ew k x - ew k y‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_; rw [norm_ew, norm_ew]; norm_num

/-- The quadrature coefficient of design (II): `X^T_k = vol Σ_j χ(t_j) e^{-i⟪k,t_j⟫} Y(t_j)` (one point per cell,
weights `vol = h^d`). -/
noncomputable def quadCoeffII {J : Type*} [Fintype J] (vol : ℝ) (Y : E → (E → ℝ) → ℝ) (χ : E → ℝ) (k : E)
    (ω : E → ℝ) (θ : J → E) : ℂ :=
  (vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * ew k (θ j) * (Y (θ j) ω : ℂ)

/-- Standing hypotheses of design (II): cells `cell j` (in the paper, the cubes `h(j + [0,1)^d)` contained in `D`)
that are disjoint, measurable, of `ν`-volume `vol` and diameter at most `r`, and cover `{χ ≠ 0}`; the `j`-th
point is uniform in `cell j` (`U j`), independently over `j`; `χ` is continuous with compact support,
`L`-Lipschitz and bounded by `M`. -/
structure DesignII (ν : Measure E) (χ : E → ℝ) {J : Type*} (cell : J → Set E) (U : J → Measure E)
    (vol r L M : ℝ) : Prop where
  cont : Continuous χ
  supp : HasCompactSupport χ
  lip : ∀ x y, |χ x - χ y| ≤ L * dist x y
  bdd : ∀ x, |χ x| ≤ M
  meas : ∀ j, MeasurableSet (cell j)
  vol_pos : 0 < vol
  vol_eq : ∀ j, ν (cell j) = ENNReal.ofReal vol
  disj : Pairwise (Function.onFun Disjoint cell)
  cover : ∀ t, χ t ≠ 0 → ∃ j, t ∈ cell j
  diam : ∀ j x y, x ∈ cell j → y ∈ cell j → dist x y ≤ r
  unif : ∀ j, U j = (ENNReal.ofReal vol)⁻¹ • ν.restrict (cell j)

variable {ν : Measure E} [IsFiniteMeasureOnCompacts ν] {χ : E → ℝ} {J : Type*} [Fintype J]
  {cell : J → Set E} {U : J → Measure E} [∀ j, IsProbabilityMeasure (U j)] {vol r L M : ℝ}
  (hD : DesignII ν χ cell U vol r L M)
include hD

lemma DesignII.ae_mem (j : J) : ∀ᵐ x ∂U j, x ∈ cell j := by
  rw [hD.unif j]
  exact Measure.ae_smul_measure_le _ (ae_restrict_mem (hD.meas j))

lemma DesignII.ae_mem_pi : ∀ᵐ θ ∂(Measure.pi U), ∀ j, θ j ∈ cell j :=
  Filter.eventually_all.2 fun j => (measurePreserving_eval U j).quasiMeasurePreserving.ae (hD.ae_mem j)

lemma DesignII.exists_mem (j : J) : ∃ y, y ∈ cell j := by
  refine nonempty_of_measure_ne_zero (μ := ν) ?_
  rw [hD.vol_eq j]; exact (ENNReal.ofReal_pos.2 hD.vol_pos).ne'

lemma DesignII.integral_U (j : J) (f : E → ℂ) :
    (vol : ℂ) * ∫ x, f x ∂U j = ∫ x in cell j, f x ∂ν := by
  rw [hD.unif j, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hD.vol_pos.le,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD.vol_pos.ne',
    Complex.ofReal_one, one_mul]

variable {h : E → ℂ} (hh : Continuous h)
include hh

lemma DesignII.cont_g : Continuous fun t => (χ t : ℂ) * h t :=
  (Complex.continuous_ofReal.comp hD.cont).mul hh

lemma DesignII.supp_g : HasCompactSupport fun t => (χ t : ℂ) * h t :=
  (hD.supp.comp_left Complex.ofReal_zero).mul_right

lemma DesignII.memLp_g (j : J) {p : ℝ≥0∞} : MemLp (fun t => (χ t : ℂ) * h t) p (U j) := by
  obtain ⟨C, hC⟩ := (hD.cont_g hh).bounded_above_of_compact_support (hD.supp_g hh)
  exact MemLp.of_bound (hD.cont_g hh).aestronglyMeasurable C (Filter.Eventually.of_forall hC)

lemma DesignII.sum_integral_U :
    ∑ j, (vol : ℂ) * ∫ x, (χ x : ℂ) * h x ∂U j = ∫ x, (χ x : ℂ) * h x ∂ν := by
  rw [Finset.sum_congr rfl fun j _ => hD.integral_U j _]
  rw [← integral_iUnion_fintype hD.meas hD.disj fun j =>
    ((hD.cont_g hh).integrable_of_hasCompactSupport (hD.supp_g hh)).integrableOn]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  by_cases h0 : χ t = 0
  · simp [h0]
  · obtain ⟨j, hj⟩ := hD.cover t h0
    exact absurd (Set.mem_iUnion.2 ⟨j, hj⟩) ht

/-- Centring of design (II): `E_θ [vol Σ_j χ(θ_j) h(θ_j)] = ∫ χ h dν`. -/
lemma DesignII.mean :
    ∫ θ, (vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * h (θ j) ∂(Measure.pi U) = ∫ x, (χ x : ℂ) * h x ∂ν := by
  rw [integral_const_mul, integral_finsetSum _ fun j _ =>
    (memLp_comp_eval U j (hD.memLp_g hh j (p := 1))).integrable le_rfl]
  simp_rw [integral_comp_eval U _ (hD.cont_g hh).aestronglyMeasurable]
  rw [Finset.mul_sum, hD.sum_integral_U hh]

/-- Conditional second moment of design (II): with `y_j ∈ cell j`,
`E_θ |vol Σ_j g(θ_j) - ∫ g|² ≤ E_θ [vol² Σ_j |g(θ_j) - g(y_j)|²]`, `g = χ h`. -/
lemma DesignII.condVar_le (y : J → E) :
    ∫ θ, ‖(vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * h (θ j) - ∫ x, (χ x : ℂ) * h x ∂ν‖ ^ 2 ∂(Measure.pi U) ≤
      ∫ θ, vol ^ 2 * ∑ j, ‖(χ (θ j) : ℂ) * h (θ j) - (χ (y j) : ℂ) * h (y j)‖ ^ 2 ∂(Measure.pi U) := by
  have hpt : ∀ θ : J → E, (vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * h (θ j) - ∫ x, (χ x : ℂ) * h x ∂ν =
      ∑ j, (vol : ℂ) * ((χ (θ j) : ℂ) * h (θ j) - ∫ x, (χ x : ℂ) * h x ∂U j) := by
    intro θ
    rw [← hD.sum_integral_U hh, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hpt]
  have hZ : ∀ j, MemLp (fun x => (vol : ℂ) * ((χ x : ℂ) * h x - ∫ x, (χ x : ℂ) * h x ∂U j)) 2 (U j) :=
    fun j => ((hD.memLp_g hh j).sub (memLp_const _)).const_mul _
  rw [integral_normSq_sum_pi U (fun j x => (vol : ℂ) * ((χ x : ℂ) * h x - ∫ x, (χ x : ℂ) * h x ∂U j)) hZ
    fun j => by
      rw [integral_const_mul, integral_sub ((hD.memLp_g hh j).integrable le_rfl) (integrable_const _),
        integral_const]; simp]
  have hmem : ∀ j, MemLp (fun x => ‖(χ x : ℂ) * h x - (χ (y j) : ℂ) * h (y j)‖ ^ 2) 1 (U j) := fun j => by
    have := ((hD.memLp_g hh j (p := 2)).sub (memLp_const ((χ (y j) : ℂ) * h (y j))))
    exact (memLp_one_iff_integrable).2 ((memLp_two_iff_integrable_sq_norm this.aestronglyMeasurable).1 this)
  rw [integral_const_mul, integral_finsetSum _ fun j _ =>
    (memLp_comp_eval U j (hmem j)).integrable le_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_comp_eval U j (g := fun x => ‖(χ x : ℂ) * h x - (χ (y j) : ℂ) * h (y j)‖ ^ 2)
    (hmem j).aestronglyMeasurable]
  simp_rw [norm_mul (vol : ℂ), mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_normSq_sub_mean_le (U j) (hD.memLp_g hh j) _) (sq_nonneg _)

end DesignII

/-! ### Lemma `lem:quadleak`, design (II) -/

section QuadleakII

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasure μ]
  {Y : E → (E → ℝ) → ℝ} (hY : IsContMod μ Y)

section Pointwise

include hY

lemma IsContMod.gaussC_lin (a b : ℂ) (x y : E) :
    GaussC μ (fun ω => a * (Y x ω : ℂ) - b * (Y y ω : ℂ)) :=
  ((GaussC.ofReal (hY.inGauss x)).const_mul a).sub ((GaussC.ofReal (hY.inGauss y)).const_mul b)

/-- `E|a Y(x) - b Y(y)|² ≤ 2|a - b|² σ² + 2|b|² E(Y(x) - Y(y))²`. -/
lemma IsContMod.integral_normSq_lin_le (a b : ℂ) (x y : E) :
    ∫ ω, ‖a * (Y x ω : ℂ) - b * (Y y ω : ℂ)‖ ^ 2 ∂(gaussianField μ) ≤
      2 * ‖a - b‖ ^ 2 * spectralCov μ 0 + 2 * ‖b‖ ^ 2 * (2 * (spectralCov μ 0 - spectralCov μ (x - y))) := by
  have hx := (hY.inGauss x).integrable_sq hS_gauss
  have hxy := ((hY.inGauss x).sub (hY.inGauss y)).integrable_sq hS_gauss
  have hR : Integrable (fun ω => 2 * ‖a - b‖ ^ 2 * Y x ω ^ 2 + 2 * ‖b‖ ^ 2 * (Y x ω - Y y ω) ^ 2)
      (gaussianField μ) := (hx.const_mul _).add (hxy.const_mul _)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _) hR
    (Filter.Eventually.of_forall fun ω => ?_)).trans_eq ?_
  · have e : a * (Y x ω : ℂ) - b * (Y y ω : ℂ) = (a - b) * (Y x ω : ℂ) + b * ((Y x ω - Y y ω : ℝ) : ℂ) := by
      push_cast; ring
    simp only
    rw [e]
    have h1 := norm_add_le ((a - b) * (Y x ω : ℂ)) (b * ((Y x ω - Y y ω : ℝ) : ℂ))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 : ‖(a - b) * (Y x ω : ℂ) + b * ((Y x ω - Y y ω : ℝ) : ℂ)‖ ^ 2 ≤
        (‖a - b‖ * |Y x ω| + ‖b‖ * |Y x ω - Y y ω|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖a - b‖ * |Y x ω| + ‖b‖ * |Y x ω - Y y ω|) ^ 2 ≤
        2 * ‖a - b‖ ^ 2 * Y x ω ^ 2 + 2 * ‖b‖ ^ 2 * (Y x ω - Y y ω) ^ 2 := by
      have := sq_nonneg (‖a - b‖ * |Y x ω| - ‖b‖ * |Y x ω - Y y ω|)
      have e1 : |Y x ω| ^ 2 = Y x ω ^ 2 := sq_abs _
      have e2 : |Y x ω - Y y ω| ^ 2 = (Y x ω - Y y ω) ^ 2 := sq_abs _
      nlinarith
    exact h2.trans h3
  · rw [integral_add (hx.const_mul _) (hxy.const_mul _), integral_const_mul, integral_const_mul,
      hY.integral_sq, hY.integral_sub_sq]

lemma IsContMod.integral_sq_lin_le (a b : ℝ) (x y : E) :
    ∫ ω, (a * Y x ω - b * Y y ω) ^ 2 ∂(gaussianField μ) ≤
      2 * (a - b) ^ 2 * spectralCov μ 0 + 2 * b ^ 2 * (2 * (spectralCov μ 0 - spectralCov μ (x - y))) := by
  have := hY.integral_normSq_lin_le (a : ℂ) (b : ℂ) x y
  have e : ∀ ω, ‖(a : ℂ) * (Y x ω : ℂ) - (b : ℂ) * (Y y ω : ℂ)‖ ^ 2 = (a * Y x ω - b * Y y ω) ^ 2 := by
    intro ω; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simp_rw [e] at this
  rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs] at this
  exact this

lemma IsContMod.measurable_comp {β : Type*} [MeasurableSpace β] {τ : (E → ℝ) × β → E} (hτ : Measurable τ) :
    Measurable fun q : (E → ℝ) × β => Y (τ q) q.1 :=
  hY.measurable_uncurry.comp (measurable_fst.prodMk hτ)

end Pointwise

variable {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [SFinite ν] {χ : E → ℝ} {J : Type*} [Fintype J]
  {cell : J → Set E} {U : J → Measure E} [∀ j, IsProbabilityMeasure (U j)] {vol r L M : ℝ}
  (hD : DesignII ν χ cell U vol r L M)
include hY hD

/-- **`lem:quadleak` (II), centring**: for every field path, `E_θ X^T_k = X_k`, i.e. `E(E_k | Y) = 0`. -/
theorem quadleakII_unbiased (k : E) (ω : E → ℝ) :
    ∫ θ, quadCoeffII vol Y χ k ω θ ∂(Measure.pi U) = pathX ν Y χ k ω := by
  have hh : Continuous fun t => ew k t * (Y t ω : ℂ) :=
    (continuous_ew k).mul (Complex.continuous_ofReal.comp (hY.cont ω))
  have e1 : quadCoeffII vol Y χ k ω = fun θ : J → E =>
      (vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * (ew k (θ j) * (Y (θ j) ω : ℂ)) := by
    funext θ; simp only [quadCoeffII, mul_assoc]
  rw [e1, hD.mean hh]
  simp only [pathX, mul_assoc]

/-- **`lem:quadleak` (II), upper bound on `e_k²`**: with `δ ≥ sup_{|x-y| ≤ r} E(Y(x) - Y(y))²` (`hδ`),
`e_k² ≤ vol² · #cells · (2 (L r + M min(2, |k| r))² σ² + 2 M² δ)`; in the paper `vol = h^d`, `r = √d h`,
`#cells · vol ≤ C`, which is `e_k² ≤ C h^d {min(1, h²|k|²) + h² + δ_Y(h)}`. -/
theorem quadleakII_ek2_le (hL : 0 ≤ L) {δ : ℝ}
    (hδ : ∀ x y : E, dist x y ≤ r → 2 * (spectralCov μ 0 - spectralCov μ (x - y)) ≤ δ) (k : E) :
    ∫ ω, ∫ θ, ‖quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω‖ ^ 2 ∂(Measure.pi U) ∂(gaussianField μ) ≤
      vol ^ 2 * Fintype.card J *
        (2 * (L * r + M * min 2 (‖k‖ * r)) ^ 2 * spectralCov μ 0 + 2 * M ^ 2 * δ) := by
  choose y hy using hD.exists_mem
  set B := 2 * (L * r + M * min 2 (‖k‖ * r)) ^ 2 * spectralCov μ 0 + 2 * M ^ 2 * δ
  let a : E → ℂ := fun t => (χ t : ℂ) * ew k t
  have hφ : ∀ ω, ∫ θ, ‖quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω‖ ^ 2 ∂(Measure.pi U) ≤
      ∫ θ, vol ^ 2 * ∑ j, ‖a (θ j) * (Y (θ j) ω : ℂ) - a (y j) * (Y (y j) ω : ℂ)‖ ^ 2 ∂(Measure.pi U) := by
    intro ω
    have hh : Continuous fun t => ew k t * (Y t ω : ℂ) :=
      (continuous_ew k).mul (Complex.continuous_ofReal.comp (hY.cont ω))
    have e1 : ∀ θ : J → E, quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω =
        (vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * (ew k (θ j) * (Y (θ j) ω : ℂ)) -
          ∫ x, (χ x : ℂ) * (ew k x * (Y x ω : ℂ)) ∂ν := by
      intro θ; simp only [quadCoeffII, pathX, mul_assoc]
    simp_rw [e1]
    refine (hD.condVar_le hh y).trans_eq ?_
    simp only [a, mul_assoc]
  have hσ : 0 ≤ spectralCov μ 0 := by rw [← hY.integral_sq 0]; exact integral_nonneg fun _ => sq_nonneg _
  have hcell : ∀ x j, x ∈ cell j → ∫ ω, ‖a x * (Y x ω : ℂ) - a (y j) * (Y (y j) ω : ℂ)‖ ^ 2 ∂(gaussianField μ) ≤ B := by
    intro x j hx
    have hd := hD.diam j x (y j) hx (hy j)
    refine (hY.integral_normSq_lin_le _ _ x (y j)).trans ?_
    have hab : ‖a x - a (y j)‖ ≤ L * r + M * min 2 (‖k‖ * r) := by
      have e : a x - a (y j) = ((χ x - χ (y j) : ℝ) : ℂ) * ew k x + (χ (y j) : ℂ) * (ew k x - ew k (y j)) := by
        simp only [a]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_ew, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact (hD.lip x (y j)).trans (mul_le_mul_of_nonneg_left hd hL)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul (hD.bdd _) (le_min (norm_ew_sub_le_two k x (y j)) ?_) (norm_nonneg _) (le_trans (abs_nonneg _) (hD.bdd 0))
        exact (norm_ew_sub_le k x (y j)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    have hb : ‖a (y j)‖ ≤ M := by
      simp only [a]; rw [norm_mul, norm_ew, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hD.bdd _
    have hab2 : ‖a x - a (y j)‖ ^ 2 ≤ (L * r + M * min 2 (‖k‖ * r)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hab 2
    have hb2 : ‖a (y j)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hδ' := hδ x (y j) hd
    have hK : 0 ≤ 2 * (spectralCov μ 0 - spectralCov μ (x - y j)) := by
      rw [← hY.integral_sub_sq]; exact integral_nonneg fun _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right hab2 hσ
    have := mul_le_mul hb2 hδ' hK (sq_nonneg M)
    simp only [B]; nlinarith
  have hFm : Measurable (fun q : (E → ℝ) × (J → E) => vol ^ 2 * ∑ j,
      ‖a (q.2 j) * (Y (q.2 j) q.1 : ℂ) - a (y j) * (Y (y j) q.1 : ℂ)‖ ^ 2) := by
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
    have hθj : Measurable fun q : (E → ℝ) × (J → E) => q.2 j := (measurable_pi_apply j).comp measurable_snd
    have ha : Measurable a := ((Complex.continuous_ofReal.comp hD.cont).mul (continuous_ew k)).measurable
    refine (((ha.comp hθj).mul (Complex.measurable_ofReal.comp (hY.measurable_comp hθj))).sub
      (measurable_const.mul (Complex.measurable_ofReal.comp ((hY.meas (y j)).comp measurable_fst)))).norm.pow_const 2
  have key := integral_le_of_integral_le (gaussianField μ) (Measure.pi U)
    (F := fun ω θ => vol ^ 2 * ∑ j, ‖a (θ j) * (Y (θ j) ω : ℂ) - a (y j) * (Y (y j) ω : ℂ)‖ ^ 2)
    (b := fun _ => vol ^ 2 * Fintype.card J * B)
    (fun ω => integral_nonneg fun θ => sq_nonneg _) hφ
    (fun ω θ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hFm.aemeasurable
    (Filter.Eventually.of_forall fun θ => (integrable_finsetSum _ fun j _ =>
      (hY.gaussC_lin _ _ _ _).integrable_normSq).const_mul _)
    (integrable_const _) ?_
  · refine key.trans_eq ?_
    rw [integral_const]; simp
  · filter_upwards [hD.ae_mem_pi] with θ hθ
    rw [integral_const_mul, integral_finsetSum _ fun j _ => (hY.gaussC_lin _ _ _ _).integrable_normSq,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∑ j, ∫ ω, ‖a (θ j) * (Y (θ j) ω : ℂ) - a (y j) * (Y (y j) ω : ℂ)‖ ^ 2 ∂(gaussianField μ)
        ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ => hcell (θ j) j (hθ j)
      _ = Fintype.card J * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **`lem:quadleak` (II), the cross term**: for all complex `c` and frequencies `|k| ≤ N`,
`E|Σ_k c_k conj(X_k) E_k|² ≤ η Σ_k |c_k|² v_k` with
`η = vol² · #cells · 6 G (M² σ² N² r² + 2 L² r² σ² + 2 M² δ)`; in the paper this is
`η_N = C h^d {h² N² + h² + δ_Y(h)}`. `G` bounds `‖Γ‖` in the weighted form `hΓ`. -/
theorem quadleakII_cross (hL : 0 ≤ L) {δ : ℝ}
    (hδ : ∀ x y : E, dist x y ≤ r → 2 * (spectralCov μ 0 - spectralCov μ (x - y)) ≤ δ)
    (Ks : Finset E) (c : E → ℂ) {G : ℝ} (hG : 0 ≤ G)
    (hΓ : ∀ w : E → ℂ, ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathX ν Y χ k ω)‖ ^ 2 ∂(gaussianField μ) ≤
      G * ∑ k ∈ Ks, ‖w k‖ ^ 2 * coeffVar μ ν Y χ k) {N : ℝ} (hN : ∀ k ∈ Ks, ‖k‖ ≤ N) :
    ∫ ω, ∫ θ, ‖∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) * (quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω)‖ ^ 2
        ∂(Measure.pi U) ∂(gaussianField μ) ≤
      vol ^ 2 * Fintype.card J * (6 * G * (M ^ 2 * spectralCov μ 0 * (N * r) ^ 2 +
        2 * L ^ 2 * r ^ 2 * spectralCov μ 0 + 2 * M ^ 2 * δ)) * ∑ k ∈ Ks, ‖c k‖ ^ 2 * coeffVar μ ν Y χ k := by
  have hχi : Integrable χ ν := hD.cont.integrable_of_hasCompactSupport hD.supp
  choose y hy using hD.exists_mem
  set σ2 := spectralCov μ 0
  set V := ∑ k ∈ Ks, ‖c k‖ ^ 2 * coeffVar μ ν Y χ k
  set B := 6 * G * (M ^ 2 * σ2 * (N * r) ^ 2 + 2 * L ^ 2 * r ^ 2 * σ2 + 2 * M ^ 2 * δ) * V
  have hσ : 0 ≤ spectralCov μ 0 := by rw [← hY.integral_sq 0]; exact integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hD.bdd 0)
  let S : (E → ℝ) → E → ℂ := fun ω t => ∑ k ∈ Ks, (c k * ew k t) * conj (pathX ν Y χ k ω)
  let h : (E → ℝ) → E → ℂ := fun ω t => (Y t ω : ℂ) * S ω t
  have hhc : ∀ ω, Continuous (h ω) := fun ω =>
    (Complex.continuous_ofReal.comp (hY.cont ω)).mul
      (continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_ew k)).mul continuous_const)
  have hSg : ∀ t, GaussC μ (fun ω => S ω t) := fun t => hY.gaussC_sum hχi Ks (fun k => c k * ew k t)
  -- the cross term is a centred stratified sum
  have hθ : ∀ (ω : E → ℝ) (θ : J → E), ∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) *
      (quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω) = (vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * h ω (θ j) - ∫ t, (χ t : ℂ) * h ω t ∂ν := by
    intro ω θ
    have hint : ∫ t, (χ t : ℂ) * h ω t ∂ν = ∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) * pathX ν Y χ k ω := by
      have hpt : (fun t => (χ t : ℂ) * h ω t) = fun t => ∑ k ∈ Ks,
          c k * conj (pathX ν Y χ k ω) * ((χ t : ℂ) * ew k t * (Y t ω : ℂ)) := by
        funext t; simp only [h, S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_; ring
      rw [hpt, integral_finsetSum _ fun k _ => ?_]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, pathX]
      · refine ((((Complex.continuous_ofReal.comp hD.cont).mul (continuous_ew k)).mul
          (Complex.continuous_ofReal.comp (hY.cont ω))).integrable_of_hasCompactSupport ?_).const_mul _
        exact ((hD.supp.comp_left Complex.ofReal_zero).mul_right).mul_right
    rw [hint]
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [quadCoeffII, h, S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hφ : ∀ ω, ∫ θ, ‖∑ k ∈ Ks, c k * conj (pathX ν Y χ k ω) *
      (quadCoeffII vol Y χ k ω θ - pathX ν Y χ k ω)‖ ^ 2 ∂(Measure.pi U) ≤
      ∫ θ, vol ^ 2 * ∑ j, ‖(χ (θ j) : ℂ) * h ω (θ j) - (χ (y j) : ℂ) * h ω (y j)‖ ^ 2 ∂(Measure.pi U) := by
    intro ω
    simp_rw [hθ ω]
    exact hD.condVar_le (hhc ω) y
  -- the field second moment of one cell
  let A : E → (E → ℝ) → ℝ := fun x ω => χ x * Y x ω
  have hpt : ∀ x z ω, (χ x : ℂ) * h ω x - (χ z : ℂ) * h ω z =
      ((A x ω : ℝ) : ℂ) * (S ω x - S ω z) + ((A x ω - A z ω : ℝ) : ℂ) * S ω z := by
    intro x z ω; simp only [h, A]; push_cast; ring
  have hAg : ∀ x, InGaussSpace (gaussianSpace μ Set.univ) (A x) := fun x => (hY.inGauss x).const_mul _
  have hDg : ∀ x z, InGaussSpace (gaussianSpace μ Set.univ) (fun ω => A x ω - A z ω) :=
    fun x z => (hAg x).sub (hAg z)
  have hΔg : ∀ x z, GaussC μ (fun ω => S ω x - S ω z) := fun x z => (hSg x).sub (hSg z)
  have hdom : ∀ x z ω, ‖(χ x : ℂ) * h ω x - (χ z : ℂ) * h ω z‖ ^ 2 ≤
      2 * (A x ω ^ 2 * ‖S ω x - S ω z‖ ^ 2) + 2 * ((A x ω - A z ω) ^ 2 * ‖S ω z‖ ^ 2) := by
    intro x z ω
    rw [hpt]
    have h1 := norm_add_le (((A x ω : ℝ) : ℂ) * (S ω x - S ω z)) (((A x ω - A z ω : ℝ) : ℂ) * S ω z)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have := sq_nonneg (|A x ω| * ‖S ω x - S ω z‖ - |A x ω - A z ω| * ‖S ω z‖)
    have e1 : |A x ω| ^ 2 = A x ω ^ 2 := sq_abs _
    have e2 : |A x ω - A z ω| ^ 2 = (A x ω - A z ω) ^ 2 := sq_abs _
    nlinarith
  have hint1 : ∀ x z, Integrable (fun ω => 2 * (A x ω ^ 2 * ‖S ω x - S ω z‖ ^ 2) +
      2 * ((A x ω - A z ω) ^ 2 * ‖S ω z‖ ^ 2)) (gaussianField μ) := fun x z =>
    ((integrable_sq_mul_normSq hS_gauss (hAg x) (hΔg x z).1 (hΔg x z).2).const_mul 2).add
      ((integrable_sq_mul_normSq hS_gauss (hDg x z) (hSg z).1 (hSg z).2).const_mul 2)
  have hFi : ∀ x z, Integrable (fun ω => ‖(χ x : ℂ) * h ω x - (χ z : ℂ) * h ω z‖ ^ 2) (gaussianField μ) := by
    intro x z
    refine (hint1 x z).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · have hSm : ∀ t, Measurable fun ω => S ω t := fun t => Finset.measurable_sum _ fun k _ =>
        measurable_const.mul (Complex.continuous_conj.measurable.comp (hY.measurable_pathX hD.cont.measurable k))
      have hm : Measurable (fun ω => ‖(χ x : ℂ) * ((Y x ω : ℂ) * S ω x) -
          (χ z : ℂ) * ((Y z ω : ℂ) * S ω z)‖ ^ 2) :=
        ((measurable_const.mul ((Complex.measurable_ofReal.comp (hY.meas x)).mul (hSm x))).sub
          (measurable_const.mul ((Complex.measurable_ofReal.comp (hY.meas z)).mul (hSm z)))).norm.pow_const 2
      exact hm.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom x z ω
  have hcell : ∀ x z, dist x z ≤ r →
      ∫ ω, ‖(χ x : ℂ) * h ω x - (χ z : ℂ) * h ω z‖ ^ 2 ∂(gaussianField μ) ≤ B := by
    intro x z hd
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _) (hint1 x z)
      (Filter.Eventually.of_forall (hdom x z))).trans ?_
    rw [integral_add ((integrable_sq_mul_normSq hS_gauss (hAg x) (hΔg x z).1 (hΔg x z).2).const_mul 2)
      ((integrable_sq_mul_normSq hS_gauss (hDg x z) (hSg z).1 (hSg z).2).const_mul 2),
      integral_const_mul, integral_const_mul]
    have b1 := integral_sq_mul_normSq_le hS_gauss (hAg x) (hΔg x z).1 (hΔg x z).2
    have b2 := integral_sq_mul_normSq_le hS_gauss (hDg x z) (hSg z).1 (hSg z).2
    set T1 := ∫ ω, A x ω ^ 2 ∂(gaussianField μ)
    set T2 := ∫ ω, ‖S ω x - S ω z‖ ^ 2 ∂(gaussianField μ)
    set T3 := ∫ ω, (A x ω - A z ω) ^ 2 ∂(gaussianField μ)
    set T4 := ∫ ω, ‖S ω z‖ ^ 2 ∂(gaussianField μ)
    have hT1 : T1 ≤ M ^ 2 * σ2 := by
      simp only [T1, A, mul_pow]
      rw [integral_const_mul, hY.integral_sq]
      exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD.bdd x) 2) hσ
    have hT2 : T2 ≤ G * ((N * r) ^ 2 * V) := by
      have e : ∀ ω, S ω x - S ω z = ∑ k ∈ Ks, (c k * (ew k x - ew k z)) * conj (pathX ν Y χ k ω) := by
        intro ω; simp only [S, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [T2, e]
      refine (hΓ _).trans (mul_le_mul_of_nonneg_left ?_ hG)
      simp only [V, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hv : 0 ≤ coeffVar μ ν Y χ k := integral_nonneg fun _ => sq_nonneg _
      rw [norm_mul, mul_pow]
      have hk : ‖ew k x - ew k z‖ ^ 2 ≤ (N * r) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_ew_sub_le k x z).trans ?_) 2
        exact mul_le_mul (hN k hk) hd dist_nonneg ((norm_nonneg k).trans (hN k hk))
      have := mul_le_mul_of_nonneg_left hk (sq_nonneg ‖c k‖)
      nlinarith [mul_le_mul_of_nonneg_right this hv]
    have hT3 : T3 ≤ 2 * L ^ 2 * r ^ 2 * σ2 + 2 * M ^ 2 * δ := by
      have := hY.integral_sq_lin_le (χ x) (χ z) x z
      refine this.trans ?_
      have h1 : (χ x - χ z) ^ 2 ≤ L ^ 2 * r ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hD.lip x z).trans (mul_le_mul_of_nonneg_left hd hL)) 2
      have h2 : χ z ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hD.bdd z) 2
      have hK : 0 ≤ 2 * (spectralCov μ 0 - spectralCov μ (x - z)) := by
        rw [← hY.integral_sub_sq]; exact integral_nonneg fun _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right h1 hσ
      have := mul_le_mul h2 (hδ x z hd) hK (sq_nonneg M)
      nlinarith
    have hT4 : T4 ≤ G * V := by
      refine (hΓ _).trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_ew, mul_one]
    have p1 : 0 ≤ T1 := integral_nonneg fun _ => sq_nonneg _
    have p2 : 0 ≤ T2 := integral_nonneg fun _ => sq_nonneg _
    have p3 : 0 ≤ T3 := integral_nonneg fun _ => sq_nonneg _
    have p4 : 0 ≤ T4 := integral_nonneg fun _ => sq_nonneg _
    have m1 : T1 * T2 ≤ M ^ 2 * σ2 * (G * ((N * r) ^ 2 * V)) :=
      mul_le_mul hT1 hT2 p2 (mul_nonneg (sq_nonneg _) hσ)
    have m2 : T3 * T4 ≤ (2 * L ^ 2 * r ^ 2 * σ2 + 2 * M ^ 2 * δ) * (G * V) :=
      mul_le_mul hT3 hT4 p4 (p3.trans hT3)
    simp only [B]
    nlinarith
  -- assemble
  have hSm2 : ∀ {τ : (E → ℝ) × (J → E) → E}, Measurable τ → Measurable fun q => S q.1 (τ q) := by
    intro τ hτ
    exact Finset.measurable_sum _ fun k _ => (measurable_const.mul ((continuous_ew k).measurable.comp hτ)).mul
      (Complex.continuous_conj.measurable.comp ((hY.measurable_pathX hD.cont.measurable k).comp measurable_fst))
  have hFm : Measurable (fun q : (E → ℝ) × (J → E) => vol ^ 2 * ∑ j,
      ‖(χ (q.2 j) : ℂ) * h q.1 (q.2 j) - (χ (y j) : ℂ) * h q.1 (y j)‖ ^ 2) := by
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
    have hθj : Measurable fun q : (E → ℝ) × (J → E) => q.2 j := (measurable_pi_apply j).comp measurable_snd
    have hc : Measurable fun q : (E → ℝ) × (J → E) => y j := measurable_const
    refine ((((Complex.measurable_ofReal.comp (hD.cont.measurable.comp hθj)).mul
      ((Complex.measurable_ofReal.comp (hY.measurable_comp hθj)).mul (hSm2 hθj))).sub
      (measurable_const.mul ((Complex.measurable_ofReal.comp (hY.measurable_comp hc)).mul (hSm2 hc)))).norm.pow_const 2)
  have key := integral_le_of_integral_le (gaussianField μ) (Measure.pi U)
    (F := fun ω θ => vol ^ 2 * ∑ j, ‖(χ (θ j) : ℂ) * h ω (θ j) - (χ (y j) : ℂ) * h ω (y j)‖ ^ 2)
    (b := fun _ => vol ^ 2 * Fintype.card J * B)
    (fun ω => integral_nonneg fun θ => sq_nonneg _) hφ
    (fun ω θ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hFm.aemeasurable
    (Filter.Eventually.of_forall fun θ => (integrable_finsetSum _ fun j _ => hFi _ _).const_mul _)
    (integrable_const _) ?_
  · refine key.trans_eq ?_
    rw [integral_const]; simp [B]; ring
  · filter_upwards [hD.ae_mem_pi] with θ hθ
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hFi _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∑ j, ∫ ω, ‖(χ (θ j) : ℂ) * h ω (θ j) - (χ (y j) : ℂ) * h ω (y j)‖ ^ 2 ∂(gaussianField μ)
        ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ => hcell (θ j) (y j) (hD.diam j _ _ (hθ j) (hy j))
      _ = Fintype.card J * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QuadleakII

/-! ### The sinc inequality of the lower bound in (II) -/

section Sinc

/-- `sin² x ≤ x² (1 - a x²)` for `|x| ≤ 1`, `a = 47/300`. -/
lemma sin_sq_le_small {x : ℝ} (hx : |x| ≤ 1) : Real.sin x ^ 2 ≤ x ^ 2 * (1 - 47 / 300 * x ^ 2) := by
  have hb := Real.sin_bound hx
  rw [abs_le] at hb
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) hx (by norm_num)
  have ha3 : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ, sq_abs, mul_comm]
  -- `|sin x| ≤ |x| (1 - (47/300) x²)`
  have key : |Real.sin x| ≤ |x| * (1 - 47 / 300 * x ^ 2) := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h5 ha3 hb ⊢
      have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three, abs_le.1 hx])
      rw [abs_of_nonneg hs]
      nlinarith
    · rw [abs_of_nonpos h0] at h5 ha3 hb ⊢
      have hs : Real.sin x ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0
        (by linarith [Real.pi_gt_three, abs_le.1 hx])
      rw [abs_of_nonpos hs]
      nlinarith
  have hpos : 0 ≤ 1 - 47 / 300 * x ^ 2 := by nlinarith
  have := pow_le_pow_left₀ (abs_nonneg _) key 2
  rw [sq_abs, mul_pow, sq_abs] at this
  refine this.trans ?_
  have : (1 - 47 / 300 * x ^ 2) ^ 2 ≤ 1 - 47 / 300 * x ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

/-- **1-d sinc bound**: `(sin x / x)² ≤ 1 - c₁ min(1, x²)`, `c₁ = 47/1200`, for every real `x`. -/
theorem sinc_sq_le (x : ℝ) : (Real.sin x / x) ^ 2 ≤ 1 - 47 / 1200 * min 1 (x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hx2 : 0 < x ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ hx2]
  rcases le_or_gt |x| 1 with h1 | h1
  · have := sin_sq_le_small h1
    have hm : min 1 (x ^ 2) = x ^ 2 := min_eq_right (by nlinarith [sq_abs x, abs_nonneg x])
    rw [hm]; nlinarith
  rcases le_or_gt |x| 2 with h2 | h2
  · -- `sin x = 2 sin(x/2) cos(x/2)`
    have hh : |x / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
    have hs := sin_sq_le_small hh
    have e : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have hc : Real.cos (x / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hx1 : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
    have hm : min 1 (x ^ 2) = 1 := min_eq_left hx1
    rw [hm, e, mul_pow, mul_pow]
    have h4 : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
    rw [h4] at hs
    have hs0 : 0 ≤ Real.sin (x / 2) ^ 2 := sq_nonneg _
    calc 2 ^ 2 * Real.sin (x / 2) ^ 2 * Real.cos (x / 2) ^ 2 ≤ 4 * Real.sin (x / 2) ^ 2 := by
          nlinarith [sq_nonneg (Real.cos (x / 2))]
      _ ≤ 4 * (x ^ 2 / 4 * (1 - 47 / 300 * (x ^ 2 / 4))) := by linarith
      _ ≤ (1 - 47 / 1200 * 1) * x ^ 2 := by nlinarith
  · have hx4 : 4 < x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have hm : min 1 (x ^ 2) = 1 := min_eq_left (by linarith)
    rw [hm]
    nlinarith [Real.sin_sq_le_one x]

/-- **Product sinc bound** (`lem:quadleak` (II), lower bound): for `x ∈ ℝ^d`,
`1 - ∏_i (sin x_i / x_i)² ≥ (c₁/d) min(1, Σ_i x_i²)`, `c₁ = 47/1200`. With `x_i = h ξ_i / 2` this is
`1 - ∏_i sinc²(h ξ_i/2) ≥ c min(1, h²|ξ|²)` (`sinc_prod_lower'`). -/
theorem sinc_prod_lower {d : ℕ} (x : Fin d → ℝ) :
    47 / 1200 / d * min 1 (∑ i, x i ^ 2) ≤ 1 - ∏ i, (Real.sin (x i) / x i) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => x i ^ 2) hne
  have hf1 : ∀ i, (Real.sin (x i) / x i) ^ 2 ≤ 1 := fun i =>
    (sinc_sq_le (x i)).trans (by have : 0 ≤ min 1 (x i ^ 2) := le_min zero_le_one (sq_nonneg _); linarith)
  have hprod : ∏ i, (Real.sin (x i) / x i) ^ 2 ≤ (Real.sin (x j) / x j) ^ 2 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    exact Finset.prod_le_one₀ (fun i _ => sq_nonneg _) fun i _ => hf1 i
  have hsum : ∑ i, x i ^ 2 ≤ d * x j ^ 2 := by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, x j ^ 2 := Finset.sum_le_sum fun i _ => hj i (Finset.mem_univ i)
      _ = d * x j ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hmin : min 1 (∑ i, x i ^ 2) ≤ d * min 1 (x j ^ 2) := by
    rcases le_total 1 (x j ^ 2) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans hsum
  have := sinc_sq_le (x j)
  calc 47 / 1200 / d * min 1 (∑ i, x i ^ 2) ≤ 47 / 1200 / d * (d * min 1 (x j ^ 2)) :=
        mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = 47 / 1200 * min 1 (x j ^ 2) := by field_simp
    _ ≤ 1 - (Real.sin (x j) / x j) ^ 2 := by linarith
    _ ≤ 1 - ∏ i, (Real.sin (x i) / x i) ^ 2 := by linarith

/-- The paper's form: `1 - ∏_i sinc²(h ξ_i / 2) ≥ (c₁/(4d)) min(1, h² Σ_i ξ_i²)`. -/
theorem sinc_prod_lower' {d : ℕ} (h : ℝ) (ξ : Fin d → ℝ) :
    47 / 1200 / d / 4 * min 1 (h ^ 2 * ∑ i, ξ i ^ 2) ≤
      1 - ∏ i, (Real.sin (h * ξ i / 2) / (h * ξ i / 2)) ^ 2 := by
  refine le_trans ?_ (sinc_prod_lower (fun i => h * ξ i / 2))
  have e : ∑ i, (h * ξ i / 2) ^ 2 = h ^ 2 * ∑ i, ξ i ^ 2 / 4 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hc : 0 ≤ 47 / 1200 / (d : ℝ) := by positivity
  have hm : min 1 (h ^ 2 * ∑ i, ξ i ^ 2) / 4 ≤ min 1 (h ^ 2 * ∑ i, ξ i ^ 2 / 4) := by
    have h1 := min_le_left 1 (h ^ 2 * ∑ i, ξ i ^ 2)
    have h2 := min_le_right 1 (h ^ 2 * ∑ i, ξ i ^ 2)
    refine le_min (by linarith) ?_
    rw [← Finset.sum_div]; linarith
  calc 47 / 1200 / d / 4 * min 1 (h ^ 2 * ∑ i, ξ i ^ 2) = 47 / 1200 / d * (min 1 (h ^ 2 * ∑ i, ξ i ^ 2) / 4) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm hc

end Sinc

/-! ### The modulus `δ_Y` in spectral form -/

section Delta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsFiniteMeasure μ]

/-- `E(Y(x) - Y(0))² = 2 (K(0) - K(x)) = 2 ∫ (1 - cos⟪ω, x⟫) dμ ≤ ∫ min(4, |ω|²|x|²) dμ`. -/
theorem two_mul_spectralCov_sub_le (x : E) :
    2 * (spectralCov μ 0 - spectralCov μ x) ≤ ∫ ω, min 4 (‖ω‖ ^ 2 * ‖x‖ ^ 2) ∂μ := by
  have hcos : ∀ y : E, Integrable (fun ω : E => Real.cos ⟪ω, y⟫_ℝ) μ := fun y =>
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _)
  have hmin : Integrable (fun ω : E => min 4 (‖ω‖ ^ 2 * ‖x‖ ^ 2)) μ :=
    (integrable_const (4 : ℝ)).mono'
      (continuous_const.min ((continuous_norm.pow 2).mul continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (by positivity))]; exact min_le_left _ _)
  unfold spectralCov
  rw [← integral_sub (hcos 0) (hcos x), ← integral_const_mul]
  refine integral_mono (((hcos 0).sub (hcos x)).const_mul 2) hmin fun ω => ?_
  simp only [inner_zero_right, Real.cos_zero]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := ⟪ω, x⟫_ℝ)
  have h2 := Real.neg_one_le_cos ⟪ω, x⟫_ℝ
  have h3 : ⟪ω, x⟫_ℝ ^ 2 ≤ ‖ω‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ω x) 2
  exact le_min (by linarith) (by linarith)

/-- Hence `δ = ∫ min(4, r²|ω|²) dμ` satisfies the hypothesis `hδ` of `quadleakII_ek2_le` and `quadleakII_cross`:
`sup_{|x - y| ≤ r} E(Y(x) - Y(y))² ≤ ∫ min(4, r²|ω|²) dμ(ω)`. -/
theorem delta_le_spectral {r : ℝ} (x y : E) (hxy : dist x y ≤ r) :
    2 * (spectralCov μ 0 - spectralCov μ (x - y)) ≤ ∫ ω, min 4 (‖ω‖ ^ 2 * r ^ 2) ∂μ := by
  refine (two_mul_spectralCov_sub_le μ (x - y)).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω => le_min (by norm_num) (by positivity)) ?_
    (Filter.Eventually.of_forall fun ω => ?_))
  · exact (integrable_const (4 : ℝ)).mono'
      (continuous_const.min ((continuous_norm.pow 2).mul continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (by positivity))]; exact min_le_left _ _)
  · have h : ‖x - y‖ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact hxy) 2
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left h (sq_nonneg _))

end Delta

end GaussianLean
