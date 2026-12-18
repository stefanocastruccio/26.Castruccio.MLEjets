import AsymptoticStats.WeightedChiSquare
import GaussianLean.GaussianFields.L2Gaussian
import GaussianLean.Matrices.SimultaneousDiag
import GaussianLean.GaussianFields.Conditioning

/-!
# Mixing for the second Wiener chaos (elementary route)

Setting: a probability space `(Ω, P)` and a submodule `S ⊆ L²(P)` all of whose elements are centered Gaussian
(e.g. the closed span of a Gaussian field). For a finite orthonormal family `ζ ⊆ S` and weights `λ`, the second-chaos
variable is `X = ∑ₖ λₖ(ζₖ² - 1)` (`chaosTwoSum`). The multivariate fourth-moment theorem used in the paper is replaced
by an exact factorization of `E[e^{itX + iξ}]`.

## Main results

* `norm_integral_chiSq_exp_sub_le_cm`: one-variable estimate `‖E[e^{is(ζ²-1)}e^{icζ}] - φ(s)e^{-c²/2}‖ ≤ 2|s|c²`;
* `norm_charFun_centredChiSq_pow_four_cm`: `|φ(s)|⁴ = 1/(1+4s²)`, `φ` the characteristic function of `ζ² - 1`;
* `integral_exp_chaosTwoSum_mul_exp_eq`: for `ξ ∈ S`, with `cₖ = ⟪ζₖ, ξ⟫` and `ξ⊥ = ξ - ∑ cₖζₖ` (independent of `ζ`),
  `E[e^{itX}e^{iξ}] = ∏ₖ E[e^{itλₖ(ζ²-1)}e^{icₖζ}] · E[e^{iξ⊥}]`;
* `norm_integral_exp_chaosTwoSum_mul_exp_sub_le`: `‖E[e^{itX}e^{iξ}] - e^{-t²∑λ²}E[e^{iξ}]‖
  ≤ ∑ₖ ‖φ(tλₖ) - e^{-t²λₖ²}‖ + 2 maxₖ|tλₖ| ‖ξ‖²`;
* `tendsto_integral_exp_chaosTwoSum_mul_exp` (and `_expSpan`): if `maxₖ|λₖ⁽ⁿ⁾| → 0` and `2∑ₖ(λₖ⁽ⁿ⁾)² → σ²`, then
  `E[e^{itXₙ}V] → e^{-σ²t²/2}E[V]` for `V = e^{iξ}`, `ξ ∈ S` (and for finite combinations of these);
* `ExpSpanDenseL1 S mV`: density of `span{e^{iξ} : ξ ∈ S}` in `L¹(mV)`; it is *proved* for `mV = σ(Z)` whenever the
  `Z_i` are versions of elements of `S` (`expSpanDenseL1_sigmaOfFamily`, from `GaussianLean.GaussianFields.Conditioning`),
  in particular for `σ(S)` (`expSpanDenseL1_gaussSpaceSigma`);
* `tendsto_integral_exp_chaosTwoSum_mul_of_expSpanDense` / `_of_bdd`: the same for every integrable (resp. bounded)
  `mV`-measurable `V`, given `ExpSpanDenseL1 S mV`; unconditional for `σ(S)`:
  `tendsto_integral_exp_chaosTwoSum_mul_gaussSpaceSigma`;
* `integral_chaosTwoSum_sq`: `E[X²] = 2∑ₖλₖ²`;
* `exists_chaosTwoSum_eq_quadForm`: a centred quadratic form `∑ᵢⱼAᵢⱼZᵢZⱼ - tr A` of an orthonormal family `Z ⊆ S` is
  a.s. `∑ₖ μₖ(ζₖ² - 1)` with `μ` the eigenvalues of `A` and `ζ ⊆ S` orthonormal;
* `tendsto_iSup_abs_of_tendsto_integral_exp_chaosTwoSum`: converse, if `2∑λ² → σ²` and `E[e^{itXₙ}] → e^{-σ²t²/2}`
  for one `t ≠ 0`, then `maxₖ|λₖ⁽ⁿ⁾| → 0`;
* `tendsto_integral_exp_chaosTwoSum_mul_of_tendstoInDistribution`: `lem:mixing` in paper form (`Var Xₙ → σ²`,
  `Xₙ ⇒ N(0,σ²)`) given `ExpSpanDenseL1 S mV`; unconditional for `σ(S)`:
  `tendsto_integral_exp_chaosTwoSum_mul_gaussSpaceSigma_of_tendstoInDistribution`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex GaussianLean
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace AsymptoticStats

/-! ### One-variable estimate -/

/-- `exp(i y) = cos y + i sin y` for real `y`. -/
lemma cexp_I_mul_ofReal_eq_cm (y : ℝ) : cexp (I * (y : ℂ)) = (Real.cos y : ℂ) + I * (Real.sin y : ℂ) := by
  rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring

/-- The integral of an odd function against `N(0,1)` vanishes. -/
lemma integral_gaussianReal_odd_eq_zero_cm (G : ℝ → ℂ) (hG : ∀ x, G (-x) = -G x) :
    ∫ x, G x ∂(gaussianReal 0 1) = 0 := by
  have h1 : ∫ x, G x ∂(gaussianReal 0 1) = ∫ x, G (-x) ∂(gaussianReal 0 1) := by
    have := integral_map_equiv (μ := gaussianReal 0 1) (MeasurableEquiv.neg ℝ) G
    rw [show (MeasurableEquiv.neg ℝ : ℝ → ℝ) = fun x => -x from rfl, gaussianReal_map_neg, neg_zero] at this
    exact this
  simp_rw [hG, integral_neg] at h1
  have : (2 : ℂ) * ∫ x, G x ∂(gaussianReal 0 1) = 0 := by rw [two_mul]; nth_rw 2 [h1]; ring
  simpa using this

lemma charFun_centredChiSq_eq_integral_cm (s : ℝ) :
    charFun centredChiSq s = ∫ x, cexp (I * ((s * (x ^ 2 - 1) : ℝ) : ℂ)) ∂(gaussianReal 0 1) := by
  rw [charFun_apply_real, centredChiSq, integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; congr 1; push_cast; ring

lemma charFun_gaussianReal_one_eq_integral_cm (c : ℝ) :
    ∫ x, cexp (I * ((c * x : ℝ) : ℂ)) ∂(gaussianReal 0 1) = ((Real.exp (-(c ^ 2 / 2)) : ℝ) : ℂ) := by
  have := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at this
  rw [show (fun x : ℝ => cexp (I * ((c * x : ℝ) : ℂ))) = fun x : ℝ => cexp (c * x * I) by
    funext x; push_cast; ring_nf, this, ofReal_exp]
  congr 1; push_cast; ring

lemma norm_cos_sub_exp_le_cm (c x : ℝ) :
    |Real.cos (c * x) - Real.exp (-(c ^ 2 / 2))| ≤ c ^ 2 * (x ^ 2 + 1) / 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := c * x)
  have h2 := Real.cos_le_one (c * x)
  have h3 := Real.add_one_le_exp (-(c ^ 2 / 2))
  have h4 : Real.exp (-(c ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg c])
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (c * x), sq_nonneg c]

/-- **One-variable estimate.** For `ζ ~ N(0,1)`,
`‖E[e^{is(ζ²-1)} e^{icζ}] - E[e^{is(ζ²-1)}] e^{-c²/2}‖ ≤ 2 |s| c²`. -/
theorem norm_integral_chiSq_exp_sub_le_cm (s c : ℝ) :
    ‖∫ x, cexp (I * ((s * (x ^ 2 - 1) : ℝ) : ℂ)) * cexp (I * ((c * x : ℝ) : ℂ)) ∂(gaussianReal 0 1)
      - charFun centredChiSq s * ((Real.exp (-(c ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 2 * |s| * c ^ 2 := by
  set γ := gaussianReal 0 1
  set f : ℝ → ℂ := fun x => cexp (I * ((s * (x ^ 2 - 1) : ℝ) : ℂ))
  set h : ℝ → ℂ := fun x => cexp (I * ((c * x : ℝ) : ℂ))
  set e : ℝ := Real.exp (-(c ^ 2 / 2))
  have hf : Continuous f := by fun_prop
  have hh : Continuous h := by fun_prop
  have hfn : ∀ x, ‖f x‖ = 1 := fun x => by simp only [f]; rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  have hhn : ∀ x, ‖h x‖ = 1 := fun x => by simp only [h]; rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  have bdd : ∀ {g : ℝ → ℂ} (C : ℝ), Continuous g → (∀ x, ‖g x‖ ≤ C) → Integrable g γ :=
    fun C hg hC => Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)
  have hfi : Integrable f γ := bdd 1 hf fun x => (hfn x).le
  set A : ℝ → ℂ := fun x => (f x - 1) * ((Real.cos (c * x) - e : ℝ) : ℂ)
  set B : ℝ → ℂ := fun x => I * ((f x - 1) * (Real.sin (c * x) : ℂ))
  set D : ℝ → ℂ := fun x => h x - e
  have hA : Integrable A γ := bdd (2 * 2) (by fun_prop) fun x => by
    simp only [A, norm_mul]
    gcongr
    · exact (norm_sub_le _ _).trans (by rw [hfn]; simp; norm_num)
    · rw [norm_real, Real.norm_eq_abs]
      have := Real.abs_cos_le_one (c * x)
      have : 0 < e := Real.exp_pos _
      have : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg c])
      rw [abs_le] at *; constructor <;> linarith
  have hB : Integrable B γ := bdd (2 * 1) (by fun_prop) fun x => by
    simp only [B, norm_mul, norm_I, one_mul]
    gcongr
    · exact (norm_sub_le _ _).trans (by rw [hfn]; simp; norm_num)
    · rw [norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hD : Integrable D γ := (bdd 1 hh fun x => (hhn x).le).sub (integrable_const _)
  have hsplit : (fun x => f x * h x - f x * e) = fun x => A x + B x + D x := by
    funext x
    simp only [A, B, D, h]
    rw [cexp_I_mul_ofReal_eq_cm]; push_cast; ring
  have hB0 : ∫ x, B x ∂γ = 0 := integral_gaussianReal_odd_eq_zero_cm B fun x => by
    simp only [B, f]
    rw [show (-x) ^ 2 = x ^ 2 by ring, show c * -x = -(c * x) by ring, Real.sin_neg]
    push_cast; ring
  have hD0 : ∫ x, D x ∂γ = 0 := by
    rw [integral_sub (bdd 1 hh fun x => (hhn x).le) (integrable_const _),
      charFun_gaussianReal_one_eq_integral_cm]
    simp [e]
  have heq : ∫ x, f x * h x ∂γ - charFun centredChiSq s * e = ∫ x, A x ∂γ := by
    have hc : charFun centredChiSq s = ∫ x, f x ∂γ := charFun_centredChiSq_eq_integral_cm s
    have hfh : Integrable (fun x => f x * h x) γ :=
      bdd 1 (hf.mul hh) fun x => by rw [norm_mul, hfn, hhn, one_mul]
    rw [hc, ← integral_mul_const, ← integral_sub hfh (hfi.mul_const _), hsplit, integral_add (f := fun x => A x + B x) (hA.add hB) hD, integral_add hA hB, hB0, hD0]
    simp
  rw [heq]
  have hbound : ∀ x, ‖A x‖ ≤ |s| * c ^ 2 / 2 * (x ^ 4 + 1) := fun x => by
    simp only [A, norm_mul]
    have h1 : ‖f x - 1‖ ≤ |s| * |x ^ 2 - 1| := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s * (x ^ 2 - 1))
      simpa [f, abs_mul] using this
    have h2 : ‖((Real.cos (c * x) - e : ℝ) : ℂ)‖ ≤ c ^ 2 * (x ^ 2 + 1) / 2 := by
      rw [norm_real, Real.norm_eq_abs]; exact norm_cos_sub_exp_le_cm c x
    have h3 : |x ^ 2 - 1| * (x ^ 2 + 1) ≤ x ^ 4 + 1 := by
      rcases le_total 0 (x ^ 2 - 1) with hx | hx
      · rw [abs_of_nonneg hx]; nlinarith [sq_nonneg x]
      · rw [abs_of_nonpos hx]; nlinarith [sq_nonneg x]
    calc ‖f x - 1‖ * ‖((Real.cos (c * x) - e : ℝ) : ℂ)‖
        ≤ (|s| * |x ^ 2 - 1|) * (c ^ 2 * (x ^ 2 + 1) / 2) := by gcongr
      _ = |s| * c ^ 2 / 2 * (|x ^ 2 - 1| * (x ^ 2 + 1)) := by ring
      _ ≤ |s| * c ^ 2 / 2 * (x ^ 4 + 1) := by gcongr
  have hint : Integrable (fun x : ℝ => |s| * c ^ 2 / 2 * (x ^ 4 + 1)) γ :=
    ((integrable_pow_gaussianReal 1 4).add (integrable_const 1)).const_mul _
  calc ‖∫ x, A x ∂γ‖ ≤ ∫ x, |s| * c ^ 2 / 2 * (x ^ 4 + 1) ∂γ :=
        norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
    _ = 2 * |s| * c ^ 2 := by
      rw [integral_const_mul, integral_add (integrable_pow_gaussianReal 1 4) (integrable_const 1),
        integral_pow_four_gaussianReal]
      simp; ring

open Real in
/-- **Modulus of the characteristic function of `ζ² - 1`**: `|φ(s)|⁴ = 1/(1 + 4s²)` (complex Gaussian integral). -/
theorem norm_charFun_centredChiSq_pow_four_cm (s : ℝ) :
    ‖charFun centredChiSq s‖ ^ 4 = 1 / (1 + 4 * s ^ 2) := by
  rw [charFun_centredChiSq_eq_integral_cm, integral_gaussianReal_eq_integral_smul one_ne_zero]
  set b : ℂ := 1 / 2 - I * s
  have hb : 0 < b.re := by simp [b]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • cexp (I * ((s * (x ^ 2 - 1) : ℝ) : ℂ)))
      = fun x : ℝ => (((√(2 * π))⁻¹ : ℝ) : ℂ) * cexp (-I * s) * cexp (-b * (x : ℂ) ^ 2) := by
    funext x
    rw [gaussianPDFReal, Complex.real_smul]
    simp only [NNReal.coe_one, mul_one, sub_zero, ofReal_mul, ofReal_exp]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [b]; push_cast; ring
  rw [hfun, integral_const_mul, integral_gaussian_complex hb,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_mul, norm_cpow_real,
    norm_div, norm_real, norm_real, Real.norm_of_nonneg pi_pos.le,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (√(2 * π))⁻¹), show -I * (s : ℂ) = ((-s : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, mul_one, ← Real.sqrt_eq_rpow]
  have hb2 : ‖b‖ ^ 2 = 1 / 4 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [b]; ring
  have hbpos : 0 < ‖b‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have : ‖b‖ ^ 2 = 0 := by rw [h0]; simp
    rw [hb2] at this; nlinarith [sq_nonneg s]
  rw [mul_pow, inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), div_pow, hb2]
  field_simp
  ring

/-! ### Second-chaos variables of a finite orthonormal family -/

section Chaos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The second-chaos variable `X = ∑ₖ λₖ (ζₖ² - 1)` of a finite family `ζ` in `L²(P)`. -/
noncomputable def chaosTwoSum {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P) (ω : Ω) : ℝ :=
  ∑ k, lam k * (ζ k ω ^ 2 - 1)

lemma measurable_chaosTwoSum {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P) :
    Measurable (chaosTwoSum lam ζ) := by
  unfold chaosTwoSum
  have : ∀ k, Measurable (ζ k : Ω → ℝ) := fun k => (Lp.stronglyMeasurable (ζ k)).measurable
  fun_prop

/-- **Factorization.** For `ζ` orthonormal in a submodule `S ⊆ L²(P)` of centered Gaussian elements and `ξ ∈ S`, with
`cₖ = ⟪ζₖ, ξ⟫` and `ξ⊥ = ξ - ∑ cₖ ζₖ` (independent of the `ζₖ`),
`E[e^{itX} e^{iξ}] = ∏ₖ E[e^{itλₖ(ζ²-1)} e^{icₖζ}] · E[e^{iξ⊥}]`, `ζ ~ N(0,1)`. -/
theorem integral_exp_chaosTwoSum_mul_exp_eq (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P)
    (hζS : ∀ k, ζ k ∈ S) (hζ : Orthonormal ℝ ζ) {ξ : Lp ℝ 2 P} (hξ : ξ ∈ S) (t : ℝ) :
    ∫ ω, cexp (I * ((t * chaosTwoSum lam ζ ω : ℝ) : ℂ)) * cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P
      = (∏ k, ∫ x, cexp (I * ((t * lam k * (x ^ 2 - 1) : ℝ) : ℂ))
            * cexp (I * ((⟪ζ k, ξ⟫_ℝ * x : ℝ) : ℂ)) ∂(gaussianReal 0 1))
        * ∫ ω, cexp (I * (((ξ - ∑ k, ⟪ζ k, ξ⟫_ℝ • ζ k : Lp ℝ 2 P) ω : ℝ) : ℂ)) ∂P := by
  set c : Fin m → ℝ := fun k => ⟪ζ k, ξ⟫_ℝ
  set ξp : Lp ℝ 2 P := ξ - ∑ k, c k • ζ k with hξp_def
  have hξp : ξp ∈ S := S.sub_mem hξ (S.sum_mem fun k _ => S.smul_mem _ (hζS k))
  have horth : ∀ k, ⟪ζ k, ξp⟫_ℝ = 0 := fun k => by
    rw [hξp_def, inner_sub_right, hζ.inner_right_fintype]; simp [c]
  let W : Option (Fin m) → Lp ℝ 2 P := fun i => Option.elim i ξp ζ
  have hW : ∀ i, W i ∈ S := fun i => by cases i <;> simp [W, hξp, hζS]
  have hG := hasGaussianLaw_pi_of_forall_mem S hS W hW
  have hind : iIndepFun (fun i => (W i : Ω → ℝ)) P := by
    refine hG.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
    rw [covariance_eq_inner (hS _ (hW i)) (hS _ (hW j))]
    rcases i with _ | k <;> rcases j with _ | l
    · exact absurd rfl hij
    · simp only [W, Option.elim]; rw [real_inner_comm]; exact horth l
    · exact horth k
    · exact hζ.inner_eq_zero fun h => hij (by rw [h])
  let F : Option (Fin m) → ℝ → ℂ := fun i => Option.elim i (fun x => cexp (I * (x : ℂ)))
    (fun k x => cexp (I * ((t * lam k * (x ^ 2 - 1) : ℝ) : ℂ)) * cexp (I * ((c k * x : ℝ) : ℂ)))
  have hF : ∀ i, Continuous (F i) := fun i => by cases i <;> simp only [F, Option.elim] <;> fun_prop
  have hprod := hind.integral_fun_prod_comp (f := F) (fun i => aemeasurable_Lp _)
    (fun i => (hF i).aestronglyMeasurable)
  have hae : (fun ω => cexp (I * ((t * chaosTwoSum lam ζ ω : ℝ) : ℂ)) * cexp (I * ((ξ ω : ℝ) : ℂ)))
      =ᵐ[P] fun ω => ∏ i, F i (W i ω) := by
    filter_upwards [Lp.coeFn_sub ξ (∑ k, c k • ζ k), coeFn_finset_sum Finset.univ (fun k => c k • ζ k),
      ae_all_iff.2 fun k => Lp.coeFn_smul (c k) (ζ k)] with ω h1 h2 h3
    have hx : ξ ω = ξp ω + ∑ k, c k * ζ k ω := by
      rw [h1, Pi.sub_apply, h2]; simp only [h3, Pi.smul_apply, smul_eq_mul]; ring
    rw [Fintype.prod_option]
    simp only [F, W, Option.elim]
    rw [hx, ← Complex.exp_add, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [chaosTwoSum]
    push_cast
    simp only [mul_add, Finset.mul_sum, mul_assoc]
    ring
  have hlaw : ∀ k, P.map (ζ k) = gaussianReal 0 1 := fun k => by
    rw [hS _ (hζS k), hζ.1 k]; simp
  rw [integral_congr_ae hae, hprod, Fintype.prod_option, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [F, W, Option.elim]
  rw [← hlaw k]
  exact (integral_map (aemeasurable_Lp _) (hF (some k)).aestronglyMeasurable).symm

lemma norm_integral_cexp_I_mul_le_one_cm {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (g : α → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) : ‖∫ x, g x ∂μ‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall hg)).trans ?_
  simp

lemma norm_cexp_I_mul_ofReal_cm (y : ℝ) : ‖cexp (I * (y : ℂ))‖ = 1 := by
  rw [mul_comm]; exact norm_exp_ofReal_mul_I _

/-- **Quantitative mixing bound.** With `sₖ = t λₖ` and `φ` the characteristic function of `ζ² - 1`,
`‖E[e^{itX} e^{iξ}] - e^{-∑ sₖ²} E[e^{iξ}]‖ ≤ ∑ₖ ‖φ(sₖ) - e^{-sₖ²}‖ + 2 maxₖ |sₖ| ‖ξ‖²`. -/
theorem norm_integral_exp_chaosTwoSum_mul_exp_sub_le (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P)
    (hζS : ∀ k, ζ k ∈ S) (hζ : Orthonormal ℝ ζ) {ξ : Lp ℝ 2 P} (hξ : ξ ∈ S) (t : ℝ) :
    ‖∫ ω, cexp (I * ((t * chaosTwoSum lam ζ ω : ℝ) : ℂ)) * cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P
      - cexp (-((∑ k, (t * lam k) ^ 2 : ℝ) : ℂ)) * ∫ ω, cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P‖
      ≤ ∑ k, ‖charFun centredChiSq (t * lam k) - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ))‖
        + 2 * (⨆ k, |t * lam k|) * ‖ξ‖ ^ 2 := by
  set γ := gaussianReal 0 1
  set c : Fin m → ℝ := fun k => ⟪ζ k, ξ⟫_ℝ
  have h0 : ∫ ω, cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P
      = ∫ ω, cexp (I * (((0 : ℝ) * chaosTwoSum lam ζ ω : ℝ) : ℂ)) * cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P := by
    simp
  rw [h0, integral_exp_chaosTwoSum_mul_exp_eq S hS lam ζ hζS hζ hξ t,
    integral_exp_chaosTwoSum_mul_exp_eq S hS lam ζ hζS hζ hξ 0]
  set J := ∫ ω, cexp (I * (((ξ - ∑ k, ⟪ζ k, ξ⟫_ℝ • ζ k : Lp ℝ 2 P) ω : ℝ) : ℂ)) ∂P
  have hJ : ‖J‖ ≤ 1 := norm_integral_cexp_I_mul_le_one_cm P _ fun ω => (norm_cexp_I_mul_ofReal_cm _).le
  set a : Fin m → ℂ := fun k => ∫ x, cexp (I * ((t * lam k * (x ^ 2 - 1) : ℝ) : ℂ))
    * cexp (I * ((c k * x : ℝ) : ℂ)) ∂γ
  set e : Fin m → ℝ := fun k => Real.exp (-(c k ^ 2 / 2))
  have hk0 : ∀ k, ∫ x, cexp (I * (((0 : ℝ) * lam k * (x ^ 2 - 1) : ℝ) : ℂ))
      * cexp (I * ((c k * x : ℝ) : ℂ)) ∂γ = (e k : ℂ) := fun k => by
    simp only [zero_mul, ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    exact charFun_gaussianReal_one_eq_integral_cm _
  have hk0' : (∏ k, ∫ x, cexp (I * (((0 : ℝ) * lam k * (x ^ 2 - 1) : ℝ) : ℂ))
      * cexp (I * ((⟪ζ k, ξ⟫_ℝ * x : ℝ) : ℂ)) ∂(gaussianReal 0 1)) = ∏ k, (e k : ℂ) :=
    Finset.prod_congr rfl fun k _ => hk0 k
  rw [hk0']
  have hexp : cexp (-((∑ k, (t * lam k) ^ 2 : ℝ) : ℂ)) = ∏ k, cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)) := by
    rw [ofReal_sum, ← Finset.sum_neg_distrib, Complex.exp_sum]
  have he1 : ∀ k, ‖((e k : ℝ) : ℂ)‖ ≤ 1 := fun k => by
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (c k)])
  have hq1 : ∀ k, ‖cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ))‖ ≤ 1 := fun k => by
    simpa using norm_exp_neg_sq_le_one (t * lam k)
  have hrw : (∏ k, a k) * J - cexp (-((∑ k, (t * lam k) ^ 2 : ℝ) : ℂ)) * ((∏ k, (e k : ℂ)) * J)
      = ((∏ k, a k) - ∏ k, (cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)) * (e k : ℂ))) * J := by
    rw [hexp, Finset.prod_mul_distrib]; ring
  rw [hrw, norm_mul]
  have ha1 : ∀ k, ‖a k‖ ≤ 1 := fun k => norm_integral_cexp_I_mul_le_one_cm γ _ fun x => by
    rw [norm_mul, norm_cexp_I_mul_ofReal_cm, norm_cexp_I_mul_ofReal_cm, one_mul]
  have hM : ∀ k, |t * lam k| ≤ ⨆ k, |t * lam k| := fun k =>
    le_ciSup (f := fun k => |t * lam k|) (Set.finite_range _).bddAbove k
  have hM0 : 0 ≤ ⨆ k, |t * lam k| := Real.iSup_nonneg fun k => abs_nonneg _
  have hbes : ∑ k, c k ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have := hζ.sum_inner_products_le (x := ξ) (s := Finset.univ)
    simpa [c, Real.norm_eq_abs, sq_abs] using this
  have hterm : ∀ k, ‖a k - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)) * (e k : ℂ)‖
      ≤ ‖charFun centredChiSq (t * lam k) - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ))‖
        + 2 * (⨆ k, |t * lam k|) * c k ^ 2 := fun k => by
    have h1 := norm_integral_chiSq_exp_sub_le_cm (t * lam k) (c k)
    have h2 : a k - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)) * (e k : ℂ)
        = (a k - charFun centredChiSq (t * lam k) * (e k : ℂ))
          + (charFun centredChiSq (t * lam k) - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ))) * (e k : ℂ) := by ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h3 : 2 * |t * lam k| * c k ^ 2 ≤ 2 * (⨆ k, |t * lam k|) * c k ^ 2 := by
      gcongr; exact hM k
    have h4 := mul_le_of_le_one_right (norm_nonneg
      (charFun centredChiSq (t * lam k) - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)))) (he1 k)
    linarith
  calc ‖(∏ k, a k) - ∏ k, (cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)) * (e k : ℂ))‖ * ‖J‖
      ≤ ‖(∏ k, a k) - ∏ k, (cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)) * (e k : ℂ))‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hJ
    _ ≤ ∑ k, ‖a k - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ)) * (e k : ℂ)‖ :=
        norm_prod_sub_prod_le_sum _ _ _ (fun k _ => ha1 k) fun k _ => by
          rw [norm_mul]; exact (mul_le_mul (hq1 k) (he1 k) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ ≤ ∑ k, (‖charFun centredChiSq (t * lam k) - cexp (-(((t * lam k) ^ 2 : ℝ) : ℂ))‖
        + 2 * (⨆ k, |t * lam k|) * c k ^ 2) := Finset.sum_le_sum fun k _ => hterm k
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      gcongr

lemma iSup_abs_mul_le_cm {m : ℕ} (t : ℝ) (lam : Fin m → ℝ) :
    ⨆ k, |t * lam k| ≤ |t| * ⨆ k, |lam k| := by
  have h0 : 0 ≤ ⨆ k, |lam k| := Real.iSup_nonneg fun k => abs_nonneg _
  refine Real.iSup_le (fun k => ?_) (mul_nonneg (abs_nonneg t) h0)
  rw [abs_mul]
  gcongr
  exact le_ciSup (f := fun k => |lam k|) (Set.finite_range _).bddAbove k

/-- If `maxₖ |λₖ⁽ⁿ⁾| → 0` then `maxₖ |t λₖ⁽ⁿ⁾| → 0`. -/
lemma tendsto_iSup_abs_mul_cm {ι : Type*} {l : Filter ι} {m : ι → ℕ} (lam : ∀ n, Fin (m n) → ℝ)
    (hmax : Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ⨆ k, |t * lam n k|) l (𝓝 0) := by
  have := hmax.const_mul |t|
  rw [mul_zero] at this
  exact squeeze_zero (fun n => Real.iSup_nonneg fun k => abs_nonneg _)
    (fun n => iSup_abs_mul_le_cm t (lam n)) this

/-- The sum of the one-variable errors `∑ₖ ‖φ(sₖ) - e^{-sₖ²}‖` tends to `0` when `maxₖ |sₖ| → 0` and `∑ₖ sₖ²` stays
bounded. -/
lemma tendsto_sum_norm_charFun_centredChiSq_sub_cm {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (s : ∀ n, Fin (m n) → ℝ) (hmax : Tendsto (fun n => ⨆ k, |s n k|) l (𝓝 0)) {B : ℝ}
    (hB : ∀ᶠ n in l, ∑ k, s n k ^ 2 ≤ B) :
    Tendsto (fun n => ∑ k, ‖charFun centredChiSq (s n k) - cexp (-(((s n k) ^ 2 : ℝ) : ℂ))‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε / (2 * (|B| + 1)) := by positivity
  obtain ⟨δ, hδ, h1⟩ := norm_charFun_centredChiSq_sub_exp_le hc
  filter_upwards [(Metric.tendsto_nhds.1 hmax) δ hδ, hB] with n hn hBn
  rw [Real.dist_eq, sub_zero] at hn
  have hk : ∀ k, |s n k| ≤ δ := fun k =>
    (le_ciSup (f := fun k => |s n k|) (Set.finite_range _).bddAbove k).trans ((le_abs_self _).trans hn.le)
  have hS : 0 ≤ ∑ k, s n k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  calc ∑ k, ‖charFun centredChiSq (s n k) - cexp (-(((s n k) ^ 2 : ℝ) : ℂ))‖
      ≤ ∑ k, ε / (2 * (|B| + 1)) * s n k ^ 2 := Finset.sum_le_sum fun k _ => h1 _ (hk k)
    _ = ε / (2 * (|B| + 1)) * ∑ k, s n k ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ε / (2 * (|B| + 1)) * (|B| + 1) := by gcongr; linarith [le_abs_self B]
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- **Mixing for exponentials.** Let `ζ⁽ⁿ⁾` be finite orthonormal families in a submodule `S ⊆ L²(P)` of centered
Gaussian elements, `Xₙ = ∑ₖ λₖ⁽ⁿ⁾((ζₖ⁽ⁿ⁾)² - 1)`, with `maxₖ |λₖ⁽ⁿ⁾| → 0` and `2 ∑ₖ (λₖ⁽ⁿ⁾)² → σ²`. Then for `ξ ∈ S`,
`E[e^{itXₙ} e^{iξ}] → e^{-σ²t²/2} E[e^{iξ}]`. -/
theorem tendsto_integral_exp_chaosTwoSum_mul_exp (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0))
    (hvar : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) l (𝓝 σ2)) (t : ℝ) {ξ : Lp ℝ 2 P} (hξ : ξ ∈ S) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ))
        * cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P)) := by
  set E := ∫ ω, cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P
  have hsum : Tendsto (fun n => ∑ k, (t * lam n k) ^ 2) l (𝓝 (σ2 * t ^ 2 / 2)) := by
    have := hvar.const_mul (t ^ 2 / 2)
    refine (this.congr fun n => ?_).trans (by rw [show t ^ 2 / 2 * σ2 = σ2 * t ^ 2 / 2 by ring])
    simp only [mul_pow, ← Finset.mul_sum]; ring
  have hG : Tendsto (fun n => cexp (-((∑ k, (t * lam n k) ^ 2 : ℝ) : ℂ)) * E) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * E)) :=
    (((continuous_ofReal.neg.cexp).tendsto _).comp hsum).mul_const E
  have hmax' := tendsto_iSup_abs_mul_cm lam hmax t
  have hB : ∀ᶠ n in l, ∑ k, (t * lam n k) ^ 2 ≤ σ2 * t ^ 2 / 2 + 1 :=
    hsum.eventually (gt_mem_nhds (by linarith)) |>.mono fun _ h => h.le
  have hb : Tendsto (fun n => ∑ k, ‖charFun centredChiSq (t * lam n k)
      - cexp (-(((t * lam n k) ^ 2 : ℝ) : ℂ))‖ + 2 * (⨆ k, |t * lam n k|) * ‖ξ‖ ^ 2) l (𝓝 0) := by
    have h1 := tendsto_sum_norm_charFun_centredChiSq_sub_cm (fun n k => t * lam n k) hmax' hB
    have h2 := (hmax'.const_mul 2).mul_const (‖ξ‖ ^ 2)
    simpa using h1.add h2
  have hdiff : Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ))
        * cexp (I * ((ξ ω : ℝ) : ℂ)) ∂P - cexp (-((∑ k, (t * lam n k) ^ 2 : ℝ) : ℂ)) * E) l (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_integral_exp_chaosTwoSum_mul_exp_sub_le S hS (lam n) (ζ n)
      (hζS n) (hζ n) hξ t) hb
  simpa using hdiff.add hG

lemma aestronglyMeasurable_cexp_I_mul_Lp_cm (ξ : Lp ℝ 2 P) :
    AEStronglyMeasurable (fun ω => cexp (I * ((ξ ω : ℝ) : ℂ))) P :=
  (by fun_prop : Continuous fun x : ℝ => cexp (I * (x : ℂ))).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable ξ)

lemma aestronglyMeasurable_cexp_chaosTwoSum_cm {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P) (t : ℝ) :
    AEStronglyMeasurable (fun ω => cexp (I * ((t * chaosTwoSum lam ζ ω : ℝ) : ℂ))) P :=
  ((by fun_prop : Continuous fun x : ℝ => cexp (I * ((t * x : ℝ) : ℂ))).measurable.comp
    (measurable_chaosTwoSum lam ζ)).aestronglyMeasurable

lemma integrable_expSpan_cm {r : ℕ} (a : Fin r → ℂ) (ξ : Fin r → Lp ℝ 2 P) :
    Integrable (fun ω => ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ))) P :=
  integrable_finsetSum _ fun j _ => (Integrable.of_bound (aestronglyMeasurable_cexp_I_mul_Lp_cm (ξ j)) 1
    (Eventually.of_forall fun _ => (norm_cexp_I_mul_ofReal_cm _).le)).const_mul (a j)

/-- **Mixing for the span of exponentials**: the conclusion of `tendsto_integral_exp_chaosTwoSum_mul_exp` for
`V = ∑ⱼ aⱼ e^{iξⱼ}`, `ξⱼ ∈ S`. -/
theorem tendsto_integral_exp_chaosTwoSum_mul_expSpan (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0))
    (hvar : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) l (𝓝 σ2)) (t : ℝ) {r : ℕ} (a : Fin r → ℂ)
    (ξ : Fin r → Lp ℝ 2 P) (hξ : ∀ j, ξ j ∈ S) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ))
        * ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ)) ∂P) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ)) ∂P)) := by
  have hint : ∀ j, Integrable (fun ω => cexp (I * ((ξ j ω : ℝ) : ℂ))) P := fun j =>
    Integrable.of_bound (aestronglyMeasurable_cexp_I_mul_Lp_cm (ξ j)) 1
      (Eventually.of_forall fun ω => (norm_cexp_I_mul_ofReal_cm _).le)
  have hint2 : ∀ n j, Integrable (fun ω => cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ))
      * (a j * cexp (I * ((ξ j ω : ℝ) : ℂ)))) P := fun n j =>
    ((hint j).const_mul (a j)).bdd_mul (c := 1) (aestronglyMeasurable_cexp_chaosTwoSum_cm _ _ t)
      (Eventually.of_forall fun ω => (norm_cexp_I_mul_ofReal_cm _).le)
  have hL : ∀ n, ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ))
        * ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ)) ∂P
      = ∑ j, a j * ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ))
        * cexp (I * ((ξ j ω : ℝ) : ℂ)) ∂P := fun n => by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => hint2 n j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]; congr 1; funext ω; ring
  have hR : cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ)) ∂P
      = ∑ j, a j * (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, cexp (I * ((ξ j ω : ℝ) : ℂ)) ∂P) := by
    rw [integral_finsetSum _ fun j _ => (hint j).const_mul (a j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; ring
  simp_rw [hL]
  rw [hR]
  exact tendsto_finsetSum _ fun j _ =>
    (tendsto_integral_exp_chaosTwoSum_mul_exp S hS lam ζ hζS hζ hmax hvar t (hξ j)).const_mul (a j)

/-- **Variance of the second-chaos variable**: `E[X²] = 2 ∑ₖ λₖ²` (and `E[X] = 0`). -/
theorem integral_chaosTwoSum_sq (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P)
    (hζS : ∀ k, ζ k ∈ S) (hζ : Orthonormal ℝ ζ) :
    ∫ ω, chaosTwoSum lam ζ ω ^ 2 ∂P = 2 * ∑ k, lam k ^ 2 := by
  have hG := hasGaussianLaw_pi_of_forall_mem S hS ζ hζS
  have hind : iIndepFun (fun k => (ζ k : Ω → ℝ)) P :=
    hG.iIndepFun_of_covariance_eq_zero fun i j hij => by
      rw [covariance_eq_inner (hS _ (hζS i)) (hS _ (hζS j))]; exact hζ.inner_eq_zero hij
  set g : ℝ → ℝ := fun x => x ^ 2 - 1
  have hgm : Measurable g := by fun_prop
  set Y : Fin m → Ω → ℝ := fun k => g ∘ (ζ k : Ω → ℝ)
  have hYlaw : ∀ k, P.map (Y k) = centredChiSq := fun k => by
    show P.map (g ∘ (ζ k : Ω → ℝ)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hgm.aemeasurable (aemeasurable_Lp _), hS _ (hζS k), hζ.1 k]
    simp [centredChiSq, g]
  have hYm : ∀ k, AEMeasurable (Y k) P := fun k => hgm.comp_aemeasurable (aemeasurable_Lp _)
  have hY2 : ∀ k, MemLp (Y k) 2 P := fun k => by
    have := memLp_centredChiSq
    rw [← hYlaw k] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hYm k)).1 this
  have hEY : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k => by
    rw [← integral_centredChiSq, ← hYlaw k]
    exact (integral_map (hYm k) aestronglyMeasurable_id).symm
  have hEY2 : ∀ k, ∫ ω, Y k ω ^ 2 ∂P = 2 := fun k => by
    rw [← integral_sq_centredChiSq, ← hYlaw k]
    exact (integral_map (hYm k) (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable).symm
  have hprod : ∀ k l, ∫ ω, Y k ω * Y l ω ∂P = if k = l then 2 else 0 := fun k l => by
    split_ifs with hkl
    · subst hkl; simp_rw [← sq]; exact hEY2 k
    · rw [((hind.indepFun hkl).comp hgm hgm).integral_fun_mul_eq_mul_integral
        (hYm k).aestronglyMeasurable (hYm l).aestronglyMeasurable]
      exact mul_eq_zero_of_left (hEY k) _
  have hint : ∀ k l, Integrable (fun ω => lam k * Y k ω * (lam l * Y l ω)) P := fun k l => by
    have := ((hY2 k).const_mul (lam k)).integrable_mul ((hY2 l).const_mul (lam l))
    exact this
  have hX : ∀ ω, chaosTwoSum lam ζ ω ^ 2 = ∑ k, ∑ l, lam k * Y k ω * (lam l * Y l ω) := fun ω => by
    rw [sq, chaosTwoSum, Finset.sum_mul_sum]; rfl
  simp_rw [hX]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  simp_rw [integral_finsetSum _ fun l _ => hint _ l]
  have : ∀ k l, ∫ ω, lam k * Y k ω * (lam l * Y l ω) ∂P = lam k * lam l * (if k = l then 2 else 0) :=
    fun k l => by
      rw [← hprod k l, ← integral_const_mul]; congr 1; funext ω; ring
  simp_rw [this, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ### Bridge from centred quadratic forms (diagonalization) -/

section Bridge
open Matrix

/-- Rotated family `ζₖ = ∑ᵢ Vᵢₖ Zᵢ`. -/
noncomputable def rotateFamily {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (Z : Fin N → Lp ℝ 2 P) (k : Fin N) :
    Lp ℝ 2 P :=
  ∑ i, V i k • Z i

lemma rotateFamily_mem {N : ℕ} (S : Submodule ℝ (Lp ℝ 2 P)) (V : Matrix (Fin N) (Fin N) ℝ)
    {Z : Fin N → Lp ℝ 2 P} (hZS : ∀ i, Z i ∈ S) (k : Fin N) : rotateFamily V Z k ∈ S :=
  S.sum_mem fun i _ => S.smul_mem _ (hZS i)

lemma orthonormal_rotateFamily {N : ℕ} {V : Matrix (Fin N) (Fin N) ℝ} (hV : Vᵀ * V = 1)
    {Z : Fin N → Lp ℝ 2 P} (hZ : Orthonormal ℝ Z) : Orthonormal ℝ (rotateFamily V Z) := by
  rw [orthonormal_iff_ite]
  intro k l
  have h : ⟪rotateFamily V Z k, rotateFamily V Z l⟫_ℝ = (Vᵀ * V) k l := by
    simp only [rotateFamily, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.1 hZ]
    simp [mul_ite, mul_comm]
    rw [Matrix.mul_apply]; rfl
  rw [h, hV, Matrix.one_apply]

lemma rotateFamily_ae {N : ℕ} (V : Matrix (Fin N) (Fin N) ℝ) (Z : Fin N → Lp ℝ 2 P) :
    ∀ᵐ ω ∂P, ∀ k, rotateFamily V Z k ω = ∑ i, V i k * Z i ω := by
  rw [ae_all_iff]
  intro k
  filter_upwards [coeFn_finset_sum Finset.univ (fun i => V i k • Z i),
    ae_all_iff.2 fun i => Lp.coeFn_smul (V i k) (Z i)] with ω h1 h2
  simp only [rotateFamily, h1, h2, Pi.smul_apply, smul_eq_mul]

/-- **Diagonalization bridge.** For `Z` orthonormal in `S` and `A` symmetric with spectral decomposition
`A = V diag(μ) Vᵀ` (`VᵀV = 1`), the centred quadratic form `∑ᵢⱼ Aᵢⱼ ZᵢZⱼ - tr A` equals a.s. the second-chaos variable
`∑ₖ μₖ(ζₖ² - 1)` of the orthonormal family `ζₖ = ∑ᵢ Vᵢₖ Zᵢ` in `S`. -/
theorem chaosTwoSum_rotateFamily_ae {N : ℕ} (A V : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ)
    (hA : A = V * diagonal μ * Vᵀ) (hV : Vᵀ * V = 1) (Z : Fin N → Lp ℝ 2 P) :
    ∀ᵐ ω ∂P, chaosTwoSum μ (rotateFamily V Z) ω
      = ∑ i, ∑ j, A i j * Z i ω * Z j ω - A.trace := by
  filter_upwards [rotateFamily_ae V Z] with ω hω
  set z : Fin N → ℝ := fun i => Z i ω
  have hy : ∀ k, rotateFamily V Z k ω = (Vᵀ *ᵥ z) k := fun k => by
    rw [hω k, mulVec, dotProduct]; simp [z, transpose_apply]
  have hq : ∑ i, ∑ j, A i j * Z i ω * Z j ω = z ⬝ᵥ (A *ᵥ z) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, z]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htr : A.trace = ∑ k, μ k := by
    rw [hA, trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal]
  have hq2 : z ⬝ᵥ (A *ᵥ z) = ∑ k, μ k * (Vᵀ *ᵥ z) k ^ 2 := by
    rw [hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_diagonal]; ring
  rw [hq, hq2, htr, chaosTwoSum]
  simp only [hy, mul_sub, mul_one, Finset.sum_sub_distrib]

/-- `∑ₖ μₖ² = ∑ᵢⱼ Aᵢⱼ²` for `A = V diag(μ) Vᵀ`, `VᵀV = 1`. -/
lemma sum_sq_eq_sum_sq_of_spectral {N : ℕ} (A V : Matrix (Fin N) (Fin N) ℝ) (μ : Fin N → ℝ)
    (hA : A = V * diagonal μ * Vᵀ) (hV : Vᵀ * V = 1) :
    ∑ k, μ k ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have h1 : (A * Aᵀ).trace = ∑ i, ∑ j, A i j ^ 2 := by
    rw [Matrix.trace]; simp [Matrix.mul_apply, sq]
  have h2 : (A * Aᵀ).trace = ∑ k, μ k ^ 2 := by
    have e : A * Aᵀ = V * (diagonal μ * (Vᵀ * V) * diagonal μ) * Vᵀ := by
      rw [hA]; simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    rw [e, hV, Matrix.mul_one, diagonal_mul_diagonal, trace_mul_comm, ← Matrix.mul_assoc, hV,
      Matrix.one_mul, trace_diagonal]
    simp [sq]
  rw [← h1, h2]

/-- **Second chaos of a finite-dimensional subspace.** For `Z` orthonormal in `S` and `A` symmetric, the centred quadratic
form `∑ᵢⱼ Aᵢⱼ ZᵢZⱼ - tr A` is a.s. `∑ₖ μₖ(ζₖ² - 1)` with `μ` the eigenvalues of `A` and `ζ` orthonormal in `S`;
moreover `∑ₖ μₖ² = ∑ᵢⱼ Aᵢⱼ²`. -/
theorem exists_chaosTwoSum_eq_quadForm (S : Submodule ℝ (Lp ℝ 2 P)) {N : ℕ} (Z : Fin N → Lp ℝ 2 P)
    (hZS : ∀ i, Z i ∈ S) (hZ : Orthonormal ℝ Z) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    ∃ ζ : Fin N → Lp ℝ 2 P, (∀ k, ζ k ∈ S) ∧ Orthonormal ℝ ζ ∧
      (∑ k, hA.eigenvalues k ^ 2 = ∑ i, ∑ j, A i j ^ 2) ∧
      ∀ᵐ ω ∂P, chaosTwoSum (fun k => hA.eigenvalues k) ζ ω = ∑ i, ∑ j, A i j * Z i ω * Z j ω - A.trace := by
  obtain ⟨h1, h2⟩ := real_spectral A hA
  exact ⟨rotateFamily _ Z, rotateFamily_mem S _ hZS, orthonormal_rotateFamily h2 hZ,
    sum_sq_eq_sum_sq_of_spectral A _ _ h1 h2, chaosTwoSum_rotateFamily_ae A _ _ h1 h2 Z⟩

end Bridge

/-! ### The converse: Gaussian limit forces `maxₖ |λₖ| → 0` -/

/-- Characteristic function of the second-chaos variable: `E[e^{itX}] = ∏ₖ φ(tλₖ)`. -/
theorem integral_exp_chaosTwoSum_eq_prod (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {m : ℕ} (lam : Fin m → ℝ) (ζ : Fin m → Lp ℝ 2 P)
    (hζS : ∀ k, ζ k ∈ S) (hζ : Orthonormal ℝ ζ) (t : ℝ) :
    ∫ ω, cexp (I * ((t * chaosTwoSum lam ζ ω : ℝ) : ℂ)) ∂P = ∏ k, charFun centredChiSq (t * lam k) := by
  have h := integral_exp_chaosTwoSum_mul_exp_eq S hS lam ζ hζS hζ S.zero_mem t
  have h0 : ∀ᵐ ω ∂P, (0 : Lp ℝ 2 P) ω = 0 := Lp.coeFn_zero ℝ 2 P
  simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, sub_zero, zero_mul] at h
  have hA : ∫ ω, cexp (I * ((t * chaosTwoSum lam ζ ω : ℝ) : ℂ)) * cexp (I * (((0 : Lp ℝ 2 P) ω : ℝ) : ℂ)) ∂P
      = ∫ ω, cexp (I * ((t * chaosTwoSum lam ζ ω : ℝ) : ℂ)) ∂P :=
    integral_congr_ae (h0.mono fun ω hω => by
      simp only [hω, ofReal_zero, mul_zero, Complex.exp_zero, mul_one])
  have hB : ∫ ω, cexp (I * (((0 : Lp ℝ 2 P) ω : ℝ) : ℂ)) ∂P = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℂ)) (h0.mono fun ω hω => by
      simp only [hω, ofReal_zero, mul_zero, Complex.exp_zero])]
    simp
  rw [hA, hB, mul_one] at h
  rw [h]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [charFun_centredChiSq_eq_integral_cm]
  simp

lemma sub_log_one_add_mono_cm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a - Real.log (1 + a) ≤ b - Real.log (1 + b) := by
  have h1 : 0 < 1 + a := by linarith
  have h2 : 0 < 1 + b := by linarith
  have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at this
  have h3 : (1 + b) / (1 + a) - 1 ≤ b - a := by
    rw [div_sub_one h1.ne', div_le_iff₀ h1]; nlinarith
  linarith

/-- **Converse direction**: if `Xₙ = ∑ₖ λₖ⁽ⁿ⁾((ζₖ⁽ⁿ⁾)² - 1)` has `2∑ₖ(λₖ⁽ⁿ⁾)² → σ²` and `E[e^{itXₙ}] → e^{-σ²t²/2}` for one
`t ≠ 0` (e.g. `Xₙ ⇒ N(0,σ²)`), then `maxₖ |λₖ⁽ⁿ⁾| → 0`. Uses `|φ(s)|⁴ = 1/(1+4s²)`. -/
theorem tendsto_iSup_abs_of_tendsto_integral_exp_chaosTwoSum (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : ℝ}
    (hvar : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) l (𝓝 σ2)) {t : ℝ} (ht : t ≠ 0)
    (hcf : Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) ∂P) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ))))) :
    Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0) := by
  set u : ∀ n, Fin (m n) → ℝ := fun n k => 4 * (t * lam n k) ^ 2
  have hu0 : ∀ n k, 0 ≤ u n k := fun n k => by positivity
  have hprod : ∀ n, ‖∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) ∂P‖ ^ 4
      = ∏ k, (1 + u n k)⁻¹ := fun n => by
    rw [integral_exp_chaosTwoSum_eq_prod S hS (lam n) (ζ n) (hζS n) (hζ n), norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_charFun_centredChiSq_pow_four_cm, one_div]
  set L : ℝ := Real.exp (-(σ2 * t ^ 2 / 2)) ^ 4
  have hL : 0 < L := by positivity
  have h1 : Tendsto (fun n => ∏ k, (1 + u n k)⁻¹) l (𝓝 L) := by
    have := (hcf.norm).pow 4
    rw [← ofReal_neg, norm_exp_ofReal] at this
    exact this.congr hprod
  have h2 : Tendsto (fun n => ∑ k, Real.log (1 + u n k)) l (𝓝 (-Real.log L)) := by
    have := ((Real.continuousAt_log hL.ne').tendsto.comp h1).neg
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Real.log_prod fun k _ => (inv_pos.2 (by linarith [hu0 n k])).ne']
    simp only [Real.log_inv, Finset.sum_neg_distrib, neg_neg]
  have hlogL : Real.log L = -(2 * σ2 * t ^ 2) := by
    simp only [L, Real.log_pow, Real.log_exp]; push_cast; ring
  have h3 : Tendsto (fun n => ∑ k, u n k) l (𝓝 (2 * σ2 * t ^ 2)) := by
    have := hvar.const_mul (2 * t ^ 2)
    refine (this.congr fun n => ?_).trans (by rw [show 2 * t ^ 2 * σ2 = 2 * σ2 * t ^ 2 by ring])
    simp only [u, mul_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hD : Tendsto (fun n => ∑ k, (u n k - Real.log (1 + u n k))) l (𝓝 0) := by
    have := h3.sub h2
    rw [hlogL, neg_neg, sub_self] at this
    exact this.congr fun n => by rw [Finset.sum_sub_distrib]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / 2
  set u0 := 4 * (t * δ) ^ 2
  have hu0pos : 0 < u0 := by positivity
  have hη : 0 < u0 - Real.log (1 + u0) := by
    have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + u0) (by linarith)
    linarith
  filter_upwards [(Metric.tendsto_nhds.1 hD) _ hη] with n hn
  rw [Real.dist_eq, sub_zero] at hn
  have hterm : ∀ k, |lam n k| < δ := by
    intro k
    by_contra hk
    push Not at hk
    have hk' : u0 ≤ u n k := by
      simp only [u0, u, mul_pow]
      have : δ ^ 2 ≤ lam n k ^ 2 := by
        rw [← sq_abs (lam n k)]; exact pow_le_pow_left₀ (by positivity) hk 2
      nlinarith [sq_nonneg t]
    have hg := sub_log_one_add_mono_cm hu0pos.le hk'
    have hnn : ∀ j, 0 ≤ u n j - Real.log (1 + u n j) := fun j => by
      have := Real.log_le_sub_one_of_pos (by linarith [hu0 n j] : 0 < 1 + u n j); linarith
    have hle := Finset.single_le_sum (f := fun j => u n j - Real.log (1 + u n j))
      (fun j _ => hnn j) (Finset.mem_univ k)
    have := (le_abs_self _).trans_lt hn
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun k => abs_nonneg _)]
  exact (Real.iSup_le (fun k => (hterm k).le) (by positivity)).trans_lt (by simp only [δ]; linarith)

end Chaos

/-! ### Extension to `σ(S)`-measurable integrable variables -/

section Extension

variable {Ω : Type*} {mV mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

set_option warn.classDefReducibility false in
/-- The σ-algebra `σ(S)` generated by (the canonical representatives of) the elements of `S ⊆ L²(P)`. -/
noncomputable def gaussSpaceSigma (S : Submodule ℝ (Lp ℝ 2 P)) : MeasurableSpace Ω :=
  ⨆ ξ : S, MeasurableSpace.comap ((ξ : Lp ℝ 2 P) : Ω → ℝ) inferInstance

lemma gaussSpaceSigma_le (S : Submodule ℝ (Lp ℝ 2 P)) : gaussSpaceSigma S ≤ mΩ :=
  iSup_le fun ξ => (Lp.stronglyMeasurable (ξ : Lp ℝ 2 P)).measurable.comap_le

/-- **Density of exponentials** (Janson 1997, Ch. 2): the complex span of `{e^{iξ} : ξ ∈ S}` is dense in
`L¹(mV, P)`: every integrable `mV`-measurable `V : Ω → ℂ` is approximated in `L¹(P)` by finite combinations
`∑ⱼ aⱼ e^{iξⱼ}`, `ξⱼ ∈ S`. -/
def ExpSpanDenseL1 (S : Submodule ℝ (Lp ℝ 2 P)) (mV : MeasurableSpace Ω) : Prop :=
  ∀ V : Ω → ℂ, StronglyMeasurable[mV] V → Integrable V P → ∀ ε > (0 : ℝ),
    ∃ (r : ℕ) (a : Fin r → ℂ) (ξ : Fin r → Lp ℝ 2 P), (∀ j, ξ j ∈ S) ∧
      ∫ ω, ‖V ω - ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ))‖ ∂P < ε

/-- **Mixing for the second chaos** (`lem:mixing`, with `maxₖ |λₖ| → 0`), given `ExpSpanDenseL1 S mV`: for every
integrable `mV`-measurable `V`, `E[e^{itXₙ} V] → e^{-σ²t²/2} E[V]`. -/
theorem tendsto_integral_exp_chaosTwoSum_mul_of_expSpanDense (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) (hdense : ExpSpanDenseL1 S mV) {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0))
    (hvar : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) l (𝓝 σ2)) (t : ℝ) {V : Ω → ℂ}
    (hVm : StronglyMeasurable[mV] V) (hVi : Integrable V P) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) * V ω ∂P) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) := by
  set g := cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (3 * (‖g‖ + 1)) := by positivity
  obtain ⟨r, a, ξ, hξ, happrox⟩ := hdense V hVm hVi _ hδ
  have hδ3 : ε / (3 * (‖g‖ + 1)) ≤ ε / 3 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by nlinarith [norm_nonneg g])
  have hδg : ‖g‖ * (ε / (3 * (‖g‖ + 1))) ≤ ε / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg g]
  set V' : Ω → ℂ := fun ω => ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ))
  have hV'i : Integrable V' P := integrable_expSpan_cm a ξ
  have hlim := tendsto_integral_exp_chaosTwoSum_mul_expSpan S hS lam ζ hζS hζ hmax hvar t a ξ hξ
  filter_upwards [(Metric.tendsto_nhds.1 hlim) (ε / 3) (by positivity)] with n hn
  set e : Ω → ℂ := fun ω => cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ))
  have he : AEStronglyMeasurable e P := aestronglyMeasurable_cexp_chaosTwoSum_cm _ _ t
  have he1 : ∀ᵐ ω ∂P, ‖e ω‖ ≤ 1 := Eventually.of_forall fun ω => (norm_cexp_I_mul_ofReal_cm _).le
  have h1 : ‖∫ ω, e ω * V ω ∂P - ∫ ω, e ω * V' ω ∂P‖ ≤ ∫ ω, ‖V ω - V' ω‖ ∂P := by
    rw [← integral_sub (hVi.bdd_mul he he1) (hV'i.bdd_mul he he1)]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (hVi.sub hV'i).norm (Eventually.of_forall fun ω => ?_))
    simp only
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_I_mul_ofReal_cm _).le
  have h2 : ‖∫ ω, V' ω ∂P - ∫ ω, V ω ∂P‖ ≤ ∫ ω, ‖V ω - V' ω‖ ∂P := by
    rw [← integral_sub hV'i hVi]
    exact (norm_integral_le_integral_norm _).trans_eq (by congr 1; funext ω; exact norm_sub_rev _ _)
  rw [dist_eq_norm] at hn ⊢
  have h3 : ∫ ω, e ω * V ω ∂P - g * ∫ ω, V ω ∂P
      = (∫ ω, e ω * V ω ∂P - ∫ ω, e ω * V' ω ∂P) + (∫ ω, e ω * V' ω ∂P - g * ∫ ω, V' ω ∂P)
        + g * (∫ ω, V' ω ∂P - ∫ ω, V ω ∂P) := by ring
  calc ‖∫ ω, e ω * V ω ∂P - g * ∫ ω, V ω ∂P‖
      ≤ ‖∫ ω, e ω * V ω ∂P - ∫ ω, e ω * V' ω ∂P‖ + ‖∫ ω, e ω * V' ω ∂P - g * ∫ ω, V' ω ∂P‖
        + ‖g‖ * ‖∫ ω, V' ω ∂P - ∫ ω, V ω ∂P‖ := by
        rw [h3, ← norm_mul]; exact norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have := mul_le_mul_of_nonneg_left (h2.trans happrox.le) (norm_nonneg g)
        linarith [h1.trans_lt happrox]
    _ = ε := by ring

/-- Bounded version: every bounded `σ(S)`-measurable `V`. -/
theorem tendsto_integral_exp_chaosTwoSum_mul_of_bdd (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) (hdense : ExpSpanDenseL1 S mV) {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0))
    (hvar : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) l (𝓝 σ2)) (t : ℝ) {V : Ω → ℂ}
    (hVm : StronglyMeasurable[mV] V) (hmV : mV ≤ mΩ) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) * V ω ∂P) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) :=
  tendsto_integral_exp_chaosTwoSum_mul_of_expSpanDense S hS hdense lam ζ hζS hζ hmax hvar t hVm
    (Integrable.of_bound (hVm.mono hmV).aestronglyMeasurable C
      (Eventually.of_forall hVC))

/-- **Mixing for the second chaos, paper form** (`lem:mixing`): `Xₙ = ∑ₖ λₖ⁽ⁿ⁾((ζₖ⁽ⁿ⁾)² - 1)` in the second chaos of
`S` (finite orthonormal families `ζ⁽ⁿ⁾ ⊆ S`), with `Var Xₙ → σ²` and `Xₙ ⇒ N(0, σ²)`. Then, given
`ExpSpanDenseL1 S mV`, `E[e^{itXₙ} V] → e^{-σ²t²/2} E[V]` for every integrable `mV`-measurable `V`. The condition
`maxₖ |λₖ⁽ⁿ⁾| → 0` is derived (`tendsto_iSup_abs_of_tendsto_integral_exp_chaosTwoSum`). -/
theorem tendsto_integral_exp_chaosTwoSum_mul_of_tendstoInDistribution (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) (hdense : ExpSpanDenseL1 S mV) {m : ℕ → ℕ}
    (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : NNReal}
    (hvar : Tendsto (fun n => ∫ ω, chaosTwoSum (lam n) (ζ n) ω ^ 2 ∂P) atTop (𝓝 (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 σ2) P')
    (hconv : TendstoInDistribution (fun n => chaosTwoSum (lam n) (ζ n)) atTop W (fun _ => P) P')
    (t : ℝ) {V : Ω → ℂ} (hVm : StronglyMeasurable[mV] V) (hVi : Integrable V P) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) * V ω ∂P) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) := by
  have hvar' : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) atTop (𝓝 (σ2 : ℝ)) :=
    hvar.congr fun n => integral_chaosTwoSum_sq S hS (lam n) (ζ n) (hζS n) (hζ n)
  have hcf : Tendsto (fun n => ∫ ω, cexp (I * (((1 : ℝ) * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) ∂P) atTop
      (𝓝 (cexp (-(((σ2 : ℝ) * 1 ^ 2 / 2 : ℝ) : ℂ)))) := by
    have h := hconv.tendsto_charFun 1
    rw [hW.map_eq, charFun_gaussianReal] at h
    refine (h.congr fun n => ?_).trans (le_of_eq (by congr 1; push_cast; ring_nf))
    rw [charFun_apply_real, integral_map (measurable_chaosTwoSum _ _).aemeasurable (by fun_prop)]
    congr 1; funext ω; congr 1; push_cast; ring
  have hmax := tendsto_iSup_abs_of_tendsto_integral_exp_chaosTwoSum S hS lam ζ hζS hζ hvar' one_ne_zero hcf
  exact tendsto_integral_exp_chaosTwoSum_mul_of_expSpanDense S hS hdense lam ζ hζS hζ hmax hvar' t hVm hVi

/-! ### Discharging the density hypothesis (`GaussianLean.GaussianFields.Conditioning`) -/

lemma exists_expSum_ae_of_mem_charExpSpan (S : Submodule ℝ (Lp ℝ 2 P)) {ι : Type*} (Z : ι → Ω → ℝ)
    (e : ι → Lp ℝ 2 P) (heS : ∀ i, e i ∈ S) (hZe : ∀ i, (e i : Ω → ℝ) =ᵐ[P] Z i)
    {W : Ω → ℂ} (hW : W ∈ charExpSpan Z) :
    ∃ (r : ℕ) (a : Fin r → ℂ) (ξ : Fin r → Lp ℝ 2 P), (∀ j, ξ j ∈ S) ∧
      W =ᵐ[P] fun ω => ∑ j, a j * cexp (I * ((ξ j ω : ℝ) : ℂ)) := by
  classical
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨t, s⟩, rfl⟩ := hx
    refine ⟨1, fun _ => 1, fun _ => ∑ k ∈ t, s k • e k, fun _ => S.sum_mem fun k _ => S.smul_mem _ (heS k), ?_⟩
    filter_upwards [coeFn_finset_sum (P := P) t (fun k => s k • e k),
      (eventually_all_finset t).2 fun k _ => Lp.coeFn_smul (s k) (e k),
      (eventually_all_finset t).2 fun k _ => hZe k] with ω h1 h2 h3
    simp only [Fin.sum_univ_one, one_mul, charExp, h1]
    rw [mul_comm]; congr 3
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h2 k hk, Pi.smul_apply, smul_eq_mul, h3 k hk]
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, Eventually.of_forall fun ω => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r1, a1, ξ1, hξ1, h1⟩ := hx
    obtain ⟨r2, a2, ξ2, hξ2, h2⟩ := hy
    refine ⟨r1 + r2, Fin.append a1 a2, Fin.append ξ1 ξ2, fun j => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [hξ1, hξ2]
    · filter_upwards [h1, h2] with ω hω1 hω2
      simp [Fin.sum_univ_add, hω1, hω2]
  | smul c x _ hx =>
    obtain ⟨r, a, ξ, hξ, h⟩ := hx
    refine ⟨r, fun j => c * a j, ξ, hξ, ?_⟩
    filter_upwards [h] with ω hω
    simp [hω, Finset.mul_sum, mul_assoc]

/-- **Density discharged** (from `GaussianLean.exists_mem_charExpSpan_integral_norm_sub_lt`): if `Z_i` are measurable
versions of elements `e_i ∈ S`, then exponentials of `S` are dense in `L¹(σ(Z))`. -/
theorem expSpanDenseL1_sigmaOfFamily (S : Submodule ℝ (Lp ℝ 2 P)) {ι : Type*} (Z : ι → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) (e : ι → Lp ℝ 2 P) (heS : ∀ i, e i ∈ S)
    (hZe : ∀ i, (e i : Ω → ℝ) =ᵐ[P] Z i) : ExpSpanDenseL1 S (sigmaOfFamily Z) := by
  intro V hVm hVi ε hε
  obtain ⟨W, hW, hlt⟩ := exists_mem_charExpSpan_integral_norm_sub_lt hZ V hVi hVm.aestronglyMeasurable hε
  obtain ⟨r, a, ξ, hξ, hae⟩ := exists_expSum_ae_of_mem_charExpSpan S Z e heS hZe hW
  refine ⟨r, a, ξ, hξ, ?_⟩
  refine lt_of_eq_of_lt (integral_congr_ae (hae.mono fun ω hω => ?_)) hlt
  simp only [hω]

/-- `ExpSpanDenseL1 S (σ(S))` holds unconditionally. -/
theorem expSpanDenseL1_gaussSpaceSigma (S : Submodule ℝ (Lp ℝ 2 P)) : ExpSpanDenseL1 S (gaussSpaceSigma S) :=
  expSpanDenseL1_sigmaOfFamily S (fun ξ : S => ((ξ : Lp ℝ 2 P) : Ω → ℝ))
    (fun _ => (Lp.stronglyMeasurable _).measurable) (fun ξ => (ξ : Lp ℝ 2 P)) (fun ξ => ξ.2)
    (fun _ => EventuallyEq.rfl)

/-- **Mixing for the second chaos, unconditional** (`maxₖ |λₖ| → 0` form): for every bounded `σ(S)`-measurable `V`,
`E[e^{itXₙ} V] → e^{-σ²t²/2} E[V]`. -/
theorem tendsto_integral_exp_chaosTwoSum_mul_gaussSpaceSigma (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {ι : Type*} {l : Filter ι}
    {m : ι → ℕ} (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : ℝ}
    (hmax : Tendsto (fun n => ⨆ k, |lam n k|) l (𝓝 0))
    (hvar : Tendsto (fun n => 2 * ∑ k, lam n k ^ 2) l (𝓝 σ2)) (t : ℝ) {V : Ω → ℂ}
    (hVm : StronglyMeasurable[gaussSpaceSigma S] V) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) * V ω ∂P) l
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) :=
  tendsto_integral_exp_chaosTwoSum_mul_of_bdd S hS (expSpanDenseL1_gaussSpaceSigma S) lam ζ hζS hζ hmax hvar t
    hVm (gaussSpaceSigma_le S) hVC

/-- **`lem:mixing`, unconditional paper form** (`Var Xₙ → σ²`, `Xₙ ⇒ N(0,σ²)`), for integrable `σ(S)`-measurable `V`. -/
theorem tendsto_integral_exp_chaosTwoSum_mul_gaussSpaceSigma_of_tendstoInDistribution
    (S : Submodule ℝ (Lp ℝ 2 P)) (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {m : ℕ → ℕ}
    (lam : ∀ n, Fin (m n) → ℝ) (ζ : ∀ n, Fin (m n) → Lp ℝ 2 P) (hζS : ∀ n k, ζ n k ∈ S)
    (hζ : ∀ n, Orthonormal ℝ (ζ n)) {σ2 : NNReal}
    (hvar : Tendsto (fun n => ∫ ω, chaosTwoSum (lam n) (ζ n) ω ^ 2 ∂P) atTop (𝓝 (σ2 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 σ2) P')
    (hconv : TendstoInDistribution (fun n => chaosTwoSum (lam n) (ζ n)) atTop W (fun _ => P) P')
    (t : ℝ) {V : Ω → ℂ} (hVm : StronglyMeasurable[gaussSpaceSigma S] V) (hVi : Integrable V P) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * chaosTwoSum (lam n) (ζ n) ω : ℝ) : ℂ)) * V ω ∂P) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂P)) :=
  tendsto_integral_exp_chaosTwoSum_mul_of_tendstoInDistribution S hS (expSpanDenseL1_gaussSpaceSigma S) lam ζ
    hζS hζ hvar hW hconv t hVm hVi

end Extension

end AsymptoticStats
