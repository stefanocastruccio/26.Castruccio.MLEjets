import MLEJets.MaternNlSparseClass
import MLEJets.NlBetaAffLinkWide
import MLEJets.FarSepLogAffine
import MLEJets.MaternDesigns
import MLEJets.MaternDesignsF
import MLEJets.W.NlBetaAffFarFR1

/-!
# Scaled Matérn densities are in the class of `lem:nlsparse`

Paper: `supp/tool_far.tex`, (FR2) of `cor:far`(c): `lem:nlsparse`(a) is applied to `f₀ = e^{τ₀}(a+|ω|²)^{-β₀}` (and to
the densities of the affine-link family, `c(a+|ω|²)^{-ν}`). General (any `d`, `c > 0`, `a > 0`):

* `densityRatio_const_mul`: `ass:tr-density`(i) is scale invariant.
* `maternDens_ge_pow`: `(a+|ω|²)^{-ν} ≥ max(a,1)^{-ν}(1+|ω|)^{-2ν}`, `ν ≥ 0`.
* **`logGrad_const_mul_maternDens`**: `LogGrad (c(a+|ω|²)^{-ν}) (2|ν|(3/2 + 1/(2a)))`.
* **`const_mul_maternDens_class`**: `DensityRatio`, `LogGrad`, evenness, two-sided power bounds `(1+|ω|)^{-2ν}`,
  measurability, integrability and positivity for `c(a+|ω|²)^{-ν}`, `d < 2ν`.
* `affF0_class`: the same for `f₀` of the affine-link family (`linkNlBeta_f0`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open scoped InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ass:tr-density`(i) is invariant under scaling by `c > 0`. -/
theorem densityRatio_const_mul {f : E → ℝ} {Cf Mf c : ℝ} (hf : DensityRatio f Cf Mf) (hc : 0 < c) :
    DensityRatio (fun ω => c * f ω) Cf Mf where
  pos ω := mul_pos hc (hf.pos ω)
  meas := hf.meas.const_mul c
  Mf_nonneg := hf.Mf_nonneg
  ratio ω η := by
    have := mul_le_mul_of_nonneg_left (hf.ratio ω η) hc.le
    linarith

/-- **Lower power bound of the Matérn density**: `(a+|ω|²)^{-ν} ≥ max(a,1)^{-ν}(1+|ω|)^{-2ν}`. -/
theorem maternDens_ge_pow {a ν : ℝ} (ha : 0 < a) (hν : 0 ≤ ν) (ω : E) :
    (max a 1) ^ (-ν) * (1 + ‖ω‖) ^ (-(2 * ν)) ≤ Part1Lower.maternDens a ν ω := by
  set M := max a 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg _
  have hy : a + r ^ 2 ≤ M * (1 + r) ^ 2 := by
    have h1 : a ≤ M := le_max_left _ _
    have h2 : 1 ≤ M := le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]
  unfold Part1Lower.maternDens
  calc M ^ (-ν) * (1 + r) ^ (-(2 * ν)) = (M * (1 + r) ^ 2) ^ (-ν) := by
        rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
    _ ≤ (a + r ^ 2) ^ (-ν) := Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith)

/-- **`LogGrad` for a scaled Matérn density**: `|∇ log(c(a+|ω|²)^{-ν})| = 2|ν||ω|/(a+|ω|²) ≤ C_g/(1+|ω|)`,
`C_g = 2|ν|(3/2 + 1/(2a))`. -/
theorem logGrad_const_mul_maternDens {a ν c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    LogGrad (fun ω : E => c * Part1Lower.maternDens a ν ω) (2 * |ν| * (3 / 2 + 1 / (2 * a))) where
  diff := (Part1Lower.maternDens_differentiable ha ν).const_mul c
  grad ω := by
    have he : (fun ξ : E => Real.log (c * Part1Lower.maternDens a ν ξ)) =
        fun ξ => Real.log c - ν * Real.log (a + ‖ξ‖ ^ 2) := funext fun ξ => by
      unfold Part1Lower.maternDens
      rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow (by positivity)]; ring
    have hP : 0 < a + ‖ω‖ ^ 2 := by positivity
    rw [he, (hasFDerivAt_log_affine (Real.log c) ν a hP.ne').fderiv]
    rw [norm_smul, norm_smul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hP), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    set r := ‖ω‖
    have hr : 0 ≤ r := norm_nonneg _
    have key : r * (1 + r) ≤ (3 / 2 + 1 / (2 * a)) * (a + r ^ 2) := by
      have h1 : 1 / 2 = (1 / (2 * a)) * a := by field_simp
      nlinarith [sq_nonneg (r - 1), (by positivity : 0 ≤ 1 / (2 * a))]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hν := abs_nonneg ν
    calc |ν| * ((a + r ^ 2)⁻¹ * (2 * r)) * (1 + r) = 2 * |ν| * (r * (1 + r)) / (a + r ^ 2) := by
          field_simp
      _ ≤ 2 * |ν| * ((3 / 2 + 1 / (2 * a)) * (a + r ^ 2)) / (a + r ^ 2) := by gcongr
      _ = 2 * |ν| * (3 / 2 + 1 / (2 * a)) := by field_simp

/-- **A scaled Matérn density is in the class of `lem:nlsparse`(a)** (exponent `β = ν`, `d < 2ν`). -/
theorem const_mul_maternDens_class {a ν c : ℝ} (ha : 0 < a) (hc : 0 < c) (hν : (d : ℝ) < 2 * ν) :
    ∃ Cr, DensityRatio (fun ω : E => c * Part1Lower.maternDens a ν ω) Cr (2 * ν) ∧
      LogGrad (fun ω : E => c * Part1Lower.maternDens a ν ω) (2 * |ν| * (3 / 2 + 1 / (2 * a))) ∧
      (∀ ω : E, c * Part1Lower.maternDens a ν (-ω) = c * Part1Lower.maternDens a ν ω) ∧
      (∀ ω : E, c * (max a 1) ^ (-ν) * (1 + ‖ω‖) ^ (-(2 * ν)) ≤ c * Part1Lower.maternDens a ν ω) ∧
      (∀ ω : E, c * Part1Lower.maternDens a ν ω ≤ c * (2 / min a 1) ^ ν * (1 + ‖ω‖) ^ (-(2 * ν))) ∧
      Measurable (fun ω : E => c * Part1Lower.maternDens a ν ω) ∧
      Integrable (fun ω : E => c * Part1Lower.maternDens a ν ω) ∧
      (∀ ω : E, 0 ≤ c * Part1Lower.maternDens a ν ω) := by
  have hν0 : 0 ≤ ν := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                         linarith
  obtain ⟨Cr, hCr⟩ := Part1Lower.maternDens_ratio_unif (d := d) hν ha (a₂ := a)
  have hDR := hCr a le_rfl le_rfl
  refine ⟨Cr, densityRatio_const_mul hDR hc, logGrad_const_mul_maternDens ha hc, fun ω => ?_, fun ω => ?_, fun ω => ?_,
    (densityRatio_const_mul hDR hc).meas, (Part1Lower.maternDens_integrable ha hν).const_mul c,
    fun ω => (mul_pos hc (Part1Lower.maternDens_pos ha ν ω)).le⟩
  · rw [Part1Lower.maternDens_even]
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (maternDens_ge_pow ha hν0 ω) hc.le
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (maternDens_le_pow ha hν0 ω) hc.le

/-- **`f₀` of the affine-link family is in the class of `lem:nlsparse`(a)** (exponent `β₀`): `f₀ = e^{τ₀}(a(η₀)+|ω|²)^{-β₀}`. -/
theorem affF0_class {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
    (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r) :
    ∃ Cr, DensityRatio (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 Cr (2 * β0) ∧
      LogGrad (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 (2 * |β0| * (3 / 2 + 1 / (2 * a η0))) ∧
      (∀ ω : E, (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 (-ω) =
        (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω) ∧
      (∀ ω : E, Real.exp τ0 * (max (a η0) 1) ^ (-β0) * (1 + ‖ω‖) ^ (-(2 * β0)) ≤
        (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω) ∧
      (∀ ω : E, (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω ≤
        Real.exp τ0 * (2 / min (a η0) 1) ^ β0 * (1 + ‖ω‖) ^ (-(2 * β0))) ∧
      Measurable (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ∧
      Integrable (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ∧
      (∀ ω : E, 0 ≤ (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 ω) := by
  have hf : (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).f0 =
      fun ω : E => Real.exp τ0 * Part1Lower.maternDens (a η0) β0 ω := funext fun ω => linkNlBeta_f0 a _ ha hdm hmβ τ0 η0 ω
  rw [hf]
  exact const_mul_maternDens_class (ha η0) (Real.exp_pos τ0) (by linarith)

end MLEJets.NlBetaW
