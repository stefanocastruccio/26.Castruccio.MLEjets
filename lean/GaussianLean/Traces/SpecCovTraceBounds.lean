import GaussianLean.Traces.DesignInfoSet

/-!
# Bounds on `tr(Σ⁻¹Σ[sf]Σ⁻¹Σ[ρf])` (the mean of a score at a wrong covariance)

For a nonnegative integrable weight `f` and `Σ = specCov x f` positive definite:

* `abs_trace_specCov_le_sup`: if `|s| ≤ B`, then `|tr(Σ⁻¹Σ[sf]Σ⁻¹Σ[ρf])| ≤ B tr(Σ⁻¹Σ[|ρ|f])`
  (operator form: `|tr(SΠRΠ)| ≤ ‖S‖ tr(Π|R|Π)`);
* `abs_trace_inv_mul_le_sqrt`: Cauchy–Schwarz for the form `(A, C) ↦ tr(Σ⁻¹AΣ⁻¹C)` on symmetric matrices;
* `abs_trace_specCov_le_sqrt`: `|tr(Σ⁻¹Σ[sf]Σ⁻¹Σ[ρf])| ≤ (tr(Σ⁻¹Σ[s²f]))^{1/2}(tr(Σ⁻¹Σ[ρ²f]))^{1/2}`
  (operator form: `|tr(SΠRΠ)| ≤ ‖ΠSΠ‖_HS‖ΠRΠ‖_HS`, `‖ΠSΠ‖²_HS ≤ tr(ΠS²Π)`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open Matrix MeasureTheory
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

lemma inv_transpose_of_posDef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) : (S⁻¹)ᵀ = S⁻¹ := by
  have h := hS.1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  rw [Matrix.transpose_nonsing_inv, h]

/-- `Σ⁻¹ Y Σ⁻¹ ⪰ 0` for `Y ⪰ 0`. -/
lemma posSemidef_inv_congr {k : ℕ} {S Y : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hY : Y.PosSemidef) :
    (S⁻¹ * Y * S⁻¹).PosSemidef := by
  have := hY.mul_mul_conjTranspose_same S⁻¹
  rwa [conjTranspose_eq_transpose_of_trivial, inv_transpose_of_posDef hS] at this

/-- **Sup bound**: `|tr(Σ⁻¹Σ[sf]Σ⁻¹Σ[ρf])| ≤ B tr(Σ⁻¹Σ[|ρ|f])` when `|s| ≤ B`. -/
theorem abs_trace_specCov_le_sup {k : ℕ} (x : Fin k → V) {f s ρ : V → ℝ} {B : ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f μ) (hS : (specCov μ x f).PosDef) (hs : ∀ ω, |s ω| ≤ B)
    (hsf : Integrable (fun ω => s ω * f ω) μ) (hρf : Integrable (fun ω => ρ ω * f ω) μ) :
    |((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω * f ω) * (specCov μ x f)⁻¹ *
        specCov μ x (fun ω => ρ ω * f ω)).trace| ≤
      B * ((specCov μ x f)⁻¹ * specCov μ x (fun ω => |ρ ω| * f ω)).trace := by
  set S := specCov μ x f
  set A := specCov μ x (fun ω => s ω * f ω)
  have hpf : Integrable (fun ω => max (ρ ω) 0 * f ω) μ := by
    refine (hρf.norm.add hρf).div_const 2 |>.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 ω)]
    rcases le_total (ρ ω) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hmf : Integrable (fun ω => max (-ρ ω) 0 * f ω) μ := by
    refine (hρf.norm.sub hρf).div_const 2 |>.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 ω)]
    rcases le_total (ρ ω) 0 with h | h
    · rw [max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_right (by linarith), abs_of_nonneg h]; ring
  set P := specCov μ x (fun ω => max (ρ ω) 0 * f ω)
  set Q := specCov μ x (fun ω => max (-ρ ω) 0 * f ω)
  have hP : P.PosSemidef := specCov_posSemidef x (fun ω => mul_nonneg (le_max_right _ _) (hf0 ω)) hpf
  have hQ : Q.PosSemidef := specCov_posSemidef x (fun ω => mul_nonneg (le_max_right _ _) (hf0 ω)) hmf
  have hR : specCov μ x (fun ω => ρ ω * f ω) = P - Q := by
    rw [← specCov_sub' x hpf hmf]; congr 1; funext ω
    rcases le_total (ρ ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hR' : specCov μ x (fun ω => |ρ ω| * f ω) = P + Q := by
    have e : (fun ω => |ρ ω| * f ω) = fun ω => max (ρ ω) 0 * f ω - (-1) * (max (-ρ ω) 0 * f ω) := by
      funext ω
      rcases le_total (ρ ω) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    rw [e, specCov_sub' x hpf (hmf.const_mul _), specCov_const_mul, neg_one_smul, sub_neg_eq_add]
  -- `BΣ ∓ Σ[sf] ⪰ 0`
  have hpm : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (S⁻¹ * (B • S - σ • A) * S⁻¹).PosSemidef := by
    intro σ hσ
    have hint : Integrable (fun ω => B * f ω - σ * (s ω * f ω)) μ := (hf.const_mul B).sub (hsf.const_mul σ)
    have hnn : ∀ ω, 0 ≤ B * f ω - σ * (s ω * f ω) := fun ω => by
      have h1 := abs_le.1 (hs ω)
      have : σ * s ω ≤ B := by rcases hσ with rfl | rfl <;> linarith
      nlinarith [hf0 ω]
    have h := specCov_posSemidef (μ := μ) x hnn hint
    rw [specCov_sub' x (hf.const_mul B) (hsf.const_mul σ), specCov_const_mul, specCov_const_mul] at h
    exact posSemidef_inv_congr hS h
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ Y : Matrix (Fin k) (Fin k) ℝ, Y.PosSemidef →
      σ * (S⁻¹ * A * S⁻¹ * Y).trace ≤ B * (S⁻¹ * Y).trace := by
    intro σ hσ Y hY
    have h := trace_mul_nonneg_of_posSemidef (hpm σ hσ) hY
    have e : S⁻¹ * (B • S - σ • A) * S⁻¹ * Y = B • (S⁻¹ * Y) - σ • (S⁻¹ * A * S⁻¹ * Y) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hu]
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [e, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at h
    linarith
  rw [hR, hR', Matrix.mul_sub, trace_sub, Matrix.mul_add, trace_add]
  have a1 := key 1 (Or.inl rfl) P hP
  have a2 := key (-1) (Or.inr rfl) P hP
  have a3 := key 1 (Or.inl rfl) Q hQ
  have a4 := key (-1) (Or.inr rfl) Q hQ
  rw [abs_le]; constructor <;> nlinarith

/-- `tr(Σ⁻¹YΣ⁻¹Y) ≥ 0` for symmetric `Y`. -/
lemma trace_inv_mul_self_nonneg {k : ℕ} {S Y : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hY : Yᵀ = Y) :
    0 ≤ (S⁻¹ * Y * S⁻¹ * Y).trace := by
  have h1 : (Y * S⁻¹ * Y).PosSemidef := by
    have := hS.inv.posSemidef.conjTranspose_mul_mul_same Y
    rwa [conjTranspose_eq_transpose_of_trivial, hY] at this
  have := trace_mul_nonneg_of_posSemidef hS.inv.posSemidef h1
  simpa only [Matrix.mul_assoc] using this

/-- **Cauchy–Schwarz** for `(A, C) ↦ tr(Σ⁻¹AΣ⁻¹C)` on symmetric matrices. -/
theorem abs_trace_inv_mul_le_sqrt {k : ℕ} {S A C : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hA : Aᵀ = A)
    (hC : Cᵀ = C) :
    |(S⁻¹ * A * S⁻¹ * C).trace| ≤ Real.sqrt (S⁻¹ * A * S⁻¹ * A).trace * Real.sqrt (S⁻¹ * C * S⁻¹ * C).trace := by
  set a := (S⁻¹ * A * S⁻¹ * A).trace
  set b := (S⁻¹ * A * S⁻¹ * C).trace
  set c := (S⁻¹ * C * S⁻¹ * C).trace
  have ha := trace_inv_mul_self_nonneg hS hA
  have hc := trace_inv_mul_self_nonneg hS hC
  have hsym : (S⁻¹ * C * S⁻¹ * A).trace = b := by
    simp only [b]
    rw [show S⁻¹ * C * S⁻¹ * A = (S⁻¹ * C) * (S⁻¹ * A) by simp only [Matrix.mul_assoc],
      show S⁻¹ * A * S⁻¹ * C = (S⁻¹ * A) * (S⁻¹ * C) by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  have hq : ∀ t : ℝ, 0 ≤ a * (t * t) + 2 * b * t + c := by
    intro t
    have h := trace_inv_mul_self_nonneg hS (Y := t • A + C) (by rw [transpose_add, transpose_smul, hA, hC])
    have e : S⁻¹ * (t • A + C) * S⁻¹ * (t • A + C) =
        (t * t) • (S⁻¹ * A * S⁻¹ * A) + t • (S⁻¹ * A * S⁻¹ * C) + t • (S⁻¹ * C * S⁻¹ * A) +
          S⁻¹ * C * S⁻¹ * C := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [smul_add, smul_smul]; abel
    rw [e, trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul, hsym] at h
    simp only [smul_eq_mul] at h
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  rw [← Real.sqrt_mul ha]
  exact Real.abs_le_sqrt (by nlinarith)

/-- **Hilbert–Schmidt bound**: `|tr(Σ⁻¹Σ[sf]Σ⁻¹Σ[ρf])| ≤ (tr(Σ⁻¹Σ[s²f]))^{1/2}(tr(Σ⁻¹Σ[ρ²f]))^{1/2}`. -/
theorem abs_trace_specCov_le_sqrt {k : ℕ} (x : Fin k → V) {f s ρ : V → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f μ) (hS : (specCov μ x f).PosDef)
    (hsf : Integrable (fun ω => s ω * f ω) μ) (hssf : Integrable (fun ω => s ω ^ 2 * f ω) μ)
    (hρf : Integrable (fun ω => ρ ω * f ω) μ) (hρρf : Integrable (fun ω => ρ ω ^ 2 * f ω) μ) :
    |((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω * f ω) * (specCov μ x f)⁻¹ *
        specCov μ x (fun ω => ρ ω * f ω)).trace| ≤
      Real.sqrt ((specCov μ x f)⁻¹ * specCov μ x (fun ω => s ω ^ 2 * f ω)).trace *
        Real.sqrt ((specCov μ x f)⁻¹ * specCov μ x (fun ω => ρ ω ^ 2 * f ω)).trace := by
  refine (abs_trace_inv_mul_le_sqrt hS (specCov_symm x _) (specCov_symm x _)).trans
    (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact trace_inv_mul_le_of_block _ _ _ hS.posSemidef (specCov_symm x _) (specCov_symm x _)
      (specCov_block_nonneg x hf0 hf hsf hssf)
  · exact trace_inv_mul_le_of_block _ _ _ hS.posSemidef (specCov_symm x _) (specCov_symm x _)
      (specCov_block_nonneg x hf0 hf hρf hρρf)

end GaussianLean
