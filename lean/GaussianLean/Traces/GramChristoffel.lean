import GaussianLean.Traces.GramBessel
import GaussianLean.Traces.DesignMeasureChristoffel
import GaussianLean.PeriodogramRegression.TaperedQuadForms

/-!
# The design density `k_T f` is the Christoffel density (eq:christoffel), and `Σ ≻ 0` for distinct points

For a spectral density `f > 0` on `ℝ^d` (`Freq d`), integrable, and `n` distinct points `x_j`:

* `specCov_posDef`: `Σ = specCov x f = (∫ cos⟨ω, x_j - x_k⟩ f)_{jk}` is positive definite (the `e^{i⟨x_j,·⟩}` are
  linearly independent in `L²(f)`; from `integral_mul_wQ_pos`, Dedekind's lemma on characters), so
  `specCov_det_isUnit`;
* `integral_sin_even`: `∫ f(ω) sin⟨ω, y⟩ dω = 0` for even `f`;
* `integral_normSq_trig`: for even `f`, `∫ f |∑_j w_j e^{i⟨x_j,ω⟩}|² = ∑_{jk} Re(w_j w̄_k) Σ_{jk}`;
* `gramDens_le_christDens`: **the lower half of eq:christoffel**: for even `f`,
  `k_T f = f · e*Σ⁻¹e ≤ f · sup{|p(ω)|² : ‖p‖²_f ≤ 1} = christDens`: the polynomial with coefficients
  `(Σ⁻¹c - iΣ⁻¹s)/√Q`, `c_j = cos⟨ω,x_j⟩`, `s_j = sin⟨ω,x_j⟩`, `Q = cᵀΣ⁻¹c + sᵀΣ⁻¹s`, has `‖p‖_f = 1` and
  `|p(ω)|² = Q`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Matrix Complex Finset
open scoped RealInnerProductSpace ENNReal ComplexConjugate

variable {d n : ℕ}

/-- `specCov` and `specMat` are the same matrix. -/
lemma specCov_eq_specMat (x : Fin n → Freq d) (f : Freq d → ℝ) : specCov volume x f = specMat f x := by
  ext j k
  simp only [specCov, specMat, of_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

/-- **`Σ ≻ 0` for distinct points**: `aᵀΣa = ∫ f |∑ a_j e^{i⟨x_j,·⟩}|² > 0` for `a ≠ 0`. -/
theorem specCov_posDef {x : Fin n → Freq d} (hx : Function.Injective x) {f : Freq d → ℝ} (hf : Integrable f)
    (hpos : ∀ ω, 0 < f ω) : (specCov volume x f).PosDef := by
  rw [specCov_eq_specMat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← specCov_eq_specMat] using
      specCov_symm (μ := volume) x f
  · have hw : (fun j => (a j : ℂ)) ≠ 0 := by
      intro h; apply ha; funext j; have := congrFun h j; simpa using this
    have h1 := integral_mul_wQ_pos hf hpos hx hw
    rw [← coefCov_specMat_re hf] at h1
    have e : (coefCov (specMat f x) (fun j => (a j : ℂ)) fun j => (a j : ℂ)).re = a ⬝ᵥ (specMat f x *ᵥ a) := by
      simp only [coefCov, dotProduct, mulVec, Finset.mul_sum, re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [conj_ofReal, ← ofReal_mul, ofReal_re]; ring
    rw [e] at h1
    simpa using h1

theorem specCov_det_isUnit {x : Fin n → Freq d} (hx : Function.Injective x) {f : Freq d → ℝ} (hf : Integrable f)
    (hpos : ∀ ω, 0 < f ω) : IsUnit (specCov volume x f).det :=
  isUnit_iff_ne_zero.2 (specCov_posDef hx hf hpos).det_pos.ne'

/-- `∫ f(ω) sin⟨ω, y⟩ dω = 0` for even `f`. -/
theorem integral_sin_even {f : Freq d → ℝ} (hfe : ∀ ω, f (-ω) = f ω) (y : Freq d) :
    ∫ ω, f ω * Real.sin ⟪ω, y⟫ = 0 := by
  have h := integral_neg_eq_self (fun ω : Freq d => f ω * Real.sin ⟪ω, y⟫) volume
  simp only [hfe, inner_neg_left, Real.sin_neg, mul_neg, integral_neg] at h
  linarith

lemma integrable_mul_sin' {b : Freq d → ℝ} (hb : Integrable b) (x : Freq d) :
    Integrable fun ω => b ω * Real.sin ⟪ω, x⟫ :=
  hb.mul_bdd (c := 1)
    ((Real.continuous_sin.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- Pointwise: `|∑_j w_j e^{i⟨x_j,ω⟩}|² = ∑_{jk} {Re(w_j w̄_k) cos⟨ω, x_j - x_k⟩ - Im(w_j w̄_k) sin⟨ω, x_j - x_k⟩}`. -/
lemma norm_sq_trig (w : Fin n → ℂ) (x : Fin n → Freq d) (ω : Freq d) :
    ‖∑ j, w j * Christoffel.wave (x j) ω‖ ^ 2 =
      ∑ j, ∑ k, ((w j * conj (w k)).re * Real.cos ⟪ω, x j - x k⟫ -
        (w j * conj (w k)).im * Real.sin ⟪ω, x j - x k⟫) := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (normSq _), Complex.normSq_eq_conj_mul_self, map_sum,
    Finset.sum_mul_sum, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : conj (w j * Christoffel.wave (x j) ω) * (w k * Christoffel.wave (x k) ω) =
      conj ((w j * conj (w k)) * Complex.exp (((⟪ω, x j - x k⟫ : ℝ) : ℂ) * I)) := by
    simp only [Christoffel.wave, map_mul, Complex.conj_conj, ← Complex.exp_conj, conj_ofReal, conj_I]
    have h1 : Complex.exp (((⟪ω, x j - x k⟫ : ℝ) : ℂ) * -I) =
        Complex.exp (((⟪x j, ω⟫ : ℝ) : ℂ) * -I) * Complex.exp (((⟪x k, ω⟫ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add, inner_sub_right, real_inner_comm ω (x j), real_inner_comm ω (x k)]
      congr 1; push_cast; ring
    rw [h1]; ring
  rw [e, Complex.conj_re, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im]
  ring

/-- For even integrable `f`: `∫ f |∑_j w_j e^{i⟨x_j,ω⟩}|² = ∑_{jk} Re(w_j w̄_k) Σ_{jk}`, `Σ = specCov x f`. -/
theorem integral_norm_sq_trig {f : Freq d → ℝ} (hf : Integrable f) (hfe : ∀ ω, f (-ω) = f ω)
    (w : Fin n → ℂ) (x : Fin n → Freq d) :
    ∫ ω, f ω * ‖∑ j, w j * Christoffel.wave (x j) ω‖ ^ 2 =
      ∑ j, ∑ k, (w j * conj (w k)).re * specCov volume x f j k := by
  simp_rw [norm_sq_trig, Finset.mul_sum]
  have hi : ∀ j k, Integrable fun ω => f ω * ((w j * conj (w k)).re * Real.cos ⟪ω, x j - x k⟫ -
      (w j * conj (w k)).im * Real.sin ⟪ω, x j - x k⟫) := fun j k => by
    have := ((integrable_mul_cos' hf (x j - x k)).const_mul (w j * conj (w k)).re).sub
      ((integrable_mul_sin' hf (x j - x k)).const_mul (w j * conj (w k)).im)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi j k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (fun ω => f ω * ((w j * conj (w k)).re * Real.cos ⟪ω, x j - x k⟫ -
      (w j * conj (w k)).im * Real.sin ⟪ω, x j - x k⟫)) =
      fun ω => (w j * conj (w k)).re * (f ω * Real.cos ⟪ω, x j - x k⟫) -
        (w j * conj (w k)).im * (f ω * Real.sin ⟪ω, x j - x k⟫) := by
    funext ω; ring
  rw [e, integral_sub ((integrable_mul_cos' hf _).const_mul _) ((integrable_mul_sin' hf _).const_mul _),
    integral_const_mul, integral_const_mul, integral_sin_even hfe, mul_zero, sub_zero]
  congr 1
  simp only [specCov, of_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

set_option maxHeartbeats 1000000 in
/-- **The extremal bound behind `eq:christoffel`, for any dominating matrix**: for even `f ≥ 0` integrable, any
`n` locations `x_j` (repeated ones allowed, `T'` the set of distinct locations) and any positive definite `Σ₀` with
`Σ_f ⪯ Σ₀` (`Σ_f = specCov x f`), `f(ω) ∑_{jk}(Σ₀⁻¹)_{jk}cos⟨ω, x_j - x_k⟩ ≤ k_{T'}f(ω) = christDens`: the
polynomial with coefficients `(Σ₀⁻¹c - iΣ₀⁻¹s)/√Q` at `x_j` (coefficients at a repeated location added) has
`‖p‖²_f = λ²(αᵀΣ_fα + βᵀΣ_fβ) ≤ λ²(αᵀΣ₀α + βᵀΣ₀β) = 1` and `|p(ω)|² = Q`. `Σ₀ = Σ_f` gives `k_Tf ≤ christDens`
(`gramDens_le_christDens_of_posDef`), `Σ₀ = Σ_f + σ²I` the noisy version (`gramDensEps_le_christDens`). -/
theorem christDens_ge_of_dominating [DecidableEq (Freq d)] (x : Fin n → Freq d) {f : Freq d → ℝ}
    (hf : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfe : ∀ ω, f (-ω) = f ω) {S0 : Matrix (Fin n) (Fin n) ℝ}
    (hS0 : S0.PosDef) (hdom : ∀ v : Fin n → ℝ, v ⬝ᵥ (specCov volume x f *ᵥ v) ≤ v ⬝ᵥ (S0 *ᵥ v)) (ω : Freq d) :
    ENNReal.ofReal (f ω * ∑ j, ∑ k, S0⁻¹ j k * Real.cos ⟪ω, x j - x k⟫) ≤
      Christoffel.christDens f (Finset.univ.image x) ω := by
  set S := specCov volume x f with hSdef
  have hdet : IsUnit S0.det := isUnit_iff_ne_zero.2 hS0.det_pos.ne'
  set A := S0⁻¹ with hAdef
  have hAsym : ∀ j k, A j k = A k j := by
    intro j k
    have hT : Aᵀ = A := by
      have h0 : S0ᵀ = S0 := by
        have := hS0.1
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
      rw [hAdef, Matrix.transpose_nonsing_inv, h0]
    have := congrFun (congrFun hT k) j
    simpa [Matrix.transpose_apply] using this
  set c : Fin n → ℝ := fun j => Real.cos ⟪ω, x j⟫ with hc
  set sn : Fin n → ℝ := fun j => Real.sin ⟪ω, x j⟫ with hsn
  set α := A *ᵥ c with hα
  set β := A *ᵥ sn with hβ
  set Q := c ⬝ᵥ α + sn ⬝ᵥ β with hQdef
  have hgram : f ω * ∑ j, ∑ k, S0⁻¹ j k * Real.cos ⟪ω, x j - x k⟫ = f ω * Q := by
    congr 1
    simp only [hQdef, hα, hβ, hAdef, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hc, hsn, inner_sub_right, Real.cos_sub]; ring
  rcases le_or_gt Q 0 with hQ | hQ
  · rw [hgram, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hf0 ω) hQ)]; exact bot_le
  set lam : ℝ := 1 / Real.sqrt Q with hlam
  have hlam2 : lam ^ 2 * Q = 1 := by
    rw [hlam, div_pow, Real.sq_sqrt hQ.le, one_pow, one_div_mul_cancel hQ.ne']
  set w : Fin n → ℂ := fun j => (lam : ℂ) * ((α j : ℂ) - (β j : ℂ) * I) with hw
  set a : Freq d → ℂ := fun t => ∑ j, if x j = t then w j else 0 with ha
  set T := Finset.univ.image x
  have hp : ∀ ω', Christoffel.trigPoly T a ω' = ∑ j, w j * Christoffel.wave (x j) ω' := by
    intro ω'
    unfold Christoffel.trigPoly
    simp only [ha, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    simp [T]
  have hS0A : S0 * A = 1 := Matrix.mul_nonsing_inv S0 hdet
  have hquad : ∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) ≤ v ⬝ᵥ (S0 *ᵥ v) := hdom
  have hαS : α ⬝ᵥ (S0 *ᵥ α) = c ⬝ᵥ α := by
    have : S0 *ᵥ α = c := by rw [hα, Matrix.mulVec_mulVec, hS0A, Matrix.one_mulVec]
    rw [this, dotProduct_comm]
  have hβS : β ⬝ᵥ (S0 *ᵥ β) = sn ⬝ᵥ β := by
    have : S0 *ᵥ β = sn := by rw [hβ, Matrix.mulVec_mulVec, hS0A, Matrix.one_mulVec]
    rw [this, dotProduct_comm]
  have hRU : α ⬝ᵥ sn = β ⬝ᵥ c := by
    simp only [hα, hβ, dotProduct, mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hAsym]; ring
  -- `‖p‖²_f ≤ 1`
  have hbd : ∀ ω', ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ≤ ∑ j, ‖w j‖ := fun ω' =>
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_mul, Christoffel.norm_wave, mul_one]))
  have hcont : Continuous fun ω' => ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2 := by
    unfold Christoffel.wave; fun_prop
  have hint : Integrable fun ω' => f ω' * ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2 :=
    hf.mul_bdd (c := (∑ j, ‖w j‖) ^ 2) hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω' => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd ω') 2)
  have hre : ∀ j k, (w j * conj (w k)).re = lam ^ 2 * (α j * α k + β j * β k) := by
    intro j k
    simp only [hw, map_mul, map_sub, conj_ofReal, conj_I, mul_re, mul_im, sub_re, sub_im, ofReal_re,
      ofReal_im, I_re, I_im, neg_re, neg_im]
    ring
  have hnorm : ∫ ω', f ω' * ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2 ≤ 1 := by
    rw [integral_norm_sq_trig hf hfe]
    simp_rw [hre]
    have e : ∑ j, ∑ k, lam ^ 2 * (α j * α k + β j * β k) * S j k =
        lam ^ 2 * (α ⬝ᵥ (S *ᵥ α) + β ⬝ᵥ (S *ᵥ β)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e]
    calc lam ^ 2 * (α ⬝ᵥ (S *ᵥ α) + β ⬝ᵥ (S *ᵥ β)) ≤ lam ^ 2 * (α ⬝ᵥ (S0 *ᵥ α) + β ⬝ᵥ (S0 *ᵥ β)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hquad α) (hquad β)) (sq_nonneg _)
      _ = 1 := by rw [hαS, hβS, ← hQdef, hlam2]
  have hw1 : Christoffel.wnorm f (Christoffel.trigPoly T a) ≤ 1 := by
    unfold Christoffel.wnorm
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω' => by have := hf0 ω'; positivity)
    have h2 : ENNReal.ofReal (∫ ω', f ω' * ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hnorm
    rw [h1] at h2
    refine le_trans (le_of_eq (lintegral_congr fun ω' => ?_)) h2
    rw [hp, ENNReal.ofReal_mul (hf0 ω'), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      mul_comm]
  -- `|p(ω)|² = Q`
  have hwv : ∀ j, Christoffel.wave (x j) ω = Complex.exp (((⟪ω, x j⟫ : ℝ) : ℂ) * I) := by
    intro j; simp only [Christoffel.wave, real_inner_comm]
  have hterm : ∀ j, w j * Complex.exp (((⟪ω, x j⟫ : ℝ) : ℂ) * I) =
      ((lam * (c j * α j + sn j * β j) : ℝ) : ℂ) + ((lam * (α j * sn j - β j * c j) : ℝ) : ℂ) * I := by
    intro j
    apply Complex.ext <;>
      simp [hw, hc, hsn, mul_re, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  have e1 : ∑ j, lam * (c j * α j + sn j * β j) = lam * (c ⬝ᵥ α + sn ⬝ᵥ β) := by
    rw [dotProduct, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : ∑ j, lam * (α j * sn j - β j * c j) = lam * (α ⬝ᵥ sn - β ⬝ᵥ c) := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hval : ∑ j, w j * Christoffel.wave (x j) ω =
      ((lam * (c ⬝ᵥ α + sn ⬝ᵥ β) : ℝ) : ℂ) + ((lam * (α ⬝ᵥ sn - β ⬝ᵥ c) : ℝ) : ℂ) * I := by
    simp_rw [hwv, hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← ofReal_sum, ← ofReal_sum, e1, e2]
  have hpw : ‖Christoffel.trigPoly T a ω‖ ^ 2 = Q := by
    rw [hp, hval, hRU, sub_self, mul_zero, ofReal_zero, zero_mul, add_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← hQdef]
    calc (lam * Q) ^ 2 = (lam ^ 2 * Q) * Q := by ring
      _ = Q := by rw [hlam2, one_mul]
  have hfin : ENNReal.ofReal (f ω * ∑ j, ∑ k, S0⁻¹ j k * Real.cos ⟪ω, x j - x k⟫) =
      ENNReal.ofReal (f ω) * ‖Christoffel.trigPoly T a ω‖ₑ ^ 2 := by
    rw [hgram, ENNReal.ofReal_mul (hf0 ω), ← hpw, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hfin]
  unfold Christoffel.christDens
  gcongr
  exact le_iSup₂_of_le (f := fun (a : Freq d → ℂ) (_ : Christoffel.wnorm f (Christoffel.trigPoly T a) ≤ 1) =>
    ‖Christoffel.trigPoly T a ω‖ₑ ^ 2) a hw1 le_rfl

/-- **eq:christoffel, lower half, for `f ≥ 0`**: for even `f ≥ 0` integrable, any points and a positive definite
`Σ = specCov x f` (e.g. `f = F·1_{C_h}`, a folded density restricted to a cell), `k_T f ≤ christDens`
(`christDens_ge_of_dominating` with `Σ₀ = Σ`). -/
theorem gramDens_le_christDens_of_posDef [DecidableEq (Freq d)] {x : Fin n → Freq d}
    {f : Freq d → ℝ} (hf : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω) (hS : (specCov volume x f).PosDef)
    (hfe : ∀ ω, f (-ω) = f ω) (ω : Freq d) :
    ENNReal.ofReal (gramDens volume x f ω) ≤ Christoffel.christDens f (Finset.univ.image x) ω :=
  christDens_ge_of_dominating x hf hf0 hfe hS (fun _ => le_rfl) ω

/-- **eq:christoffel, lower half**: for even `f > 0` integrable and distinct points, `k_T f ≤ christDens`. -/
theorem gramDens_le_christDens [DecidableEq (Freq d)] {x : Fin n → Freq d} (hx : Function.Injective x) {f : Freq d → ℝ}
    (hf : Integrable f) (hpos : ∀ ω, 0 < f ω) (hfe : ∀ ω, f (-ω) = f ω) (ω : Freq d) :
    ENNReal.ofReal (gramDens volume x f ω) ≤ Christoffel.christDens f (Finset.univ.image x) ω :=
  gramDens_le_christDens_of_posDef hf (fun ω => (hpos ω).le) (specCov_posDef hx hf hpos) hfe ω

end GaussianLean
