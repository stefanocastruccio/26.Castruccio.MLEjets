import MLEJets.Bridge.P1CorVerifyPeriodicTaperCell

/-!
# `cor:verify`(b), periodic designs, part 19: the `q = 0` Gram integrand is `|𝓕χ|²G'_h`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.466-470): "the Gram matrix of `{u_{k,r}}_r` is
asymptotically proportional to `G'_h(k)`". With the `q = 0` aliases `m_{k,r}` of the tapered fibres
(`taperMain`), `\bar m_{k,r}G_{h,rs}m_{k,s} = A^{-2}|𝓕χ(k-ω)|²(D(k)G'_h(ω)D(k)^*)_{rs}` (`A = h^d|det B|`,
`D = diag(e^{iω·hx_r})`), so the `q = 0` Gram matrix is `D(k)[A^{-2}∫_C|𝓕χ(k-ω)|²G'_h(ω)dω]D(k)^*`, and the
termwise comparison `quad_Gp_slow`/`quad_Gp_le` bounds it by `G'_h(k)`.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* **`taperMain_entry`**: the entry identity above;
* `taperMain_quad`: `Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{k,s}y_s = A^{-2}|𝓕χ|²·y'^*G'_h(ω)y'`, `y' = D(k)^*y`;
* **`taperMain_quad_le`**: if `f(ω_q) ≤ c·f(k_q)` for every alias, the `q = 0` quadratic form is at most
  `c·A^{-2}|𝓕χ(k-ω)|²·y'^*G'_h(k)y'` (and `≥` for the reverse comparison, `taperMain_quad_ge`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The `q = 0` Gram integrand**: `\bar m_{k,r}(ω)G_h(ω)_{rs}m_{k,s}(ω) = A^{-2}|𝓕χ(-(ω-k))|²(D(k)G'_h(ω)D(k)^*)_{rs}`. -/
theorem taperMain_entry (h : ℝ) (f : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k ω : Fin d → ℝ) (r s : Fin p) :
    (starRingEnd ℂ) (P.taperMain h χ r k ω) * P.G h f ω r s * P.taperMain h χ s k ω =
      (((h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 : ℝ) : ℂ) *
        (P.Dph h k * P.Gp h f ω * (P.Dph h k)ᴴ) r s := by
  set F := angFT χ (-WithLp.toLp 2 (ω - k))
  set a : ℝ := (h ^ d * |P.B.det|)⁻¹
  have hF : (starRingEnd ℂ) F * F = (‖F‖ : ℂ) ^ 2 := Complex.conj_mul' F
  have hph : ∀ t : Fin p, Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x t) : E), -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) *
      Complex.I)) = Complex.exp (Complex.I * ((ω ⬝ᵥ (h • P.x t) : ℝ) : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((k ⬝ᵥ (h • P.x t) : ℝ) : ℂ))) := by
    intro t
    rw [conj_exp_I, ← Complex.exp_add]
    congr 1
    rw [← WithLp.toLp_neg, inner_toLp_dot, neg_sub, dotProduct_sub, dotProduct_comm (h • P.x t) k,
      dotProduct_comm (h • P.x t) ω]
    push_cast; ring
  have hcph : ∀ t : Fin p, (starRingEnd ℂ) (Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x t) : E),
      -WithLp.toLp 2 (ω - k)⟫ : ℝ) : ℂ) * Complex.I))) =
        Complex.exp (Complex.I * ((k ⬝ᵥ (h • P.x t) : ℝ) : ℂ)) *
          (starRingEnd ℂ) (Complex.exp (Complex.I * ((ω ⬝ᵥ (h • P.x t) : ℝ) : ℂ))) := by
    intro t
    rw [hph, map_mul, Complex.conj_conj, mul_comm]
  simp only [taperMain, Gp, Dph, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, hph, Complex.conj_conj]
  have ha : ((h ^ d * |P.B.det| : ℝ) : ℂ)⁻¹ = (a : ℂ) := by simp [a]
  rw [ha]
  push_cast
  linear_combination (↑a * ↑a * (Complex.exp (Complex.I * ((k ⬝ᵥ (h • P.x r) : ℝ) : ℂ)) *
    (starRingEnd ℂ) (Complex.exp (Complex.I * ((ω ⬝ᵥ (h • P.x r) : ℝ) : ℂ)))) * P.G h f ω r s *
    (Complex.exp (Complex.I * ((ω ⬝ᵥ (h • P.x s) : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((k ⬝ᵥ (h • P.x s) : ℝ) : ℂ))))) * hF

/-- **The `q = 0` quadratic form**: `Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{k,s}y_s = A^{-2}|𝓕χ|²·y'^*G'_h(ω)y'` with
`y' = D(k)^*y`. -/
theorem taperMain_quad (h : ℝ) (f : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k ω : Fin d → ℝ) (y : Fin p → ℂ) :
    ∑ r, ∑ s, (starRingEnd ℂ) (y r) * ((starRingEnd ℂ) (P.taperMain h χ r k ω) * P.G h f ω r s *
        P.taperMain h χ s k ω) * y s =
      (((h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 : ℝ) : ℂ) *
        (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))) := by
  simp only [P.taperMain_entry h f χ k ω]
  have e : star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y)) =
      star y ⬝ᵥ ((P.Dph h k * P.Gp h f ω * (P.Dph h k)ᴴ) *ᵥ y) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  rw [e]
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Upper comparison of the `q = 0` quadratic form**: if `f(ω_q) ≤ c·f(k_q)` for every alias, then
`Re Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{k,s}y_s ≤ c·A^{-2}|𝓕χ(-(ω-k))|²·Re y'^*G'_h(k)y'`, `y' = D(k)^*y`. -/
theorem taperMain_quad_le {h c : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} (χ : E → ℂ) {k ω : Fin d → ℝ}
    (hω : Summable fun q => f (P.als h ω q)) (hk : Summable fun q => f (P.als h k q))
    (hle : ∀ q, f (P.als h ω q) ≤ c * f (P.als h k q)) (y : Fin p → ℂ) :
    (∑ r, ∑ s, (starRingEnd ℂ) (y r) * ((starRingEnd ℂ) (P.taperMain h χ r k ω) * P.G h f ω r s *
        P.taperMain h χ s k ω) * y s).re ≤
      c * ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2) *
        (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re := by
  rw [P.taperMain_quad h f χ k ω y, Complex.re_ofReal_mul]
  have := P.quad_Gp_le hh hω hk hle ((P.Dph h k)ᴴ *ᵥ y)
  have h0 : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 := by positivity
  calc _ ≤ ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2) *
        (c * (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re) :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- **Lower comparison of the `q = 0` quadratic form**: if `f(k_q) ≤ c·f(ω_q)` for every alias, then
`A^{-2}|𝓕χ(-(ω-k))|²·Re y'^*G'_h(k)y' ≤ c·Re Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{k,s}y_s`. -/
theorem taperMain_quad_ge {h c : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} (χ : E → ℂ) {k ω : Fin d → ℝ}
    (hω : Summable fun q => f (P.als h ω q)) (hk : Summable fun q => f (P.als h k q))
    (hle : ∀ q, f (P.als h k q) ≤ c * f (P.als h ω q)) (y : Fin p → ℂ) :
    ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2) *
        (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re ≤
      c * (∑ r, ∑ s, (starRingEnd ℂ) (y r) * ((starRingEnd ℂ) (P.taperMain h χ r k ω) * P.G h f ω r s *
        P.taperMain h χ s k ω) * y s).re := by
  rw [P.taperMain_quad h f χ k ω y, Complex.re_ofReal_mul]
  have := P.quad_Gp_le hh hk hω hle ((P.Dph h k)ᴴ *ᵥ y)
  have h0 : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 := by positivity
  calc _ ≤ ((h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2) *
        (c * (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re) :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

end MLEJets.Periodic.PerPattern
