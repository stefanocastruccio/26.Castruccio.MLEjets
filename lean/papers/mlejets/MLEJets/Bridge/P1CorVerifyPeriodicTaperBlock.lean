import MLEJets.Bridge.P1CorVerifyPeriodicTaperFam

/-!
# `cor:verify`(b), periodic designs, part 23: toward the block decay of the tapered Gram matrix

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.472-474): "blocks
`(⟨ũ_{k,j}, ũ_{l,j'}⟩)_{jj'}`, `k ≠ l`, of operator norm at most `C_M(1+|k-l|)^{-M} + C_Mh^M`". The `q = 0` cross
integrand of blocks `k` and `l` is `A^{-2}\bar F_kF_l·y'^*G'_h(ω)z'` (`F_k = 𝓕χ(k-ω)`, `y' = D(k)^*y`,
`z' = D(l)^*z`), bounded by Cauchy–Schwarz and the polynomial comparison by
`A^{-2}C|F_k||F_l|(1+|ω-k|)^{s/2}(1+|ω-l|)^{s/2}√(Q_k(y')Q_l(z'))`; the convolution of two decaying weights decays.

General:
* **`conv_decay`**: `∫(1+|k-ω|)^{-a}(1+|l-ω|)^{-a}dω ≤ 2^{a+1}I_a(1+|k-l|)^{-a}`, `I_a = ∫(1+|ξ|)^{-a}`, `a > d`.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* **`taperMain_cross_entry`**: `\bar m_{k,r}G_{h,rs}m_{l,s} = A^{-2}\bar F_kF_l(D(k)G'_h(ω)D(l)^*)_{rs}`;
* `taperMain_cross_quad`: the cross form `Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{l,s}z_s = A^{-2}\bar F_kF_l·y'^*G'_hz'`;
* **`norm_taperMain_cross_le`**: for `G'_h(ω) ⪰ 0`,
  `|Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{l,s}z_s|² ≤ (A^{-2}|F_k||F_l|)²·Re(y'^*G'_h(ω)y')·Re(z'^*G'_h(ω)z')`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory Set

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The pointwise Peetre-type bound `u^{-a}v^{-a} ≤ 2^aw^{-a}(u^{-a} + v^{-a})` for `0 < w ≤ u + v`, `u, v > 0`,
`a ≥ 0`. -/
lemma rpow_prod_le {u v w a : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hwuv : w ≤ u + v) (ha : 0 ≤ a) :
    u ^ (-a) * v ^ (-a) ≤ 2 ^ a * w ^ (-a) * (u ^ (-a) + v ^ (-a)) := by
  have hmax : w ≤ 2 * max u v := by
    have := le_max_left u v; have := le_max_right u v; linarith
  have hW : w ^ a ≤ 2 ^ a * (u ^ a + v ^ a) := by
    calc w ^ a ≤ (2 * max u v) ^ a := Real.rpow_le_rpow hw.le hmax ha
      _ = 2 ^ a * max u v ^ a := Real.mul_rpow (by norm_num) (le_max_of_le_left hu.le)
      _ ≤ 2 ^ a * (u ^ a + v ^ a) := by
          gcongr
          rcases le_total u v with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu.le a]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg hv.le a]
  have hU := Real.rpow_pos_of_pos hu a
  have hV := Real.rpow_pos_of_pos hv a
  have hWp := Real.rpow_pos_of_pos hw a
  rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le, Real.rpow_neg hw.le]
  have e : 2 ^ a * (w ^ a)⁻¹ * ((u ^ a)⁻¹ + (v ^ a)⁻¹) - (u ^ a)⁻¹ * (v ^ a)⁻¹ =
      (2 ^ a * (u ^ a + v ^ a) - w ^ a) / (w ^ a * u ^ a * v ^ a) := by
    field_simp; ring
  have : 0 ≤ (2 ^ a * (u ^ a + v ^ a) - w ^ a) / (w ^ a * u ^ a * v ^ a) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- **The convolution of two decaying weights decays**: for `a > d`,
`∫(1+|k-ω|)^{-a}(1+|l-ω|)^{-a}dω ≤ 2^{a+1}I_a(1+|k-l|)^{-a}`, `I_a = ∫(1+|ξ|)^{-a}`. -/
theorem conv_decay {a : ℝ} (ha : (d : ℝ) < a) (k l : Fin d → ℝ) :
    ∫ ω, (1 + ‖(WithLp.toLp 2 (k - ω) : E)‖) ^ (-a) * (1 + ‖(WithLp.toLp 2 (l - ω) : E)‖) ^ (-a) ≤
      2 ^ (a + 1) * (∫ ξ : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-a)) *
        (1 + ‖(WithLp.toLp 2 (k - l) : E)‖) ^ (-a) := by
  have ha0 : 0 ≤ a := (Nat.cast_nonneg d).trans ha.le
  set G : (Fin d → ℝ) → ℝ := fun ξ => (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-a)
  have hGi : Integrable G := integrable_one_add_toLp_rpow ha
  have hG0 : ∀ ξ, 0 ≤ G ξ := fun ξ => by positivity
  have hG1 : ∀ ξ, G ξ ≤ 1 := fun ξ =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ξ : E)]) (by linarith)
  have hGm : Measurable G := (measurable_norm_toLp.const_add 1).pow_const _
  set w := (1 + ‖(WithLp.toLp 2 (k - l) : E)‖) ^ (-a)
  have hpt : ∀ ω, G (k - ω) * G (l - ω) ≤ 2 ^ a * w * (G (k - ω) + G (l - ω)) := by
    intro ω
    refine rpow_prod_le (by positivity) (by positivity) (by positivity) ?_ ha0
    have e : (WithLp.toLp 2 (k - l) : E) = WithLp.toLp 2 (k - ω) - WithLp.toLp 2 (l - ω) := by
      rw [← WithLp.toLp_sub]; congr 1; abel
    rw [e]
    have := norm_sub_le (WithLp.toLp 2 (k - ω) : E) (WithLp.toLp 2 (l - ω))
    linarith [norm_nonneg (WithLp.toLp 2 (k - ω) : E)]
  have hk := hGi.comp_sub_left k
  have hl := hGi.comp_sub_left l
  have hprod : Integrable fun ω => G (k - ω) * G (l - ω) :=
    hk.mono' ((hGm.comp (measurable_const.sub measurable_id)).mul
      (hGm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 _) (hG0 _))]
        exact mul_le_of_le_one_right (hG0 _) (hG1 _))
  have eg : ∫ ω, G (k - ω) = ∫ ξ, G ξ := integral_sub_left_eq_self G _ k
  have eh : ∫ ω, G (l - ω) = ∫ ξ, G ξ := integral_sub_left_eq_self G _ l
  calc ∫ ω, G (k - ω) * G (l - ω) ≤ ∫ ω, 2 ^ a * w * (G (k - ω) + G (l - ω)) :=
        integral_mono hprod ((hk.add hl).const_mul _) hpt
    _ = 2 ^ a * w * (2 * ∫ ξ, G ξ) := by
        rw [integral_const_mul, integral_add hk hl, eg, eh]; ring
    _ = _ := by rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; ring

namespace PerPattern

open Matrix Complex GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace ComplexOrder

variable {p : ℕ} (P : PerPattern d p)

/-- **The `q = 0` cross integrand of blocks `k`, `l`**:
`\bar m_{k,r}G_{h,rs}m_{l,s} = A^{-2}\bar F_kF_l(D(k)G'_h(ω)D(l)^*)_{rs}`. -/
theorem taperMain_cross_entry (h : ℝ) (f : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k l ω : Fin d → ℝ) (r s : Fin p) :
    (starRingEnd ℂ) (P.taperMain h χ r k ω) * P.G h f ω r s * P.taperMain h χ s l ω =
      (((h ^ d * |P.B.det|)⁻¹ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (angFT χ (-WithLp.toLp 2 (ω - k))) *
        angFT χ (-WithLp.toLp 2 (ω - l))) * (P.Dph h k * P.Gp h f ω * (P.Dph h l)ᴴ) r s := by
  have hph : ∀ (m : Fin d → ℝ) (t : Fin p), Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x t) : E),
      -WithLp.toLp 2 (ω - m)⟫ : ℝ) : ℂ) * Complex.I)) = Complex.exp (Complex.I * ((ω ⬝ᵥ (h • P.x t) : ℝ) : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((m ⬝ᵥ (h • P.x t) : ℝ) : ℂ))) := by
    intro m t
    rw [conj_exp_I, ← Complex.exp_add]
    congr 1
    rw [← WithLp.toLp_neg, inner_toLp_dot, neg_sub, dotProduct_sub, dotProduct_comm (h • P.x t) m,
      dotProduct_comm (h • P.x t) ω]
    push_cast; ring
  simp only [taperMain, Gp, Dph, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, hph, Complex.conj_conj]
  push_cast
  ring

/-- The `q = 0` cross form: `Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{l,s}z_s = A^{-2}\bar F_kF_l·y'^*G'_h(ω)z'`. -/
theorem taperMain_cross_quad (h : ℝ) (f : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k l ω : Fin d → ℝ) (y z : Fin p → ℂ) :
    ∑ r, ∑ s, (starRingEnd ℂ) (y r) * ((starRingEnd ℂ) (P.taperMain h χ r k ω) * P.G h f ω r s *
        P.taperMain h χ s l ω) * z s =
      (((h ^ d * |P.B.det|)⁻¹ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (angFT χ (-WithLp.toLp 2 (ω - k))) *
        angFT χ (-WithLp.toLp 2 (ω - l))) *
        (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h l)ᴴ *ᵥ z))) := by
  simp only [P.taperMain_cross_entry h f χ k l ω]
  have e : star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h l)ᴴ *ᵥ z)) =
      star y ⬝ᵥ ((P.Dph h k * P.Gp h f ω * (P.Dph h l)ᴴ) *ᵥ z) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  rw [e]
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Cauchy–Schwarz for the `q = 0` cross form**: for `G'_h(ω) ⪰ 0`,
`|Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{l,s}z_s|² ≤ (A^{-2}|F_k||F_l|)²·Re(y'^*G'_h(ω)y')·Re(z'^*G'_h(ω)z')`. -/
theorem norm_taperMain_cross_le (h : ℝ) (f : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k l ω : Fin d → ℝ)
    (hG : (P.Gp h f ω).PosSemidef) (y z : Fin p → ℂ) :
    ‖∑ r, ∑ s, (starRingEnd ℂ) (y r) * ((starRingEnd ℂ) (P.taperMain h χ r k ω) * P.G h f ω r s *
        P.taperMain h χ s l ω) * z s‖ ^ 2 ≤
      ((h ^ d * |P.B.det|)⁻¹ ^ 2 * (‖angFT χ (-WithLp.toLp 2 (ω - k))‖ * ‖angFT χ (-WithLp.toLp 2 (ω - l))‖)) ^ 2 *
        ((star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re *
          (star ((P.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h l)ᴴ *ᵥ z))).re) := by
  rw [P.taperMain_cross_quad h f χ k l ω y z, norm_mul, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow]
  have := cs_form hG ((P.Dph h k)ᴴ *ᵥ y) ((P.Dph h l)ᴴ *ᵥ z)
  have h0 : 0 ≤ ((h ^ d * |P.B.det|)⁻¹ ^ 2) ^ 2 * (‖angFT χ (-WithLp.toLp 2 (ω - k))‖ *
      ‖angFT χ (-WithLp.toLp 2 (ω - l))‖) ^ 2 := by positivity
  calc ((h ^ d * |P.B.det|)⁻¹ ^ 2) ^ 2 * (‖angFT χ (-WithLp.toLp 2 (ω - k))‖ *
        ‖angFT χ (-WithLp.toLp 2 (ω - l))‖) ^ 2 *
        ‖star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h l)ᴴ *ᵥ z))‖ ^ 2
      ≤ ((h ^ d * |P.B.det|)⁻¹ ^ 2) ^ 2 * (‖angFT χ (-WithLp.toLp 2 (ω - k))‖ *
        ‖angFT χ (-WithLp.toLp 2 (ω - l))‖) ^ 2 *
        ((star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re *
          (star ((P.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h l)ᴴ *ᵥ z))).re) :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Matrix Set GaussianLean MLEJets.Periodic GaussianLean.Taper GaussianLean.Poisson
open scoped RealInnerProductSpace ComplexOrder

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Pointwise decay of the `q = 0` cross form** (family): with `a = N_χ - s/2`,
`|Σ_{rs}\bar y_r\bar m_{k,r}G_{rs}m_{l,s}z_s| ≤ A^{-2}(C₀/c₀)C_χ²(1+|k-ω|)^{-a}(1+|l-ω|)^{-a}√(Q_k(y')Q_l(z'))`. -/
theorem norm_taperMain_cross_fam (Pat : PerPattern d p) (hD : Pat.Distinct) {h : ℝ} (hh : 0 < h)
    {χ : E → ℂ} {Nd Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd))
    (k l ω : Fin d → ℝ) (y z : Fin p → ℂ) :
    ‖∑ r, ∑ s, (starRingEnd ℂ) (y r) * ((starRingEnd ℂ) (Pat.taperMain h χ r k ω) * Pat.G h P.f0R ω r s *
        Pat.taperMain h χ s l ω) * z s‖ ≤
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (P.C0 / P.c0) * Cχ ^ 2 *
        ((1 + ‖(WithLp.toLp 2 (k - ω) : E)‖) ^ (-(Nd - P.s / 2)) *
          (1 + ‖(WithLp.toLp 2 (l - ω) : E)‖) ^ (-(Nd - P.s / 2))) *
        √((star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re *
          (star ((Pat.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (Pat.Gp h P.f0R l *ᵥ ((Pat.Dph h l)ᴴ *ᵥ z))).re) := by
  have hFk : ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ≤ Cχ * (1 + ‖(WithLp.toLp 2 (k - ω) : E)‖) ^ (-Nd) := by
    have e : -(WithLp.toLp 2 (ω - k) : E) = WithLp.toLp 2 (k - ω) := by rw [← WithLp.toLp_neg, neg_sub]
    rw [e]; exact hF _
  have hFl : ‖angFT χ (-WithLp.toLp 2 (ω - l))‖ ≤ Cχ * (1 + ‖(WithLp.toLp 2 (l - ω) : E)‖) ^ (-Nd) := by
    have e : -(WithLp.toLp 2 (ω - l) : E) = WithLp.toLp 2 (l - ω) := by rw [← WithLp.toLp_neg, neg_sub]
    rw [e]; exact hF _
  have hpk : (star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re ≤
      P.C0 / P.c0 * (1 + ‖(WithLp.toLp 2 (k - ω) : E)‖) ^ P.s *
        (star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re := by
    have := P.quad_Gp_poly Pat hh ω k ((Pat.Dph h k)ᴴ *ᵥ y)
    rwa [norm_toLp_sub_comm] at this
  have hpl : (star ((Pat.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ ((Pat.Dph h l)ᴴ *ᵥ z))).re ≤
      P.C0 / P.c0 * (1 + ‖(WithLp.toLp 2 (l - ω) : E)‖) ^ P.s *
        (star ((Pat.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (Pat.Gp h P.f0R l *ᵥ ((Pat.Dph h l)ᴴ *ᵥ z))).re := by
    have := P.quad_Gp_poly Pat hh ω l ((Pat.Dph h l)ᴴ *ᵥ z)
    rwa [norm_toLp_sub_comm] at this
  have hPSD := (Pat.Gp_posDef hD hh.ne' (Pat.summable_als hh P.s_gt P.f0R_le ω)
    (fun _ => P.f0R_pos _)).posSemidef
  have h1 := Pat.norm_taperMain_cross_le h P.f0R χ k l ω hPSD y z
  have hQk := P.quad_Gp_nonneg Pat hh k ((Pat.Dph h k)ᴴ *ᵥ y)
  have hQl := P.quad_Gp_nonneg Pat hh l ((Pat.Dph h l)ᴴ *ᵥ z)
  have hQωk := P.quad_Gp_nonneg Pat hh ω ((Pat.Dph h k)ᴴ *ᵥ y)
  have hQωl := P.quad_Gp_nonneg Pat hh ω ((Pat.Dph h l)ᴴ *ᵥ z)
  have hK : 0 ≤ P.C0 / P.c0 := div_nonneg P.C0_nonneg P.c0_pos.le
  have hu : 0 < 1 + ‖(WithLp.toLp 2 (k - ω) : E)‖ := by positivity
  have hv : 0 < 1 + ‖(WithLp.toLp 2 (l - ω) : E)‖ := by positivity
  have hFk0 := norm_nonneg (angFT χ (-WithLp.toLp 2 (ω - k)))
  have hFl0 := norm_nonneg (angFT χ (-WithLp.toLp 2 (ω - l)))
  have hc : 0 ≤ (h ^ d * |Pat.B.det|)⁻¹ ^ 2 := by positivity
  generalize (star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re = Qk at *
  generalize (star ((Pat.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (Pat.Gp h P.f0R l *ᵥ ((Pat.Dph h l)ᴴ *ᵥ z))).re = Ql at *
  generalize (star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re = Qωk at *
  generalize (star ((Pat.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (Pat.Gp h P.f0R ω *ᵥ ((Pat.Dph h l)ᴴ *ᵥ z))).re = Qωl at *
  generalize ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ = Fk at *
  generalize ‖angFT χ (-WithLp.toLp 2 (ω - l))‖ = Fl at *
  generalize 1 + ‖(WithLp.toLp 2 (k - ω) : E)‖ = u at *
  generalize 1 + ‖(WithLp.toLp 2 (l - ω) : E)‖ = v at *
  generalize P.C0 / P.c0 = K at *
  generalize (h ^ d * |Pat.B.det|)⁻¹ ^ 2 = c at *
  generalize ∑ r, ∑ s, (starRingEnd ℂ) (y r) * ((starRingEnd ℂ) (Pat.taperMain h χ r k ω) *
    Pat.G h P.f0R ω r s * Pat.taperMain h χ s l ω) * z s = X at *
  -- the square of the bound
  set B := c * K * Cχ ^ 2 * (u ^ (-(Nd - P.s / 2)) * v ^ (-(Nd - P.s / 2))) * √(Qk * Ql)
  have hB0 : 0 ≤ B := by positivity
  have hsq : ‖X‖ ^ 2 ≤ B ^ 2 := by
    have e1 : ∀ w : ℝ, 0 < w → (w ^ (-(Nd - P.s / 2))) ^ 2 = (w ^ (-Nd)) ^ 2 * w ^ P.s := by
      intro w hw
      rw [← Real.rpow_mul_natCast hw.le, ← Real.rpow_mul_natCast hw.le, ← Real.rpow_add hw]
      congr 1; push_cast; ring
    have eB : B ^ 2 = c ^ 2 * K ^ 2 * Cχ ^ 4 * ((u ^ (-Nd)) ^ 2 * u ^ P.s) * ((v ^ (-Nd)) ^ 2 * v ^ P.s) *
        (Qk * Ql) := by
      simp only [B]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, e1 u hu, e1 v hv, Real.sq_sqrt (mul_nonneg hQk hQl)]
      ring
    rw [eB]
    refine h1.trans ?_
    have hA : (c * (Fk * Fl)) ^ 2 ≤ c ^ 2 * (Cχ * u ^ (-Nd)) ^ 2 * (Cχ * v ^ (-Nd)) ^ 2 := by
      rw [mul_pow, mul_pow]
      have h2 := pow_le_pow_left₀ hFk0 hFk 2
      have h3 := pow_le_pow_left₀ hFl0 hFl 2
      have hc2 : 0 ≤ c ^ 2 := by positivity
      calc c ^ 2 * (Fk ^ 2 * Fl ^ 2) ≤ c ^ 2 * ((Cχ * u ^ (-Nd)) ^ 2 * (Cχ * v ^ (-Nd)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (sq_nonneg _) (sq_nonneg _)) hc2
        _ = _ := by ring
    have hQ : Qωk * Qωl ≤
        (K * u ^ P.s * Qk) * (K * v ^ P.s * Ql) := mul_le_mul hpk hpl hQωl (by positivity)
    calc (c * (Fk * Fl)) ^ 2 * (Qωk * Qωl)
        ≤ (c ^ 2 * (Cχ * u ^ (-Nd)) ^ 2 * (Cχ * v ^ (-Nd)) ^ 2) * ((K * u ^ P.s * Qk) * (K * v ^ P.s * Ql)) :=
          mul_le_mul hA hQ (mul_nonneg hQωk hQωl) (by positivity)
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 hsq

/-- **The off-diagonal Gram blocks of the tapered vectors decay** (l.472-474, family): for blocks `k`, `l` with
`|k|, |l| ≤ c₀/h`, `0 < h ≤ 1`, `a = N_χ - s/2 > d`, and `y, z ∈ ℂ^p`,
`|Re(v_y^{k*}Σ[f₀]v_z^l)| ≤ A^{-2}(C₀/c₀)C_χ²2^{a+1}I_a(1+|k-l|)^{-a}√(Q_k(y')Q_l(z')) + err`, `err = O(h^{N-r})` as in
`cellForm_approx`. After the normalisation by `G'_h(k)^{-1/2}` this is the block bound
`C_M(1+|k-l|)^{-M} + C_Mh^M` (relative to `A^{-2}`). -/
theorem taperBlock_fam (Pat : PerPattern d p) (hD : Pat.Distinct)
    {χ : E → ℂ} (hc : Continuous χ) {Nd r Cχ : ℝ} (hr : (d : ℝ) < r) (hrN : r ≤ Nd) (hN : (d : ℝ) < Nd)
    (hg : Decay χ Nd) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ)
    (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-Nd)) (ha : (d : ℝ) < Nd - P.s / 2)
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (Pat.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k l : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h)
    (hl : ‖(WithLp.toLp 2 l : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h) (y z : Fin p → ℂ) :
    |(∑ j, ∑ j', (starRingEnd ℂ) (Pat.taperVecY h χ k rr lam y j) * Pat.taperVecY h χ l rr lam z j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (Pat.tpt h (rr j) (lam j)) : E))
          (fun ω => P.f0R (WithLp.ofLp ω)) j j' : ℂ)).re| ≤
      (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (P.C0 / P.c0) * Cχ ^ 2 *
        (2 ^ (Nd - P.s / 2 + 1) * (∫ ξ : Fin d → ℝ, (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(Nd - P.s / 2))) *
          (1 + ‖(WithLp.toLp 2 (k - l) : E)‖) ^ (-(Nd - P.s / 2))) *
        √((star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re *
          (star ((Pat.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (Pat.Gp h P.f0R l *ᵥ ((Pat.Dph h l)ᴴ *ᵥ z))).re) +
      (PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
          (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (PerPattern.nrm1 z * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) + PerPattern.nrm1 z * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        PerPattern.nrm1 y * ((h ^ d * |Pat.B.det|)⁻¹ * Cχ) * (PerPattern.nrm1 z * ((h ^ d * |Pat.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
            (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) * ∫ ω, |P.f0R ω| := by
  have hfi : Integrable P.f0R := P.integrable_R P.measurable_f0R P.f0R_le
  have hs : ∀ ω, Summable fun l => |P.f0R (Pat.als h ω l)| := fun ω =>
    Pat.summable_als (g := fun ξ => |P.f0R ξ|) hh P.s_gt (fun ξ => by rw [abs_abs]; exact P.f0R_le ξ) ω
  have hN0 : 0 ≤ Nd := (Nat.cast_nonneg d).trans hN.le
  have hA : 0 < h ^ d * |Pat.B.det| := mul_pos (pow_pos hh d) (abs_pos.2 Pat.B_det)
  set e := (h ^ d * |Pat.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob Pat.Bᵀ)) / h) ^ (-(Nd - r)) *
    (√(frob Pat.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))
  set m := (h ^ d * |Pat.B.det|)⁻¹ * Cχ
  have hm : 0 ≤ m := by positivity
  have he : 0 ≤ e := by
    have := GaussianLean.foldOneConst_nonneg (d := d) (s := r) zero_le_one
    have hF0 := Real.sqrt_pos.2 (frob_pos Pat.Bᵀ)
    positivity
  have hmeas : ∀ (w : Fin p → ℂ) (κ : Fin d → ℝ),
      Measurable fun ω => fun s => w s * Pat.taperMain h χ s κ ω := by
    intro w κ
    refine measurable_pi_iff.2 fun s => Continuous.measurable ?_
    refine continuous_const.mul ?_
    unfold PerPattern.taperMain
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · refine Complex.continuous_exp.comp (Continuous.neg (Continuous.mul ?_ continuous_const))
      refine Complex.continuous_ofReal.comp (continuous_const.inner ?_)
      exact (PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const) |>.neg
    · exact hFc.comp ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const)).neg
  have hE : ∀ (w : Fin p → ℂ) (κ : Fin d → ℝ), ‖(WithLp.toLp 2 κ : E)‖ ≤ π / (2 * √(frob Pat.Bᵀ)) / h →
      ∀ ω ∈ Pat.cell h, PerPattern.nrm1 (∑ j, Pat.taperVecY h χ κ rr lam w j • Pat.cf h (rr j) (lam j) ω -
        fun s => w s * Pat.taperMain h χ s κ ω) ≤ PerPattern.nrm1 w * e := by
    intro w κ hκ ω hω
    rw [Pat.taper_fibre_y h rr lam χ hcov hinj κ w]
    unfold PerPattern.nrm1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [Pi.sub_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (Pat.taperCoef_sub_main_le hh hh1 hr hrN s hc hN hg hCχ hF hω hκ) (norm_nonneg _)
  have hM : ∀ (w : Fin p → ℂ) (κ : Fin d → ℝ), ∀ ω ∈ Pat.cell h,
      PerPattern.nrm1 (fun s => w s * Pat.taperMain h χ s κ ω) ≤ PerPattern.nrm1 w * m := by
    intro w κ ω _
    unfold PerPattern.nrm1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_left (Pat.norm_taperMain_le hh s hCχ hF hN0 κ ω) (norm_nonneg _)
  have h0 := Pat.cellForm_approx hh.ne' rr lam P.measurable_f0R hfi P.f0R_even hs (Pat.taperVecY h χ k rr lam y)
    (Pat.taperVecY h χ l rr lam z) (hmeas y k) (hmeas z l) (hE y k hk) (hE z l hl) (hM y k) (hM z l)
    (by have := PerPattern.nrm1_nonneg y; positivity) (by have := PerPattern.nrm1_nonneg z; positivity)
    (by have := PerPattern.nrm1_nonneg y; positivity) (by have := PerPattern.nrm1_nonneg z; positivity)
  -- the `q = 0` cross integral
  set a := Nd - P.s / 2
  set Gw : (Fin d → ℝ) → ℝ := fun ξ => (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-a)
  have hGi : Integrable Gw := integrable_one_add_toLp_rpow ha
  have hGm : Measurable Gw := (measurable_norm_toLp.const_add 1).pow_const _
  have hG0 : ∀ ξ, 0 ≤ Gw ξ := fun ξ => by positivity
  have hG1 : ∀ ξ, Gw ξ ≤ 1 := fun ξ =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (WithLp.toLp 2 ξ : E)]) (by linarith)
  have hprod : Integrable fun ω => Gw (k - ω) * Gw (l - ω) :=
    (hGi.comp_sub_left k).mono' ((hGm.comp (measurable_const.sub measurable_id)).mul
      (hGm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 _) (hG0 _))]
        exact mul_le_of_le_one_right (hG0 _) (hG1 _))
  set Cst := (h ^ d * |Pat.B.det|)⁻¹ ^ 2 * (P.C0 / P.c0) * Cχ ^ 2 *
    √((star ((Pat.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ ((Pat.Dph h k)ᴴ *ᵥ y))).re *
      (star ((Pat.Dph h l)ᴴ *ᵥ z) ⬝ᵥ (Pat.Gp h P.f0R l *ᵥ ((Pat.Dph h l)ᴴ *ᵥ z))).re)
  have hCst : 0 ≤ Cst := by
    have := div_nonneg P.C0_nonneg P.c0_pos.le
    positivity
  have hbil : ∀ ω, |Periodic.bil (Pat.G h P.f0R ω) (fun s => y s * Pat.taperMain h χ s k ω)
      (fun s => z s * Pat.taperMain h χ s l ω)| ≤ Cst * (Gw (k - ω) * Gw (l - ω)) := by
    intro ω
    have e1 : Periodic.bil (Pat.G h P.f0R ω) (fun s => y s * Pat.taperMain h χ s k ω)
        (fun s => z s * Pat.taperMain h χ s l ω) = (∑ r, ∑ s, (starRingEnd ℂ) (y r) *
          ((starRingEnd ℂ) (Pat.taperMain h χ r k ω) * Pat.G h P.f0R ω r s * Pat.taperMain h χ s l ω) * z s).re := by
      unfold Periodic.bil
      congr 1
      simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum, map_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [e1]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (P.norm_taperMain_cross_fam Pat hD hh hCχ hF k l ω y z).trans_eq ?_
    simp only [Cst, Gw, a]; ring
  have hI : |∫ ω in Pat.cell h, Periodic.bil (Pat.G h P.f0R ω) (fun s => y s * Pat.taperMain h χ s k ω)
      (fun s => z s * Pat.taperMain h χ s l ω)| ≤
      Cst * (2 ^ (a + 1) * (∫ ξ : Fin d → ℝ, Gw ξ) * (1 + ‖(WithLp.toLp 2 (k - l) : E)‖) ^ (-a)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hprod.const_mul Cst).integrableOn
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbil ω)).trans ?_
    refine (setIntegral_le_integral (hprod.const_mul Cst) (Filter.Eventually.of_forall fun ω =>
      mul_nonneg hCst (mul_nonneg (hG0 _) (hG0 _)))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (conv_decay ha k l) hCst
  have h2 := (abs_sub_le_iff.1 h0)
  have h3 := abs_le.1 hI
  rw [abs_le]
  constructor
  · nlinarith [h2.1, h2.2, h3.1, h3.2]
  · nlinarith [h2.1, h2.2, h3.1, h3.2]

end MLEJets.Bridge.P1ScoreFamily
