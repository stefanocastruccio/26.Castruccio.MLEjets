import GaussianLean.Tapers.GridNorms

/-!
# Tapered exponentials on grids: two-sided bounds on `‖q_k‖²` and related integrals

General part of `lem:taper` (moved from `MLEJets.GridTaper.TaperLemma`): for a density `f` with `DensityRatio f C_f M_f`
and a taper `g`,
* `qnorm_ge_unif`, `qnorm_le`, `qnorm_lower_chi`: `c f(k) ≤ ‖q_k‖² ≤ C_f f(k) ∫ (1+|ζ|)^{M_f} |G|²`, `c` uniform over all
  densities with the same `C_f`, `M_f`;
* `integral_norm_sq_chiHat` (`∫ |\hat χ|² = (2π)^d ∫ χ²`) and its positivity;
* `Pkl`, `sQ` (Gram entries and multiplication-operator quadratic forms of the grid vectors), `Nk_nonneg`, `pt_offdiag`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Uniform two-sided bounds on `‖q_k‖²` -/

/-- `gd-lem:taperc`, first claim, with `c` uniform over all densities with the same `C_f`, `M_f`
(as the paper says: `c` depends only on the taper, `C_f`, `M_f`); the case `V = ℝ^d` of `qnorm_ge_uniform`. -/
theorem qnorm_ge_unif {g : E → ℂ} (hg : IsCTaper g) (hne : ∃ x, g x ≠ 0) {Cf Mf : ℝ} (hCf : 0 < Cf) :
    ∃ c > 0, ∀ f : E → ℝ, DensityRatio f Cf Mf → ∀ k : E, c * f k ≤ qnorm f (angFT g) k :=
  qnorm_ge_uniform hg hne hCf

/-- Upper bound `‖q_k‖² ≤ C_f f(k) ∫ (1+|ζ|)^{M_f} |G|²`. -/
theorem qnorm_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {G : E → ℂ} (hG : RapidDecay G)
    (hc : Continuous G) (k : E) :
    qnorm f G k ≤ Cf * f k * ∫ ζ, (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ ^ 2 := by
  have hw := hG.integrable_weight_sq hc Mf
  unfold qnorm
  calc ∫ ω, f ω * ‖G (ω - k)‖ ^ 2 ≤ ∫ ω, Cf * f k * ((1 + ‖ω - k‖) ^ Mf * ‖G (ω - k)‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
          ((hw.comp_sub_right k).const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
        · have := (hf.pos ω).le; positivity
        · have h1 := hf.ratio ω k
          have : 0 ≤ ‖G (ω - k)‖ ^ 2 := by positivity
          calc f ω * ‖G (ω - k)‖ ^ 2 ≤ (Cf * (1 + ‖ω - k‖) ^ Mf * f k) * ‖G (ω - k)‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 this
            _ = _ := by ring
    _ = Cf * f k * ∫ ζ, (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ ^ 2 := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun ζ => (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ ^ 2) k

/-- `‖q_k‖²` for `χ` equals R3's `qnorm` for the reflected taper. -/
lemma qnorm_lower_chi {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) {Cf Mf : ℝ} (hCf : 0 < Cf) :
    ∃ c > 0, ∀ f : E → ℝ, DensityRatio f Cf Mf → ∀ k : E, c * f k ≤ qnorm f (chiHat χ) k := by
  have hg := (IsTaper.neg' hχ).cplx
  have hne' : ∃ x, cplx (fun x => χ (-x)) x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨-x, by simp [cplx, hx]⟩
  obtain ⟨c, hc, h⟩ := qnorm_ge_unif hg hne' hCf (Mf := Mf)
  exact ⟨c, hc, fun f hf k => by rw [qnorm_chiHat]; exact h f hf k⟩

/-- Elementary: `(1+R)^{-1} ≤ 1/R` for `R > 0`. -/
lemma one_add_rpow_neg_one_le {R : ℝ} (hR : 0 < R) : (1 + R) ^ (-(1 : ℝ)) ≤ 1 / R := by
  rw [Real.rpow_neg_one, ← one_div]
  exact one_div_le_one_div_of_le hR (by linarith)

/-- `∫ |\hat χ|² = (2π)^d ∫ χ²`. -/
lemma integral_norm_sq_chiHat {χ : E → ℝ} (hχ : IsTaper χ) :
    ∫ ζ, ‖chiHat χ ζ‖ ^ 2 = (2 * π) ^ d * ∫ x, χ x ^ 2 := by
  have h1 : (fun ζ => ‖chiHat χ ζ‖ ^ 2) = fun ζ => ‖angFT (cplx (fun x => χ (-x))) ζ‖ ^ 2 := by
    funext ζ; rw [chiHat_eq]
  rw [h1, integral_norm_sq_angFT (IsTaper.neg' hχ).cplx, finrank_euclideanSpace_fin]
  congr 1
  have : (fun x : E => ‖cplx (fun x => χ (-x)) x‖ ^ 2) = fun x => χ (-x) ^ 2 := by
    funext x; simp [cplx, sq_abs]
  rw [this]
  exact integral_neg_eq_self (fun x : E => χ x ^ 2) volume

lemma integral_norm_sq_chiHat_pos {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) :
    0 < ∫ ζ, ‖chiHat χ ζ‖ ^ 2 := by
  have h1 : DensityRatio (fun _ : E => (1 : ℝ)) 1 0 :=
    ⟨fun _ => one_pos, measurable_const, le_rfl, fun _ _ => by simp⟩
  obtain ⟨c, hc0, hlow⟩ := qnorm_lower_chi hχ hne one_pos (Mf := 0)
  have := hlow _ h1 0
  simp only [qnorm, sub_zero, one_mul, mul_one] at this
  linarith

/-- `⟨Φa^l, Φa^k⟩ = ∫_{C_h} F conj(\widehat{a^k}) \widehat{a^l}`. -/
def Pkl (F : E → ℝ) (h : ℝ) (χ : E → ℝ) (k l : E) : ℂ :=
  ∫ ω in Ch h, ((F ω : ℝ) : ℂ) * ((starRingEnd ℂ) (gridFT h χ k ω) * gridFT h χ l ω)

lemma Nk_nonneg {F : E → ℝ} {Cf Mf : ℝ} (hF : DensityRatio F Cf Mf) (h : ℝ) (χ : E → ℝ) (k : E) :
    0 ≤ Nk F h χ k :=
  setIntegral_nonneg (measurableSet_Ch h) fun ω _ => by have := (hF.pos ω).le; positivity

/-- Pointwise: `F ‖q_k‖ ‖q_l‖ ≤ C_f √(F(k)F(l)) G_{kl}` with the off-diagonal integrand `G_{kl}`. -/
lemma pt_offdiag {F : E → ℝ} {Cf Mf : ℝ} (hF : DensityRatio F Cf Mf) (G : E → ℂ) (ω k l : E) :
    F ω * (‖G (ω - k)‖ * ‖G (ω - l)‖) ≤ Cf * Real.sqrt (F k * F l) *
      ((1 + ‖ω - k‖) ^ (Mf / 2) * ‖G (ω - k)‖ * ((1 + ‖ω - l‖) ^ (Mf / 2) * ‖G (ω - l)‖)) := by
  have h := hF.le_geom ω k l
  have : 0 ≤ ‖G (ω - k)‖ * ‖G (ω - l)‖ := by positivity
  calc F ω * (‖G (ω - k)‖ * ‖G (ω - l)‖)
      ≤ (Cf * Real.sqrt (F k * F l) * ((1 + ‖ω - k‖) ^ (Mf / 2) * (1 + ‖ω - l‖) ^ (Mf / 2))) *
          (‖G (ω - k)‖ * ‖G (ω - l)‖) := mul_le_mul_of_nonneg_right h this
    _ = _ := by ring

/-- `⟨SΦa^k, Φa^k⟩ = ∫_{C_h} s F |\widehat{a^k}|²` (`S` multiplication by `s`). -/
def sQ (F : E → ℝ) (s : E → ℝ) (h : ℝ) (χ : E → ℝ) (k : E) : ℝ :=
  ∫ ω in Ch h, s ω * (F ω * ‖gridFT h χ k ω‖ ^ 2)

end GaussianLean.TaperGrid
