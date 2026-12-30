import MLEJets.Bridge.P3MaternRangeD4
import MLEJets.Bridge.P3MaternInfoS
import MLEJets.GammaSD4Log

/-!
# `cor:matern`(b): the sharp constant `J_{h,22} ∼ |D|β²log(1/h)/(16π²)` in `d = 4`

Paper: `paper/sections/part1.tex`, `cor:matern`(b) (the bound for the range in `d = 4` is
`16π²/(|D|β²log(1/h))(1+o(1))`, `β = ν + d/2`). The score symbol of the range coordinate `ϑ₂ = α²` of the
range-as-jet Matérn model (`RangeParams`, `P3MaternRange`) is the symbol `s_a` of `thm:gammaS` (`sSymb … 1`): the
factor `e^{ϑ₁}` cancels in the folded ratio. The asymptotic `∫_{C_h}s_a² ∼ 2π²β²log(1/h)` was proved in
`GammaSD4Log` (`tendsto_integral_sSymb_one_sq_div_log`), both halves. Hence:

* `sym0_one_eq_sSymb`: `s_{h,2} = sSymb t₀ p h · 1`;
* **`J11_sharp`**: `J_{h,22} / (c_D/2 · 2π²p²log(1/h)) → 1`;
* **`J11_sharp_paper`**: with `c_D = |D̄|/(2π)⁴`, `J_{h,22} / (|D̄|p²log(1/h)/(16π²)) → 1`.

All class 1.
-/

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson MLEJets.Partials19b

namespace RangeParams

variable {d : ℕ} (P : RangeParams d)

lemma fθ0_eq (η : Fin d → ℝ) :
    P.fθ (P.ϑ0, 0) η = Real.exp (P.ϑ0.ofLp 0) * (P.ϑ0.ofLp 1 + MaternKernel.sq η) ^ (-P.pw) := rfl

lemma sq_fold_eq_rhoH (h : ℝ) (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    MaternKernel.sq (ω + (2 * π / h) • intVec q) = rhoH h ω q := by
  unfold MaternKernel.sq rhoH; refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]; ring

/-- **The range score symbol is the `s_a` of `thm:gammaS`**: `s_{h,2} = sSymb t₀ p h · 1`. -/
lemma sym0_one_eq_sSymb (n : ℕ) (ω : Fin d → ℝ) :
    P.model.sym0 n 1 ω = sSymb (P.ϑ0.ofLp 1) P.pw (P.h n) ω 1 := by
  rw [P.sym0_one]
  unfold foldSum g0
  simp only [sSymb, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp_rw [fθ0_eq, sq_fold_eq_rhoH]
  set e := Real.exp (P.ϑ0.ofLp 0)
  have he : 0 < e := Real.exp_pos _
  have hpos : ∀ q, 0 < P.ϑ0.ofLp 1 + rhoH (P.h n) ω q := fun q =>
    add_pos_of_pos_of_nonneg P.t0_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hterm : ∀ q, P.pw * (e * (P.ϑ0.ofLp 1 + rhoH (P.h n) ω q) ^ (-P.pw)) *
      (P.ϑ0.ofLp 1 + rhoH (P.h n) ω q)⁻¹ = e * -(-P.pw * (P.ϑ0.ofLp 1 + rhoH (P.h n) ω q) ^ (-P.pw - 1)) := by
    intro q
    rw [Real.rpow_sub_one (hpos q).ne']
    field_simp
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_mul_left, tsum_neg]
  field_simp

/-- **The sharp constant of `cor:matern`(b), `d = 4`**: `J_{h,22} / (c_D/2·2π²p²log(1/h)) → 1`. -/
theorem J11_sharp (P : RangeParams 4) {cD : ℝ} (hcD : 0 < cD) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => P.model.Jmat cD n 1 1 / (cD / 2 * (2 * π ^ 2 * P.pw ^ 2 * Real.log (1 / P.h n))))
      atTop (𝓝 1) := by
  have hβ : (4 : ℝ) < 2 * P.pw := by unfold pw; have := P.ν_pos; push_cast; linarith
  have hT : Tendsto P.h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall P.hh⟩
  refine (tendsto_integral_sSymb_one_sq_div_log hβ P.t0_pos P.hh hT).congr fun n => ?_
  have hJ : P.model.Jmat cD n 1 1 = cD / 2 *
      ∫ ω in cellH 4 (P.h n), sSymb (P.ϑ0.ofLp 1) P.pw (P.h n) ω 1 ^ 2 := by
    show cD / 2 * ∫ ω in gridCube (d := 4) (P.h n) 0, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω = _
    rw [MaternInfoS.gridCube_zero_eq_cellH]
    simp_rw [P.sym0_one_eq_sSymb, ← _root_.sq]
  rw [hJ, mul_div_mul_left _ _ (by positivity : cD / 2 ≠ 0)]

/-- **`cor:matern`(b), the constant in the paper's form**: with `c_D = |D̄|/(2π)⁴`,
`J_{h,22} ∼ |D̄|β²log(1/h)/(16π²)` (`β = p = ν + 2`), i.e. the bound for the range is
`16π²/(|D̄|β²log(1/h))(1+o(1))`. -/
theorem J11_sharp_paper (P : RangeParams 4) {V : ℝ} (hV : 0 < V) (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => P.model.Jmat (V / (2 * π) ^ 4) n 1 1 /
      (V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2))) atTop (𝓝 1) := by
  refine (J11_sharp P (cD := V / (2 * π) ^ 4) (by positivity) hh0).congr fun n => ?_
  have := pi_pos
  rw [show V / (2 * π) ^ 4 / 2 * (2 * π ^ 2 * P.pw ^ 2 * Real.log (1 / P.h n)) =
    V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2) by field_simp; ring]

end RangeParams

end MLEJets.Bridge.MaternRange
