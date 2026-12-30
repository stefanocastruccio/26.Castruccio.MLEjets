import MLEJets.Bridge.P1CorVerifyPeriodicDom
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# `cor:verify`(b), periodic designs: linearity of `G_h` and the integral identity for `vᵀĨ^per v`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic` (l.452-487): the quadratic form `vᵀĨ^per_hv` is
`|D|/(2(2π)^d)∫_{C_{h,Λ}}tr{(G_h⁻¹M_h)²}` with `M_h = ∂_vG_h = G_h[s_vf]`, `s_vf = Σ_av_a∂_af`.

General (namespace `MLEJets.Periodic.PerPattern`):
* `summable_G_term`; **`G_lin`**: `G_h[Σ_av_ag_a] = Σ_av_aG_h[g_a]` (aliases summable).
* `trace_quad_sum`: `Re tr(X(Σv_aA_a)X(Σv_bA_b)) = Σ_{ab}v_av_b Re tr(XA_aXA_b)`.
* Measurability: `measurable_matrix_inv` (`A ↦ A⁻¹`), `Measurable.matrix_mul'`, `measurable_trace_re`,
  **`measurable_G`** (a `tsum` of measurable terms), **`measurable_trI`** (the trace integrand, inverse of a `tsum`
  matrix included).
* **`integrableOn_trI`**: the integrand of `Ĩ^per_{h,ab}` is integrable on the cell under the domination hypotheses.
* **`quad_Iper`**: `Σ_{ab}v_av_bĨ^per_{h,ab} = |D|/(2(2π)^d)∫_{C_{h,Λ}} Re tr{(G_h⁻¹G_h[Σv_ag_a])²}`.

Paper-specific (`P1ScoreFamily`):
* `measurable_g0R`, **`quad_Iper_cell`**: the identity for the family, `M_h = G_h[gv v]`, from the paper's assumptions
  (offsets distinct modulo `Λ`, `h > 0`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix Set GaussianLean

variable {d p : ℕ}

/-- `A ↦ A⁻¹` is measurable on complex square matrices (`A⁻¹ = det(A)⁻¹ adj(A)`). -/
lemma measurable_matrix_inv : Measurable fun A : Matrix (Fin p) (Fin p) ℂ => A⁻¹ := by
  have e : (fun A : Matrix (Fin p) (Fin p) ℂ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e, Matrix.measurable_iff]
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).mul
    ((continuous_id.matrix_adjugate).measurable.eval_matrix)

lemma Measurable.matrix_mul' {α : Type*} [MeasurableSpace α] {X Y : α → Matrix (Fin p) (Fin p) ℂ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable fun a => X a * Y a := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => hX.eval_matrix.mul hY.eval_matrix

lemma measurable_trace_re {α : Type*} [MeasurableSpace α] {X : α → Matrix (Fin p) (Fin p) ℂ}
    (hX : Measurable X) : Measurable fun a => (X a).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.measurable_sum _ fun i _ => Complex.measurable_re.comp hX.eval_matrix

/-- `Re tr(X(Σ_av_aA_a)X(Σ_bv_bA_b)) = Σ_{ab}v_av_b Re tr(XA_aXA_b)`. -/
lemma trace_quad_sum {q : ℕ} (X : Matrix (Fin p) (Fin p) ℂ) (A : Fin q → Matrix (Fin p) (Fin p) ℂ)
    (v : Fin q → ℝ) :
    (X * (∑ a, (v a : ℂ) • A a) * X * (∑ b, (v b : ℂ) • A b)).trace.re =
      ∑ a, ∑ b, v a * v b * (X * A a * X * A b).trace.re := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

namespace PerPattern

variable (P : PerPattern d p)

lemma summable_G_term {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (r s : Fin p) :
    Summable fun k => (f (P.als h ω k) : ℂ) *
      Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ)) := by
  refine Summable.of_norm_bounded hs.abs fun k => ?_
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Linearity of `G_h`** in the density: `G_h[Σ_av_ag_a] = Σ_av_aG_h[g_a]`. -/
theorem G_lin {q : ℕ} (h : ℝ) (v : Fin q → ℝ) (g : Fin q → (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ)
    (hs : ∀ a, Summable fun k => g a (P.als h ω k)) :
    P.G h (fun ξ => ∑ a, v a * g a ξ) ω = ∑ a, (v a : ℂ) • P.G h (g a) ω := by
  ext r s
  simp only [G, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun a _ => ((P.summable_G_term (hs a) r s).mul_left (v a : ℂ))]
  refine tsum_congr fun k => ?_
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **`G_h[f]` is measurable in `ω`** for measurable `f` (a `tsum` of measurable terms). -/
theorem measurable_G (h : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) : Measurable fun ω => P.G h f ω := by
  rw [Matrix.measurable_iff]
  intro r s
  simp only [G, Matrix.of_apply]
  refine Measurable.tsum fun k => ?_
  have hals : Continuous fun ω : Fin d → ℝ => P.als h ω k := continuous_id.add continuous_const
  refine (Complex.measurable_ofReal.comp (hf.comp hals.measurable)).mul (Continuous.measurable ?_)
  fun_prop

/-- The trace integrand `Re tr(G_h[f]⁻¹G_h[g]G_h[f]⁻¹G_h[g'])`. -/
def trI (h : ℝ) (f g g' : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) : ℝ :=
  ((P.G h f ω)⁻¹ * P.G h g ω * (P.G h f ω)⁻¹ * P.G h g' ω).trace.re

/-- **The trace integrand is measurable** (inverse of a `tsum` matrix included). -/
theorem measurable_trI (h : ℝ) {f g g' : (Fin d → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hg' : Measurable g') : Measurable (P.trI h f g g') := by
  have hi : Measurable fun ω => (P.G h f ω)⁻¹ := measurable_matrix_inv.comp (P.measurable_G h hf)
  exact measurable_trace_re (Measurable.matrix_mul' (Measurable.matrix_mul' (Measurable.matrix_mul' hi
    (P.measurable_G h hg)) hi) (P.measurable_G h hg'))

/-- **The integrand of `Ĩ^per_{h,ab}` is integrable on the cell** under the domination hypotheses of `Iper_abs_le'`. -/
theorem integrableOn_trI (hD : P.Distinct) {h : ℝ} (hh : h ≠ 0) {f ga gb : (Fin d → ℝ) → ℝ}
    {Sa Sb : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hgam : Measurable ga) (hgbm : Measurable gb)
    (hfpos : ∀ ω, 0 < f ω) (hf : ∀ ω ∈ P.cell h, Summable fun k => f (P.als h ω k))
    (hga : ∀ ω ∈ P.cell h, Summable fun k => ga (P.als h ω k))
    (hgb : ∀ ω ∈ P.cell h, Summable fun k => gb (P.als h ω k))
    (hgaf : ∀ ω ∈ P.cell h, ∀ k, |ga (P.als h ω k)| ≤ Sa ω * f (P.als h ω k))
    (hgbf : ∀ ω ∈ P.cell h, ∀ k, |gb (P.als h ω k)| ≤ Sb ω * f (P.als h ω k))
    (hint : IntegrableOn (fun ω => Sa ω ^ 2 + Sb ω ^ 2) (P.cell h)) :
    IntegrableOn (P.trI h f ga gb) (P.cell h) := by
  refine (hint.const_mul ((p : ℝ) / 2)).mono' (P.measurable_trI h hfm hgam hgbm).aestronglyMeasurable
    (ae_restrict_of_forall_mem (P.cell_measurable h) fun ω hω => ?_)
  rw [Real.norm_eq_abs]
  have := P.trace_G_ab_le (hf ω hω) (hga ω hω) (hgb ω hω) (hgaf ω hω) (hgbf ω hω)
    (P.G_posDef hD hh (hf ω hω) fun _ => hfpos _)
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **The integral identity for the quadratic form of `Ĩ^per`**:
`Σ_{ab}v_av_bĨ^per_{h,ab} = |D|/(2(2π)^d)∫_{C_{h,Λ}} Re tr{(G_h⁻¹G_h[Σ_av_ag_a])²}`. -/
theorem quad_Iper (hD : P.Distinct) {q : ℕ} {vD h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ}
    {g : Fin q → (Fin d → ℝ) → ℝ} {S : Fin q → (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hgm : ∀ a, Measurable (g a))
    (hfpos : ∀ ω, 0 < f ω) (hf : ∀ ω ∈ P.cell h, Summable fun k => f (P.als h ω k))
    (hg : ∀ a, ∀ ω ∈ P.cell h, Summable fun k => g a (P.als h ω k))
    (hgf : ∀ a, ∀ ω ∈ P.cell h, ∀ k, |g a (P.als h ω k)| ≤ S a ω * f (P.als h ω k))
    (hint : ∀ a, IntegrableOn (fun ω => S a ω ^ 2) (P.cell h)) (v : Fin q → ℝ) :
    ∑ a, ∑ b, v a * v b * P.Iper vD h f g a b = vD / (2 * (2 * π) ^ d) *
      ∫ ω in P.cell h, P.trI h f (fun ξ => ∑ a, v a * g a ξ) (fun ξ => ∑ a, v a * g a ξ) ω := by
  have hI : ∀ a b, IntegrableOn (P.trI h f (g a) (g b)) (P.cell h) := fun a b =>
    P.integrableOn_trI hD hh hfm (hgm a) (hgm b) hfpos hf (hg a) (hg b) (hgf a) (hgf b)
      ((hint a).add (hint b))
  have hpt : ∀ ω ∈ P.cell h, P.trI h f (fun ξ => ∑ a, v a * g a ξ) (fun ξ => ∑ a, v a * g a ξ) ω =
      ∑ a, ∑ b, v a * v b * P.trI h f (g a) (g b) ω := by
    intro ω hω
    simp only [trI]
    rw [P.G_lin h v g ω fun a => hg a ω hω, trace_quad_sum]
  rw [setIntegral_congr_fun (P.cell_measurable h) hpt, integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (hI a b).const_mul _]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hI a b).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, Iper]
  simp only [trI]
  ring

end PerPattern

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix Set GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma measurable_g0R (a : Fin q) : Measurable (P.g0R a) := (P.measurable_scR a).mul P.measurable_f0R

/-- **`vᵀĨ^per_hv = |D|/(2(2π)^d)∫_{C_{h,Λ}} Re tr{(G_h⁻¹M_h)²}`, `M_h = G_h[s_vf₀]`** for the family, from the
paper's assumptions (offsets distinct modulo `Λ`, `h > 0`). -/
theorem quad_Iper_cell (Pat : PerPattern d p) (hD : Pat.Distinct) {vD h : ℝ} (hh : 0 < h) (v : Fin q → ℝ) :
    ∑ a, ∑ b, v a * v b * Pat.Iper vD h P.f0R P.g0R a b =
      vD / (2 * (2 * π) ^ d) * ∫ ω in Pat.cell h, Pat.trI h P.f0R (P.gv v) (P.gv v) ω :=
  Pat.quad_Iper hD hh.ne' (S := fun a ω => P.Cℓ * wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖) P.measurable_f0R
    P.measurable_g0R (fun _ω => P.f0R_pos _ω) (fun ω _ => Pat.summable_als hh P.s_gt P.f0R_le ω)
    (fun c ω _ => Pat.summable_als hh P.s_gt (P.g0R_le c) ω) (fun a _ω hω k => P.g0R_abs_le_cell Pat hω a k)
    (fun _a => integrableOn_cell_wN_sq Pat hh _ _) v

end MLEJets.Bridge.P1ScoreFamily
