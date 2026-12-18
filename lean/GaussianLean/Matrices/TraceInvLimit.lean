import Mathlib

/-!
# Limits and scaling of `tr(A⁻¹BA⁻¹C)`

For square matrices over `ℝ` or `ℂ` (`RCLike 𝕜`):
* `tendsto_trace_inv_mul`: if `A_x → A₀` with `det A₀ ≠ 0`, `B_x → B₀`, `C_x → C₀`, then
  `tr(A_x⁻¹B_xA_x⁻¹C_x) → tr(A₀⁻¹B₀A₀⁻¹C₀)` (continuity of the inverse at an invertible matrix,
  `continuousAt_matrix_inv`);
* `trace_inv_smul_mul`: `tr((aA)⁻¹(bB)(aA)⁻¹(cC)) = (b/a)(c/a) tr(A⁻¹BA⁻¹C)` for `a ≠ 0` (also when `A` is singular,
  both sides being `0`).

Used for the information integrand `tr(G_h⁻¹∂_jG_hG_h⁻¹∂_kG_h)` of a periodic design (`prop:gdpattern`, mlejets).
-/

namespace GaussianLean

open Matrix Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Continuity of `tr(A⁻¹BA⁻¹C)` at an invertible `A₀`.** -/
theorem tendsto_trace_inv_mul {α : Type*} {l : Filter α} {A B C : α → Matrix n n 𝕜} {A₀ B₀ C₀ : Matrix n n 𝕜}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) (hC : Tendsto C l (𝓝 C₀)) (hdet : A₀.det ≠ 0) :
    Tendsto (fun x => trace ((A x)⁻¹ * B x * (A x)⁻¹ * C x)) l (𝓝 (trace (A₀⁻¹ * B₀ * A₀⁻¹ * C₀))) := by
  have hinv : ContinuousAt Inv.inv A₀ := by
    refine continuousAt_matrix_inv A₀ ?_
    have := NormedRing.inverse_continuousAt (Units.mk0 A₀.det hdet)
    simpa using this
  have hAi : Tendsto (fun x => (A x)⁻¹) l (𝓝 A₀⁻¹) := hinv.tendsto.comp hA
  have hprod : Tendsto (fun x => (A x)⁻¹ * B x * (A x)⁻¹ * C x) l (𝓝 (A₀⁻¹ * B₀ * A₀⁻¹ * C₀)) :=
    (((hAi.mul hB).mul hAi).mul hC)
  exact ((continuous_id.matrix_trace).tendsto _).comp hprod

/-- **Scaling.** `tr((aA)⁻¹(bB)(aA)⁻¹(cC)) = (b/a)(c/a)·tr(A⁻¹BA⁻¹C)` for `a ≠ 0`. -/
theorem trace_inv_smul_mul (A B C : Matrix n n 𝕜) {a : 𝕜} (ha : a ≠ 0) (b c : 𝕜) :
    trace ((a • A)⁻¹ * (b • B) * (a • A)⁻¹ * (c • C)) = b / a * (c / a) * trace (A⁻¹ * B * A⁻¹ * C) := by
  by_cases hA : IsUnit A.det
  · rw [show a • A = (Units.mk0 a ha) • A from rfl, inv_smul' A (Units.mk0 a ha) hA]
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul,
      smul_eq_mul]
    field_simp
  · have hA' : ¬ IsUnit (a • A).det := by
      rw [det_smul, IsUnit.mul_iff, not_and_or]; exact Or.inr hA
    rw [nonsing_inv_apply_not_isUnit _ hA', nonsing_inv_apply_not_isUnit _ hA]
    simp

end GaussianLean
