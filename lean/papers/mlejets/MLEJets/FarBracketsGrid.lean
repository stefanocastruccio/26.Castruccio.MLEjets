import Mathlib
import MLEJets.FarBrackets
import GaussianLean.Traces.GramFolding

/-!
# `lem:far-brackets`(ii): the grid matrix step

`far_brackets_ii` gives the folded order `f⁺_{Q,h} ≤ e^{C'ρL} f⁻_{Q,h}` on all of `ℝ^d`. On the grid the quadratic
form of `Σ[g]` only sees `g_h` (`eq:form`), so the folded order is the matrix order
`Σ[f⁺_Q] ≤ e^{C'ρL} Σ[f⁻_Q]`, i.e. (FR1) with `δ_n = C'ρL` (`far_brackets_ii_matrix`, from the general
`GaussianLean.covMat_posSemidef_of_foldSum_le`). The design enters only through the periodicity condition
`⟨(2π/h)q, t_i⟩ ∈ 2πℤ`, which holds for grid points `t_i ∈ hℤ^d` and the dot product
(`GaussianLean.grid_pairing_mem`).
-/

namespace GaussianLean

open Real MeasureTheory Matrix

variable {d : ℕ}

lemma continuous_brX : Continuous (brX (d := d)) := by
  unfold brX
  exact continuous_const.add ((continuous_const.add continuous_norm).log fun η => by
    have := norm_nonneg η; simp only [Pi.add_apply]; linarith)

/-- **`lem:far-brackets`(ii), matrix order on grids**: under the hypotheses of `far_brackets_ii`, with `f`
continuous and a design with `⟨(2π/h)q, t_i⟩ ∈ 2πℤ` (grid points, `grid_pairing_mem`),
`Σ[f⁺_Q] ≤ e^{C' a L} Σ[f⁻_Q]` (`a = C₄ρ`, `L = log(1/h)`): (FR1) with `δ_n = C'C₄ρL`. -/
theorem far_brackets_ii_matrix {f fm : (Fin d → ℝ) → ℝ} {c C cm s sm η₀ ε₀ a h : ℝ} (hc : 0 < c)
    (hcm : 0 < cm) (hfc : Continuous f)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hlom : ∀ η, cm * (1 + ‖η‖) ^ (-sm) ≤ fm η) (hhim : ∀ η, fm η ≤ C * (1 + ‖η‖) ^ (-sm))
    (hfm : ∀ η, fm η = f η * exp (-a * brX η))
    (ha : 0 ≤ a) (haη : 2 * a ≤ η₀) (hε₀ : 0 < ε₀) (hs : (d : ℝ) < s - η₀ - 2 * ε₀)
    (hsm : (d : ℝ) < sm - η₀ - 2 * ε₀) (hh : 0 < h) (hL : 1 ≤ Real.log (1 / h))
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) {ι : Type*} [Fintype ι] (t : ι → Fin d → ℝ)
    (hB : ∀ i (q : Fin d → ℤ), ∃ k : ℤ, B ((2 * π / h) • intVec q) (t i) = k * (2 * π)) :
    let Cp := 2 * (2 + Real.log (1 + 2 * π) + max (foldBrD c C s η₀ ε₀ d) (foldBrD cm C sm η₀ ε₀ d))
    let fp : (Fin d → ℝ) → ℝ := fun η => f η * exp (a * brX η)
    (exp (Cp * a * Real.log (1 / h)) • covMat volume B t fm - covMat volume B t fp).PosSemidef := by
  intro Cp fp
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hfm0 : ∀ η, 0 ≤ fm η := fun η => le_trans (by positivity) (hlom η)
  have hfp0 : ∀ η, 0 ≤ fp η := fun η => mul_nonneg (hf0 η) (exp_pos _).le
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsa : (d : ℝ) < s - a := by linarith
  have hsm' : (d : ℝ) < sm := by linarith
  -- measurability
  have hmf : Measurable f := hfc.measurable
  have hmfp : Measurable fp := (hfc.mul ((continuous_const.mul continuous_brX).rexp)).measurable
  have hmfm : Measurable fm := by
    have : fm = fun η => f η * exp (-a * brX η) := funext hfm
    rw [this]; exact (hfc.mul ((continuous_const.mul continuous_brX).rexp)).measurable
  -- the bound of `f⁺` with exponent `s - a`
  have hφ : ∀ η, fp η ≤ C * exp a * (1 + ‖η‖) ^ (-(s - a)) := by
    intro η
    have hX := exp_mul_one_add_log a ‖η‖ (norm_nonneg η)
    have h1 : (1 + ‖η‖) ^ (-(s - a)) = (1 + ‖η‖) ^ (-s) * (1 + ‖η‖) ^ a := by
      rw [← rpow_add (by positivity)]; ring_nf
    simp only [fp, brX]
    rw [hX, h1]
    have := hhi η
    have : 0 ≤ exp a * (1 + ‖η‖) ^ a := by positivity
    calc f η * (exp a * (1 + ‖η‖) ^ a) ≤ C * (1 + ‖η‖) ^ (-s) * (exp a * (1 + ‖η‖) ^ a) := by gcongr
      _ = C * exp a * ((1 + ‖η‖) ^ (-s) * (1 + ‖η‖) ^ a) := by ring
  -- integrability
  have hint : ∀ {g : (Fin d → ℝ) → ℝ} {K r : ℝ}, Measurable g → (∀ η, 0 ≤ g η) →
      (∀ η, g η ≤ K * (1 + ‖η‖) ^ (-r)) → (d : ℝ) < r → Integrable g := by
    intro g K r hg hg0 hgK hr
    refine Integrable.mono' ((integrable_one_add_norm (E := Fin d → ℝ) (μ := volume)
      (by rw [finrank_fin_fun_real]; exact hr)).const_mul K) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 η)]; exact hgK η
  have hfold : ∀ ω, foldSum h fp ω ≤ exp (Cp * a * Real.log (1 / h)) * foldSum h fm ω := fun ω =>
    (far_brackets_ii hc hcm hlo hhi hlom hhim hfm ha haη hε₀ hs hsm hh hL ω).1
  exact covMat_posSemidef_of_foldSum_le B t hh (exp_pos _).le hB
    (hint hmfp hfp0 hφ hsa) (hint hmfm hfm0 hhim hsm') hmfp hmfm hfp0 hfm0
    (summable_fold_of_le hh hsa hfp0 hφ) (summable_fold_of_le hh hsm' hfm0 hhim) hfold

end GaussianLean
