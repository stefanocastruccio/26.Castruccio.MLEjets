import MLEJets.Bridge.P2InfoJetL2

/-!
# (ID2) of `prop:nlkl`, the Hilbert–Schmidt step: `tr(G⁻¹X_fG⁻¹X_f) ≤ ∫ g² dμ^ε_T`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, *Envelopes and (ID2)*, and `lem:gdhs`(a) with measurement error:
`‖ΠGΠ‖²_HS ≤ ‖GΠ‖²_HS = ∫ g² dμ^ε_T` for `G = g ⊕ 0`.

* **`P2CovData.trace_field_sq_le`** (general): on a noisy covariance model, if the field part of `Σₙ(u) − Σₙ(0)`
  is `Σ[g f₀]` (`f_u − f₀ = g f₀`, `g` measurable, `g²f₀ ∈ L¹`), then
  `tr(G⁻¹X_fG⁻¹X_f) ≤ ∫ g² k^ε_T f₀`, `G = Σₙ(0)`, `X_f = Σ[f_u − f₀]`. The symbol `g` may be unbounded.
  This is the pattern of `info_le_integral_L2` with the covariance difference in place of the derivative.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Noisy GaussianLean.L2Compression

namespace P2CovData

variable {q r d : ℕ} {C : P2CovData q r d}

/-- **(ID2), the trace step**: `tr(G⁻¹X_fG⁻¹X_f) ≤ ∫ g² k^ε_Tf₀` when `f_u − f₀ = g f₀`. -/
theorem trace_field_sq_le (n : ℕ) (u : P2Vec q) {f0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF0 : C.F n 0 C.η0 = f0) (hpos : ∀ ω, 0 < f0 ω) (hfm : Measurable f0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hgm : Measurable g)
    (hg : ∀ ω, C.F n u C.η0 ω - C.F n 0 C.η0 ω = g ω * f0 ω) (hg2 : Integrable (fun ω => g ω ^ 2 * f0 ω)) :
    ((C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω) *
        (C.Sig n 0 C.η0)⁻¹ * specCov volume (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω)).trace ≤
      ∫ ω, g ω ^ 2 * gramDensEps volume (C.x n) f0 C.σ0sq ω := by
  have hfi : Integrable f0 := hF0 ▸ C.F_int n 0 C.η0
  have hsf : Integrable (fun ω => g ω * f0 ω) := by
    refine ((hg2.add hfi).div_const 2).mono' (hgm.mul hfm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have hf := (hpos ω).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
    have : |g ω| ≤ (g ω ^ 2 + 1) / 2 := by nlinarith [sq_abs (g ω), abs_nonneg (g ω), sq_nonneg (|g ω| - 1)]
    calc |g ω| * f0 ω ≤ (g ω ^ 2 + 1) / 2 * f0 ω := mul_le_mul_of_nonneg_right this hf
      _ = (g ω ^ 2 * f0 ω + f0 ω) / 2 := by ring
  have hWW := C.whitenSqrt_eq_of n hF0
  have hwh := inv_whiten_eq (C.whitenSqrt_unit n) hWW
  have hwh' : (C.whitenSqrt n)⁻¹ * C.Sig n 0 C.η0 * (C.whitenSqrt n)⁻¹ᵀ = 1 := by
    rw [Sig_zero, Sf, hF0]; exact hwh
  have hX : (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω) = fun ω => g ω * f0 ω := funext hg
  have hdS : (C.whitenSqrt n)⁻¹ * specCov volume (C.x n) (fun ω => C.F n u C.η0 ω - C.F n 0 C.η0 ω) *
      (C.whitenSqrt n)⁻¹ᵀ =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
        (Sum.elim (fun p => g p.1) fun _ => 0) := by
    rw [l2Mat_noisyBasisN (fun ω => (hpos ω).le) hfm hgm.aestronglyMeasurable hsf (C.x n) _ C.σ0sq_pos.le 0, hX,
      zero_mul, zero_smul, add_zero]
  rw [trace_whiten₂ hwh', hdS]
  set Lm := l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN f0 (C.x n) (C.whitenSqrt n)⁻¹ C.σ0sq)
    (Sum.elim (fun p => g p.1) fun _ => 0) with hL
  have hsymm : ∀ i l, Lm i l = Lm l i := fun i l => by
    simp only [hL, l2Mat, Matrix.of_apply]; congr 1; funext z; ring
  have htr : (Lm * Lm).trace = ∑ i, ∑ l, Lm i l ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [hsymm l i]
  have hhs := hs_l2Mat_noisyBasisN_L2 (μ := volume) hpos hfm hfi (C.x n) (C.whitenSqrt n)
    (C.whitenSqrt_unit n) C.σ0sq_pos hWW hgm hg2
  rw [← hL] at hhs
  rw [htr]
  exact hhs

end P2CovData

end MLEJets.Bridge
