import GaussianLean.Traces.Compressions
import GaussianLean.Traces.TestVectors

/-!
# Commuting a multiplication operator past a projection (Hilbert–Schmidt bounds)

Moved from `MLEJets.Qucommute` (general part, `lem:qucommute` of the MLE-jets paper in matrix form). Namespace
`GaussianLean.R1` kept. For an orthogonal projection `Π` on `ℝ^ι` and symmetric `S_J`, `S_b`:
* `trace_transpose_mul_sq_le`: `tr(XᵀY)² ≤ tr(XᵀX) tr(YᵀY)`;
* `trace_offdiag_sq`: `‖(I - Π) S Π‖²_HS = ‖S Π‖²_HS - ‖Π S Π‖²_HS`;
* `qucommute_identity`, `qucommute_sq`, `qucommute`: `tr(Π S_J Π S_b) = tr(Π S_J S_b Π) - tr(Π S_J (I-Π) S_b Π)`, and if
  `‖S_J Π‖² ≤ (1 + ε)‖Π S_J Π‖²` the defect is at most `√ε ‖Π S_J Π‖_HS ‖S_b Π‖_HS`;
* `qucommute_integral`, `qucommute_integral_blocks`: the diagonal (multiplication-operator) case.
-/

namespace GaussianLean.R1

open Matrix

set_option linter.unusedSectionVars false

section Lemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `tr(Xᵀ Y) = ∑_{i,j} X_ij Y_ij`. -/
lemma trace_transpose_mul_eq_sum (X Y : Matrix ι ι ℝ) :
    (Xᵀ * Y).trace = ∑ p : ι × ι, X p.1 p.2 * Y p.1 p.2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- **Cauchy–Schwarz for the Hilbert–Schmidt inner product** (general real matrices):
`tr(XᵀY)² ≤ tr(XᵀX) tr(YᵀY)`. -/
theorem trace_transpose_mul_sq_le (X Y : Matrix ι ι ℝ) :
    (Xᵀ * Y).trace ^ 2 ≤ (Xᵀ * X).trace * (Yᵀ * Y).trace := by
  rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι => X p.1 p.2) (fun p => Y p.1 p.2)
  simpa [sq] using this

lemma one_sub_proj_idem (P : Matrix ι ι ℝ) (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  simp [Matrix.sub_mul, Matrix.mul_sub, hP]

lemma trace_proj_cyc (P X : Matrix ι ι ℝ) (hP : P * P = P) : (P * X * P).trace = (P * X).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP]

/-- `tr(Π S Π S) ≥ 0` for an orthogonal projection `Π` and symmetric `S` (`= ‖Π S Π‖²_HS`). -/
lemma trace_proj_sq_nonneg (P S : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hS : Sᵀ = S) :
    0 ≤ (P * S * P * S).trace := by
  have h := trace_transpose_mul_self_nonneg (P * S * P)
  have e : ((P * S * P)ᵀ * (P * S * P)).trace = (P * S * P * S).trace := by
    have := trace_proj_cyc P (S * P * S) hP
    simp only [Matrix.transpose_mul, hPt, hS, Matrix.mul_assoc] at this ⊢
    rw [← Matrix.mul_assoc P P (S * P), hP]
    exact this
  rw [e] at h
  exact h

/-- `‖(I - Π) S Π‖²_HS = ‖S Π‖²_HS - ‖Π S Π‖²_HS`, i.e. `tr(Π S (I-Π) S Π) = tr(Π S² Π) - tr(Π S Π S)`. -/
lemma trace_offdiag_sq (P S : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hS : Sᵀ = S) :
    (((1 - P) * S * P)ᵀ * ((1 - P) * S * P)).trace = (P * (S * S) * P).trace - (P * S * P * S).trace := by
  have ht : ((1 - P) * S * P)ᵀ = P * S * (1 - P) := by
    simp [Matrix.transpose_mul, Matrix.transpose_sub, hPt, hS, Matrix.mul_assoc]
  rw [ht]
  have e : P * S * (1 - P) * ((1 - P) * S * P) = P * S * ((1 - P) * (1 - P)) * S * P := by
    simp only [Matrix.mul_assoc]
  rw [e, one_sub_proj_idem P hP]
  have e2 : P * S * (1 - P) * S * P = P * (S * S) * P - P * S * P * S * P := by noncomm_ring
  rw [e2, Matrix.trace_sub]
  congr 1
  have := trace_proj_cyc P (S * P * S) hP
  simp only [Matrix.mul_assoc] at this ⊢
  exact this

/-- The identity of the proof: `tr(Π S_J Π S_b) = tr(Π S_J S_b Π) - tr(Π S_J (I-Π) S_b Π)`. -/
theorem qucommute_identity (P SJ Sb : Matrix ι ι ℝ) (hP : P * P = P) :
    (P * SJ * P * Sb).trace = (P * (SJ * Sb) * P).trace - (P * SJ * (1 - P) * Sb * P).trace := by
  have e : P * SJ * (1 - P) * Sb * P = P * (SJ * Sb) * P - P * SJ * P * Sb * P := by noncomm_ring
  rw [e, Matrix.trace_sub, sub_sub_cancel]
  have := trace_proj_cyc P (SJ * P * Sb) hP
  simp only [Matrix.mul_assoc] at this ⊢
  exact this.symm

/-- **`lem:qucommute`, squared form.** For an orthogonal projection `Π` and symmetric `S_J`, `S_b`:
`(tr(Π S_J Π S_b) - tr(Π S_J S_b Π))² ≤ (‖S_J Π‖²_HS - ‖Π S_J Π‖²_HS) ‖S_b Π‖²_HS`. -/
theorem qucommute_sq (P SJ Sb : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hJ : SJᵀ = SJ) (hb : Sbᵀ = Sb) :
    ((P * SJ * P * Sb).trace - (P * (SJ * Sb) * P).trace) ^ 2 ≤
      ((P * (SJ * SJ) * P).trace - (P * SJ * P * SJ).trace) * (P * (Sb * Sb) * P).trace := by
  set X := (1 - P) * SJ * P
  set Y := (1 - P) * Sb * P
  have hXY : (Xᵀ * Y).trace = (P * SJ * (1 - P) * Sb * P).trace := by
    have ht : Xᵀ = P * SJ * (1 - P) := by
      simp [X, Matrix.transpose_mul, Matrix.transpose_sub, hPt, hJ, Matrix.mul_assoc]
    rw [ht, show P * SJ * (1 - P) * ((1 - P) * Sb * P) = P * SJ * ((1 - P) * (1 - P)) * Sb * P by
      simp only [Matrix.mul_assoc], one_sub_proj_idem P hP]
  have cs := trace_transpose_mul_sq_le X Y
  rw [hXY, trace_offdiag_sq P SJ hP hPt hJ, trace_offdiag_sq P Sb hP hPt hb] at cs
  rw [qucommute_identity P SJ Sb hP]
  have h0 := trace_proj_sq_nonneg P Sb hP hPt hb
  have h1 : 0 ≤ (P * (SJ * SJ) * P).trace - (P * SJ * P * SJ).trace := by
    rw [← trace_offdiag_sq P SJ hP hPt hJ]; exact trace_transpose_mul_self_nonneg _
  have h2 : (P * (Sb * Sb) * P).trace - (P * Sb * P * Sb).trace ≤ (P * (Sb * Sb) * P).trace := by linarith
  have e : (P * (SJ * Sb) * P).trace - (P * SJ * (1 - P) * Sb * P).trace - (P * (SJ * Sb) * P).trace =
      -(P * SJ * (1 - P) * Sb * P).trace := by ring
  rw [e, neg_sq]
  exact cs.trans (mul_le_mul_of_nonneg_left h2 h1)

/-- **`lem:qucommute`, quantitative form.** If `‖S_J Π‖²_HS ≤ (1 + ε) ‖Π S_J Π‖²_HS` (the hypothesis
`‖S_J Π‖² = ‖Π S_J Π‖²{1 + o(1)}` with `ε = o(1)`), then
`|tr(Π S_J Π S_b) - tr(Π S_J S_b Π)| ≤ √ε ‖Π S_J Π‖_HS ‖S_b Π‖_HS`,
with `‖Π S_J Π‖²_HS = tr(Π S_J Π S_J)` and `‖S_b Π‖²_HS = tr(Π S_b² Π)`. -/
theorem qucommute (P SJ Sb : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hJ : SJᵀ = SJ) (hb : Sbᵀ = Sb)
    (ε : ℝ) (hε : 0 ≤ ε) (hsharp : (P * (SJ * SJ) * P).trace ≤ (1 + ε) * (P * SJ * P * SJ).trace) :
    |(P * SJ * P * Sb).trace - (P * (SJ * Sb) * P).trace| ≤
      Real.sqrt ε * Real.sqrt (P * SJ * P * SJ).trace * Real.sqrt (P * (Sb * Sb) * P).trace := by
  have h := qucommute_sq P SJ Sb hP hPt hJ hb
  have hJ0 := trace_proj_sq_nonneg P SJ hP hPt hJ
  have hb0 : 0 ≤ (P * (Sb * Sb) * P).trace := by
    have := trace_transpose_mul_self_nonneg (Sb * P)
    rwa [Matrix.transpose_mul, hPt, hb, show P * Sb * (Sb * P) = P * (Sb * Sb) * P by
      simp only [Matrix.mul_assoc]] at this
  have h2 : ((P * SJ * P * Sb).trace - (P * (SJ * Sb) * P).trace) ^ 2 ≤
      ε * (P * SJ * P * SJ).trace * (P * (Sb * Sb) * P).trace := by
    refine h.trans ?_
    have : (P * (SJ * SJ) * P).trace - (P * SJ * P * SJ).trace ≤ ε * (P * SJ * P * SJ).trace := by linarith
    calc _ ≤ ε * (P * SJ * P * SJ).trace * (P * (Sb * Sb) * P).trace := by
          rw [mul_assoc ε]; nlinarith [mul_le_mul_of_nonneg_right this hb0]
      _ = _ := rfl
  rw [← Real.sqrt_mul hε, ← Real.sqrt_mul (mul_nonneg hε hJ0)]
  exact Real.abs_le_sqrt h2

/-- **`lem:qucommute`, last claim (no noise).** For multiplication operators `S_J = diag(s_J)`, `S_b = diag(s_b)`,
`tr(Π S_J S_b Π) = ∑_a s_J(a) s_b(a) Π_aa = ∫ s_J s_b dμ`. -/
theorem qucommute_integral (P : Matrix ι ι ℝ) (hP : P * P = P) (sJ sb : ι → ℝ) :
    (P * (diagonal sJ * diagonal sb) * P).trace = ∑ a, sJ a * sb a * P a a := by
  rw [diagonal_mul_diagonal, gdhs_trace P hP]

/-- **`lem:qucommute`, last claim (with noise).** For `S_J = s_J ⊕ c_J I`, `S_b = s_b ⊕ c_b I`,
`tr(Π S_J S_b Π) = ∫ s_J s_b dμ + c_J c_b ∑_b Π_bb` (the noise part, `= c_J c_b σ_ε² tr(Σ₀⁻¹)`). -/
theorem qucommute_integral_blocks {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : P * P = P) (sJ sb : α → ℝ) (cJ cb : ℝ) :
    (P * (diagonal (Sum.elim sJ fun _ : β => cJ) * diagonal (Sum.elim sb fun _ : β => cb)) * P).trace =
      ∑ a, sJ a * sb a * P (Sum.inl a) (Sum.inl a) + cJ * cb * ∑ b, P (Sum.inr b) (Sum.inr b) := by
  rw [diagonal_mul_diagonal]
  have : (fun i => Sum.elim sJ (fun _ : β => cJ) i * Sum.elim sb (fun _ : β => cb) i) =
      Sum.elim (fun a => sJ a * sb a) (fun _ : β => cJ * cb) := by
    funext i; rcases i with a | b <;> rfl
  rw [this, gdhs_trace_blocks P hP]

end Lemma

end GaussianLean.R1
