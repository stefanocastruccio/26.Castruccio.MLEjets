import MLEJets.Bridge.P1NuisDmMat51o
import MLEJets.Bridge.ConditionsInputsKL
import MLEJets.Bridge.P1TruncKL
import MLEJets.DeriveResCore
import GaussianLean.Densities.Jacobi
import GaussianLean.Densities.Likelihood
import GaussianLean.Matrices.QuadFormBounds

/-!
# The mean shift of the pointwise nuisance remainder: a matrix bound

With `E_a = E(u,η)`, `E_b = E(0,η)`, `E_c = E(u,η₀)` (`E(0,η₀) = 0`) the mean shift of the remainder is
`Kₙ = 𝒦(E_a) − 𝒦(E_b) − 𝒦(E_c) + 𝒦(0)`, `𝒦(E) = ½(log det(I+E) − tr(E(I+E)⁻¹))` (`klPart`). Along the segments
`s ↦ E_b + s(E_a − E_b)` and `s ↦ sE_c`, `d/ds 𝒦 = ½ tr((R − R²)E')`, `R = (I+E)⁻¹` (Jacobi's formula), and the
mean value theorem with the resolvent identity gives, for **any** splitting `E_b = B₁ + B₂` and any `T` with
`|tr(B₁Y)| ≤ T‖Y‖` for all `Y` (a trace-norm bound for the low-frequency part of the nuisance increment):

`|Kₙ| ≤ (1 + 2/c)³ (3√S ‖M‖_HS + √S ‖B₂‖_HS + T‖E_c‖)`, `M = E_a − E_b − E_c`,

when the spectra of `I + E_a`, `I + E_b`, `I + E_c` are `≥ c` (`0 < c ≤ 1`) and `‖E_b‖²_HS, ‖E_c‖²_HS, ‖M‖²_HS ≤ S`
(the frequency split of supp/tool_lik.tex l.273-274: `B₁` is the band `|ω| ≤ A`, `B₂` the tail).

* `quad_lo_of_eig`, `eig_lo_of_quad`, `eig_path`: spectra along segments;
* `klPart_eq_res`, `hasDerivAt_klRes`: the derivative of `𝒦` along a line;
* **`abs_klPart_mixed_le`**: the bound above.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

/-- Spectrum `≥ c` gives the quadratic form `≥ c/2`. -/
lemma quad_lo_of_eig {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i) (y : Fin k → ℝ) : c / 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 + E) *ᵥ y) := by
  refine (quad_bracket_of_eig hE (C := ∑ j, |1 + hE.eigenvalues j|) hc (fun i => ⟨h i, ?_⟩) y).1
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |1 + hE.eigenvalues j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))

/-- A quadratic-form lower bound gives the spectral lower bound. -/
lemma eig_lo_of_quad {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c : ℝ}
    (h : ∀ x : Fin k → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + E) *ᵥ x)) (i : Fin k) : c ≤ 1 + hE.eigenvalues i := by
  set v : Fin k → ℝ := ⇑(hE.eigenvectorBasis i)
  have hv : (1 + E) *ᵥ v = (1 + hE.eigenvalues i) • v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hE.mulVec_eigenvectorBasis, add_smul, one_smul]
  have hvv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hE.eigenvectorBasis i‖ = 1 := hE.eigenvectorBasis.orthonormal.1 i
    have h2 := real_inner_self_eq_norm_sq (hE.eigenvectorBasis i)
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [v] using h2
  have h1 := h v
  rw [hv, dotProduct_smul, hvv, smul_eq_mul, mul_one, mul_one] at h1
  exact h1

lemma dotProduct_self_nonneg51o (y : Fin k → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)

/-- **Spectra along a segment**: if `I + P = (1−s)(I + A) + s(I + B)`, `s ∈ [0,1]`, and the quadratic forms of `I + A`,
`I + B` are `≥ c'`, so is the spectrum of `I + P`. -/
lemma eig_path {A B P : Matrix (Fin k) (Fin k) ℝ} (hP : P.IsHermitian) {c' s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hqa : ∀ y : Fin k → ℝ, c' * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 + A) *ᵥ y))
    (hqb : ∀ y : Fin k → ℝ, c' * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 + B) *ᵥ y))
    (he : 1 + P = (1 - s) • (1 + A) + s • (1 + B)) (i : Fin k) : c' ≤ 1 + hP.eigenvalues i := by
  refine eig_lo_of_quad hP (fun y => ?_) i
  rw [he, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hqa y) (by linarith : (0 : ℝ) ≤ 1 - s)
  have h2 := mul_le_mul_of_nonneg_left (hqb y) hs0
  nlinarith

/-- `𝒦(E) = ½(log det(I+E) − k + tr (I+E)⁻¹)` when `I + E` is invertible. -/
lemma klPart_eq_res {E : Matrix (Fin k) (Fin k) ℝ} (hu : IsUnit (1 + E).det) :
    klPart E = (1 / 2) * (Real.log (1 + E).det - k + ((1 + E)⁻¹).trace) := by
  have e : E * (1 + E)⁻¹ = 1 - (1 + E)⁻¹ := by
    have h := mul_nonsing_inv (1 + E) hu
    rw [Matrix.add_mul, Matrix.one_mul] at h
    calc E * (1 + E)⁻¹ = ((1 + E)⁻¹ + E * (1 + E)⁻¹) - (1 + E)⁻¹ := by abel
      _ = 1 - (1 + E)⁻¹ := by rw [h]
  rw [klPart, e, trace_sub, trace_one, Fintype.card_fin]
  ring

/-- **The derivative of `𝒦` along a line** (Jacobi's formula and the derivative of the inverse). -/
lemma hasDerivAt_klRes (X V : Matrix (Fin k) (Fin k) ℝ) {s : ℝ} (hpos : 0 < (1 + (X + s • V)).det) :
    HasDerivAt (fun t : ℝ => (1 / 2) * (Real.log (1 + (X + t • V)).det - k + ((1 + (X + t • V))⁻¹).trace))
      ((1 / 2) * (((1 + (X + s • V))⁻¹ * V).trace -
        ((1 + (X + s • V))⁻¹ * V * (1 + (X + s • V))⁻¹).trace)) s := by
  have h1 : HasDerivAt (fun t : ℝ => t • V) V s := by simpa using (hasDerivAt_id s).smul_const V
  have hA : HasDerivAt (fun t : ℝ => 1 + (X + t • V)) V s := (h1.const_add X).const_add 1
  have hL := GaussianLean.Density.hasDerivAt_log_det_of_hasDerivAt hA hpos
  have hu : IsUnit (1 + (X + s • V)) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hpos.ne')
  have hI := GaussianLean.Density.hasDerivAt_inv_curve' (fun t : ℝ => 1 + (X + t • V)) V s hA hu
  set Tr : Matrix (Fin k) (Fin k) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin k) ℝ ℝ)
  have hT : HasDerivAt (fun t : ℝ => ((1 + (X + t • V))⁻¹).trace)
      (-((1 + (X + s • V))⁻¹ * V * (1 + (X + s • V))⁻¹)).trace s := by
    have := Tr.hasFDerivAt.comp_hasDerivAt s hI
    simpa [Tr, Function.comp_def] using this
  have h := ((hL.sub_const (k : ℝ)).add hT).const_mul (1 / 2)
  convert h using 1
  rw [trace_neg]; ring

/-- `|tr(A W B C)| ≤ ‖W‖_HS ‖A‖‖B‖ ‖C‖_HS`. -/
lemma abs_trace_sw_le (A W B C : Matrix (Fin k) (Fin k) ℝ) {K S : ℝ} (hK : ‖A‖ * ‖B‖ ≤ K)
    (hS : hs2 C ≤ S) : |(A * W * B * C).trace| ≤ Real.sqrt (hs2 W) * (K * Real.sqrt S) := by
  have e : (A * W * B * C).trace = (W * (B * C * A)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e]
  refine (MLEJets.DeriveRes.abs_trace_mul_le_hs2' _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hK0 : 0 ≤ K := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hK
  have h1 : hs2 (B * C * A) ≤ (‖A‖ * ‖B‖) ^ 2 * hs2 C := by
    have a1 := hs2_mul_right (B * C) A
    have a2 := hs2_mul_left B C
    have := mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖A‖)
    nlinarith [hs2_nonneg C, sq_nonneg ‖A‖, sq_nonneg ‖B‖]
  have h2 : (‖A‖ * ‖B‖) ^ 2 * hs2 C ≤ K ^ 2 * S :=
    mul_le_mul (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK 2) hS (hs2_nonneg _)
      (sq_nonneg _)
  calc Real.sqrt (hs2 (B * C * A)) ≤ Real.sqrt (K ^ 2 * S) := Real.sqrt_le_sqrt (h1.trans h2)
    _ = K * Real.sqrt S := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]

/-- `|tr(A B₁ B C)| ≤ T ‖A‖‖B‖‖C‖` under a trace-norm bound for `B₁`. -/
lemma abs_trace_sw_le' (A W B C : Matrix (Fin k) (Fin k) ℝ) {K T : ℝ} (hK : ‖A‖ * ‖B‖ ≤ K) (hT0 : 0 ≤ T)
    (hT : ∀ Y : Matrix (Fin k) (Fin k) ℝ, |(W * Y).trace| ≤ T * ‖Y‖) :
    |(A * W * B * C).trace| ≤ T * (K * ‖C‖) := by
  have e : (A * W * B * C).trace = (W * (B * C * A)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e]
  refine (hT _).trans (mul_le_mul_of_nonneg_left ?_ hT0)
  calc ‖B * C * A‖ ≤ ‖B‖ * ‖C‖ * ‖A‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖A‖ * ‖B‖) * ‖C‖ := by ring
    _ ≤ K * ‖C‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

lemma hs2_smul (s : ℝ) (X : Matrix (Fin k) (Fin k) ℝ) : hs2 (s • X) = s ^ 2 * hs2 X := by
  simp only [hs2, transpose_smul, smul_mul_smul_comm, trace_smul, smul_eq_mul]; ring

/-- The algebraic core: with `R − Q + R E_b Q + R N Q = 0` and `J = E_c + M`, the derivative difference is a sum of
sandwiches. -/
lemma mixed_res_identity (R Q Eb Ec M N : Matrix (Fin k) (Fin k) ℝ) (hD : R - Q + R * Eb * Q + R * N * Q = 0) :
    R * (Ec + M) - R * (R * (Ec + M)) - Q * Ec + Q * (Q * Ec) =
      (R - R * R) * M - (R - R * R) * Eb * Q * Ec + R * Eb * (Q * Q) * Ec - (R - R * R) * N * Q * Ec +
        R * N * (Q * Q) * Ec := by
  have h : R * (Ec + M) - R * (R * (Ec + M)) - Q * Ec + Q * (Q * Ec) -
      ((R - R * R) * M - (R - R * R) * Eb * Q * Ec + R * Eb * (Q * Q) * Ec - (R - R * R) * N * Q * Ec +
        R * N * (Q * Q) * Ec) =
      ((1 - R) * (R - Q + R * Eb * Q + R * N * Q) - (R - Q + R * Eb * Q + R * N * Q) * Q) * Ec := by
    noncomm_ring
  rw [hD, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.zero_mul] at h
  exact sub_eq_zero.1 h

/-- **The mean shift of the nuisance remainder, matrix bound.** -/
theorem abs_klPart_mixed_le {Ea Eb Ec B1 : Matrix (Fin k) (Fin k) ℝ} (ha : Ea.IsHermitian) (hb : Eb.IsHermitian)
    (hc : Ec.IsHermitian) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hsa : ∀ i, c ≤ 1 + ha.eigenvalues i)
    (hsb : ∀ i, c ≤ 1 + hb.eigenvalues i) (hsc : ∀ i, c ≤ 1 + hc.eigenvalues i) {S T : ℝ}
    (hSb : hs2 Eb ≤ S) (hSc : hs2 Ec ≤ S) (hSM : hs2 (Ea - Eb - Ec) ≤ S) (hT0 : 0 ≤ T)
    (hT : ∀ Y : Matrix (Fin k) (Fin k) ℝ, |(B1 * Y).trace| ≤ T * ‖Y‖) :
    |klPart Ea - klPart Eb - klPart Ec| ≤
      (1 + 2 / c) ^ 3 * (3 * (Real.sqrt S * Real.sqrt (hs2 (Ea - Eb - Ec))) +
        Real.sqrt S * Real.sqrt (hs2 (Eb - B1)) + T * ‖Ec‖) := by
  set J := Ea - Eb with hJ
  set M := Ea - Eb - Ec with hM
  set B2 := Eb - B1 with hB2
  set b := 2 / c with hbdef
  set K := (1 + b) ^ 3 with hK
  have hb0 : 0 ≤ b := by positivity
  have hS0 : 0 ≤ S := (hs2_nonneg _).trans hSb
  have hc2 : 0 < c / 2 := by positivity
  have hqa := quad_lo_of_eig ha hc0 hsa
  have hqb := quad_lo_of_eig hb hc0 hsb
  have hqc := quad_lo_of_eig hc hc0 hsc
  have hq0 : ∀ y : Fin k → ℝ, c / 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((1 + (0 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ y) := fun y => by
    rw [add_zero, one_mulVec]
    have := dotProduct_self_nonneg51o y
    nlinarith
  have hHX : ∀ s : ℝ, (Eb + s • J).IsHermitian := fun s =>
    hb.add ((ha.sub hb).smul (IsSelfAdjoint.all s))
  have hHY : ∀ s : ℝ, ((0 : Matrix (Fin k) (Fin k) ℝ) + s • Ec).IsHermitian := fun s =>
    isHermitian_zero.add (hc.smul (IsSelfAdjoint.all s))
  have heX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, c / 2 ≤ 1 + (hHX s).eigenvalues i := fun s hs i =>
    eig_path (hHX s) hs.1 hs.2 hqb hqa (by simp only [J]; module) i
  have heY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, c / 2 ≤ 1 + (hHY s).eigenvalues i := fun s hs i =>
    eig_path (hHY s) hs.1 hs.2 hq0 hqc (by module) i
  have hposX : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 + (Eb + s • J)).det := fun s hs =>
    (AsymptoticStats.posDef_one_add_of_eigenvalues (hHX s) hc2 (heX s hs)).det_pos
  have hposY : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 + ((0 : Matrix (Fin k) (Fin k) ℝ) + s • Ec)).det := fun s hs =>
    (AsymptoticStats.posDef_one_add_of_eigenvalues (hHY s) hc2 (heY s hs)).det_pos
  have hbinv : (c / 2)⁻¹ = b := by rw [inv_div]
  have hnX : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 + (Eb + s • J))⁻¹‖ ≤ b := fun s hs =>
    hbinv ▸ norm_inv_one_add_le (hHX s) hc2 (heX s hs)
  have hnY : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 + ((0 : Matrix (Fin k) (Fin k) ℝ) + s • Ec))⁻¹‖ ≤ b := fun s hs =>
    hbinv ▸ norm_inv_one_add_le (hHY s) hc2 (heY s hs)
  -- the mean value theorem
  set φ : ℝ → ℝ := fun t =>
    (1 / 2) * (Real.log (1 + (Eb + t • J)).det - k + ((1 + (Eb + t • J))⁻¹).trace) -
      (1 / 2) * (Real.log (1 + ((0 : Matrix (Fin k) (Fin k) ℝ) + t • Ec)).det - k +
        ((1 + ((0 : Matrix (Fin k) (Fin k) ℝ) + t • Ec))⁻¹).trace) with hφ
  set φ' : ℝ → ℝ := fun s =>
    (1 / 2) * (((1 + (Eb + s • J))⁻¹ * J).trace - ((1 + (Eb + s • J))⁻¹ * J * (1 + (Eb + s • J))⁻¹).trace) -
      (1 / 2) * (((1 + ((0 : Matrix (Fin k) (Fin k) ℝ) + s • Ec))⁻¹ * Ec).trace -
        ((1 + ((0 : Matrix (Fin k) (Fin k) ℝ) + s • Ec))⁻¹ * Ec *
          (1 + ((0 : Matrix (Fin k) (Fin k) ℝ) + s • Ec))⁻¹).trace) with hφ'
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs =>
    (hasDerivAt_klRes Eb J (hposX s hs)).sub (hasDerivAt_klRes 0 Ec (hposY s hs))
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hξI : ξ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hξ
  have uA : IsUnit (1 + Ea).det := isUnit_det_one_add ha hc0 hsa
  have uB : IsUnit (1 + Eb).det := isUnit_det_one_add hb hc0 hsb
  have uC : IsUnit (1 + Ec).det := isUnit_det_one_add hc hc0 hsc
  have hK0 : klPart (0 : Matrix (Fin k) (Fin k) ℝ) = 0 := by simp [klPart]
  have hend : φ 1 - φ 0 = klPart Ea - klPart Eb - klPart Ec := by
    have u0 : IsUnit (1 + (0 : Matrix (Fin k) (Fin k) ℝ)).det := by simp
    rw [klPart_eq_res uA, klPart_eq_res uB, klPart_eq_res uC]
    have e0 := klPart_eq_res u0
    rw [hK0] at e0
    simp only [φ, one_smul, zero_smul, add_zero, zero_add, J, add_sub_cancel]
    linarith
  rw [← hend, show φ 1 - φ 0 = φ' ξ by rw [hξeq, sub_zero, div_one]]
  -- the resolvents at `ξ`
  set X := Eb + ξ • J with hX
  set Y := (0 : Matrix (Fin k) (Fin k) ℝ) + ξ • Ec with hY
  set R := (1 + X)⁻¹ with hR
  set Q := (1 + Y)⁻¹ with hQ
  set N := ξ • M with hN
  have uX : IsUnit (1 + X).det := isUnit_iff_ne_zero.2 (hposX ξ hξI).ne'
  have uY : IsUnit (1 + Y).det := isUnit_iff_ne_zero.2 (hposY ξ hξI).ne'
  have hR2 : R * (1 + X) = 1 := nonsing_inv_mul _ uX
  have hQ1 : (1 + Y) * Q = 1 := mul_nonsing_inv _ uY
  have hnR : ‖R‖ ≤ b := hnX ξ hξI
  have hnQ : ‖Q‖ ≤ b := hnY ξ hξI
  have hXY : 1 + X = (1 + Y) + (Eb + N) := by simp only [X, Y, N, J, M]; module
  have hD : R - Q + R * Eb * Q + R * N * Q = 0 := by
    have e1 : R * (1 + X) * Q = Q := by rw [hR2, Matrix.one_mul]
    have e2 : R * (1 + Y) * Q = R := by rw [Matrix.mul_assoc, hQ1, Matrix.mul_one]
    rw [hXY] at e1
    have e3 : R * (1 + Y + (Eb + N)) * Q = R * (1 + Y) * Q + R * Eb * Q + R * N * Q := by noncomm_ring
    rw [e3, e2] at e1
    calc R - Q + R * Eb * Q + R * N * Q = (R + R * Eb * Q + R * N * Q) - Q := by abel
      _ = 0 := by rw [e1, sub_self]
  have hJM : J = Ec + M := by simp only [J, M]; abel
  have hRXR : R * X * R = R - R * R := by
    calc R * X * R = (R * (1 + X) - R) * R := by noncomm_ring
      _ = R - R * R := by rw [hR2]; noncomm_ring
  -- the trace identity
  have htr : 2 * φ' ξ = (R * X * R * M).trace - ((R - R * R) * B1 * Q * Ec).trace -
      ((R - R * R) * B2 * Q * Ec).trace + (R * B1 * (Q * Q) * Ec).trace + (R * B2 * (Q * Q) * Ec).trace -
      ((R - R * R) * N * Q * Ec).trace + (R * N * (Q * Q) * Ec).trace := by
    have c1 : (R * J * R).trace = (R * (R * J)).trace := by rw [Matrix.trace_mul_comm]
    have c2 : (Q * Ec * Q).trace = (Q * (Q * Ec)).trace := by rw [Matrix.trace_mul_comm]
    have hEb : Eb = B1 + B2 := by simp only [B2]; abel
    have hid := mixed_res_identity R Q Eb Ec M N hD
    have ht := congrArg Matrix.trace hid
    simp only [trace_add, trace_sub] at ht
    have s1 : ((R - R * R) * Eb * Q * Ec).trace = ((R - R * R) * B1 * Q * Ec).trace +
        ((R - R * R) * B2 * Q * Ec).trace := by
      rw [hEb]; simp only [Matrix.mul_add, Matrix.add_mul, trace_add]
    have s2 : (R * Eb * (Q * Q) * Ec).trace = (R * B1 * (Q * Q) * Ec).trace + (R * B2 * (Q * Q) * Ec).trace := by
      rw [hEb]; simp only [Matrix.mul_add, Matrix.add_mul, trace_add]
    rw [hRXR]
    show 2 * ((1 / 2) * ((R * J).trace - (R * J * R).trace) - (1 / 2) * ((Q * Ec).trace - (Q * Ec * Q).trace)) = _
    rw [c1, c2, hJM]
    linarith
  -- the bounds
  have hRR : ‖R - R * R‖ ≤ b + b * b :=
    (norm_sub_le _ _).trans (add_le_add hnR ((norm_mul_le _ _).trans (mul_le_mul hnR hnR (norm_nonneg _) hb0)))
  have hK1 : ‖R - R * R‖ * ‖Q‖ ≤ K := by
    have := mul_le_mul hRR hnQ (norm_nonneg _) (by positivity)
    refine this.trans ?_
    have e : K = (b + b * b) * b + (1 + 3 * b + 2 * (b * b)) := by simp only [K]; ring
    rw [e]; linarith [mul_nonneg hb0 hb0]
  have hQQ : ‖Q * Q‖ ≤ b * b := (norm_mul_le _ _).trans (mul_le_mul hnQ hnQ (norm_nonneg _) hb0)
  have hK2 : ‖R‖ * ‖Q * Q‖ ≤ K := by
    have := mul_le_mul hnR hQQ (norm_nonneg _) hb0
    refine this.trans ?_
    have e : K = b * (b * b) + (1 + 3 * b + 3 * (b * b)) := by simp only [K]; ring
    rw [e]; linarith [mul_nonneg hb0 hb0]
  have hK3 : ‖R‖ * ‖R‖ ≤ b * b := mul_le_mul hnR hnR (norm_nonneg _) hb0
  have hξ2 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξI.1 hξI.2
  have hNS : hs2 N ≤ hs2 M := by
    have e : hs2 N = ξ ^ 2 * hs2 M := hs2_smul ξ M
    rw [e]; exact mul_le_of_le_one_left (hs2_nonneg M) hξ2
  have hsN : Real.sqrt (hs2 N) ≤ Real.sqrt (hs2 M) := Real.sqrt_le_sqrt hNS
  have hX10 : hs2 X ≤ 16 * S := by
    have a1 := hs2_add_le Eb (ξ • J)
    rw [hs2_smul] at a1
    have a2 : hs2 J ≤ 4 * S := by
      rw [hJM]; have := hs2_add_le Ec M; linarith
    have a3 : ξ ^ 2 * hs2 J ≤ hs2 J := mul_le_of_le_one_left (hs2_nonneg J) hξ2
    linarith
  have hsX : Real.sqrt (hs2 X) ≤ 4 * Real.sqrt S := by
    calc Real.sqrt (hs2 X) ≤ Real.sqrt (4 ^ 2 * S) := Real.sqrt_le_sqrt (by linarith)
      _ = 4 * Real.sqrt S := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hsS : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
  have hsM : 0 ≤ Real.sqrt (hs2 M) := Real.sqrt_nonneg _
  have hsB : 0 ≤ Real.sqrt (hs2 B2) := Real.sqrt_nonneg _
  have hK00 : 0 ≤ K := by positivity
  have hbbK : b * b ≤ K := by
    have e : K = b * b + (1 + 3 * b + 2 * (b * b) + b * (b * b)) := by simp only [K]; ring
    rw [e]; linarith [mul_nonneg hb0 hb0, mul_nonneg hb0 (mul_nonneg hb0 hb0)]
  have t0 : |(R * X * R * M).trace| ≤ 4 * K * (Real.sqrt S * Real.sqrt (hs2 M)) := by
    have := abs_trace_sw_le R X R M hK3 le_rfl
    calc _ ≤ _ := this
      _ ≤ (4 * Real.sqrt S) * ((b * b) * Real.sqrt (hs2 M)) :=
          mul_le_mul hsX le_rfl (by positivity) (by positivity)
      _ ≤ (4 * Real.sqrt S) * (K * Real.sqrt (hs2 M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbbK hsM) (by positivity)
      _ = _ := by ring
  have t1 := abs_trace_sw_le' (R - R * R) B1 Q Ec hK1 hT0 hT
  have t2 := abs_trace_sw_le (R - R * R) B2 Q Ec hK1 hSc
  have t3 := abs_trace_sw_le' R B1 (Q * Q) Ec hK2 hT0 hT
  have t4 := abs_trace_sw_le R B2 (Q * Q) Ec hK2 hSc
  have t5 := abs_trace_sw_le (R - R * R) N Q Ec hK1 hSc
  have t6 := abs_trace_sw_le R N (Q * Q) Ec hK2 hSc
  have t5' : Real.sqrt (hs2 N) * (K * Real.sqrt S) ≤ Real.sqrt (hs2 M) * (K * Real.sqrt S) :=
    mul_le_mul_of_nonneg_right hsN (by positivity)
  have h2 : |2 * φ' ξ| ≤ 2 * (K * (3 * (Real.sqrt S * Real.sqrt (hs2 M)) + Real.sqrt S * Real.sqrt (hs2 B2) +
      T * ‖Ec‖)) := by
    rw [htr]
    have u0 := abs_le.1 t0
    have u1 := abs_le.1 t1
    have u2 := abs_le.1 t2
    have u3 := abs_le.1 t3
    have u4 := abs_le.1 t4
    have u5 := abs_le.1 t5
    have u6 := abs_le.1 t6
    refine (abs_le.2 ⟨?_, ?_⟩)
    · linarith
    · linarith
  rw [abs_mul, abs_two] at h2
  linarith

section TraceNorm

open MeasureTheory GaussianLean.L2Compression

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- **Trace-norm bound for a compression**: `|tr((ΠGΠ)Y)| ≤ ‖Y‖ ∫|g| Π(ω,ω)` (`tr(Π|G|Π) = ∫|g|Π`, (F3)). -/
theorem abs_trace_l2Mat_mul_le {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ) {g : X → ℝ} {B : ℝ} (hg : BddSymb ν g B)
    (Y : Matrix (Fin k) (Fin k) ℝ) :
    |(l2Mat ν φ g * Y).trace| ≤ ‖Y‖ * ∫ x, |g x| * chrW φ x ∂ν := by
  have hi : ∀ i l, Integrable (fun x => g x * (φ i x * φ l x)) ν := fun i l => by
    have := (memLp_symb_mul hφ hg (hφ.memLp i)).integrable_mul (hφ.memLp l)
    exact this.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  set v : X → Fin k → ℝ := fun x i => φ i x
  have e2 : ∀ x, g x * (v x ⬝ᵥ (Yᵀ *ᵥ v x)) = ∑ i, ∑ l, g x * (φ i x * φ l x) * Y l i := by
    intro x
    simp only [v, dotProduct, mulVec, transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have e : (l2Mat ν φ g * Y).trace = ∫ x, g x * (v x ⬝ᵥ (Yᵀ *ᵥ v x)) ∂ν := by
    rw [integral_congr_ae (Filter.Eventually.of_forall e2),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => (hi i l).mul_const _)]
    simp only [trace, diag, mul_apply, l2Mat, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun l _ => (hi i l).mul_const _), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [of_apply, integral_mul_const]
  have hchr : Integrable (chrW φ) ν := by
    have := integrable_finsetSum Finset.univ fun i _ => (hφ.memLp i).integrable_sq
    exact this.congr (Filter.Eventually.of_forall fun x => by simp [chrW])
  have hB : Integrable (fun x => |g x| * chrW φ x) ν := by
    refine (hchr.const_mul B).mono' ((continuous_abs.comp_aestronglyMeasurable hg.meas).mul
      hchr.aestronglyMeasurable) (hg.bound.mono fun x hx => ?_)
    have hc := chrW_nonneg φ x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc)]
    exact mul_le_mul_of_nonneg_right hx hc
  rw [e, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hB.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  have hq := GaussianLean.abs_dotProduct_mulVec_le_opNorm Yᵀ (v x)
  have hvv : v x ⬝ᵥ v x = chrW φ x := by simp only [v, dotProduct, chrW, sq]
  rw [norm_transpose', hvv] at hq
  rw [Real.norm_eq_abs, abs_mul]
  calc |g x| * |v x ⬝ᵥ (Yᵀ *ᵥ v x)| ≤ |g x| * (‖Y‖ * chrW φ x) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = ‖Y‖ * (|g x| * chrW φ x) := by ring

end TraceNorm

end MLEJets.Bridge
