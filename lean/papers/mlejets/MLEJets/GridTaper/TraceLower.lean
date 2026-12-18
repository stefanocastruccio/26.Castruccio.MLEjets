import GaussianLean.Traces.TestVectorTrace

/-!
# The trace lower-bound principle of `lem:tv-gridsum`(c)

`TraceLowerBound c ν η T σ`: for every `t : K → ℝ`,
`c{(1-η)ν∑_k t_k² - η⁻¹ν∑_k(σ_k - t_k)²} ≤ T`.
This is the only property of the test vectors used in the proof of `lem:pc-lower` (`pc_lower_grid` and its
corollaries take it in place of `(Π, S, u_k)`). It holds

* for real test vectors (`traceLowerBound_real`, from `tv_gridsum_c`): `T = tr(ΠSΠS)`, `σ_k = ⟨Su_k,u_k⟩`;
* for complex test vectors (`traceLowerBound_complex`, from `tv_gridsum_c_complex`): `T = Re tr(ΠSΠS)`;

with `c = ν⁻¹g₀⁻¹(1+η'/g₀)⁻¹` in both cases; and, Construction 1's whitening step
(`traceLowerBound_whiten`), for `T = Re tr(Σ⁻¹Σ'Σ⁻¹Σ')`, `σ_k = Re b_k*Σ'b_k` when `Σ ≻ 0`, `Σ'` is Hermitian and the
`b_k` have `Σ`-Gram row sums `∑_l |b_k*Σb_l|² ≤ g₀ + η'` (`Π = I`, `S = Σ^{-1/2}Σ'Σ^{-1/2}`, `u_k = Σ^{1/2}b_k`).
-/

namespace GaussianLean.R1

open Matrix

set_option linter.unusedSectionVars false

/-- **The trace lower-bound principle** of `lem:tv-gridsum`(c): for every `t : K → ℝ`,
`c{(1-η)ν∑_k t_k² - η⁻¹ν∑_k(σ_k - t_k)²} ≤ T`. -/
def TraceLowerBound {K : Type*} [Fintype K] (c ν η T : ℝ) (σ : K → ℝ) : Prop :=
  ∀ t : K → ℝ, c * ((1 - η) * (ν * ∑ k, t k ^ 2) - η⁻¹ * (ν * ∑ k, (σ k - t k) ^ 2)) ≤ T

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K]

/-- The principle for real test vectors `u_k ∈ range Π` (`tv_gridsum_c`). -/
theorem traceLowerBound_real (P S : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (hSt : Sᵀ = S)
    (u : K → ι → ℝ) (hV : ∀ k, P *ᵥ u k = u k) (g0 η' : ℝ) (hg0 : 0 < g0) (hη' : 0 ≤ η')
    (hrow : ∀ k, ∑ l, (u k ⬝ᵥ u l) ^ 2 ≤ g0 + η') (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    TraceLowerBound ((ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹) ν η (P * S * P * S).trace
      (fun k => u k ⬝ᵥ S *ᵥ u k) :=
  fun t => tv_gridsum_c P S hP hPt hSt u hV g0 η' hg0 hη' hrow t ν hν η hη

/-- The principle for complex test vectors `u_k ∈ range Π` (`tv_gridsum_c_complex`). -/
theorem traceLowerBound_complex (P S : Matrix ι ι ℂ) (hP : P * P = P) (hPh : Pᴴ = P) (hSh : Sᴴ = S)
    (u : K → ι → ℂ) (hV : ∀ k, P *ᵥ u k = u k) (g0 η' : ℝ) (hg0 : 0 < g0) (hη' : 0 ≤ η')
    (hrow : ∀ k, ∑ l, ‖star (u k) ⬝ᵥ u l‖ ^ 2 ≤ g0 + η') (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    TraceLowerBound ((ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹) ν η ((P * S * P * S).trace).re
      (fun k => (star (u k) ⬝ᵥ S *ᵥ u k).re) :=
  fun t => tv_gridsum_c_complex P S hP hPh hSh u hV g0 η' hg0 hη' hrow t ν hν η hη

/-- Monotonicity in `T`. -/
lemma TraceLowerBound.mono {c ν η T T' : ℝ} {σ : K → ℝ} (h : TraceLowerBound c ν η T σ) (hT : T ≤ T') :
    TraceLowerBound c ν η T' σ := fun t => (h t).trans hT

section Whiten

open scoped MatrixOrder ComplexOrder

lemma star_mulVec_dot_mulVec (R X : Matrix ι ι ℂ) (b b' : ι → ℂ) :
    star (R *ᵥ b) ⬝ᵥ X *ᵥ (R *ᵥ b') = star b ⬝ᵥ (Rᴴ * X * R) *ᵥ b' := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Whitened form: a Hermitian invertible `R` with `R² = Σ`. -/
theorem traceLowerBound_of_sqrt (Sig Sig' R : Matrix ι ι ℂ) (hRh : Rᴴ = R) (hRR : R * R = Sig)
    (hR : IsUnit R.det) (hSig' : Sig'ᴴ = Sig')
    (b : K → ι → ℂ) (g0 η' : ℝ) (hg0 : 0 < g0) (hη' : 0 ≤ η')
    (hrow : ∀ k, ∑ l, ‖star (b k) ⬝ᵥ Sig *ᵥ b l‖ ^ 2 ≤ g0 + η') (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    TraceLowerBound ((ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹) ν η ((Sig⁻¹ * Sig' * Sig⁻¹ * Sig').trace).re
      (fun k => (star (b k) ⬝ᵥ Sig' *ᵥ b k).re) := by
  set Ri := R⁻¹
  have hRi : R * Ri = 1 := mul_nonsing_inv R hR
  have hRi' : Ri * R = 1 := nonsing_inv_mul R hR
  have hRih : Riᴴ = Ri := by simp only [Ri, conjTranspose_nonsing_inv, hRh]
  set S := Ri * Sig' * Ri
  have hSh : Sᴴ = S := by
    simp only [S, conjTranspose_mul, hRih, hSig', Matrix.mul_assoc]
  have key := traceLowerBound_complex (1 : Matrix ι ι ℂ) S (by simp) (by simp) hSh (fun k => R *ᵥ b k)
    (by simp) g0 η' hg0 hη' (fun k => by
      have e : ∀ l, star (R *ᵥ b k) ⬝ᵥ R *ᵥ b l = star (b k) ⬝ᵥ Sig *ᵥ b l := fun l => by
        have := star_mulVec_dot_mulVec R 1 (b k) (b l)
        rw [one_mulVec] at this
        rw [this, hRh, Matrix.mul_one, hRR]
      simp only [e]; exact hrow k) ν hν η hη
  have hσ : ∀ k, star (R *ᵥ b k) ⬝ᵥ S *ᵥ (R *ᵥ b k) = star (b k) ⬝ᵥ Sig' *ᵥ b k := fun k => by
    rw [star_mulVec_dot_mulVec, hRh]
    congr 2
    simp only [S, ← Matrix.mul_assoc, hRi, Matrix.one_mul]
    rw [Matrix.mul_assoc, hRi', Matrix.mul_one]
  have hinv : Sig⁻¹ = Ri * Ri := by rw [← hRR, Matrix.mul_inv_rev]
  have htr : (1 * S * 1 * S).trace = (Sig⁻¹ * Sig' * Sig⁻¹ * Sig').trace := by
    simp only [Matrix.mul_one, Matrix.one_mul, S, hinv]
    have e1 : (Ri * Sig' * Ri * (Ri * Sig' * Ri)).trace = (Sig' * Ri * Ri * Sig' * Ri * Ri).trace := by
      rw [show Ri * Sig' * Ri * (Ri * Sig' * Ri) = Ri * (Sig' * Ri * Ri * Sig' * Ri) by
        simp only [Matrix.mul_assoc], trace_mul_comm]
    have e2 : (Ri * Ri * Sig' * (Ri * Ri) * Sig').trace = (Sig' * Ri * Ri * Sig' * Ri * Ri).trace := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [e1, e2]
  intro t
  have := key t
  simp only [hσ, htr] at this
  exact this

/-- **Construction 1, whitening step.** For `Σ ≻ 0`, `Σ'` Hermitian and vectors `b_k` with `Σ`-Gram row sums
`∑_l |b_k*Σb_l|² ≤ g₀ + η'`, the principle holds for `T = Re tr(Σ⁻¹Σ'Σ⁻¹Σ')`, `σ_k = Re b_k*Σ'b_k` (test vectors
`u_k = Σ^{1/2}b_k`, `S = Σ^{-1/2}Σ'Σ^{-1/2}`, `Π = I`). -/
theorem traceLowerBound_whiten (Sig Sig' : Matrix ι ι ℂ) (hSig : Sig.PosDef) (hSig' : Sig'ᴴ = Sig')
    (b : K → ι → ℂ) (g0 η' : ℝ) (hg0 : 0 < g0) (hη' : 0 ≤ η')
    (hrow : ∀ k, ∑ l, ‖star (b k) ⬝ᵥ Sig *ᵥ b l‖ ^ 2 ≤ g0 + η') (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    TraceLowerBound ((ν⁻¹ * g0⁻¹) * (1 + η' / g0)⁻¹) ν η ((Sig⁻¹ * Sig' * Sig⁻¹ * Sig').trace).re
      (fun k => (star (b k) ⬝ᵥ Sig' *ᵥ b k).re) := by
  have hRR : CFC.sqrt Sig * CFC.sqrt Sig = Sig := CFC.sqrt_mul_sqrt_self Sig hSig.posSemidef.nonneg
  have hRh : (CFC.sqrt Sig)ᴴ = CFC.sqrt Sig := (CFC.sqrt_nonneg Sig).isSelfAdjoint
  have hdet : IsUnit (CFC.sqrt Sig).det := by
    have h1 : IsUnit Sig.det := (Matrix.isUnit_iff_isUnit_det _).1 hSig.isUnit
    rw [← hRR, det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  exact traceLowerBound_of_sqrt Sig Sig' _ hRh hRR hdet hSig' b g0 η' hg0 hη' hrow ν hν η hη

end Whiten

end GaussianLean.R1
