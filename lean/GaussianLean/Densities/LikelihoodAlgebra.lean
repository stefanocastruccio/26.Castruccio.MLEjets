import GaussianLean.Matrices.SimultaneousDiag

/-!
# Likelihood algebra (`lem:lk-quad`), matrix identities

In the coordinates `Z = Σ₀^{-1/2} Y` of `V`, `Σ₀^{-1/2} Σ_p Σ₀^{-1/2} = I + E` with `E = E_p` symmetric; `S = Σ₀^{1/2}`.
* `lk_quad_inv`: `(I+E)⁻¹ - I = -N`, `N = E (I+E)⁻¹`, so `-½ Zᵀ((I+E)⁻¹ - I) Z = ½ Zᵀ N Z`.
* `lk_quad_spectral`: with eigenvalues `λᵢ` of `E` (`1 + λᵢ > 0`): `tr N = ∑ λᵢ/(1+λᵢ)`, `det(I+E) = ∏(1+λᵢ)`,
  `½ tr N - ½ log det(I+E) = -½ ∑ ψ(λᵢ)` with `ψ(λ) = log(1+λ) - λ/(1+λ)` (so `log dP_p/dP₀ = 𝒱 - 𝒦`),
  `½ (tr(I+E) - n - log det(I+E)) = ½ ∑ (λᵢ - log(1+λᵢ))` (the other divergence), and `‖E‖²_HS = ∑ λᵢ²`.
* `lk_score_trace`: `tr((I+E)⁻¹ B) = tr W + tr(W E)`, `W = (I+E)⁻¹ B (I+E)⁻¹` (eq. `lk-scorep`).
* `lk_score_coords`: with `Σ_p = S (I+E) S`, `∂Σ_p = S B S`: `Σ_p⁻¹ ∂Σ_p Σ_p⁻¹ = S⁻¹ W S⁻¹` (so
  `Yᵀ Σ_p⁻¹ ∂Σ_p Σ_p⁻¹ Y = Zᵀ W Z`), `tr(Σ_p⁻¹ ∂Σ_p) = tr((I+E)⁻¹ B)`, and the information
  `tr(Σ_p⁻¹ ∂_aΣ_p Σ_p⁻¹ ∂_bΣ_p) = tr((I+E)⁻¹ B_a (I+E)⁻¹ B_b)`; at `p₀` (`E = 0`) `W = B`.
* `hasDerivAt_inv_curve`: the derivative of `t ↦ Σ(t)⁻¹` is `-Σ⁻¹ Σ' Σ⁻¹` (the quadratic part of the score).

Not formalized: Jacobi's formula for `∂ log det Σ_p` (not in Mathlib) and the Gaussian moment identities
`E(ZᵀNZ - tr N) = 0`, `E(ZᵀNZ - tr N)² = 2‖N‖²_HS`, and the hypercontractivity bound.
-/

namespace GaussianLean

open Matrix

variable {n : ℕ}

/-- `(I+E)⁻¹ - I = -E (I+E)⁻¹` when `I + E` is invertible. -/
theorem lk_quad_inv (E : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit (1 + E).det) :
    (1 + E)⁻¹ - 1 = -(E * (1 + E)⁻¹) := by
  have := Matrix.mul_nonsing_inv (1 + E) h
  rw [Matrix.add_mul, Matrix.one_mul] at this
  calc (1 + E)⁻¹ - 1 = ((1 + E)⁻¹ + E * (1 + E)⁻¹) - E * (1 + E)⁻¹ - 1 := by abel
    _ = 1 - E * (1 + E)⁻¹ - 1 := by rw [this]
    _ = -(E * (1 + E)⁻¹) := by abel

/-- **`lem:lk-quad`, spectral identities.** -/
theorem lk_quad_spectral (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsHermitian)
    (hpos : ∀ i, 0 < 1 + hE.eigenvalues i) :
    let lam := hE.eigenvalues
    let A := 1 + E
    let N := E * A⁻¹
    N.trace = ∑ i, lam i / (1 + lam i) ∧ A.det = ∏ i, (1 + lam i) ∧
      (1 / 2) * N.trace - (1 / 2) * Real.log A.det =
        -((1 / 2) * ∑ i, (Real.log (1 + lam i) - lam i / (1 + lam i))) ∧
      (1 / 2) * (A.trace - n - Real.log A.det) = (1 / 2) * ∑ i, (lam i - Real.log (1 + lam i)) ∧
      (E * E).trace = ∑ i, lam i ^ 2 := by
  intro lam A N
  obtain ⟨hEeq, hV⟩ := real_spectral E hE
  set V : Matrix (Fin n) (Fin n) ℝ := (hE.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hne : ∀ i, 1 + lam i ≠ 0 := fun i => (hpos i).ne'
  -- conjugation by `V`
  have conj_mul : ∀ d e : Fin n → ℝ, V * diagonal d * Vᵀ * (V * diagonal e * Vᵀ) = V * diagonal (d * e) * Vᵀ := by
    intro d e
    calc V * diagonal d * Vᵀ * (V * diagonal e * Vᵀ) = V * diagonal d * (Vᵀ * V) * diagonal e * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (diagonal d * diagonal e) * Vᵀ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (d * e) * Vᵀ := by rw [diagonal_mul_diagonal']; rfl
  have conj_tr : ∀ d : Fin n → ℝ, (V * diagonal d * Vᵀ).trace = ∑ i, d i := by
    intro d
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul, trace_diagonal]
  have conj_det : ∀ d : Fin n → ℝ, (V * diagonal d * Vᵀ).det = ∏ i, d i := by
    intro d
    have h1 : V.det * Vᵀ.det = 1 := by rw [← det_mul, hVV, det_one]
    rw [det_mul, det_mul, det_diagonal]
    calc V.det * (∏ i, d i) * Vᵀ.det = (V.det * Vᵀ.det) * ∏ i, d i := by ring
      _ = ∏ i, d i := by rw [h1, one_mul]
  have hA : A = V * diagonal (fun i => 1 + lam i) * Vᵀ := by
    have : (1 : Matrix (Fin n) (Fin n) ℝ) = V * diagonal (fun _ => 1) * Vᵀ := by
      rw [diagonal_one, Matrix.mul_one, hVV]
    simp only [A]
    conv_lhs => rw [this, hEeq]
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  have hAinv : A⁻¹ = V * diagonal (fun i => (1 + lam i)⁻¹) * Vᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hA, conj_mul]
    have : ((fun i => 1 + lam i) * fun i => (1 + lam i)⁻¹) = fun _ => (1 : ℝ) := by
      funext i; simp [hne i]
    rw [this, diagonal_one, Matrix.mul_one, hVV]
  have hN : N = V * diagonal (fun i => lam i / (1 + lam i)) * Vᵀ := by
    simp only [N]
    rw [hAinv]; conv_lhs => rw [hEeq]
    rw [conj_mul]; rfl
  have htrN : N.trace = ∑ i, lam i / (1 + lam i) := by rw [hN, conj_tr]
  have hdet : A.det = ∏ i, (1 + lam i) := by rw [hA, conj_det]
  have hlog : Real.log A.det = ∑ i, Real.log (1 + lam i) := by
    rw [hdet, Real.log_prod (fun i _ => hne i)]
  refine ⟨htrN, hdet, ?_, ?_, ?_⟩
  · rw [htrN, hlog, Finset.sum_sub_distrib]; ring
  · have htrA : A.trace = ∑ i, (1 + lam i) := by rw [hA, conj_tr]
    rw [htrA, hlog, Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp
  · rw [hEeq, conj_mul, conj_tr]; simp [sq, lam]

/-- **Score trace identity** (`eq:lk-scorep`): `tr((I+E)⁻¹ B) = tr W + tr(W E)`, `W = (I+E)⁻¹ B (I+E)⁻¹`. -/
theorem lk_score_trace (E B : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit (1 + E).det) :
    ((1 + E)⁻¹ * B).trace = ((1 + E)⁻¹ * B * (1 + E)⁻¹).trace + ((1 + E)⁻¹ * B * (1 + E)⁻¹ * E).trace := by
  have : (1 + E)⁻¹ * B * (1 + E)⁻¹ + (1 + E)⁻¹ * B * (1 + E)⁻¹ * E = (1 + E)⁻¹ * B := by
    calc (1 + E)⁻¹ * B * (1 + E)⁻¹ + (1 + E)⁻¹ * B * (1 + E)⁻¹ * E = (1 + E)⁻¹ * B * (1 + E)⁻¹ * (1 + E) := by
          rw [Matrix.mul_add, Matrix.mul_one]
      _ = (1 + E)⁻¹ * B * ((1 + E)⁻¹ * (1 + E)) := by simp only [Matrix.mul_assoc]
      _ = (1 + E)⁻¹ * B := by rw [Matrix.nonsing_inv_mul _ h, Matrix.mul_one]
  rw [← Matrix.trace_add, this]

/-- **Score and information in the coordinates of `Z`.** With `Σ_p = S (I+E) S` and `∂Σ_p = S B S` (`S = Σ₀^{1/2}`
invertible), `Σ_p⁻¹ ∂Σ_p Σ_p⁻¹ = S⁻¹ W S⁻¹`, `W = (I+E)⁻¹ B (I+E)⁻¹`, `tr(Σ_p⁻¹ ∂Σ_p) = tr((I+E)⁻¹ B)`, and
`tr(Σ_p⁻¹ ∂_aΣ_p Σ_p⁻¹ ∂_bΣ_p) = tr((I+E)⁻¹ B_a (I+E)⁻¹ B_b)`; `Yᵀ (S⁻¹ W S⁻¹) Y = (S⁻¹Y)ᵀ W (S⁻¹Y)` for symmetric `S`. -/
theorem lk_score_coords (S E Ba Bb : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S.det) (hSt : Sᵀ = S) (Y : Fin n → ℝ) :
    let Sig := S * (1 + E) * S
    Sig⁻¹ * (S * Ba * S) * Sig⁻¹ = S⁻¹ * ((1 + E)⁻¹ * Ba * (1 + E)⁻¹) * S⁻¹ ∧
      (Sig⁻¹ * (S * Ba * S)).trace = ((1 + E)⁻¹ * Ba).trace ∧
      (Sig⁻¹ * (S * Ba * S) * Sig⁻¹ * (S * Bb * S)).trace = ((1 + E)⁻¹ * Ba * (1 + E)⁻¹ * Bb).trace ∧
      Y ⬝ᵥ (S⁻¹ * ((1 + E)⁻¹ * Ba * (1 + E)⁻¹) * S⁻¹) *ᵥ Y =
        (S⁻¹ *ᵥ Y) ⬝ᵥ ((1 + E)⁻¹ * Ba * (1 + E)⁻¹) *ᵥ (S⁻¹ *ᵥ Y) := by
  intro Sig
  have hSi : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hSi' : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hinv : Sig⁻¹ = S⁻¹ * (1 + E)⁻¹ * S⁻¹ := by
    simp only [Sig, Matrix.mul_inv_rev, Matrix.mul_assoc]
  set Ai := (1 + E)⁻¹
  have e1 : Sig⁻¹ * (S * Ba * S) = S⁻¹ * (Ai * Ba * S) := by
    rw [hinv, show S⁻¹ * Ai * S⁻¹ * (S * Ba * S) = S⁻¹ * Ai * (S⁻¹ * S) * Ba * S by simp only [Matrix.mul_assoc],
      hSi]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, hinv, show S⁻¹ * (Ai * Ba * S) * (S⁻¹ * Ai * S⁻¹) = S⁻¹ * (Ai * Ba * (S * S⁻¹) * Ai) * S⁻¹ by
      simp only [Matrix.mul_assoc], hSi', Matrix.mul_one]
  · rw [e1, Matrix.trace_mul_comm, show Ai * Ba * S * S⁻¹ = Ai * Ba * (S * S⁻¹) by simp only [Matrix.mul_assoc],
      hSi', Matrix.mul_one]
  · rw [e1, hinv]
    rw [show S⁻¹ * (Ai * Ba * S) * (S⁻¹ * Ai * S⁻¹) * (S * Bb * S) =
      S⁻¹ * (Ai * Ba * (S * S⁻¹) * Ai * (S⁻¹ * S) * Bb * S) by simp only [Matrix.mul_assoc], hSi', hSi,
      Matrix.mul_one, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc _ S S⁻¹, hSi', Matrix.mul_one]
  · have hSit : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSt]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSit,
      Matrix.mulVec_mulVec]

open scoped Matrix.Norms.L2Operator in
/-- **Derivative of the inverse along a curve** (quadratic part of the score): if `Σ(t)` is invertible at `t₀` and
`Σ'(t₀) = D`, then `d/dt Σ(t)⁻¹ = -Σ⁻¹ D Σ⁻¹` at `t₀`. -/
theorem hasDerivAt_inv_curve (Sig : ℝ → Matrix (Fin n) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hd : HasDerivAt Sig D t₀) (hu : IsUnit (Sig t₀)) :
    HasDerivAt (fun t => (Sig t)⁻¹) (-((Sig t₀)⁻¹ * D * (Sig t₀)⁻¹)) t₀ := by
  obtain ⟨u, hu⟩ := hu
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h1
  have h2 := h1.comp_hasDerivAt t₀ hd
  have e : ∀ M : Matrix (Fin n) (Fin n) ℝ, Ring.inverse M = M⁻¹ := fun M => (Matrix.nonsing_inv_eq_ringInverse M).symm
  have hinv : (Sig t₀)⁻¹ = ↑u⁻¹ := by rw [← hu, ← e, Ring.inverse_unit]
  have hfun : (fun t => (Sig t)⁻¹) = Ring.inverse ∘ Sig := by funext t; simp [e]
  rw [hfun, hinv]
  convert h2 using 1
  simp [ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_assoc]

end GaussianLean
