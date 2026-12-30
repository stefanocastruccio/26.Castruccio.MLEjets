import MLEJets.Bridge.IdentifyExper
import AsymptoticStats.QuadFormCLT

/-!
# The score and information fields of the covariance model at a general point `(u, η)`

For the concrete Gaussian experiment (`CovData`), if the curve `t ↦ Σₙ(u + t eₐ, η)` has derivative `Dₐ` at `t = 0`
(`L²` operator norm, the convention of `CovData.IsDeriv`), then

* `CovData.hasDerivAt_logLik_dir`, `CovData.scoreField_eq`: the score field at `(u,η)` is
  `scₙ(u,η)(y)ₐ = ½(yᵀΣ⁻¹DₐΣ⁻¹y - tr(Σ⁻¹Dₐ))`, `Σ = Σₙ(u,η)`;
* `derivAt_symm`: `Dₐ` is symmetric (derivative of a symmetric curve);
* `CovData.infoField_eq`: **the information formula at general `u`**,
  `Iₙ(u,η)ₐᵦ = E_{u,η}[scₐ scᵦ] = ½tr(Σ⁻¹DₐΣ⁻¹Dᵦ)` (via `AsymptoticStats.integral_quadForm_mul`);
* `CovData.infoField_eq_whitened`: the same as `½tr(D̃ₐD̃ᵦ)` with `D̃ₐ = Σ^{-1/2}DₐΣ^{-1/2}`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Matrix ProbabilityTheory GaussianLean GaussianLean.Density

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}

section Symm

open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

/-- The derivative of a curve of symmetric matrices is symmetric. -/
lemma derivAt_symm {S : ℝ → Matrix (Fin k) (Fin k) ℝ} {D : Matrix (Fin k) (Fin k) ℝ} {t₀ : ℝ}
    (hd : HasDerivAt S D t₀) (hs : ∀ t, (S t)ᵀ = S t) : Dᵀ = D := by
  let T : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    { toFun := Matrix.transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have h2 := (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasDerivAt t₀ hd
  have e : (⇑(LinearMap.toContinuousLinearMap T) ∘ S) = S := funext fun t => hs t
  rw [e] at h2
  exact (hd.unique h2).symm

end Symm

namespace CovData

variable (C : CovData m q N)

open scoped Matrix.Norms.L2Operator in
/-- **Score at `(u,η)`**: if `t ↦ Σₙ(u + t eₐ, η)` has derivative `D` at `0`, then
`d/dt Lₙ(u + t eₐ, η)(y)|₀ = ½(yᵀΣ⁻¹DΣ⁻¹y - tr(Σ⁻¹D))`, `Σ = Σₙ(u,η)`. -/
theorem hasDerivAt_logLik_dir (n : ℕ) (u : Fin q → ℝ) (η : N) (a : Fin q) {D : Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hd : HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) η) D 0) (y : EuclideanSpace ℝ (Fin (m n))) :
    HasDerivAt (fun t : ℝ => C.logLik n (u + t • Pi.single a 1) η y)
      ((quadForm ((C.Sig n u η)⁻¹ * D * (C.Sig n u η)⁻¹) y - ((C.Sig n u η)⁻¹ * D).trace) / 2) 0 := by
  have h := hasDerivAt_log_mvGaussianPDFReal hd (by simpa using C.Sig_pd n u η) y
  have h2 := h.sub_const (Real.log (mvGaussianPDFReal (C.Sig n 0 C.η₀) y))
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [logLik]
    rw [Real.log_div (mvGaussianPDFReal_pos (C.Sig_pd n _ η) y).ne'
      (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y).ne']
  · simp only [zero_smul, add_zero, quadForm]
    ring

open scoped Matrix.Norms.L2Operator in
/-- **The score field at a general point**: `scₙ(u,η)(y)ₐ = ½(yᵀΣ⁻¹DₐΣ⁻¹y - tr(Σ⁻¹Dₐ))`. -/
theorem scoreField_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (D : Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hd : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) η) (D a) 0)
    (y : EuclideanSpace ℝ (Fin (m n))) (a : Fin q) :
    C.scoreField n u η y a =
      (quadForm ((C.Sig n u η)⁻¹ * D a * (C.Sig n u η)⁻¹) y - ((C.Sig n u η)⁻¹ * D a).trace) / 2 :=
  (C.hasDerivAt_logLik_dir n u η a (hd a) y).deriv

open scoped Matrix.Norms.L2Operator in
/-- **The information formula at general `u`**: `Iₙ(u,η)ₐᵦ = ½tr(Σ⁻¹DₐΣ⁻¹Dᵦ)`, `Σ = Σₙ(u,η)`, when `Dₐ` are the
directional derivatives of `Σₙ(·,η)` at `u`. -/
theorem infoField_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (D : Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hd : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) η) (D a) 0) :
    C.infoField n u η = Matrix.of fun a b =>
      ((C.Sig n u η)⁻¹ * D a * (C.Sig n u η)⁻¹ * D b).trace / 2 := by
  set S := C.Sig n u η with hSdef
  have hS := C.Sig_pd n u η
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hSt : Sᵀ = S := C.Sig_symm n u η
  have hDs : ∀ a, (D a)ᵀ = D a := fun a => derivAt_symm (hd a) fun t => C.Sig_symm n _ η
  have hSi : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSt]
  have hA : ∀ a, (S⁻¹ * D a * S⁻¹)ᵀ = S⁻¹ * D a * S⁻¹ := fun a => by
    simp [Matrix.transpose_mul, hSi, hDs a, Matrix.mul_assoc]
  have htr : ∀ a, (S⁻¹ * D a * S⁻¹ * S).trace = (S⁻¹ * D a).trace := fun a => by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  ext a b
  simp only [infoField, of_apply]
  have hint := AsymptoticStats.integral_quadForm_mul S (S⁻¹ * D a * S⁻¹) (S⁻¹ * D b * S⁻¹) hS.posSemidef (hA a)
    (hA b)
  rw [htr, htr] at hint
  have e : (fun y => C.scoreField n u η y a * C.scoreField n u η y b) = fun y =>
      (1 / 4) * ((quadForm (S⁻¹ * D a * S⁻¹) y - (S⁻¹ * D a).trace) *
        (quadForm (S⁻¹ * D b * S⁻¹) y - (S⁻¹ * D b).trace)) := by
    funext y
    rw [C.scoreField_eq n u η D hd y a, C.scoreField_eq n u η D hd y b]
    ring
  rw [e, integral_const_mul, hint]
  have e2 : (S⁻¹ * D a * S⁻¹ * S * (S⁻¹ * D b * S⁻¹) * S).trace = (S⁻¹ * D a * S⁻¹ * D b).trace := by
    simp only [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [e2]
  ring

open scoped Matrix.Norms.L2Operator in
/-- The information at `(u,η)` in whitened form: `Iₙ(u,η)ₐᵦ = ½tr(D̃ₐD̃ᵦ)`, `D̃ₐ = Σ^{-1/2}DₐΣ^{-1/2}`. -/
theorem infoField_eq_whitened (n : ℕ) (u : Fin q → ℝ) (η : N) (D : Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hd : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (u + t • Pi.single a 1) η) (D a) 0) :
    C.infoField n u η = Matrix.of fun a b =>
      (invSqrt (C.Sig n u η) * D a * invSqrt (C.Sig n u η) *
        (invSqrt (C.Sig n u η) * D b * invSqrt (C.Sig n u η))).trace / 2 := by
  rw [C.infoField_eq n u η D hd]
  ext a b
  simp only [of_apply]
  congr 1
  have hinv := inv_eq_of_whiten (invSqrt_whiten (C.Sig_pd n u η))
  rw [transpose_invSqrt] at hinv
  set W := invSqrt (C.Sig n u η)
  rw [hinv]
  simp only [Matrix.mul_assoc]
  conv_lhs => rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

end CovData

end MLEJets.Bridge
