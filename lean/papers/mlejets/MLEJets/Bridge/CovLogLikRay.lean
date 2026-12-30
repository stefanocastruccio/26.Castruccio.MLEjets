import MLEJets.Bridge.L2ScoreRep
import MLEJets.HSAnalysisInfo

/-!
# The log-likelihood of a covariance model along rays

For a Gaussian covariance model `Σₙ(u,η)` written as `Σ(v) = V(I + E(v))Vᵀ` with entrywise Fréchet differentiable
`E`, `t ↦ Lₙ(tu,η)(y)` has derivative `scₙ(tu,η)(y)·u` (the score field along the ray). This is the input
`hray` of `AsymptoticStats.unifQuadApproxOn_of_unifScoreApprox`.

* `hasDerivAt_cj_ray`: `t ↦ Σ(tu)` has derivative `V(dirMat G u)Vᵀ` at `t₀` (as `hasDerivAt_cj_dir`, general ray);
* `dirMat_eq_sum_single`: `dirMat G u = ∑ₐ uₐ dirMat G eₐ`;
* **`CovData.hasDerivAt_logLik_ray`**: the ray derivative of `Lₙ` from the partial derivatives `Dₐ` of `Σ` at `t₀u`
  and the ray derivative `∑ₐ uₐDₐ`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open GaussianLean.Density
open scoped Matrix.Norms.L2Operator

section Gen

variable {k : ℕ}

/-- **Ray derivative of a represented covariance**: `Σ(v) = V(I + E(v))Vᵀ` with entries of `E` differentiable at
`t₀u` (derivatives `Gᵢₗ`) gives `t ↦ Σ(tu)` derivative `V(dirMat G u)Vᵀ` at `t₀` (spectral norm). -/
lemma hasDerivAt_cj_ray {q : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) (Sig Em : (Fin q → ℝ) → Matrix (Fin k) (Fin k) ℝ)
    (G : Fin k → Fin k → (Fin q → ℝ) →L[ℝ] ℝ) (u : Fin q → ℝ) (t₀ : ℝ)
    (hrep : ∀ v, Sig v = V * (1 + Em v) * Vᵀ) (hE : ∀ i l, HasFDerivAt (fun v => Em v i l) (G i l) (t₀ • u)) :
    HasDerivAt (fun t : ℝ => Sig (t • u)) (V * dirMat G u * Vᵀ) t₀ := by
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    (LinearMap.mulRight ℝ Vᵀ).comp (LinearMap.mulLeft ℝ V)
  have hj : ∀ i l, HasDerivAt (fun t : ℝ => Em (t • u) i l) (G i l u) t₀ := fun i l => by
    have := (hE i l).comp_hasDerivAt_of_eq (x := t₀) ((hasDerivAt_id t₀).smul_const u) (by simp)
    rw [one_smul] at this
    exact this
  have hs : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) +
      ∑ i, ∑ l, Em (t • u) i l • Matrix.single i l (1 : ℝ))
      (∑ i, ∑ l, G i l u • Matrix.single i l (1 : ℝ)) t₀ :=
    (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => (hj i l).smul_const _).const_add _
  have h := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t₀ hs
  have e1 : ((LinearMap.toContinuousLinearMap L) ∘ fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) +
      ∑ i, ∑ l, Em (t • u) i l • Matrix.single i l (1 : ℝ)) = fun t => Sig (t • u) := by
    funext t
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_comp,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hrep, sum_smul_single]
  rw [e1] at h
  convert h using 1
  have e2 : dirMat G u = ∑ i, ∑ l, G i l u • Matrix.single i l (1 : ℝ) := by
    conv_lhs => rw [← sum_smul_single (dirMat G u)]
    rfl
  simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, e2]

/-- `dirMat G u = ∑ₐ uₐ • dirMat G eₐ`. -/
lemma dirMat_eq_sum_single {q : ℕ} (G : Fin k → Fin k → (Fin q → ℝ) →L[ℝ] ℝ) (u : Fin q → ℝ) :
    dirMat G u = ∑ a, u a • dirMat G (Pi.single a 1) := by
  ext i l
  simp only [dirMat, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  conv_lhs => rw [show u = ∑ a, u a • Pi.single a (1 : ℝ) from by
    ext b; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp [map_smul]

end Gen

namespace CovData

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} (C : CovData m q N)

/-- **The log-likelihood along a ray**: if `Dₐ` are the partial derivatives of `Σₙ(·,η)` at `t₀u`
(`t ↦ Σₙ(t₀u + teₐ,η)` has derivative `Dₐ` at `0`) and `t ↦ Σₙ(tu,η)` has derivative `∑ₐuₐDₐ` at `t₀`, then
`t ↦ Lₙ(tu,η)(y)` has derivative `scₙ(t₀u,η)(y)·u` at `t₀`. -/
theorem hasDerivAt_logLik_ray (n : ℕ) (η : N) (u : Fin q → ℝ) (t₀ : ℝ) (D : Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hpart : ∀ a, HasDerivAt (fun t : ℝ => C.Sig n (t₀ • u + t • Pi.single a 1) η) (D a) 0)
    (hray : HasDerivAt (fun t : ℝ => C.Sig n (t • u) η) (∑ a, u a • D a) t₀) (y : EuclideanSpace ℝ (Fin (m n))) :
    HasDerivAt (fun t : ℝ => C.logLik n (t • u) η y) (C.scoreField n (t₀ • u) η y ⬝ᵥ u) t₀ := by
  have h := hasDerivAt_log_mvGaussianPDFReal hray (by simpa using C.Sig_pd n (t₀ • u) η) y
  have h2 := h.sub_const (Real.log (mvGaussianPDFReal (C.Sig n 0 C.η₀) y))
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [logLik]
    rw [Real.log_div (mvGaussianPDFReal_pos (C.Sig_pd n _ η) y).ne'
      (mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y).ne']
  · have hsc : ∀ a, C.scoreField n (t₀ • u) η y a =
        (quadForm ((C.Sig n (t₀ • u) η)⁻¹ * D a * (C.Sig n (t₀ • u) η)⁻¹) y -
          ((C.Sig n (t₀ • u) η)⁻¹ * D a).trace) / 2 := fun a =>
      C.scoreField_eq n (t₀ • u) η D hpart y a
    rw [show C.scoreField n (t₀ • u) η y ⬝ᵥ u = ∑ a, C.scoreField n (t₀ • u) η y a * u a from rfl]
    simp only [hsc, quadForm, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, dotProduct_sum, trace_sum,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, trace_smul, smul_eq_mul,
      sub_zero]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

end CovData

end MLEJets.Bridge
