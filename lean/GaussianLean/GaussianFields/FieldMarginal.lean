import GaussianLean.GaussianFields.Field

/-!
# Finite-dimensional marginals of the stationary Gaussian field

* `map_ofLp_multivariateGaussian_eq_gaussLaw`: on a finite index type, `N(0,S)` (read on `ι → ℝ`) is the Gaussian
  process law `gaussLaw` with kernel `(i,j) ↦ S i j`;
* `map_eval_gaussianField`: the values `(Y(xᵢ))ᵢ` of the stationary Gaussian field `gaussianField μ` at finitely many
  points have law `N(0,S)` whenever `Sᵢⱼ = K(xᵢ - xⱼ) = ∫cos⟨ω, xᵢ - xⱼ⟩dμ`.

No `sorry`, no `axiom`.
-/

open MeasureTheory ProbabilityTheory WithLp
open scoped InnerProductSpace

namespace GaussianLean

/-- A positive semidefinite matrix is a positive semidefinite kernel on its index type. -/
lemma isPSDKernel_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    IsPSDKernel (fun i j : ι => S i j) := fun I =>
  hS.submatrix (Subtype.val : I → ι)

/-- **`N(0,S)` is the Gaussian process law with kernel `S`** on a finite index type. -/
theorem map_ofLp_multivariateGaussian_eq_gaussLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map ofLp = gaussLaw (fun i j : ι => S i j) (isPSDKernel_of_posSemidef hS) := by
  have hm : Measurable (ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
  have : IsGaussian ((multivariateGaussian 0 S).map ofLp) := by
    rw [show (ofLp : EuclideanSpace ℝ ι → ι → ℝ) = ⇑(EuclideanSpace.equiv ι ℝ) from rfl]
    infer_instance
  apply eq_gaussLaw_of_covariance
  · refine ⟨fun I => ?_⟩
    let L : (ι → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x i := x i
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_pi fun i => continuous_apply _ }
    have h := (IsGaussian.hasGaussianLaw_id (μ := (multivariateGaussian 0 S).map ofLp)).map L
    exact h
  · intro t
    rw [integral_map hm.aemeasurable (measurable_pi_apply t).aestronglyMeasurable]
    have h := (measurePreserving_eval_multivariateGaussian hS (μ := 0) (i := t))
    rw [show (∫ y : EuclideanSpace ℝ ι, ofLp y t ∂(multivariateGaussian 0 S)) =
        ∫ x, x ∂((multivariateGaussian 0 S).map (fun y : EuclideanSpace ℝ ι => y t)) from
      (integral_map h.measurable.aemeasurable aestronglyMeasurable_id).symm, h.map_eq]
    simp
  · intro s t
    rw [covariance_map (measurable_pi_apply s).aestronglyMeasurable (measurable_pi_apply t).aestronglyMeasurable
      hm.aemeasurable]
    exact covariance_eval_multivariateGaussian hS s t

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- **Finite-dimensional marginals of the stationary field**: if `Sᵢⱼ = K(xᵢ - xⱼ)` (`K = spectralCov μ`) and `S` is
positive semidefinite, then `(Y(xᵢ))ᵢ ∼ N(0,S)` under `gaussianField μ`. -/
theorem map_eval_gaussianField {k : ℕ} (x : Fin k → E) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (hSx : ∀ i j, S i j = spectralCov μ (x i - x j)) :
    (gaussianField μ).map (fun ω i => ω (x i)) = (multivariateGaussian 0 S).map ofLp := by
  have hK : IsPSDKernel fun i j : Fin k => stationaryKernel μ (x i) (x j) := by
    have e : (fun i j : Fin k => stationaryKernel μ (x i) (x j)) = fun i j => S i j := by
      funext i j; rw [hSx]; rfl
    rw [e]; exact isPSDKernel_of_posSemidef hS
  rw [gaussianField, map_comp_gaussLaw _ x hK, map_ofLp_multivariateGaussian_eq_gaussLaw hS]
  congr 1
  · funext i j; rw [hSx]; rfl

end GaussianLean
