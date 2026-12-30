import Mathlib
import GaussianLean.GaussianFields.FieldMarginal
import GaussianLean.GaussianFields.L2Gaussian
import GaussianLean.PeriodogramRegression.Normality

/-!
# Finite Gaussian vectors from their covariances, and coefficient vectors

Two general tools for reducing a statement about complex Gaussian coefficients `X_k` (for instance the localized
Fourier coefficients `X_k = ∫ χ(t) e^{-ik·t} Y(t) dt` of a continuously observed field) to the finite-vector
setting of `GaussianLean/PeriodogramRegression` (data `ξ ~ N(0, S)`, coefficients `X_k = ∑_t w_k(t) ξ_t`):

* `hasLaw_multivariateGaussian_52s`: a real random vector `ξ : Ω → (Fin n → ℝ)` with a Gaussian law and centered
  coordinates has law `N(0, S)` with `S_{ij} = E[ξ_i ξ_j]` (`secondMoment_52s`), which is positive semidefinite
  (`secondMoment_posSemidef_52s`, a Gram matrix in `L²(P)`);
* `coefCov_secondMoment_52s`, `coefPCov_secondMoment_52s`: for such `ξ`, the library's covariance and
  pseudo-covariance of `X = ∑_t w_t ξ_t` are the true ones, `coefCov S w w' = E[X conj X']`,
  `coefPCov S w w' = E[X X']`;
* the **coefficient vector** of finitely many complex random variables `X_k`, `k ∈ K`: `coefData_52s K X`
  lists `(Re X_k, Im X_k)` (indexed by `Fin (#(K × Bool))`), and the selection weights `selW_52s K k` recover
  `X_k = coefVal (selW_52s K k) (coefData_52s K X)` (`coefVal_selW_52s`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Matrix WithLp Complex
open scoped InnerProductSpace ComplexConjugate

namespace GaussianLean.ContPathR52s

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The second-moment matrix `S_{ij} = E[ξ_i ξ_j]` of a real random vector. -/
noncomputable def secondMoment_52s (P : Measure Ω) {n : ℕ} (ξ : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ ω, ξ ω i * ξ ω j ∂P

variable [IsProbabilityMeasure P]

/-- The second-moment matrix of a square-integrable vector is a Gram matrix in `L²(P)`, hence positive
semidefinite. -/
theorem secondMoment_posSemidef_52s {n : ℕ} {ξ : Ω → Fin n → ℝ} (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P) :
    (secondMoment_52s P ξ).PosSemidef := by
  have e : secondMoment_52s P ξ = Matrix.gram ℝ (fun i => (hξ i).toLp) := by
    ext i j
    simp only [secondMoment_52s, Matrix.gram_apply]
    rw [← integral_mul_eq_inner]
    refine integral_congr_ae ?_
    filter_upwards [(hξ i).coeFn_toLp, (hξ j).coeFn_toLp] with ω h1 h2
    rw [h1, h2]
  rw [e]
  exact Matrix.posSemidef_gram ℝ _

/-- **A centered Gaussian vector has law `N(0, S)`, `S` its second-moment (= covariance) matrix.** -/
theorem hasLaw_multivariateGaussian_52s {n : ℕ} {ξ : Ω → Fin n → ℝ} (hξ : HasGaussianLaw ξ P)
    (hc : ∀ i, ∫ ω, ξ ω i ∂P = 0) :
    HasLaw (fun ω => toLp 2 (ξ ω)) (multivariateGaussian 0 (secondMoment_52s P ξ)) P := by
  have hev : ∀ i, HasGaussianLaw (fun ω => ξ ω i) P := fun i => hξ.eval i
  have hmem : ∀ i, MemLp (fun ω => ξ ω i) 2 P := fun i => (hev i).memLp_two
  have hS := secondMoment_posSemidef_52s hmem
  have hmeas : AEMeasurable ξ P := hξ.aemeasurable
  have hQ : IsGaussian (P.map ξ) := hξ.isGaussian_map
  have hlaw : P.map ξ = gaussLaw (fun i j : Fin n => secondMoment_52s P ξ i j) (isPSDKernel_of_posSemidef hS) := by
    apply eq_gaussLaw_of_covariance
    · refine ⟨fun I => ?_⟩
      let L : (Fin n → ℝ) →L[ℝ] (I → ℝ) :=
        { toFun x i := x i
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          cont := continuous_pi fun i => continuous_apply _ }
      exact (IsGaussian.hasGaussianLaw_id (μ := P.map ξ)).map L
    · intro t
      rw [integral_map hmeas (measurable_pi_apply t).aestronglyMeasurable]
      exact hc t
    · intro s t
      rw [covariance_map (measurable_pi_apply s).aestronglyMeasurable
        (measurable_pi_apply t).aestronglyMeasurable hmeas]
      show cov[fun ω => ξ ω s, fun ω => ξ ω t; P] = secondMoment_52s P ξ s t
      rw [covariance_eq_sub (hmem s) (hmem t), hc s, hc t, mul_zero, sub_zero]
      rfl
  refine ⟨(PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hmeas, ?_⟩
  have hm2 : Measurable (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := (PiLp.continuous_toLp 2 _).measurable
  have hcomp : (fun ω => toLp 2 (ξ ω)) = (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘ ξ := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hm2.aemeasurable hmeas, hlaw,
    ← map_ofLp_multivariateGaussian_eq_gaussLaw hS,
    Measure.map_map hm2 (PiLp.continuous_ofLp 2 _).measurable]
  have : (toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ∘ ofLp = id := by funext x; simp
  rw [this, Measure.map_id]

/-! ### Covariances of linear coefficients -/

omit [IsProbabilityMeasure P] in
lemma integrable_mul_of_memLp_52s {n : ℕ} {ξ : Ω → Fin n → ℝ} (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (i j : Fin n) : Integrable (fun ω => ξ ω i * ξ ω j) P :=
  (hξ i).integrable_mul (hξ j)

omit [IsProbabilityMeasure P] in
/-- `coefCov S w w' = E[X conj X']` for `X = ∑_t w_t ξ_t`, `X' = ∑_t w'_t ξ_t`, `S = E[ξ ξᵀ]`. -/
theorem coefCov_secondMoment_52s {n : ℕ} {ξ : Ω → Fin n → ℝ} (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (w w' : Fin n → ℂ) :
    coefCov (secondMoment_52s P ξ) w w' = ∫ ω, coefVal w (ξ ω) * conj (coefVal w' (ξ ω)) ∂P := by
  have hint := integrable_mul_of_memLp_52s hξ
  have hexp : ∀ ω, coefVal w (ξ ω) * conj (coefVal w' (ξ ω)) =
      ∑ t, ∑ u, w t * conj (w' u) * ((ξ ω t * ξ ω u : ℝ) : ℂ) := by
    intro ω
    rw [coefVal, coefVal, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [map_mul, conj_ofReal]
    push_cast; ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_const_mul, integral_complex_ofReal]
      rfl
    · exact fun u _ => ((hint t u).ofReal (𝕜 := ℂ)).const_mul _
  · exact fun t _ => integrable_finsetSum _ fun u _ => ((hint t u).ofReal (𝕜 := ℂ)).const_mul _

omit [IsProbabilityMeasure P] in
/-- `coefPCov S w w' = E[X X']`. -/
theorem coefPCov_secondMoment_52s {n : ℕ} {ξ : Ω → Fin n → ℝ} (hξ : ∀ i, MemLp (fun ω => ξ ω i) 2 P)
    (w w' : Fin n → ℂ) :
    coefPCov (secondMoment_52s P ξ) w w' = ∫ ω, coefVal w (ξ ω) * coefVal w' (ξ ω) ∂P := by
  have hint := integrable_mul_of_memLp_52s hξ
  have hexp : ∀ ω, coefVal w (ξ ω) * coefVal w' (ξ ω) =
      ∑ t, ∑ u, w t * w' u * ((ξ ω t * ξ ω u : ℝ) : ℂ) := by
    intro ω
    rw [coefVal, coefVal, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
    push_cast; ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_const_mul, integral_complex_ofReal]
      rfl
    · exact fun u _ => ((hint t u).ofReal (𝕜 := ℂ)).const_mul _
  · exact fun t _ => integrable_finsetSum _ fun u _ => ((hint t u).ofReal (𝕜 := ℂ)).const_mul _

/-! ### The coefficient vector of finitely many complex random variables -/

variable {ι : Type*}

/-- Dimension `#(K × Bool) = 2#K` of the coefficient vector. -/
noncomputable def coefDim_52s (K : Finset ι) : ℕ := Fintype.card (K × Bool)

/-- Indexing of the coefficient vector: `i ↦ (k, true)` is `Re X_k`, `i ↦ (k, false)` is `Im X_k`. -/
noncomputable def coefIdx_52s (K : Finset ι) : Fin (coefDim_52s K) ≃ K × Bool := (Fintype.equivFin _).symm

/-- The real data vector `(Re X_k, Im X_k)_{k ∈ K}` of complex random variables `X_k`. -/
noncomputable def coefData_52s (K : Finset ι) (X : ι → Ω → ℂ) (ω : Ω) : Fin (coefDim_52s K) → ℝ :=
  fun i => if (coefIdx_52s K i).2 then (X (coefIdx_52s K i).1 ω).re else (X (coefIdx_52s K i).1 ω).im

/-- Selection weights: `coefVal (selW_52s K k) = Re X_k + i Im X_k`. -/
noncomputable def selW_52s [DecidableEq ι] (K : Finset ι) (k : ι) : Fin (coefDim_52s K) → ℂ :=
  fun i => if ((coefIdx_52s K i).1 : ι) = k then (if (coefIdx_52s K i).2 then 1 else I) else 0

/-- **The selection weights recover the coefficients**: `∑_i (selW_52s K k)_i ξ_i = X_k` for `k ∈ K`. -/
theorem coefVal_selW_52s [DecidableEq ι] {K : Finset ι} {k : ι} (hk : k ∈ K) (X : ι → Ω → ℂ) (ω : Ω) :
    coefVal (selW_52s K k) (coefData_52s K X ω) = X k ω := by
  let G : K × Bool → ℂ := fun p => (if (p.1 : ι) = k then (if p.2 then 1 else I) else 0) *
    ((if p.2 then (X p.1 ω).re else (X p.1 ω).im : ℝ) : ℂ)
  have h1 : coefVal (selW_52s K k) (coefData_52s K X ω) = ∑ i, G (coefIdx_52s K i) := rfl
  rw [h1, Equiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single ⟨k, hk⟩]
  · simp only [G, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    simp [Complex.re_add_im, mul_comm I]
  · intro q _ hq
    have hq' : (q : ι) ≠ k := fun h => hq (Subtype.ext h)
    simp [G, hq']
  · intro h; exact absurd (Finset.mem_univ _) h

omit [IsProbabilityMeasure P] in
/-- Reindexing a Gaussian vector `(Re X_k, Im X_k)_{(k, b) ∈ K × Bool}` to `Fin (coefDim_52s K)`. -/
theorem hasGaussianLaw_coefData_52s {K : Finset ι} {X : ι → Ω → ℂ}
    (hX : HasGaussianLaw (fun ω (p : K × Bool) => if p.2 then (X p.1 ω).re else (X p.1 ω).im) P) :
    HasGaussianLaw (coefData_52s K X) P := by
  let L : (K × Bool → ℝ) →L[ℝ] (Fin (coefDim_52s K) → ℝ) :=
    { toFun v i := v (coefIdx_52s K i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_pi fun i => continuous_apply _ }
  exact hX.map L

end GaussianLean.ContPathR52s
