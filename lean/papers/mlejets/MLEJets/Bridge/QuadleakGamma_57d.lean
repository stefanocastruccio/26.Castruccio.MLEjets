import Mathlib
import MLEJets.Bridge.SchurField_53e
import GaussianLean.Matrices.SchurOpNorm

/-!
# The matrix `Γ` of `sec:quad` and its operator norm

`Γ_{kℓ} = E(X_k conj X_ℓ)/(v_kv_ℓ)^{1/2}`, `v_k = E|X_k|²`, with the `ℓ²` operator norm.

* `corrMat_57d`: the matrix; `weighted_le_corrMat_57d`: `E|Σ_k w_k conj X_k|² ≤ ‖Γ‖ Σ_k |w_k|²v_k`;
* `gammaQ_57d`: `Γ` for the coefficients `X_k` of the paper on a finite set of lattice frequencies;
* **`norm_gammaQ_le_57d`**: `‖Γ‖ ≤ C` uniformly over the finite sets (Schur test).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric
open scoped Topology ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace MLEJets.QuadleakR57d

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.QuadCoupR53e

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : Type*} [Fintype K] [DecidableEq K]

/-- The correlation matrix `Γ_{kℓ} = E(X_k conj X_ℓ)/(v_kv_ℓ)^{1/2}`, `v_k = E|X_k|²`. -/
noncomputable def corrMat_57d (P : Measure Ω) (X : K → Ω → ℂ) : Matrix K K ℂ := fun k l =>
  (∫ ω, X k ω * conj (X l ω) ∂P) / ((Real.sqrt ((∫ ω, ‖X k ω‖ ^ 2 ∂P) * ∫ ω, ‖X l ω‖ ^ 2 ∂P) : ℝ) : ℂ)

/-- `|Σ_{kℓ} conj(y_k) A_{kℓ} y_ℓ| ≤ ‖A‖ Σ|y_k|²`. -/
lemma norm_quad_le_57d (A : Matrix K K ℂ) (y : K → ℂ) :
    ‖∑ k, ∑ l, conj (y k) * A k l * y l‖ ≤ ‖A‖ * ∑ k, ‖y k‖ ^ 2 := by
  have h1 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 y : EuclideanSpace ℂ K)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ K) (WithLp.toLp 2 (A.mulVec y))
  have e1 : ⟪(WithLp.toLp 2 y : EuclideanSpace ℂ K), WithLp.toLp 2 (A.mulVec y)⟫_ℂ =
      ∑ k, ∑ l, conj (y k) * A k l * y l := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ K)‖ ^ 2 = ∑ k, ‖y k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [← e1, ← e2]
  calc _ ≤ _ := h2
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ K)‖ * (‖A‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ K)‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = _ := by ring

/-- **`E|Σ_k w_k conj X_k|² ≤ ‖Γ‖ Σ_k |w_k|²v_k`.** -/
theorem weighted_le_corrMat_57d {X : K → Ω → ℂ} (hX : ∀ k, MemLp (X k) 2 P)
    (hv : ∀ k, 0 < ∫ ω, ‖X k ω‖ ^ 2 ∂P) (w : K → ℂ) :
    ∫ ω, ‖∑ k, w k * conj (X k ω)‖ ^ 2 ∂P ≤ ‖corrMat_57d P X‖ * ∑ k, ‖w k‖ ^ 2 * ∫ ω, ‖X k ω‖ ^ 2 ∂P := by
  set v : K → ℝ := fun k => ∫ ω, ‖X k ω‖ ^ 2 ∂P with hvdef
  have hXc : ∀ k, MemLp (fun ω => conj (X k ω)) 2 P := fun k =>
    (hX k).congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable (hX k).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simp)
  have hint : ∀ k l, Integrable (fun ω => X k ω * conj (X l ω)) P := fun k l => (hX k).integrable_mul (hXc l)
  set y : K → ℂ := fun k => w k * ((Real.sqrt (v k) : ℝ) : ℂ)
  have hpt : ∀ ω, ((‖∑ k, w k * conj (X k ω)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k, ∑ l, conj (w k) * w l * (X k ω * conj (X l ω)) := fun ω => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    simp only [map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hexp : ((∫ ω, ‖∑ k, w k * conj (X k ω)‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∑ k, ∑ l, conj (y k) * corrMat_57d P X k l * y l := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
    have h1 : ((Real.sqrt (v k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hv k)).ne'
    have h2 : ((Real.sqrt (v l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (hv l)).ne'
    have h3 : corrMat_57d P X k l = (∫ ω, X k ω * conj (X l ω) ∂P) /
        (((Real.sqrt (v k) : ℝ) : ℂ) * ((Real.sqrt (v l) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hv k).le]; rfl
    rw [h3]
    simp only [y, map_mul, Complex.conj_ofReal]
    field_simp
  have hb := norm_quad_le_57d (corrMat_57d P X) y
  rw [← hexp, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hb
  refine hb.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [y, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (hv k).le]

end Abstract

section Field

variable {d : ℕ} {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)]

/-- The paper's matrix `Γ_{kℓ} = E(X_k conj X_ℓ)/(v_kv_ℓ)^{1/2}`, `k, ℓ` in a finite set of lattice frequencies. -/
noncomputable def gammaQ_57d (f χ : Freq d → ℝ) [IsFiniteMeasure (specMeasure_52s f)] (Y' : Freq d → (Freq d → ℝ) → ℝ)
    (L : ℝ) (Ks : Finset (Fin d → ℤ)) : Matrix Ks Ks ℂ :=
  corrMat_57d (gaussianField (specMeasure_52s f)) fun (k : Ks) ω => pathCoeff_52s volume χ Y' (freqPt L k.1) ω

/-- **`‖Γ‖ ≤ C` uniformly over finite sets of lattice frequencies, and the weighted form.** -/
theorem norm_gammaQ_le_57d {c C β : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : 0 ≤ β) (hfm : Measurable f) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hχi : Integrable χ volume) (hχm : Measurable χ)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) {L : ℝ} (hL : 0 < L) :
    (∃ G, 0 ≤ G ∧ ∀ Ks : Finset (Fin d → ℤ), ‖gammaQ_57d f χ Y' L Ks‖ ≤ G) ∧
    ∀ (Ks : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ),
      ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω)‖ ^ 2
          ∂(gaussianField (specMeasure_52s f)) ≤
        ‖gammaQ_57d f χ Y' L Ks‖ * ∑ k ∈ Ks, ‖w k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω‖ ^ 2
          ∂(gaussianField (specMeasure_52s f)) := by
  set P := gaussianField (specMeasure_52s f)
  set X : (Fin d → ℤ) → (Freq d → ℝ) → ℂ := fun k ω => pathCoeff_52s volume χ Y' (freqPt L k) ω with hXdef
  set Sg := specSigma_52s (specMeasure_52s f) volume χ (freqPt L) with hSg
  set v : (Fin d → ℤ) → ℝ := fun k => specVar_52s Sg k with hvdef
  have hs : 0 ≤ 2 * β := by linarith
  have hv : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂P = v k := fun k => by
    rw [integral_norm_sq_pathCoeff_53e hc hlow hup hβ hfm heven hχ hcs hχi hYcont hm hmod k,
      ← specVar_eq_locVar'_52s hc hlow hup hs hfm hχ hcs (freqPt L) k]
  have hvpos : ∀ k, 0 < v k := fun k => specVar_pos_52s hc hlow hup hs hfm hχ hcs hχ0 (freqPt L) k
  have hcov : ∀ k l, ∫ ω, X k ω * conj (X l ω) ∂P = Sg k l := fun k l =>
    integral_pathCoeff_mul_conj_53e heven hχi hYcont hm hmod L k l
  have hY := (⟨hYcont, hm, hmod⟩ : IsContMod (specMeasure_52s f) Y')
  have hGC : ∀ k, GaussC (specMeasure_52s f) (X k) := fun k => hY.gaussC_pathX hχi (freqPt L k)
  have hXm : ∀ k, AEStronglyMeasurable (X k) P := fun k =>
    (stronglyMeasurable_pathCoeff_53e hYcont hm hχm (freqPt L k)).aestronglyMeasurable
  have hXL : ∀ k, MemLp (X k) 2 P := fun k =>
    (memLp_two_iff_integrable_sq_norm (hXm k)).2 (hGC k).integrable_normSq
  refine ⟨?_, fun Ks w => ?_⟩
  · have hapos : 0 < 2 * π / L := by positivity
    obtain ⟨ρ, hρ⟩ := specRowSum_le_52s hc hlow hup hs hfm hχ hcs hχ0 (freqPt L) (M := (d : ℝ) + 1)
      (Z := 2 * latticeConst d (2 * π / L) ((d : ℝ) + 1)) (by positivity)
      (fun k T => lattice_rowWeight_le_52s hapos (by linarith) k T)
    have hρ0 : 0 ≤ ρ := by
      have := hρ ∅ 0
      simpa [specRowSum_52s] using this
    refine ⟨ρ, hρ0, fun Ks => ?_⟩
    set q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => ‖Sg k l‖ / Real.sqrt (v k * v l) with hq
    have hSgsymm : ∀ k l, ‖Sg l k‖ = ‖Sg k l‖ := fun k l => by
      have h1 : conj (∫ ω, X k ω * conj (X l ω) ∂P) = ∫ ω, X l ω * conj (X k ω) ∂P := by
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [map_mul, Complex.conj_conj]
        exact mul_comm _ _
      rw [← hcov l k, ← hcov k l, ← h1, Complex.norm_conj]
    refine l2_opNorm_le_of_sym_rowsum _ (fun k l : Ks => q k.1 l.1) hρ0 (fun k l => le_of_eq ?_) (fun k l => ?_)
      fun k => ?_
    · change ‖(∫ ω, X k.1 ω * conj (X l.1 ω) ∂P) / ((Real.sqrt ((∫ ω, ‖X k.1 ω‖ ^ 2 ∂P) *
        ∫ ω, ‖X l.1 ω‖ ^ 2 ∂P) : ℝ) : ℂ)‖ = _
      rw [hcov, hv, hv, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    · simp only [hq, hSgsymm k.1 l.1, mul_comm (v k.1)]
    · rw [Finset.sum_coe_sort Ks fun l => q k.1 l]
      refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hρ Ks k.1)
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (Real.sqrt_nonneg _)
  · have h := weighted_le_corrMat_57d (P := P) (X := fun k : Ks => X k.1) (fun k => hXL k.1)
      (fun k => by rw [hv]; exact hvpos _) (fun k => w k.1)
    rw [Finset.sum_coe_sort Ks fun k => ‖w k‖ ^ 2 * ∫ ω, ‖X k ω‖ ^ 2 ∂P] at h
    have e : ∀ ω, ∑ k : Ks, w k.1 * conj (X k.1 ω) = ∑ k ∈ Ks, w k * conj (X k ω) := fun ω =>
      Finset.sum_coe_sort Ks fun k => w k * conj (X k ω)
    simp_rw [e] at h
    exact h

end Field

end MLEJets.QuadleakR57d
