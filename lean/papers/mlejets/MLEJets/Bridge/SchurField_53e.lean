import Mathlib
import MLEJets.Bridge.HcoupContPath_53e
import GaussianLean.Quadrature.QuadratureError

/-!
# `‖Γ‖ ≤ C` for the concrete field: the Schur bound of `sec:quad`

Paper, `sec:quad`, after `quad-eq:sizes`: the matrix `Γ_{kℓ} = E(X_k conj X_ℓ)/(v_kv_ℓ)^{1/2}`, `k, ℓ ∈ 𝒦_N`, has
operator norm `‖Γ‖ ≤ C` uniformly in `N`, since `|Γ_{kℓ}| ≤ C_M(1+|k-ℓ|)^{-M}` (Lemma S2 of the companion paper,
`lem:loc`) and the Schur test. In the weighted form used by `lem:quadleak`:

* **`schur_pathCoeff_53e`**: there is `G ≥ 0` with `E|Σ_{k∈K} w_k conj X_k|² ≤ G Σ_{k∈K}|w_k|²v_k` for **every**
  finite set `K` of lattice frequencies and all complex `w`.

Ingredients: `E(X_k conj X_ℓ) = Σ_{kℓ}` (`covCoeff_eq` and the a.s. identity of pathwise and mean-square
coefficients), `v_k = Σ_{kk} > 0` (`specVar_pos_52s`), the row-sum bound of `lem:loc` on the lattice
(`specRowSum_le_52s`, `lattice_rowWeight_le_52s`), and the symmetric Schur argument (`sum_sum_sym_52y`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric
open scoped Topology ComplexConjugate InnerProductSpace

namespace MLEJets.QuadCoupR53e

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b

variable {d : ℕ} {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)]

/-- `E(X_k conj X_ℓ) = Σ_{kℓ}` for the pathwise coefficients. -/
lemma integral_pathCoeff_mul_conj_53e (heven : ∀ ω, f (-ω) = f ω) (hχi : Integrable χ volume)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) (L : ℝ) (k l : Fin d → ℤ) :
    ∫ ω, pathCoeff_52s volume χ Y' (freqPt L k) ω * conj (pathCoeff_52s volume χ Y' (freqPt L l) ω)
        ∂(gaussianField (specMeasure_52s f)) =
      specSigma_52s (specMeasure_52s f) volume χ (freqPt L) k l := by
  have hk := pathIntegral_ae_eq_fourierCoeff_of_continuous (specMeasure_52s f) volume hYcont hm hmod hχi (freqPt L k)
  have hl := pathIntegral_ae_eq_fourierCoeff_of_continuous (specMeasure_52s f) volume hYcont hm hmod hχi (freqPt L l)
  rw [specSigma_52s, ← covCoeff_eq (specMeasure_52s f) (ν := volume) (map_neg_specMeasure_52s heven) hχi]
  refine integral_congr_ae ?_
  filter_upwards [hk, hl] with ω h1 h2
  simp only [pathCoeff_52s]
  rw [h1, h2]

/-- **Schur bound `‖Γ‖ ≤ G`** for the pathwise coefficients on the lattice, uniformly over finite frequency sets. -/
theorem schur_pathCoeff_53e {c C β : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : 0 ≤ β) (hfm : Measurable f) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hχi : Integrable χ volume) (hχm : Measurable χ)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t) {L : ℝ} (hL : 0 < L) :
    ∃ G, 0 ≤ G ∧ ∀ (Ks : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℂ),
      ∫ ω, ‖∑ k ∈ Ks, w k * conj (pathCoeff_52s volume χ Y' (freqPt L k) ω)‖ ^ 2
          ∂(gaussianField (specMeasure_52s f)) ≤
        G * ∑ k ∈ Ks, ‖w k‖ ^ 2 * ∫ ω, ‖pathCoeff_52s volume χ Y' (freqPt L k) ω‖ ^ 2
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
  -- integrability of `conj X_k · X_ℓ`
  have hint : ∀ k l, Integrable (fun ω => conj (X k ω) * X l ω) P := fun k l => by
    refine (((hGC k).integrable_normSq.add (hGC l).integrable_normSq)).mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable (hXm k)).mul (hXm l))
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_conj, Pi.add_apply]
    nlinarith [sq_nonneg (‖X k ω‖ - ‖X l ω‖), norm_nonneg (X k ω), norm_nonneg (X l ω)]
  -- the row-sum bound of `lem:loc` on the lattice
  have hapos : 0 < 2 * π / L := by positivity
  obtain ⟨ρ, hρ⟩ := specRowSum_le_52s hc hlow hup hs hfm hχ hcs hχ0 (freqPt L) (M := (d : ℝ) + 1)
    (Z := 2 * latticeConst d (2 * π / L) ((d : ℝ) + 1)) (by positivity)
    (fun k T => lattice_rowWeight_le_52s hapos (by linarith) k T)
  have hρ0 : 0 ≤ ρ := by
    have := hρ ∅ 0
    simpa [specRowSum_52s] using this
  refine ⟨ρ, hρ0, fun Ks w => ?_⟩
  -- symmetric normalized correlations
  set q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k l => ‖Sg k l‖ / Real.sqrt (v k * v l) with hq
  have hSgsymm : ∀ k l, ‖Sg l k‖ = ‖Sg k l‖ := fun k l => by
    have h1 : conj (∫ ω, X k ω * conj (X l ω) ∂P) = ∫ ω, X l ω * conj (X k ω) ∂P := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [map_mul, Complex.conj_conj]
      exact mul_comm _ _
    rw [← hcov l k, ← hcov k l, ← h1, Complex.norm_conj]
  have hqsymm : ∀ k l, q l k = q k l := fun k l => by
    simp only [hq, hSgsymm, mul_comm (v l)]
  have hq0 : ∀ k l, 0 ≤ q k l := fun k l => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hrow : ∀ k, ∑ l ∈ Ks, q k l ≤ ρ := fun k => by
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hρ Ks k)
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (Real.sqrt_nonneg _)
  -- expansion of the second moment
  set S : (Freq d → ℝ) → ℂ := fun ω => ∑ k ∈ Ks, w k * conj (X k ω)
  have hpt : ∀ ω, ((‖S ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Ks, ∑ l ∈ Ks, w k * conj (w l) * (conj (X k ω) * X l ω) := fun ω => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [S, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hexp : ((∫ ω, ‖S ω‖ ^ 2 ∂P : ℝ) : ℂ) = ∑ k ∈ Ks, ∑ l ∈ Ks, w k * conj (w l) * conj (Sg k l) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : ∫ ω, conj (X k ω) * X l ω ∂P = conj (∫ ω, X k ω * conj (X l ω) ∂P) := by
      rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [map_mul, Complex.conj_conj])
    rw [integral_const_mul, h2, hcov]
  -- the bound
  set A : (Fin d → ℤ) → ℝ := fun k => ‖w k‖ * Real.sqrt (v k)
  have hterm : ∀ k l, ‖w k‖ * ‖w l‖ * ‖Sg k l‖ ≤ (A k ^ 2 * q k l + A l ^ 2 * q l k) / 2 := fun k l => by
    have hvk := hvpos k
    have hvl := hvpos l
    have hsq : Real.sqrt (v k * v l) = Real.sqrt (v k) * Real.sqrt (v l) := Real.sqrt_mul hvk.le _
    have hsp : 0 < Real.sqrt (v k * v l) := Real.sqrt_pos.2 (mul_pos hvk hvl)
    have hSq : ‖Sg k l‖ = q k l * (Real.sqrt (v k) * Real.sqrt (v l)) := by
      simp only [hq]; rw [← hsq, div_mul_cancel₀ _ hsp.ne']
    rw [hqsymm k l, hSq]
    have hAm : ‖w k‖ * ‖w l‖ * (q k l * (Real.sqrt (v k) * Real.sqrt (v l))) = A k * A l * q k l := by
      simp only [A]; ring
    rw [hAm]
    nlinarith [mul_nonneg (sq_nonneg (A k - A l)) (hq0 k l)]
  have hre : ∫ ω, ‖S ω‖ ^ 2 ∂P ≤ ∑ k ∈ Ks, ∑ l ∈ Ks, ‖w k‖ * ‖w l‖ * ‖Sg k l‖ := by
    have h1 : ∫ ω, ‖S ω‖ ^ 2 ∂P = (∑ k ∈ Ks, ∑ l ∈ Ks, w k * conj (w l) * conj (Sg k l)).re := by
      rw [← hexp, Complex.ofReal_re]
    rw [h1]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => le_of_eq ?_)))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  calc ∫ ω, ‖S ω‖ ^ 2 ∂P ≤ ∑ k ∈ Ks, ∑ l ∈ Ks, ‖w k‖ * ‖w l‖ * ‖Sg k l‖ := hre
    _ ≤ ∑ k ∈ Ks, ∑ l ∈ Ks, (A k ^ 2 * q k l + A l ^ 2 * q l k) / 2 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm k l
    _ = ∑ k ∈ Ks, A k ^ 2 * ∑ l ∈ Ks, q k l := MLEJets.ContPathBridgeR52y.sum_sum_sym_52y Ks A q
    _ ≤ ∑ k ∈ Ks, A k ^ 2 * ρ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (sq_nonneg _)
    _ = ρ * ∑ k ∈ Ks, ‖w k‖ ^ 2 * ∫ ω, ‖X k ω‖ ^ 2 ∂P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [A, hv k, mul_pow, Real.sq_sqrt (hvpos k).le]
        ring

end MLEJets.QuadCoupR53e
