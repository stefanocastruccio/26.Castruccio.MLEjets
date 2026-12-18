import Mathlib
import AsymptoticStats.CLT.GaussianQuadForms
import AsymptoticStats.CLT.FourthPowerTrace
/-!
# Joint CLT for finitely many Gaussian quadratic forms (paper: Lemma `lem:qf` as used in `thm:clt`)

`ξ_N ~ N(0, S_N)`, symmetric `M_{N,1}, …, M_{N,K}`. If `2 tr(M_{N,k} S_N M_{N,l} S_N) → C_{kl}` for all
`k, l` and `tr((M_{N,k} S_N)⁴) → 0` for each `k`, then the vector of centred forms
`(ξ_Nᵀ M_{N,k} ξ_N - E ξ_Nᵀ M_{N,k} ξ_N)_k ⇒ N(0, C)` (`tendstoInDistribution_quadForm_vector`).

Proof: Cramér–Wold (`tendstoInDistribution_of_inner'`, a version of Mathlib's
`TendstoInDistribution.of_inner` allowing a different probability space for each `N`): a linear
combination `∑ₖ tₖ (quadratic form k)` is the quadratic form of `∑ₖ tₖ M_{N,k}`, whose fourth-power trace
tends to `0` by `tendsto_trace_pow_four_sum`; then the scalar theorem `tendstoInDistribution_quadForm_trace`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Real Topology NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace AsymptoticStats

open GaussianLean

section CramerWold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Cramér–Wold** for a sequence of random vectors defined on varying probability spaces. -/
theorem tendstoInDistribution_of_inner' {X : (n : ℕ) → Ω n → E} {X' : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hX' : AEMeasurable X' P')
    (h : ∀ t, TendstoInDistribution (fun n ω => ⟪X n ω, t⟫) atTop (fun ω => ⟪X' ω, t⟫) P P') :
    TendstoInDistribution X atTop X' P P' := by
  refine .of_tendsto_charFun hX hX' fun t ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one hX']
  refine (h t).tendsto_charFun 1 |>.congr fun n ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one (hX n)]

end CramerWold

variable {n : ℕ}

lemma quadForm_sum_smul {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (M : ι → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (∑ k ∈ s, t k • M k) x = ∑ k ∈ s, t k * quadForm (M k) x := by
  simp only [quadForm, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]

/-- `E[quadForm M ξ] = tr(MS)` when `ξ ~ N(0,S)`. -/
lemma integral_quadForm_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : HasLaw ξ (multivariateGaussian 0 S) P) :
    P[fun ω => quadForm M (ξ ω)] = (M * S).trace := by
  rw [show (fun ω => quadForm M (ξ ω)) = quadForm M ∘ ξ from rfl,
    hξ.integral_comp (continuous_quadForm M).aestronglyMeasurable, integral_quadForm _ _ hS hM]

/-- `tr((MS)⁴) = tr((S^{1/2} M S^{1/2})⁴)`. -/
lemma trace_pow_four_eq_sqrt (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    ((M * S) ^ 4).trace = ((CFC.sqrt S * M * CFC.sqrt S) ^ 4).trace := by
  have hA := isHermitian_mul_mul_of_symm (CFC.sqrt S) M (transpose_cfcSqrt S) hM
  have hR : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
    rw [transpose_cfcSqrt]; exact CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have h1 := (map_quadForm_sub_eq_eigen S M (CFC.sqrt S) _ hA hR (by rw [transpose_cfcSqrt])).2 4
  have h2 := (map_quadForm_sub_eq_eigen 1 (CFC.sqrt S * M * CFC.sqrt S) 1 _ hA (by simp)
    (by simp)).2 4
  rw [← h1, h2, Matrix.mul_one]

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Joint CLT for Gaussian quadratic forms.** `ξ_N ~ N(0, S_N)` in `ℝ^{d_N}`, `S_N` positive
semidefinite, `M_{N,k}` symmetric (`k < K`). If `2 tr(M_{N,k} S_N M_{N,l} S_N) → C k l` for all `k, l`
(with `C` positive semidefinite) and `tr((M_{N,k} S_N)⁴) → 0` for each `k`, then the vector
`(ξ_Nᵀ M_{N,k} ξ_N - E ξ_Nᵀ M_{N,k} ξ_N)_{k < K}` converges in distribution to `N(0, C)`. -/
theorem tendstoInDistribution_quadForm_vector (d : ℕ → ℕ) {K : ℕ}
    (S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ)
    (M : (N : ℕ) → Fin K → Matrix (Fin (d N)) (Fin (d N)) ℝ)
    (hS : ∀ N, (S N).PosSemidef) (hM : ∀ N k, (M N k)ᵀ = M N k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    (C : Matrix (Fin K) (Fin K) ℝ) (hC : C.PosSemidef)
    (hcov : ∀ k l, Tendsto (fun N => 2 * (M N k * S N * M N l * S N).trace) atTop (𝓝 (C k l)))
    (h4 : ∀ k, Tendsto (fun N => ((M N k * S N) ^ 4).trace) atTop (𝓝 0))
    {Y : Ω' → EuclideanSpace ℝ (Fin K)} (hY : HasLaw Y (multivariateGaussian 0 C) P') :
    TendstoInDistribution
      (fun N ω => WithLp.toLp 2
        (fun k => quadForm (M N k) (ξ N ω) - (P N)[fun ω => quadForm (M N k) (ξ N ω)]))
      atTop Y P P' := by
  have hqm : ∀ N k, AEMeasurable (fun ω => quadForm (M N k) (ξ N ω)) (P N) := fun N k =>
    (continuous_quadForm (M N k)).measurable.comp_aemeasurable (hξ N).aemeasurable
  refine tendstoInDistribution_of_inner' (fun N => ?_) hY.aemeasurable fun t => ?_
  · refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable ?_
    exact AEMeasurable.of_eval fun k => (hqm N k).sub_const _
  set Mt : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ := fun N => ∑ k, t k • M N k with hMt
  have hMts : ∀ N, (Mt N)ᵀ = Mt N := fun N => by
    rw [hMt, transpose_sum]; exact Finset.sum_congr rfl fun k _ => by rw [transpose_smul, hM]
  have hE : ∀ N k, (P N)[fun ω => quadForm (M N k) (ξ N ω)] = (M N k * S N).trace := fun N k =>
    integral_quadForm_of_hasLaw _ _ (hS N) (hM N k) (hξ N)
  have key : (fun N ω => ⟪WithLp.toLp 2
        (fun k => quadForm (M N k) (ξ N ω) - (P N)[fun ω => quadForm (M N k) (ξ N ω)]), t⟫) =
      fun N ω => quadForm (Mt N) (ξ N ω) - (P N)[fun ω => quadForm (Mt N) (ξ N ω)] := by
    funext N ω
    rw [integral_quadForm_of_hasLaw _ _ (hS N) (hMts N) (hξ N), hMt, quadForm_sum_smul,
      Finset.sum_mul, trace_sum, ← Finset.sum_sub_distrib]
    simp only [hE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_mul, trace_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  have hY' : HasLaw (fun ω => ⟪Y ω, t⟫) (gaussianReal 0 (t ⬝ᵥ C *ᵥ t).toNNReal) P' := by
    have := hY.inner_multivariateGaussian hC t
    simp only [inner_zero_right] at this
    simpa only [real_inner_comm] using this
  refine tendstoInDistribution_quadForm_trace d S Mt hS hMts ξ hξ ?_ ?_ hY'
  · rw [Real.coe_toNNReal _ (by simpa using hC.dotProduct_mulVec_nonneg t.ofLp)]
    have hexp : ∀ N, 2 * (Mt N * S N * Mt N * S N).trace =
        ∑ k, ∑ l, t k * t l * (2 * (M N k * S N * M N l * S N).trace) := by
      intro N
      simp only [hMt, Finset.sum_mul, Finset.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul,
        trace_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexp]
    have hlim : t ⬝ᵥ C *ᵥ t = ∑ k, ∑ l, t k * t l * C k l := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hlim]
    exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      (hcov k l).const_mul _
  · have hsq : ∀ N, ((Mt N * S N) ^ 4).trace =
        ((∑ k, t k • (CFC.sqrt (S N) * M N k * CFC.sqrt (S N))) ^ 4).trace := by
      intro N
      rw [trace_pow_four_eq_sqrt _ _ (hS N) (hMts N), hMt]
      congr 3
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp_rw [hsq]
    refine tendsto_trace_pow_four_sum Finset.univ d
      (fun N k => CFC.sqrt (S N) * M N k * CFC.sqrt (S N))
      (fun N k => isHermitian_mul_mul_of_symm _ _ (transpose_cfcSqrt _) (hM N k)) (fun k => t k)
      fun k _ => ?_
    simp_rw [← trace_pow_four_eq_sqrt _ _ (hS _) (hM _ k)]
    exact h4 k

end AsymptoticStats

/-! Old names: these results lived in namespace `GaussianLean` (modules `GaussianLean.Asymptotics.*`,
`GaussianLean.CLT.*`) until the December 2026 consolidation; the aliases below keep `open GaussianLean` callers
working (see `DEPRECATED.md`). -/
namespace GaussianLean
export AsymptoticStats (
  tendstoInDistribution_of_inner' quadForm_sum_smul integral_quadForm_of_hasLaw trace_pow_four_eq_sqrt
  tendstoInDistribution_quadForm_vector)
end GaussianLean
