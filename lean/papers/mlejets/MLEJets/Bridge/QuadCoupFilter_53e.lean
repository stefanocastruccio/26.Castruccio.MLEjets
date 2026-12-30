import Mathlib
import AsymptoticStats.QuadratureCoupling
import AsymptoticStats.Rates.StochasticOrder
import MLEJets.Bridge.CorQuadContPath_53b

/-!
# `lem:quadcoup` along the paper's filter, and its form for the concrete regressors

The library's `AsymptoticStats.quadcoup` is indexed by `N : ℕ`, needs every pointwise hypothesis for **all** `N`
(in particular `D_{N,ii} > 0`, which fails for small `N`), and concludes coordinatewise `ConvP`. The hypothesis
`hcoup` of `prop_quad_a_*`/`cor_quad_a_*` is a statement along an arbitrary countably generated filter `l`
(`h → 0⁺`, `N = h^{-a}`) for the vector `D_N^{1/2}(μ̂^T - μ̂)`. Here:

* **`quadcoup_filter_53e`**: `lem:quadcoup` along a countably generated filter, with every pointwise hypothesis
  required only **eventually** (sequential characterization of the limit, and an index shift along each
  sequence);
* `tendstoInProb_euclidean_of_coord_53e`: coordinatewise convergence in probability gives convergence of the
  vector in `EuclideanSpace ℝ (Fin m)`;
* `quadGram_subtype_53e`, `quadEst_subtype_53e`: `quadGram`/`quadEst` over the subtype `↥K` are `gramOn`/
  `contEst_52s` over the finset `K` (the library's two encodings of the same estimator);
* **`hcoup_of_quadcoup_53e`**: for the regressors of any finite frequency sets `K_i`, the conclusion of
  `lem:quadcoup` in the vector form `TendstoInProb (sqrtDiag D_N (μ̂^T_N - μ̂_N)) 0` used by `prop_quad_a_*`, where
  `μ̂^T_N = contEst_52s(X + E)` is the quadrature estimator and `E_k = X^T_k - X_k`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology ComplexConjugate

namespace MLEJets.QuadCoupR53e

open AsymptoticStats

section Filter

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {κ : ι → Type*} [∀ i, Fintype (κ i)] {m : ℕ}

/-- **`lem:quadcoup` along a countably generated filter**, with eventual pointwise hypotheses. Conclusion:
`D_{N,jj}^{1/2}(μ̂^T_N - μ̂_N)_j → 0` in probability along `l`. -/
theorem quadcoup_filter_53e (X E : ∀ i, κ i → Ω i → ℂ) (a : ∀ i, Fin m → κ i → ℝ) (B0 nk : ∀ i, κ i → ℝ)
    (β : ℝ) (γ : Fin m → ℝ) (Ca cB Cv M : ℝ) (η : ι → ℝ)
    (hXm : ∀ᶠ i in l, ∀ k, AEStronglyMeasurable (X i k) (P i))
    (hEm : ∀ᶠ i in l, ∀ k, AEStronglyMeasurable (E i k) (P i))
    (hEi : ∀ᶠ i in l, ∀ k, Integrable (fun ω => ‖E i k ω‖ ^ 2) (P i))
    (hXEi : ∀ᶠ i in l, ∀ k, Integrable (fun ω => ‖X i k ω * E i k ω‖ ^ 2) (P i))
    (hD : ∀ᶠ i in l, ∀ j, 0 < quadGram (a i) j j)
    (hHt : ∀ᶠ i in l, ∀ j j', |(quadNormGram (a i))⁻¹ j j'| ≤ M)
    (hnk : ∀ᶠ i in l, ∀ k, 0 < nk i k) (hcB : 0 < cB)
    (hv : ∀ᶠ i in l, ∀ k, ∫ ω, ‖X i k ω‖ ^ 2 ∂P i ≤ Cv * nk i k ^ (-2 * β))
    (hB0 : ∀ᶠ i in l, ∀ k, cB * nk i k ^ (-2 * β) ≤ B0 i k)
    (ha : ∀ᶠ i in l, ∀ j k, |a i j k| ≤ Ca * nk i k ^ (-γ j))
    (hη0 : ∀ᶠ i in l, 0 ≤ η i)
    (hcross : ∀ᶠ i in l, ∀ c : κ i → ℂ, ∫ ω, ‖∑ k, c k * conj (X i k ω) * E i k ω‖ ^ 2 ∂P i ≤
      η i * ∑ k, ‖c k‖ ^ 2 * ∫ ω, ‖X i k ω‖ ^ 2 ∂P i)
    (hi : ∀ j, Tendsto (fun i => (Real.sqrt (quadGram (a i) j j))⁻¹ *
      ∑ k, nk i k ^ (2 * β - γ j) * ∫ ω, ‖E i k ω‖ ^ 2 ∂P i) l (𝓝 0))
    (hii : ∀ j, Tendsto (fun i => η i * (quadGram (a i) j j)⁻¹ * ∑ k, nk i k ^ (2 * β - 2 * γ j)) l (𝓝 0))
    (j : Fin m) :
    TendstoInProb P l (fun i ω => Real.sqrt (quadGram (a i) j j) *
      (quadEst (a i) (B0 i) (fun k => X i k ω + E i k ω) j - quadEst (a i) (B0 i) (fun k => X i k ω) j)) 0 := by
  intro ε hε
  refine tendsto_of_seq_tendsto fun φ hφ => ?_
  have hall := hXm.and (hEm.and (hEi.and (hXEi.and (hD.and (hHt.and (hnk.and (hv.and (hB0.and (ha.and
    (hη0.and hcross))))))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hφ.eventually hall)
  set ψ : ℕ → ι := fun N => φ (N + N₀) with hψdef
  have hψ : Tendsto ψ atTop l := hφ.comp (tendsto_add_atTop_nat N₀)
  have hg : ∀ N, _ := fun N => hN₀ (N + N₀) (Nat.le_add_left _ _)
  have H := AsymptoticStats.quadcoup (Ω := fun N => Ω (ψ N)) (P := fun N => P (ψ N))
    (κ := fun N => κ (ψ N)) (fun N => X (ψ N)) (fun N => E (ψ N)) (fun N => a (ψ N)) (fun N => B0 (ψ N))
    (fun N => nk (ψ N)) β γ Ca cB Cv M (fun N => η (ψ N))
    (fun N => (hg N).1) (fun N => (hg N).2.1) (fun N => (hg N).2.2.1) (fun N => (hg N).2.2.2.1)
    (fun N => (hg N).2.2.2.2.1) (Eventually.of_forall fun N => (hg N).2.2.2.2.2.1)
    (fun N => (hg N).2.2.2.2.2.2.1) hcB (fun N => (hg N).2.2.2.2.2.2.2.1)
    (fun N => (hg N).2.2.2.2.2.2.2.2.1) (fun N => (hg N).2.2.2.2.2.2.2.2.2.1)
    (fun N => (hg N).2.2.2.2.2.2.2.2.2.2.1) (fun N => (hg N).2.2.2.2.2.2.2.2.2.2.2)
    (fun j => (hi j).comp hψ) (fun j => (hii j).comp hψ) j ε hε
  refine (tendsto_add_atTop_iff_nat N₀).1 ?_
  simp only [Function.comp_def, sub_zero, Real.norm_eq_abs]
  exact H

omit [l.IsCountablyGenerated] [∀ i, IsProbabilityMeasure (P i)] in
/-- Coordinatewise convergence in probability gives convergence of the vector in `EuclideanSpace ℝ (Fin m)`. -/
theorem tendstoInProb_euclidean_of_coord_53e {V : ∀ i, Ω i → EuclideanSpace ℝ (Fin m)}
    (h : ∀ j, TendstoInProb P l (fun i ω => V i ω j) 0) : TendstoInProb P l V 0 := by
  intro ε hε
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine tendsto_const_nhds.congr fun i => ?_
    have : {ω | ε ≤ ‖V i ω - 0‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, sub_zero]
      rw [Subsingleton.elim (V i ω) 0, norm_zero]; exact hε
    rw [this, measure_empty]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : ∀ i, {ω | ε ≤ ‖V i ω - 0‖} ⊆ ⋃ j, {ω | ε / m ≤ ‖V i ω j - 0‖} := by
    intro i ω hω
    simp only [Set.mem_ofPred_eq, sub_zero] at hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs]
    by_contra hc
    push Not at hc
    have hnorm : ‖V i ω‖ ≤ ∑ j, |V i ω j| := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
      have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |V i ω j|)
        (fun j _ => abs_nonneg _)
      simpa only [Real.norm_eq_abs, sq_abs] using this
    have hlt : ∑ j, |V i ω j| < ∑ _j : Fin m, ε / m :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ => hc j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hmR.ne'] at hlt
    linarith
  have hsum : Tendsto (fun i => ∑ j, P i {ω | ε / m ≤ ‖V i ω j - 0‖}) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => h j (ε / m) (by positivity)
  exact tendsto_zero_of_eventually_le hsum (Eventually.of_forall fun i =>
    (measure_mono (hsub i)).trans (measure_iUnion_fintype_le _ _))

end Filter

section Subtype

open GaussianLean GaussianLean.ContPathR52s

variable {ι' : Type*} {m : ℕ}

/-- The regressors on the subtype `↥K`, in the layout of `quadGram`/`quadEst`. -/
def regSub_53e (K : Finset ι') (a : ι' → Fin m → ℝ) : Fin m → K → ℝ := fun j k => a k.1 j

lemma quadGram_subtype_53e (K : Finset ι') (a : ι' → Fin m → ℝ) :
    quadGram (regSub_53e K a) = gramOn K a := by
  ext i j
  simp only [quadGram, regSub_53e, gramOn, Matrix.sum_apply, vecMulVec_apply]
  exact Finset.sum_coe_sort K (fun k => a k i * a k j)

lemma quadGram_diag_subtype_53e (K : Finset ι') (a : ι' → Fin m → ℝ) (j : Fin m) :
    quadGram (regSub_53e K a) j j = gramDiag K a j := by
  simp only [quadGram, regSub_53e, gramDiag, sq]
  exact Finset.sum_coe_sort K (fun k => a k j * a k j)

lemma quadEst_subtype_53e (K : Finset ι') (a : ι' → Fin m → ℝ) (B0 : ι' → ℝ) (Z : ι' → ℂ) :
    quadEst (regSub_53e K a) (fun k => B0 k) (fun k => Z k) = contEst_52s K a B0 Z := by
  simp only [quadEst, contEst_52s, quadGram_subtype_53e]
  congr 1
  funext i
  simp only [regSub_53e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.normSq_eq_norm_sq]; ring

open scoped Classical in
/-- Extension by zero of a function on `↥K`. -/
noncomputable def extSub_53e {K : Finset ι'} {β : Type*} [Zero β] (c : K → β) : ι' → β :=
  fun k => if h : k ∈ K then c ⟨k, h⟩ else 0

open scoped Classical in
lemma sum_subtype_extSub_53e {K : Finset ι'} {β M : Type*} [Zero β] [AddCommMonoid M] (c : K → β)
    (F : β → ι' → M) : ∑ k : K, F (c k) k = ∑ k ∈ K, F (extSub_53e c k) k := by
  rw [← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [extSub_53e, k.2, ↓reduceDIte]

end Subtype

section Concrete

open GaussianLean GaussianLean.ContPathR52s

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {ι' : Type*} {m : ℕ}

/-- **`lem:quadcoup` for regressors on finite frequency sets, in the vector form of `hcoup`.** For finite sets
`K_i`, regressors `a`, normalizations `B₀`, coefficients `X_i(k)` and quadrature errors `E_i(k)` satisfying the
size bounds `quad-eq:sizes`, `‖H̃_N⁻¹‖ = O(1)`, the cross-term bound of `lem:quadleak` and conditions (i), (ii)
of `lem:quadcoup` (all eventually along `l`), the quadrature estimator `μ̂^T = contEst(X + E)` satisfies
`D_N^{1/2}(μ̂^T - μ̂) → 0` in probability. -/
theorem hcoup_of_quadcoup_53e (K : ι → Finset ι') (a : ι' → Fin m → ℝ) (B0 nk : ι' → ℝ)
    (X E : ∀ i, ι' → Ω i → ℂ) (β : ℝ) (γ : Fin m → ℝ) (Ca cB Cv M : ℝ) (η : ι → ℝ)
    (hXm : ∀ᶠ i in l, ∀ k ∈ K i, AEStronglyMeasurable (X i k) (P i))
    (hEm : ∀ᶠ i in l, ∀ k ∈ K i, AEStronglyMeasurable (E i k) (P i))
    (hEi : ∀ᶠ i in l, ∀ k ∈ K i, Integrable (fun ω => ‖E i k ω‖ ^ 2) (P i))
    (hXEi : ∀ᶠ i in l, ∀ k ∈ K i, Integrable (fun ω => ‖X i k ω * E i k ω‖ ^ 2) (P i))
    (hD : ∀ᶠ i in l, ∀ j, 0 < gramDiag (K i) a j)
    (hHt : ∀ᶠ i in l, ∀ j j', |(quadNormGram (regSub_53e (K i) a))⁻¹ j j'| ≤ M)
    (hnk : ∀ᶠ i in l, ∀ k ∈ K i, 0 < nk k) (hcB : 0 < cB)
    (hv : ∀ᶠ i in l, ∀ k ∈ K i, ∫ ω, ‖X i k ω‖ ^ 2 ∂P i ≤ Cv * nk k ^ (-2 * β))
    (hB0 : ∀ᶠ i in l, ∀ k ∈ K i, cB * nk k ^ (-2 * β) ≤ B0 k)
    (ha : ∀ᶠ i in l, ∀ k ∈ K i, ∀ j, |a k j| ≤ Ca * nk k ^ (-γ j))
    (hη0 : ∀ᶠ i in l, 0 ≤ η i)
    (hcross : ∀ᶠ i in l, ∀ c : ι' → ℂ, ∫ ω, ‖∑ k ∈ K i, c k * conj (X i k ω) * E i k ω‖ ^ 2 ∂P i ≤
      η i * ∑ k ∈ K i, ‖c k‖ ^ 2 * ∫ ω, ‖X i k ω‖ ^ 2 ∂P i)
    (hi : ∀ j, Tendsto (fun i => (Real.sqrt (gramDiag (K i) a j))⁻¹ *
      ∑ k ∈ K i, nk k ^ (2 * β - γ j) * ∫ ω, ‖E i k ω‖ ^ 2 ∂P i) l (𝓝 0))
    (hii : ∀ j, Tendsto (fun i => η i * (gramDiag (K i) a j)⁻¹ * ∑ k ∈ K i, nk k ^ (2 * β - 2 * γ j))
      l (𝓝 0)) :
    TendstoInProb P l (fun i ω => MLEJets.Quad.sqrtDiag (gramDiag (K i) a)
      (toLp 2 (contEst_52s (K i) a B0 (fun k => X i k ω + E i k ω)) -
        toLp 2 (contEst_52s (K i) a B0 (fun k => X i k ω)))) 0 := by
  refine tendstoInProb_euclidean_of_coord_53e fun j => ?_
  have H := quadcoup_filter_53e (κ := fun i => K i) (fun i k => X i k.1) (fun i k => E i k.1)
    (fun i => regSub_53e (K i) a) (fun _ k => B0 k.1) (fun _ k => nk k.1) β γ Ca cB Cv M η
    (hXm.mono fun i h k => h k.1 k.2) (hEm.mono fun i h k => h k.1 k.2) (hEi.mono fun i h k => h k.1 k.2)
    (hXEi.mono fun i h k => h k.1 k.2)
    (hD.mono fun i h j => by rw [quadGram_diag_subtype_53e]; exact h j) hHt
    (hnk.mono fun i h k => h k.1 k.2) hcB (hv.mono fun i h k => h k.1 k.2)
    (hB0.mono fun i h k => h k.1 k.2) (ha.mono fun i h j k => h k.1 k.2 j) hη0
    (hcross.mono fun i h c => by
      have e1 : ∀ ω, ∑ k : K i, c k * conj (X i k ω) * E i k ω =
          ∑ k ∈ K i, extSub_53e c k * conj (X i k ω) * E i k ω := fun ω =>
        sum_subtype_extSub_53e c (fun c k => c * conj (X i k ω) * E i k ω)
      have e2 : ∑ k : K i, ‖c k‖ ^ 2 * ∫ ω, ‖X i k ω‖ ^ 2 ∂P i =
          ∑ k ∈ K i, ‖extSub_53e c k‖ ^ 2 * ∫ ω, ‖X i k ω‖ ^ 2 ∂P i :=
        sum_subtype_extSub_53e c (fun c k => ‖c‖ ^ 2 * ∫ ω, ‖X i k ω‖ ^ 2 ∂P i)
      simp only [e1, e2]
      exact h (extSub_53e c))
    (fun j => (hi j).congr fun i => by
      rw [quadGram_diag_subtype_53e]
      congr 1
      exact (Finset.sum_coe_sort (K i) (fun k => nk k ^ (2 * β - γ j) * ∫ ω, ‖E i k ω‖ ^ 2 ∂P i)).symm)
    (fun j => (hii j).congr fun i => by
      rw [quadGram_diag_subtype_53e]
      congr 1
      exact (Finset.sum_coe_sort (K i) (fun k => nk k ^ (2 * β - 2 * γ j))).symm) j
  have heq : (fun i ω => (MLEJets.Quad.sqrtDiag (gramDiag (K i) a)
      (toLp 2 (contEst_52s (K i) a B0 (fun k => X i k ω + E i k ω)) -
        toLp 2 (contEst_52s (K i) a B0 (fun k => X i k ω)))) j) = fun i ω =>
      Real.sqrt (quadGram (regSub_53e (K i) a) j j) *
        (quadEst (regSub_53e (K i) a) (fun k => B0 k.1) (fun k => X i k.1 ω + E i k.1 ω) j -
          quadEst (regSub_53e (K i) a) (fun k => B0 k.1) (fun k => X i k.1 ω) j) := by
    funext i ω
    rw [MLEJets.Quad.sqrtDiag_apply, quadGram_diag_subtype_53e,
      quadEst_subtype_53e (K i) a B0 (fun k => X i k ω + E i k ω),
      quadEst_subtype_53e (K i) a B0 (fun k => X i k ω)]
    rfl
  rw [heq]
  exact H

end Concrete

end MLEJets.QuadCoupR53e
