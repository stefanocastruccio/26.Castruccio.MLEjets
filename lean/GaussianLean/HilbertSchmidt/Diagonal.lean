import GaussianLean.HilbertSchmidt.Operators
import GaussianLean.HilbertSchmidt.CompactSpectral
/-!
# Diagonal form of `𝒯` with `𝒯 - I` Hilbert–Schmidt (operator side of Feldman–Hájek)

Real Hilbert space `E`, bounded symmetric `𝒯` with `⟨𝒯x, x⟩ ≥ c‖x‖²`.

* `hsNormSq_sub_one_of_eigen`: for **any** Hilbert basis of eigenvectors `𝒯 b_i = λ_i b_i`,
  `‖𝒯 - I‖²_HS = ∑_i (λ_i - 1)²` in `[0, ∞]` (both sides may be infinite); hence
  `summable_iff_isHilbertSchmidt_of_eigen`: `∑ (λ_i - 1)² < ∞ ↔ 𝒯 - I` is Hilbert–Schmidt (both directions).
* `eigen_bounds`: `λ_i ∈ [c, ‖𝒯‖]`.
* `exists_eigenbasis_of_compact_sub_one`: if `𝒯 - I` is compact (e.g. Hilbert–Schmidt) there is such a Hilbert basis;
  it contains a Hilbert basis of `ker (𝒯 - I)` (the `b_i` with `λ_i = 1`), and only countably many `λ_i ≠ 1`.
* `exists_diagonal_of_isHilbertSchmidt`: the packaged statement of target 3.
* `countable_of_hilbertBasis`: in a separable space every Hilbert basis is countably indexed;
  `exists_nat_reindex`: a countable family of eigenvalues, padded with `1`, as a sequence `ℕ → ℝ≥0`
  with the same `∑ (λ - 1)²` — the input format of `gaussPi_dichotomy_one`.
* `exists_eigenbasis_hsNormSq`: a symmetric Hilbert–Schmidt `A` has a Hilbert basis of eigenvectors and
  `‖A‖²_HS = ∑ μ_i²` (with multiplicity).
* `isHilbertSchmidt_conj_iff`, `isHilbertSchmidt_whitened_iff`: for `𝒯 = S C' S` with `S C S = I` and `S` boundedly
  invertible, `𝒯 - I = S (C' - C) S` is Hilbert–Schmidt iff `C' - C` is.
-/

namespace GaussianLean

open scoped ENNReal NNReal InnerProductSpace
open Filter Topology

universe u v

lemma summable_iff_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    Summable f ↔ ∑' i, ENNReal.ofReal (f i) ≠ ⊤ := by
  rw [show (fun i => ENNReal.ofReal (f i)) = fun i => ((f i).toNNReal : ℝ≥0∞) from rfl,
    ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp only [Real.coe_toNNReal _ (h _)]

section General

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In a separable inner product space every Hilbert basis is countably indexed. -/
theorem countable_of_hilbertBasis [TopologicalSpace.SeparableSpace E] {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) : Countable ι := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have h : ∀ i, ∃ d ∈ D, dist (b i) d < 1 / 2 := fun i => hDd.exists_dist_lt (b i) (by norm_num)
  choose d hdD hd using h
  have hsep : ∀ i j, i ≠ j → 1 ≤ dist (b i) (b j) := by
    intro i j hij
    have h2 := norm_sub_sq (𝕜 := 𝕜) (b i) (b j)
    rw [b.orthonormal.2 hij, b.orthonormal.1 i, b.orthonormal.1 j] at h2
    simp only [map_zero, mul_zero, sub_zero, one_pow] at h2
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  have hinj : Function.Injective (fun i => (⟨d i, hdD i⟩ : D)) := by
    intro i j hij
    by_contra hne
    have hdij : d i = d j := congrArg Subtype.val hij
    have := hsep i j hne
    have h3 : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) (d i) + dist (d j) (b j) := by
            rw [hdij]; exact dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by rw [dist_comm (d j)]; exact add_lt_add (hd i) (hd j)
        _ = 1 := by norm_num
    linarith
  have := hDc.to_subtype
  exact hinj.countable

variable [CompleteSpace E]

/-- Two-sided ideal: `S X R` is Hilbert–Schmidt iff `X` is, for boundedly invertible `S`, `R`. -/
theorem isHilbertSchmidt_conj_iff (S S' R R' X : E →L[𝕜] E) (hS : S' * S = 1) (hR : R * R' = 1) :
    IsHilbertSchmidt (S * X * R) ↔ IsHilbertSchmidt X := by
  have key : ∀ (P Y Q : E →L[𝕜] E), IsHilbertSchmidt Y → IsHilbertSchmidt (P * Y * Q) := by
    intro P Y Q hY
    unfold IsHilbertSchmidt at *
    calc hsNormSq (P * Y * Q) = hsNormSq (P ∘L (Y ∘L Q)) := by rw [mul_assoc]; rfl
      _ ≤ ‖P‖ₑ ^ 2 * hsNormSq (Y ∘L Q) := hsNormSq_comp_le_left _ _
      _ ≤ ‖P‖ₑ ^ 2 * (hsNormSq Y * ‖Q‖ₑ ^ 2) := by gcongr; exact hsNormSq_comp_le_right _ _
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top)
            (ENNReal.mul_lt_top hY (ENNReal.pow_lt_top eNorm_lt_top))
  refine ⟨fun h => ?_, key S X R⟩
  have := key S' (S * X * R) R' h
  have e : S' * (S * X * R) * R' = X := by
    calc S' * (S * X * R) * R' = (S' * S) * X * (R * R') := by noncomm_ring
      _ = X := by rw [hS, hR, one_mul, mul_one]
  rwa [e] at this

/-- **Whitening.** If `S C S = I` (`S = C^{-1/2}`) and `𝒯 = S C' S`, then `𝒯 - I = S (C' - C) S`, so
`𝒯 - I` is Hilbert–Schmidt iff `C' - C` is (for `S` with bounded inverse `S'`). -/
theorem isHilbertSchmidt_whitened_iff (S S' C C' : E →L[𝕜] E) (hS : S' * S = 1) (hS' : S * S' = 1)
    (hC : S * C * S = 1) : IsHilbertSchmidt (S * C' * S - 1) ↔ IsHilbertSchmidt (C' - C) := by
  have e : S * C' * S - 1 = S * (C' - C) * S := by
    rw [mul_sub, sub_mul, hC]
  rw [e]
  exact isHilbertSchmidt_conj_iff S S' S S' (C' - C) hS hS'

/-- **Self-adjoint Hilbert–Schmidt operators**: a Hilbert basis of eigenvectors with real eigenvalues and
`‖A‖²_HS = ∑ μ_i²` (eigenvalues with multiplicity). -/
theorem exists_eigenbasis_hsNormSq (A : E →L[𝕜] E) (hA : IsHilbertSchmidt A)
    (hs : (A : E →ₗ[𝕜] E).IsSymmetric) :
    ∃ (ι : Type (max u v)) (b : HilbertBasis ι 𝕜 E) (μ : ι → ℝ), (∀ i, A (b i) = (μ i : 𝕜) • b i) ∧
      hsNormSq A = ∑' i, ENNReal.ofReal (μ i ^ 2) ∧ Summable (fun i => μ i ^ 2) := by
  obtain ⟨ι, b, μ, hb⟩ := exists_hilbertBasis_eigenvectors A hA.isCompactOperator hs
  have he : hsNormSq A = ∑' i, ENNReal.ofReal (μ i ^ 2) := by
    rw [hsNormSq_of_eigen b A (fun i => (μ i : 𝕜)) hb]
    refine tsum_congr fun i => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), RCLike.norm_ofReal, sq_abs]
  refine ⟨ι, b, μ, hb, he, ?_⟩
  rw [summable_iff_tsum_ofReal_ne_top (fun i => sq_nonneg _), ← he]
  exact hA.ne

end General

section Real

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Diagonal identity** `‖𝒯 - I‖²_HS = ∑_i (λ_i - 1)²` for any Hilbert basis of eigenvectors (no compactness
assumption; both sides may be `∞`). -/
theorem hsNormSq_sub_one_of_eigen {ι : Type*} (𝒯 : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (lam : ι → ℝ)
    (hb : ∀ i, 𝒯 (b i) = lam i • b i) :
    hsNormSq (𝒯 - 1) = ∑' i, ENNReal.ofReal ((lam i - 1) ^ 2) := by
  rw [hsNormSq_of_eigen b (𝒯 - 1) (fun i => lam i - 1) (fun i => by
    rw [sub_apply, hb, sub_smul, one_smul]; rfl)]
  refine tsum_congr fun i => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- `∑ (λ_i - 1)² < ∞ ↔ 𝒯 - I` is Hilbert–Schmidt, for any diagonalising Hilbert basis (both directions; the
`←` direction is the operator form of H2, the `→` direction the contrapositive of the divergence used in H3). -/
theorem summable_iff_isHilbertSchmidt_of_eigen {ι : Type*} (𝒯 : E →L[ℝ] E) (b : HilbertBasis ι ℝ E)
    (lam : ι → ℝ) (hb : ∀ i, 𝒯 (b i) = lam i • b i) :
    Summable (fun i => (lam i - 1) ^ 2) ↔ IsHilbertSchmidt (𝒯 - 1) := by
  rw [summable_iff_tsum_ofReal_ne_top (fun i => sq_nonneg _), IsHilbertSchmidt,
    hsNormSq_sub_one_of_eigen 𝒯 b lam hb, lt_top_iff_ne_top]

/-- If `𝒯 - I` is not Hilbert–Schmidt then `∑_j ‖(𝒯 - I) b_j‖² = ∞` in **every** Hilbert basis. -/
theorem tsum_eq_top_of_not_isHilbertSchmidt {ι : Type*} (A : E →L[ℝ] E) (hA : ¬ IsHilbertSchmidt A)
    (b : HilbertBasis ι ℝ E) : ∑' j, ‖A (b j)‖ₑ ^ 2 = ⊤ := by
  rw [IsHilbertSchmidt, hsNormSq_eq b, not_lt, top_le_iff] at hA
  exact hA

omit [CompleteSpace E] in
/-- Eigenvalue bounds `c ≤ λ_i ≤ ‖𝒯‖`. -/
theorem eigen_bounds (𝒯 : E →L[ℝ] E) {c : ℝ} (hc : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪𝒯 x, x⟫_ℝ) {ι : Type*}
    (b : HilbertBasis ι ℝ E) (lam : ι → ℝ) (hb : ∀ i, 𝒯 (b i) = lam i • b i) (i : ι) :
    c ≤ lam i ∧ lam i ≤ ‖𝒯‖ := by
  have hn : ‖b i‖ = 1 := b.orthonormal.1 i
  constructor
  · have := hc (b i)
    rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at this
    simpa using this
  · calc lam i ≤ |lam i| := le_abs_self _
      _ = ‖𝒯 (b i)‖ := by rw [hb, norm_smul, hn, mul_one, Real.norm_eq_abs]
      _ ≤ ‖𝒯‖ * ‖b i‖ := 𝒯.le_opNorm _
      _ = ‖𝒯‖ := by rw [hn, mul_one]

omit [CompleteSpace E] in
theorem isSymmetric_sub_one (𝒯 : E →L[ℝ] E) (hs : (𝒯 : E →ₗ[ℝ] E).IsSymmetric) :
    ((𝒯 - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, sub_apply]
  have := hs x y
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [inner_sub_left, inner_sub_right, this]
  rfl

/-- **Existence of a diagonalising Hilbert basis** when `𝒯 - I` is compact (spectral theorem applied to `𝒯 - I`).
The basis vectors with `λ_i = 1` form a Hilbert basis of `ker (𝒯 - I)`; only countably many `λ_i ≠ 1`, and
`λ_i → 1`. -/
theorem exists_eigenbasis_of_compact_sub_one (𝒯 : E →L[ℝ] E) (hs : (𝒯 : E →ₗ[ℝ] E).IsSymmetric)
    (hK : IsCompactOperator ((𝒯 - 1 : E →L[ℝ] E) : E → E)) :
    ∃ (ι : Type v) (b : HilbertBasis ι ℝ E) (lam : ι → ℝ), (∀ i, 𝒯 (b i) = lam i • b i) ∧
      {i | lam i ≠ 1}.Countable ∧ Tendsto lam cofinite (𝓝 1) := by
  obtain ⟨ι, b, μ, hb⟩ := exists_hilbertBasis_eigenvectors (𝒯 - 1) hK (isSymmetric_sub_one 𝒯 hs)
  have hb' : ∀ i, 𝒯 (b i) = (μ i + 1) • b i := by
    intro i
    have := hb i
    rw [sub_apply] at this
    have h1 := eq_add_of_sub_eq this
    rw [add_smul, one_smul]
    simpa using h1
  refine ⟨ι, b, fun i => μ i + 1, hb', ?_, ?_⟩
  · have := countable_support_of_eigen (𝕜 := ℝ) (𝒯 - 1) b μ hK hb
    convert this using 2 with i
    simp
  · have := (tendsto_cofinite_of_eigen (𝕜 := ℝ) (𝒯 - 1) b μ hK hb).add_const 1
    simpa using this

/-- **Target 3 (diagonal form for Feldman–Hájek).** For bounded symmetric `𝒯` with `𝒯 ≥ c I` and `𝒯 - I`
Hilbert–Schmidt there is a Hilbert basis `(b_i)` of `E` with `𝒯 b_i = λ_i b_i`, `λ_i ∈ [c, ‖𝒯‖]`,
`∑ (λ_i - 1)² = ‖𝒯 - I‖²_HS < ∞`; the `b_i` with `λ_i = 1` span `ker (𝒯 - I)`. -/
theorem exists_diagonal_of_isHilbertSchmidt (𝒯 : E →L[ℝ] E) (hs : (𝒯 : E →ₗ[ℝ] E).IsSymmetric) {c : ℝ}
    (hc : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪𝒯 x, x⟫_ℝ) (hHS : IsHilbertSchmidt (𝒯 - 1)) :
    ∃ (ι : Type v) (b : HilbertBasis ι ℝ E) (lam : ι → ℝ), (∀ i, 𝒯 (b i) = lam i • b i) ∧
      (∀ i, c ≤ lam i ∧ lam i ≤ ‖𝒯‖) ∧
      ∑' i, ENNReal.ofReal ((lam i - 1) ^ 2) = hsNormSq (𝒯 - 1) ∧
      Summable (fun i => (lam i - 1) ^ 2) ∧ {i | lam i ≠ 1}.Countable := by
  obtain ⟨ι, b, lam, hb, hcount, -⟩ :=
    exists_eigenbasis_of_compact_sub_one 𝒯 hs hHS.isCompactOperator
  exact ⟨ι, b, lam, hb, eigen_bounds 𝒯 hc b lam hb, (hsNormSq_sub_one_of_eigen 𝒯 b lam hb).symm,
    (summable_iff_isHilbertSchmidt_of_eigen 𝒯 b lam hb).2 hHS, hcount⟩

end Real

/-- **Reindexing by `ℕ`, padding with `1`.** A countable family `λ_i ∈ [a, B]` (`a > 0`) yields a sequence
`λ' : ℕ → ℝ≥0` with values in `[min a 1, max B 1]`, consisting of the `λ_i` and of `1`s, with the same
`∑ (λ - 1)²` (in `[0, ∞]`), hence the same summability. -/
theorem exists_nat_reindex {ι : Type*} [Countable ι] (lam : ι → ℝ) {a B : ℝ} (ha : 0 < a)
    (hlam : ∀ i, a ≤ lam i ∧ lam i ≤ B) :
    ∃ lam' : ℕ → ℝ≥0, (∀ n, min a 1 ≤ (lam' n : ℝ) ∧ (lam' n : ℝ) ≤ max B 1) ∧
      ∑' n, ENNReal.ofReal (((lam' n : ℝ) - 1) ^ 2) = ∑' i, ENNReal.ofReal ((lam i - 1) ^ 2) ∧
      (Summable (fun n => ((lam' n : ℝ) - 1) ^ 2) ↔ Summable (fun i => (lam i - 1) ^ 2)) := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let lam' : ℕ → ℝ≥0 := fun n =>
    if h : n ∈ Set.range f then (lam (Classical.choose h)).toNNReal else 1
  have hval : ∀ i, (lam' (f i) : ℝ) = lam i := by
    intro i
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    have hi : Classical.choose h = i := hf (Classical.choose_spec h)
    simp only [lam', dite_eq_left h, hi]
    exact Real.coe_toNNReal _ (ha.le.trans (hlam i).1)
  have hout : ∀ n, n ∉ Set.range f → (lam' n : ℝ) = 1 := by
    intro n hn
    simp only [lam', dite_eq_right hn, NNReal.coe_one]
  refine ⟨lam', fun n => ?_, ?_, ?_⟩
  · by_cases hn : n ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hn
      rw [hval]
      exact ⟨(min_le_left _ _).trans (hlam i).1, (hlam i).2.trans (le_max_left _ _)⟩
    · rw [hout n hn]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  · rw [← hf.tsum_eq]
    · simp only [hval]
    · intro n hn
      by_contra hn'
      apply hn
      simp [hout n hn']
  · rw [← hf.summable_iff]
    · simp only [Function.comp_def, hval]
    · intro n hn
      simp [hout n hn]

end GaussianLean
