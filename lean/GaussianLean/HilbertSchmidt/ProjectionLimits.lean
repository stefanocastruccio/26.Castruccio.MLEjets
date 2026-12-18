import Mathlib
import GaussianLean.HilbertSchmidt.Operators
import GaussianLean.Traces.TraceRepresentation

/-!
# Hilbert–Schmidt norms of compressions to growing subspaces

For a bounded operator `A` on a Hilbert space `E`:

* `hsNormSq_le_liminf_of_tendsto`: if `A_n x → A x` for every `x`, then `‖A‖²_HS ≤ liminf ‖A_n‖²_HS` (in `[0, ∞]`;
  lower semicontinuity of the Hilbert–Schmidt norm for strong convergence, the "Fatou" step);
* `hsNormSq_compress_le`: `‖P A P‖²_HS ≤ ‖A‖²_HS` for `‖P‖ ≤ 1`;
* `tendsto_hsNormSq_compress`: if `‖P_n‖ ≤ 1` and `P_n → I` strongly, then `‖P_n A P_n‖²_HS → ‖A‖²_HS` in `[0, ∞]`,
  finite or not;
* `coe_starProjection_eq_map_subtype`: projections computed in a closed subspace `S` agree with those in `E`;
* `hsNormSq_starProjection_compress`: for a finite-dimensional `K` with orthonormal basis `(φ_i)`,
  `‖P_K A P_K‖²_HS = ∑_{k,i} |⟪A φ_i, φ_k⟫|²`;
* `ofReal_trace_gram_eq_hsNormSq` (real case): for linearly independent `x_1, …, x_n`, Gram matrix
  `G_{st} = ⟪x_s, x_t⟫` and `M_{st} = ⟪A x_s, x_t⟫` with `A` symmetric, `tr(G⁻¹ M G⁻¹ M) = ‖P A P‖²_HS`, `P` the
  orthogonal projection onto `span{x_s}`. With `G = Σ` the covariance of a Gaussian vector and `M = Σ̇` the derivative
  of its covariance, the left side is twice the Gaussian Fisher information `½ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`.
-/

namespace GaussianLean

open scoped ENNReal NNReal InnerProductSpace
open Filter Topology

section General

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- **Lower semicontinuity of `‖·‖²_HS` under strong convergence** (Fatou for the double series). -/
theorem hsNormSq_le_liminf_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {A : E →L[𝕜] E}
    {An : α → E →L[𝕜] E} (h : ∀ x, Tendsto (fun n => An n x) l (𝓝 (A x))) :
    hsNormSq A ≤ liminf (fun n => hsNormSq (An n)) l := by
  set b := stdHilbertBasis 𝕜 E
  rw [hsNormSq_eq b, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hT : Tendsto (fun n => ∑ j ∈ F, ‖An n (b j)‖ₑ ^ 2) l (𝓝 (∑ j ∈ F, ‖A (b j)‖ₑ ^ 2)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (continuous_eNorm.continuousAt.tendsto.comp (h (b j)))
  rw [← hT.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [hsNormSq_eq b]
  exact ENNReal.sum_le_tsum (f := fun j => ‖An n (b j)‖ₑ ^ 2) F

/-- `‖P A P‖²_HS ≤ ‖A‖²_HS` for a contraction `P`. -/
theorem hsNormSq_compress_le (P A : E →L[𝕜] E) (hP : ‖P‖ ≤ 1) :
    hsNormSq (P ∘L A ∘L P) ≤ hsNormSq A := by
  have hPe : ‖P‖ₑ ^ 2 ≤ 1 := by
    rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _)]
    calc ENNReal.ofReal ‖P‖ ^ 2 ≤ 1 ^ 2 := by
          gcongr; exact ENNReal.ofReal_le_one.2 hP
      _ = 1 := one_pow 2
  calc hsNormSq (P ∘L A ∘L P) ≤ ‖P‖ₑ ^ 2 * hsNormSq (A ∘L P) := hsNormSq_comp_le_left _ _
    _ ≤ 1 * (hsNormSq A * 1) := by
        gcongr
        exact (hsNormSq_comp_le_right A P).trans (by gcongr)
    _ = hsNormSq A := by simp

/-- **Compressions to subspaces increasing to `E`**: if `‖P_n‖ ≤ 1` and `P_n x → x` for every `x`, then
`‖P_n A P_n‖²_HS → ‖A‖²_HS` in `[0, ∞]`. -/
theorem tendsto_hsNormSq_compress {α : Type*} {l : Filter α} (A : E →L[𝕜] E) {P : α → E →L[𝕜] E}
    (hP : ∀ n, ‖P n‖ ≤ 1) (hconv : ∀ x, Tendsto (fun n => P n x) l (𝓝 x)) :
    Tendsto (fun n => hsNormSq (P n ∘L A ∘L P n)) l (𝓝 (hsNormSq A)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hs : ∀ x, Tendsto (fun n => (P n ∘L A ∘L P n) x) l (𝓝 (A x)) := by
    intro x
    have h1 : Tendsto (fun n => A (P n x)) l (𝓝 (A x)) := (A.continuous.tendsto x).comp (hconv x)
    -- `‖P_n A P_n x - A x‖ ≤ ‖A P_n x - A x‖ + ‖P_n (A x) - A x‖`
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h1)
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 (hconv (A x)))
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using h2.add h3)
    have e : (P n ∘L A ∘L P n) x - A x = P n (A (P n x) - A x) + (P n (A x) - A x) := by
      simp [map_sub]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact ((P n).le_of_opNorm_le (hP n) _).trans (by rw [one_mul])
  refine tendsto_of_le_liminf_of_limsup_le (hsNormSq_le_liminf_of_tendsto hs) ?_
  exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => hsNormSq_compress_le _ _ (hP n))

/-- `‖P_K y‖² = ∑_k |⟪φ_k, y⟫|²` for an orthonormal basis `(φ_k)` of a finite-dimensional `K`. -/
theorem enorm_starProjection_sq {ι : Type*} [Fintype ι] (K : Submodule 𝕜 E) [FiniteDimensional 𝕜 K]
    (φ : OrthonormalBasis ι 𝕜 K) (y : E) :
    ‖K.starProjection y‖ₑ ^ 2 = ∑ k, ‖⟪((φ k : K) : E), y⟫‖ₑ ^ 2 := by
  have : ‖K.starProjection y‖ₑ = ‖K.orthogonalProjectionOnto y‖ₑ := by
    rw [Submodule.starProjection_apply]; rfl
  rw [this, ← φ.toHilbertBasis.tsum_eNorm_inner_sq (K.orthogonalProjectionOnto y), tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [OrthonormalBasis.coe_toHilbertBasis, K.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- **Hilbert–Schmidt norm of a finite-rank compression**: `‖P_K A P_K‖²_HS = ∑_{k,i} |⟪A φ_i, φ_k⟫|²`. -/
theorem hsNormSq_starProjection_compress {ι : Type*} [Fintype ι] (K : Submodule 𝕜 E) [FiniteDimensional 𝕜 K]
    (φ : OrthonormalBasis ι 𝕜 K) (A : E →L[𝕜] E) :
    hsNormSq (K.starProjection ∘L A ∘L K.starProjection) =
      ∑ k, ∑ i, ‖⟪A ((φ i : K) : E), ((φ k : K) : E)⟫‖ₑ ^ 2 := by
  set b := stdHilbertBasis 𝕜 E
  rw [hsNormSq_eq b]
  have hpt : ∀ j, ‖(K.starProjection ∘L A ∘L K.starProjection) (b j)‖ₑ ^ 2 =
      ∑ k, ‖⟪((φ k : K) : E), A (K.starProjection (b j))⟫‖ₑ ^ 2 := fun j => enorm_starProjection_sq K φ _
  rw [tsum_congr hpt]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  set P := K.starProjection
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ j, ‖⟪((φ k : K) : E), A (P (b j))⟫‖ₑ = ‖⟪b j, P (ContinuousLinearMap.adjoint A (φ k : E))⟫‖ₑ := by
    intro j
    rw [← ContinuousLinearMap.adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right, enorm_inner_symm]
  rw [tsum_congr fun j => by rw [e j], b.tsum_eNorm_inner_sq, enorm_starProjection_sq K φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, enorm_inner_symm]

/-- **Projections inside a subspace**: for `K' ⊆ S`, the projection onto `K'` computed in the Hilbert space `S` is the
projection onto `K'` (as a subspace of `E`) computed in `E`. -/
theorem coe_starProjection_eq_map_subtype {S : Submodule 𝕜 E} (K' : Submodule 𝕜 S) [K'.HasOrthogonalProjection]
    [(K'.map S.subtype).HasOrthogonalProjection] (ξ : S) :
    ((K'.starProjection ξ : S) : E) = (K'.map S.subtype).starProjection (ξ : E) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, K'.starProjection_apply_mem ξ, rfl⟩ ?_
  rintro w ⟨w', hw', rfl⟩
  rw [Submodule.subtype_apply, ← Submodule.coe_sub, ← Submodule.coe_inner]
  exact K'.starProjection_inner_eq_zero ξ w' hw'

end General

section Real

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Gaussian information of finitely many vectors as a Hilbert–Schmidt norm.** For linearly independent
`x : Fin n → E` spanning `K`, `G_{st} = ⟪x_s, x_t⟫`, `M_{st} = ⟪A x_s, x_t⟫` with `A` symmetric, and `P_K` the orthogonal
projection onto `K`: `tr(G⁻¹ M G⁻¹ M) = ‖P_K A P_K‖²_HS`. -/
theorem ofReal_trace_gram_eq_hsNormSq {n : ℕ} {x : Fin n → E} (hx : LinearIndependent ℝ x)
    (K : Submodule ℝ E) [FiniteDimensional ℝ K] (hK : K = Submodule.span ℝ (Set.range x)) (A : E →L[ℝ] E)
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) :
    ENNReal.ofReal ((Matrix.of fun s t => ⟪x s, x t⟫_ℝ)⁻¹ * (Matrix.of fun s t => ⟪A (x s), x t⟫_ℝ) *
        (Matrix.of fun s t => ⟪x s, x t⟫_ℝ)⁻¹ * (Matrix.of fun s t => ⟪A (x s), x t⟫_ℝ)).trace =
      hsNormSq (K.starProjection ∘L A ∘L K.starProjection) := by
  set G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun s t => ⟪x s, x t⟫_ℝ with hGdef
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun s t => ⟪A (x s), x t⟫_ℝ with hMdef
  have hrank : Module.finrank ℝ K = n := by
    subst hK; simpa using finrank_span_eq_card hx
  let φ : OrthonormalBasis (Fin n) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hrank)
  have hmem : ∀ s, x s ∈ K := fun s => hK ▸ Submodule.subset_span (Set.mem_range_self s)
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i s => ⟪((φ i : K) : E), x s⟫_ℝ
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => ⟪A ((φ i : K) : E), ((φ k : K) : E)⟫_ℝ
  -- `x_s = ∑_i B_{is} φ_i`
  have hexp : ∀ s, x s = ∑ i, B i s • ((φ i : K) : E) := by
    intro s
    have h2 := congrArg Subtype.val (φ.sum_repr' ⟨x s, hmem s⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [B, Submodule.coe_inner]
  have hG : G = Bᵀ * B := by
    ext s t
    have h := φ.sum_inner_mul_inner (⟨x s, hmem s⟩ : K) ⟨x t, hmem t⟩
    simp only [Submodule.coe_inner] at h
    simp only [G, B, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (x s)]
  have hM : M = Bᵀ * N * B := by
    ext s t
    simp only [M, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, N]
    conv_lhs => rw [hexp s, hexp t]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  -- `B` is invertible: `det G = (det B)² ≠ 0`
  have hGdet : G.det ≠ 0 := by
    have hpd := Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) hx
    have : G = Matrix.gram ℝ x := by
      ext s t; simp [G, Matrix.gram]
    rw [this]; exact hpd.det_pos.ne'
  have hBdet : IsUnit B.det := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose] at hGdet
    exact isUnit_iff_ne_zero.2 (fun h => hGdet (by rw [h, mul_zero]))
  have hBt : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hPi : B * (Bᵀ * B)⁻¹ * Bᵀ = 1 := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hBt]
  have htr : (G⁻¹ * M * G⁻¹ * M).trace = (N * N).trace := by
    rw [hG, hM, trace_rep B N N, hPi, Matrix.mul_one, Matrix.mul_one]
  have hNsym : ∀ i k, N k i = N i k := by
    intro i k
    simp only [N, Matrix.of_apply]
    rw [real_inner_comm, ← ContinuousLinearMap.coe_coe A, hA, ContinuousLinearMap.coe_coe]
  rw [htr, hsNormSq_starProjection_compress K φ A, Matrix.trace, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hNsym i k, ← sq, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rfl
    · intro i _; rw [hNsym i k]; exact mul_self_nonneg _
  · intro k _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ => by rw [hNsym i k]; exact mul_self_nonneg _

end Real

end GaussianLean
