import MLEJets.FarBlockRowsPVec
import GaussianLean.Lattice.BandHalfSpace
import GaussianLean.Traces.DesignInfoSet

/-!
# The statistic of `lem:nlsparse` indexed by lattice labels, and reindexing in the `L²` operator norm

Paper: `supp/tool_far.tex`, `lem:nlsparse`(a) and (FR2)/(FR3) of `cor:far`: the frequencies of (FR3) are labelled by
`m ∈ bandIdx d s K H` (points `sm`), those of `lem:nlsparse`(a) by `k ∈ ℤ^d` with `R | k` (points `2πk/L`). General:

* `rowsOn_pVec_cov_idx`, **`rowsOn_pVec_normalized_idx`**: `rowsOn_pVec_cov`/`rowsOn_pVec_normalized` for rows indexed
  by any labels `k ∈ κ'` with frequencies `ν(k)` (`w_{k,j} = \bar a_j(ν k)`).
* `l2_opNorm_le_one_of_conjTranspose_mul_self`, **`l2_opNorm_reindex`**: `‖reindex e e A‖ = ‖A‖` (`L²` operator norm),
  so the normalized bounds transfer between labellings; `realCov_submatrix`, **`normalized_rows_of_gram`** (the
  `lem_nlsparse_a` bound on `S'` gives the normalized rows bound on `S ≃ S'`).
* `lat_smul`, `smulEmb`, **`band_nlsparse_set`**: `S ⊆ bandIdx d (2πR/L) K H` ⇒ `R·S` satisfies the frequency
  conditions of `lem_nlsparse_a`.
* `nrmDiag_scale`, **`normalized_rows_scale`**: scale invariance of the normalized bound.
* `extRows`, `rowsOn_extRows`, **`rowsOn_extRows_specCov`**, **`rowsOn_extRows_gram`**: rows on a sub-design `x ∘ e`
  (the weights of `exists_isLPRWeights_sub`) extended by zero to the full design.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Matrix Complex GaussianLean.WeightedL2 GaussianLean.Taper
open scoped InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`eq:form` for labelled frequencies**: rows `w_{k,j} = \bar a_j(ν k)`,
`W_S Σ[g] W_Sᵀ = ½ realCov(⟨p_{ν k}, p_{ν l}⟩, ⟨p_{ν k}, p_{-ν l}⟩)`. -/
theorem rowsOn_pVec_cov_idx {κ' : Type*} [DecidableEq κ'] (ν : κ' → E) {n : ℕ} {f : E → ℝ} (hfm : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f) (hfe : ∀ ω, f (-ω) = f ω) (χ : E → ℝ) (t : Fin n → E)
    (u : Fin n → E → ℝ) (S : Finset κ') :
    rowsOn (fun k => nlRows χ u (ν k)) S * specCov volume t f * (rowsOn (fun k => nlRows χ u (ν k)) S)ᵀ =
      (1 / 2 : ℝ) • realCov (Matrix.of fun k l : S => ⟪pVec f χ t u (ν k), pVec f χ t u (ν l)⟫_ℂ)
        (Matrix.of fun k l : S => ⟪pVec f χ t u (ν k), pVec f χ t u (-(ν l))⟫_ℂ) := by
  rw [rowsOn, mul_mul_transpose_realRows]
  congr 2
  · ext k l
    simp only [Matrix.of_apply, inner_pVec_specCov hfm hf0 hf hfe, nlRows, Complex.conj_conj]
  · ext k l
    simp only [Matrix.of_apply, inner_pVec_specCov hfm hf0 hf hfe, nlRows, lprCoef_modul_neg]

/-- **The normalized covariance for labelled frequencies** (`rowsOn_pVec_normalized` with `k ↦ ν k`). -/
theorem rowsOn_pVec_normalized_idx {κ' : Type*} [DecidableEq κ'] (ν : κ' → E) {n : ℕ} {f : E → ℝ}
    (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f) (hfe : ∀ ω, f (-ω) = f ω) (χ : E → ℝ)
    (t : Fin n → E) (u : Fin n → E → ℝ) (S : Finset κ') {D : κ' → ℝ} (hD : ∀ k, 0 ≤ D k) :
    nrmDiag (nomOn D S) * (rowsOn (fun k => nlRows χ u (ν k)) S * specCov volume t f *
        (rowsOn (fun k => nlRows χ u (ν k)) S)ᵀ) * nrmDiag (nomOn D S) =
      realCov (Matrix.of fun k l : S => ⟪pVec f χ t u (ν k), pVec f χ t u (ν l)⟫_ℂ /
          ((Real.sqrt (2 * D k * (2 * D l)) : ℝ) : ℂ))
        (Matrix.of fun k l : S => ⟪pVec f χ t u (ν k), pVec f χ t u (-(ν l))⟫_ℂ /
          ((Real.sqrt (2 * D k * (2 * D l)) : ℝ) : ℂ)) := by
  rw [rowsOn_pVec_cov_idx ν hfm hf0 hf hfe, nrmDiag_half, nomOn_two]
  have := realCov_normalize (Matrix.of fun k l : S => ⟪pVec f χ t u (ν k), pVec f χ t u (ν l)⟫_ℂ)
    (Matrix.of fun k l : S => ⟪pVec f χ t u (ν k), pVec f χ t u (-(ν l))⟫_ℂ) (D := fun k : S => 2 * D k)
    (fun k => by have := hD k; positivity)
  simp only [Matrix.of_apply] at this
  rw [this]
  have e : nrmDiag (nomOn (fun k => 2 * D k) S) =
      diagonal (Sum.elim (fun k : S => (Real.sqrt (2 * D k))⁻¹) (fun k : S => (Real.sqrt (2 * D k))⁻¹)) := by
    unfold nrmDiag
    congr 1
    funext p; cases p <;> rfl
  rw [e]

/-- A matrix with `PᴴP = 1` has `L²` operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) (hP : Pᴴ * P = 1) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [hP] at h
  have h1 : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun i => by simp
  nlinarith [norm_nonneg P]

/-- The permutation matrix of `e : m ≃ n`: `P_{i,j} = [e.symm i = j]`. -/
def permMat {m n : Type*} [DecidableEq m] (e : m ≃ n) : Matrix n m ℝ :=
  (1 : Matrix m m ℝ).submatrix e.symm (Equiv.refl m)

lemma permMat_conjTranspose {m n : Type*} [DecidableEq m] (e : m ≃ n) :
    (permMat e)ᴴ = (1 : Matrix m m ℝ).submatrix (Equiv.refl m) e.symm := by
  rw [permMat, conjTranspose_submatrix, conjTranspose_one]

lemma permMat_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (e : m ≃ n) :
    (permMat e)ᴴ * permMat e = 1 := by
  rw [permMat_conjTranspose, permMat, submatrix_mul_equiv, Matrix.one_mul]
  exact submatrix_one_equiv (Equiv.refl m)

lemma reindex_eq_permMat {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (e : m ≃ n)
    (A : Matrix m m ℝ) : reindex e e A = permMat e * A * (permMat e)ᴴ := by
  rw [permMat_conjTranspose, permMat, one_submatrix_mul, mul_submatrix_one, submatrix_submatrix, reindex_apply]
  rfl

/-- `‖reindex e e A‖ ≤ ‖A‖`. -/
theorem l2_opNorm_reindex_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    (A : Matrix m m ℝ) : ‖reindex e e A‖ ≤ ‖A‖ := by
  rw [reindex_eq_permMat]
  have hP := l2_opNorm_le_one_of_conjTranspose_mul_self _ (permMat_conjTranspose_mul_self e)
  have hP' : ‖(permMat e)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hP
  have hA := norm_nonneg A
  calc ‖permMat e * A * (permMat e)ᴴ‖ ≤ ‖permMat e * A‖ * ‖(permMat e)ᴴ‖ := l2_opNorm_mul _ _
    _ ≤ (‖permMat e‖ * ‖A‖) * 1 :=
        mul_le_mul (l2_opNorm_mul _ _) hP' (norm_nonneg _) (mul_nonneg (norm_nonneg _) hA)
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- **The `L²` operator norm is invariant under reindexing.** -/
theorem l2_opNorm_reindex {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (e : m ≃ n)
    (A : Matrix m m ℝ) : ‖reindex e e A‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e A) ?_
  have h := l2_opNorm_reindex_le e.symm (reindex e e A)
  have e' : reindex e.symm e.symm (reindex e e A) = A := by
    rw [reindex_apply, reindex_apply, submatrix_submatrix]; simp
  rwa [e'] at h

/-- `realCov` commutes with reindexing: `realCov(A∘e, B∘e) = realCov(A,B)∘(e ⊕ e)`. -/
theorem realCov_submatrix {K K' : Type*} (A B : Matrix K' K' ℂ) (e : K → K') :
    realCov (A.submatrix e e) (B.submatrix e e) = (realCov A B).submatrix (Sum.map e e) (Sum.map e e) := by
  ext (i | i) (j | j) <;> simp [realCov]

/-- **Transfer of the normalized bound of `lem:nlsparse`(a) to labelled rows**: if `e : S ≃ S'` matches the labels
(`lat L (e m) = ν m`) and the matrix of `lem_nlsparse_a` on `S'` is within `c` of `I`, then so is the normalized
covariance of the rows `w_m = \bar a(ν m)` on `S` at nominal values `D(m) = ½N₂(χ)g(ν m)`. -/
theorem normalized_rows_of_gram {κ' : Type*} [DecidableEq κ'] (ν : κ' → E) {n : ℕ} {g : E → ℝ}
    (hgm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hgi : Integrable g) (hge : ∀ ω, g (-ω) = g ω) (χ : E → ℝ)
    (t : Fin n → E) (u : Fin n → E → ℝ) (L : ℝ) (S : Finset κ') (S' : Finset (Fin d → ℤ)) (e : S ≃ S')
    (he : ∀ m : S, lat L ((e m : S') : Fin d → ℤ) = ν m) (htN : 0 ≤ tN2 χ) {c : ℝ}
    (hB : ‖realCov
        (Matrix.of fun k l : S' =>
          ⟪((1 / Real.sqrt (tN2 χ * g (lat L k)) : ℝ) : ℂ) • pVec g χ t u (lat L k),
            ((1 / Real.sqrt (tN2 χ * g (lat L l)) : ℝ) : ℂ) • pVec g χ t u (lat L l)⟫_ℂ)
        (Matrix.of fun k l : S' =>
          ⟪((1 / Real.sqrt (tN2 χ * g (lat L k)) : ℝ) : ℂ) • pVec g χ t u (lat L k),
            ((1 / Real.sqrt (tN2 χ * g (lat L l)) : ℝ) : ℂ) • pVec g χ t u (-lat L l)⟫_ℂ) - 1‖ ≤ c) :
    ‖nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S) *
        (rowsOn (fun m => nlRows χ u (ν m)) S * specCov volume t g * (rowsOn (fun m => nlRows χ u (ν m)) S)ᵀ) *
        nrmDiag (nomOn (fun m => tN2 χ / 2 * g (ν m)) S) - 1‖ ≤ c := by
  rw [rowsOn_pVec_normalized_idx ν hgm hg0 hgi hge χ t u S (fun k => by have := hg0 (ν k); positivity)]
  set A' : Matrix S' S' ℂ := Matrix.of fun k l : S' =>
    ⟪((1 / Real.sqrt (tN2 χ * g (lat L k)) : ℝ) : ℂ) • pVec g χ t u (lat L k),
      ((1 / Real.sqrt (tN2 χ * g (lat L l)) : ℝ) : ℂ) • pVec g χ t u (lat L l)⟫_ℂ
  set B' : Matrix S' S' ℂ := Matrix.of fun k l : S' =>
    ⟪((1 / Real.sqrt (tN2 χ * g (lat L k)) : ℝ) : ℂ) • pVec g χ t u (lat L k),
      ((1 / Real.sqrt (tN2 χ * g (lat L l)) : ℝ) : ℂ) • pVec g χ t u (-lat L l)⟫_ℂ
  have hsc : ∀ k l : S, (((Real.sqrt (2 * (tN2 χ / 2 * g (ν k)) * (2 * (tN2 χ / 2 * g (ν l))))) : ℝ) : ℂ)⁻¹ =
      ((1 / Real.sqrt (tN2 χ * g (ν k)) : ℝ) : ℂ) * ((1 / Real.sqrt (tN2 χ * g (ν l)) : ℝ) : ℂ) := by
    intro k l
    have h2 : ∀ x, 2 * (tN2 χ / 2 * x) = tN2 χ * x := fun x => by ring
    rw [h2, h2, Real.sqrt_mul (mul_nonneg htN (hg0 _)), ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1
    rw [one_div, one_div, mul_inv]
  have hA : (Matrix.of fun k l : S => ⟪pVec g χ t u (ν k), pVec g χ t u (ν l)⟫_ℂ /
      ((Real.sqrt (2 * (tN2 χ / 2 * g (ν k)) * (2 * (tN2 χ / 2 * g (ν l)))) : ℝ) : ℂ)) = A'.submatrix e e := by
    ext k l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, A', he]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, div_eq_mul_inv, hsc]
    ring
  have hB' : (Matrix.of fun k l : S => ⟪pVec g χ t u (ν k), pVec g χ t u (-(ν l))⟫_ℂ /
      ((Real.sqrt (2 * (tN2 χ / 2 * g (ν k)) * (2 * (tN2 χ / 2 * g (ν l)))) : ℝ) : ℂ)) = B'.submatrix e e := by
    ext k l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, B', he]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, div_eq_mul_inv, hsc]
    ring
  rw [hA, hB', realCov_submatrix]
  have h1 : (1 : Matrix (S ⊕ S) (S ⊕ S) ℝ) =
      (1 : Matrix (S' ⊕ S') (S' ⊕ S') ℝ).submatrix (Sum.map e e) (Sum.map e e) :=
    (submatrix_one_equiv (Equiv.sumCongr e e)).symm
  rw [h1, show (realCov A' B').submatrix (Sum.map e e) (Sum.map e e) -
      (1 : Matrix (S' ⊕ S') (S' ⊕ S') ℝ).submatrix (Sum.map e e) (Sum.map e e) =
      (realCov A' B' - 1).submatrix (Sum.map e e) (Sum.map e e) from rfl]
  have := l2_opNorm_reindex (Equiv.sumCongr e e).symm (realCov A' B' - 1)
  rw [reindex_apply, Equiv.symm_symm] at this
  rw [show (Sum.map e e : S ⊕ S → S' ⊕ S') = ⇑(Equiv.sumCongr e e) from rfl, this]
  exact hB

/-- `lat L (R m) = lcPt d (2πR/L) m`: the lattice `(2π/L)Rℤ^d` of `lem:nlsparse` as the lattice `sℤ^d` of (FR3). -/
theorem lat_smul (L : ℝ) (R : ℕ) (m : Fin d → ℤ) : lat L ((R : ℤ) • m) = lcPt d (2 * Real.pi * R / L) m := by
  ext i
  simp only [lat, lcPt, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Multiplication by `R ≥ 1` as an embedding of `ℤ^d`. -/
def smulEmb (R : ℕ) (hR : 0 < R) : (Fin d → ℤ) ↪ (Fin d → ℤ) :=
  ⟨fun m => (R : ℤ) • m, fun m l h => by
    funext i
    have := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast hR.ne') this⟩

/-- **The frequency set of (FR3) satisfies the conditions of `lem:nlsparse`(a)**: for `S ⊆ bandIdx d s K H`,
`s = 2πR/L`, the labels `S' = R·S` satisfy `K/2 ≤ |lat L k| ≤ K`, `R | k` and `k + l ≠ 0` (half-space), and
`lat L (R m) = sm`. -/
theorem band_nlsparse_set {L : ℝ} (hL : 0 < L) {R : ℕ} (hR : 0 < R) {K : ℝ} {H : Set E} {u : E}
    (hH : HalfSpaceLike H u) {S : Finset (Fin d → ℤ)} (hS : S ⊆ bandIdx d (2 * Real.pi * R / L) K H) :
    (∀ k ∈ S.map (smulEmb R hR), ‖lat L k‖ ≤ K) ∧ (∀ k ∈ S.map (smulEmb R hR), K / 2 ≤ ‖lat L k‖) ∧
      (∀ k ∈ S.map (smulEmb R hR), ∀ i, (R : ℤ) ∣ k i) ∧
      (∀ k ∈ S.map (smulEmb R hR), ∀ l ∈ S.map (smulEmb R hR), k + l ≠ 0) ∧
      ∀ m : S, lat L ((Finset.equivMap (smulEmb R hR) S m : S.map (smulEmb R hR)) : Fin d → ℤ) =
        lcPt d (2 * Real.pi * R / L) m := by
  have hs : 0 < 2 * Real.pi * R / L := by have : (0 : ℝ) < R := by exact_mod_cast hR
                                          positivity
  have hmem : ∀ m ∈ S, lcPt d (2 * Real.pi * R / L) m ∈ GaussianLean.closedAnnulus (K / 2) K ∧
      lcPt d (2 * Real.pi * R / L) m ∈ H := fun m hm => (mem_bandIdx hs m).1 (hS hm)
  refine ⟨?_, ?_, ?_, ?_, fun m => ?_⟩
  · intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hk
    show ‖lat L ((R : ℤ) • m)‖ ≤ K
    rw [lat_smul]; exact (hmem m hm).1.2
  · intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hk
    show K / 2 ≤ ‖lat L ((R : ℤ) • m)‖
    rw [lat_smul]; exact (hmem m hm).1.1
  · intro k hk i
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hk
    exact ⟨m i, by simp [smulEmb]⟩
  · intro k hk l hl hkl
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hk
    obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hl
    have h0 : m' = -m := by
      have hR' : ((R : ℤ)) ≠ 0 := by exact_mod_cast hR.ne'
      funext i
      have h := congrFun hkl i
      have e : ((smulEmb R hR) m + (smulEmb R hR) m') i = (R : ℤ) * (m i + m' i) := by
        show (R : ℤ) * m i + (R : ℤ) * m' i = _; ring
      have : (R : ℤ) * (m i + m' i) = 0 := by rw [← e, h]; rfl
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hR'
      · simp only [Pi.neg_apply]; linarith
    have hneg : lcPt d (2 * Real.pi * R / L) m' = -lcPt d (2 * Real.pi * R / L) m := by
      rw [h0]; ext i; simp [lcPt]
    exact hH.disj _ (hmem m hm).2 (hneg ▸ (hmem m' hm').2)
  · show lat L ((R : ℤ) • (m : Fin d → ℤ)) = _
    rw [lat_smul]

/-- **Scale invariance of the normalized bound**: `Δ(cD)(cA)Δ(cD) = Δ(D)AΔ(D)` for `c > 0`, `D ≥ 0`. -/
theorem nrmDiag_scale {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) {D : κ → ℝ}
    (hD : ∀ i, 0 ≤ D i) (A : Matrix κ κ ℝ) :
    nrmDiag (fun i => c * D i) * (c • A) * nrmDiag (fun i => c * D i) = nrmDiag D * A * nrmDiag D := by
  ext p q
  simp only [nrmDiag, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul hc.le, Real.sqrt_mul hc.le, mul_inv, mul_inv]
  have hs : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  calc (Real.sqrt c)⁻¹ * (Real.sqrt (D p))⁻¹ * (c * A p q) * ((Real.sqrt c)⁻¹ * (Real.sqrt (D q))⁻¹)
      = ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c) * ((Real.sqrt (D p))⁻¹ * A p q * (Real.sqrt (D q))⁻¹) := by ring
    _ = _ := by rw [hs, one_mul]

/-- **Scale invariance for the rows**: the normalized covariance of the rows on `S` under `Σ[cg]` at nominal values
`cD` equals that under `Σ[g]` at `D` (`c > 0`, `D ≥ 0`). -/
theorem normalized_rows_scale {κ' : Type*} [DecidableEq κ'] {n : ℕ} (w : κ' → Fin n → ℂ) (S : Finset κ')
    (x : Fin n → E) (g : E → ℝ) {c : ℝ} (hc : 0 < c) {D : κ' → ℝ} (hD : ∀ k, 0 ≤ D k) :
    nrmDiag (nomOn (fun k => c * D k) S) * (rowsOn w S * specCov volume x (fun ω => c * g ω) * (rowsOn w S)ᵀ) *
        nrmDiag (nomOn (fun k => c * D k) S) =
      nrmDiag (nomOn D S) * (rowsOn w S * specCov volume x g * (rowsOn w S)ᵀ) * nrmDiag (nomOn D S) := by
  have e1 : nomOn (fun k => c * D k) S = fun p => c * nomOn D S p := by funext p; cases p <;> rfl
  rw [e1, specCov_const_mul x c g, Matrix.mul_smul, Matrix.smul_mul]
  exact nrmDiag_scale hc (fun p => by cases p <;> exact hD _) _

/-! ### Rows on a sub-design (`exists_isLPRWeights_sub` gives weights on a separated sub-design `t ∘ e`) -/

/-- Rows on the sub-design `e : Fin k → Fin n`, extended by zero to the full design. -/
def extRows {κ' : Type*} {n k : ℕ} (e : Fin k → Fin n) (w : κ' → Fin k → ℂ) : κ' → Fin n → ℂ :=
  fun κ j => ∑ i, if e i = j then w κ i else 0

lemma rowsOn_extRows {κ' : Type*} [DecidableEq κ'] {n k : ℕ} (e : Fin k → Fin n) (w : κ' → Fin k → ℂ)
    (S : Finset κ') :
    rowsOn (extRows e w) S = rowsOn w S * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id := by
  ext p j
  rcases p with p | p <;>
  simp [rowsOn, realRows, extRows, Matrix.mul_apply, Matrix.one_apply, Complex.re_sum, Complex.im_sum,
    apply_ite, eq_comm]

lemma sel_mul_mul_sel {n k : ℕ} (e : Fin k → Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id * A * ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id)ᵀ =
      A.submatrix e e := by
  ext i i'
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- **Rows on a sub-design**: `W_ext Σ W_extᵀ = W Σ_{e,e} Wᵀ` (`Σ[g]` on `x` restricted to `x ∘ e`). -/
theorem rowsOn_extRows_specCov {κ' : Type*} [DecidableEq κ'] {n k : ℕ} (e : Fin k → Fin n)
    (w : κ' → Fin k → ℂ) (S : Finset κ') (x : Fin n → E) (g : E → ℝ) :
    rowsOn (extRows e w) S * specCov volume x g * (rowsOn (extRows e w) S)ᵀ =
      rowsOn w S * specCov volume (x ∘ e) g * (rowsOn w S)ᵀ := by
  rw [rowsOn_extRows, Matrix.transpose_mul]
  have : rowsOn w S * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id * specCov volume x g *
      (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id)ᵀ * (rowsOn w S)ᵀ) =
      rowsOn w S * ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id * specCov volume x g *
        ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id)ᵀ) * (rowsOn w S)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, sel_mul_mul_sel]
  rfl

/-- **Rows on an injective sub-design**: `W_ext W_extᵀ = W Wᵀ`. -/
theorem rowsOn_extRows_gram {κ' : Type*} [DecidableEq κ'] {n k : ℕ} {e : Fin k → Fin n}
    (he : Function.Injective e) (w : κ' → Fin k → ℂ) (S : Finset κ') :
    rowsOn (extRows e w) S * (rowsOn (extRows e w) S)ᵀ = rowsOn w S * (rowsOn w S)ᵀ := by
  rw [rowsOn_extRows, Matrix.transpose_mul]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id * ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id)ᵀ = 1 := by
    have := sel_mul_mul_sel e (1 : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.mul_one] at this
    rw [this]
    exact Matrix.submatrix_one_embedding ⟨e, he⟩
  calc rowsOn w S * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id *
        (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id)ᵀ * (rowsOn w S)ᵀ)
      = rowsOn w S * ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id *
        ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id)ᵀ) * (rowsOn w S)ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, Matrix.mul_one]

end GaussianLean
