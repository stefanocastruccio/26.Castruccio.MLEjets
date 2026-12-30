import GaussianLean.Eigenvalues.Inertia
import GaussianLean.Eigenvalues.SortedInterlacing

/-!
# Finite-rank change of a matrix pencil

Let `(A₀, A_g)` and `(Ã₀, Ã_g)` be pencils diagonalized by invertible `B`, `B̃` (`B A₀ Bᵀ = I`, `B A_g Bᵀ = diag μ`, and the
same with tildes). If `Ã₀ x = A₀ x` and `Ã_g x = A_g x` on a subspace `K` of codimension at most `k`, then for every `t`,
`#{μᵢ ≥ t} ≤ #{μ̃ᵢ ≥ t} + k`; consequently `∑ φ(μ̃ᵢ) ≥ ∑ φ(μᵢ) - 2k` for `φ` with values in `[0,1]`, nonincreasing on `(0,1]`
and nondecreasing on `[1,∞)`. This is the pencil lemma used for restricted likelihoods (finite-rank changes of covariance pairs).
-/

namespace GaussianLean

open Matrix Module Submodule Finset

variable {n : ℕ}

/-- The quadratic form of `A` in the coordinates `y = (B⁻¹)ᵀ x`, when `B A Bᵀ = diag d`. -/
lemma quad_eq_sum_of_congr (A B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (d : Fin n → ℝ)
    (h : B * A * Bᵀ = diagonal d) (x : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, d i * ((B⁻¹)ᵀ *ᵥ x) i ^ 2 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hdetT : IsUnit Bᵀ.det := by rwa [det_transpose]
  have hA : A = B⁻¹ * diagonal d * (B⁻¹)ᵀ := by
    rw [← h, Matrix.transpose_nonsing_inv]
    calc A = (B⁻¹ * B) * A * (Bᵀ * Bᵀ⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mul, Matrix.mul_one]
      _ = B⁻¹ * (B * A * Bᵀ) * Bᵀ⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The coordinate change `x ↦ (B⁻¹)ᵀ x` as a linear equivalence. -/
noncomputable def coordEquiv (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' ((B⁻¹)ᵀ)) (Matrix.toLin' Bᵀ)
    (by
      have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one,
        Matrix.toLin'_one])
    (by
      have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.transpose_one,
        Matrix.toLin'_one])

lemma coordEquiv_apply (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (x : Fin n → ℝ) :
    coordEquiv B hB x = (B⁻¹)ᵀ *ᵥ x := by
  simp [coordEquiv]
  rw [Matrix.mulVec_transpose]

/-- The pencil form `xᵀ (A_g - t A₀) x = ∑ (μᵢ - t) yᵢ²`. -/
lemma pencil_form (A₀ Ag B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (mu : Fin n → ℝ)
    (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu) (t : ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Ag - t • A₀) *ᵥ x = ∑ i, (mu i - t) * (coordEquiv B hB x i) ^ 2 := by
  have h : B * (Ag - t • A₀) * Bᵀ = diagonal fun i => mu i - t := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hg, Matrix.mul_smul, Matrix.smul_mul, h₀, Matrix.smul_one_eq_diagonal,
      ← diagonal_sub]
  rw [quad_eq_sum_of_congr _ B hB _ h x]
  simp [coordEquiv_apply]

open Classical in
/-- **Pencil interlacing, counting form.** -/
theorem pencil_card_le_add (A₀ Ag At₀ Atg B Bt : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (hBt : IsUnit Bt)
    (mu mt : Fin n → ℝ) (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu)
    (ht₀ : Bt * At₀ * Btᵀ = 1) (htg : Bt * Atg * Btᵀ = diagonal mt)
    (K : Submodule ℝ (Fin n → ℝ)) (k : ℕ) (hK : n ≤ finrank ℝ K + k)
    (hK₀ : ∀ x ∈ K, At₀ *ᵥ x = A₀ *ᵥ x) (hKg : ∀ x ∈ K, Atg *ᵥ x = Ag *ᵥ x) (t : ℝ) :
    (univ.filter fun i => t ≤ mu i).card ≤ (univ.filter fun i => t ≤ mt i).card + k := by
  obtain ⟨W, hWdim, hW⟩ := exists_nonneg_subspace (coordEquiv B hB) (fun i => mu i - t)
  have hWK : ∀ x ∈ W ⊓ K, 0 ≤ ∑ i, (mt i - t) * (coordEquiv Bt hBt x i) ^ 2 := by
    intro x hx
    obtain ⟨hxW, hxK⟩ := mem_inf.mp hx
    rw [← pencil_form At₀ Atg Bt hBt mt ht₀ htg t x, Matrix.sub_mulVec, Matrix.smul_mulVec, hK₀ x hxK, hKg x hxK,
      ← Matrix.smul_mulVec, ← Matrix.sub_mulVec, pencil_form A₀ Ag B hB mu h₀ hg t x]
    exact hW x hxW
  have h1 := finrank_le_card_nonneg (coordEquiv Bt hBt) (fun i => mt i - t) (W ⊓ K) hWK
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W K
  have h3 := Submodule.finrank_le (W ⊔ K)
  simp only [Module.finrank_fin_fun] at h3
  simp only [sub_nonneg] at hWdim h1
  omega

/-- **Pencil lemma, sum form.** Under the hypotheses of `pencil_card_le_add` (and with `μ̃ᵢ > 0`), for `φ` with values in
`[0,1]`, nonincreasing on `(0,1]` and nondecreasing on `[1,∞)`, `∑ φ(μ̃ᵢ) ≥ ∑ φ(μᵢ) - 2k`. -/
theorem pencil_sum_phi (A₀ Ag At₀ Atg B Bt : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (hBt : IsUnit Bt)
    (mu mt : Fin n → ℝ) (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu)
    (ht₀ : Bt * At₀ * Btᵀ = 1) (htg : Bt * Atg * Btᵀ = diagonal mt)
    (K : Submodule ℝ (Fin n → ℝ)) (k : ℕ) (hK : n ≤ finrank ℝ K + k)
    (hK₀ : ∀ x ∈ K, At₀ *ᵥ x = A₀ *ᵥ x) (hKg : ∀ x ∈ K, Atg *ᵥ x = Ag *ᵥ x)
    (hpos : ∀ i, 0 < mt i) (phi : ℝ → ℝ) (h0 : ∀ x, 0 ≤ phi x) (hle : ∀ x, phi x ≤ 1)
    (hdec : AntitoneOn phi (Set.Ioc 0 1)) (hinc : MonotoneOn phi (Set.Ici 1)) :
    ∑ i, phi (mu i) - 2 * k ≤ ∑ i, phi (mt i) := by
  set s := sortedN mu
  set s' := sortedN mt
  have c1 : ∀ t, ((range n).filter fun j => t ≤ s j).card ≤ ((range n).filter fun j => t ≤ s' j).card + k := by
    intro t; rw [card_sortedN, card_sortedN]
    exact pencil_card_le_add A₀ Ag At₀ Atg B Bt hB hBt mu mt h₀ hg ht₀ htg K k hK hK₀ hKg t
  have c2 : ∀ t, ((range n).filter fun j => t ≤ s' j).card ≤ ((range n).filter fun j => t ≤ s j).card + k := by
    intro t; rw [card_sortedN, card_sortedN]
    exact pencil_card_le_add At₀ Atg A₀ Ag Bt B hBt hB mt mu ht₀ htg h₀ hg K k hK
      (fun x hx => (hK₀ x hx).symm) (fun x hx => (hKg x hx).symm) t
  have i1 := sorted_interlace s s' (sortedN_mono _) (sortedN_mono _) c1
  have i2 := sorted_interlace s' s (sortedN_mono _) (sortedN_mono _) c2
  have hp : ∀ i < n, 0 < s' i := by
    intro i hi; simp only [s', sortedN, extN, hi, dite_true, Function.comp_apply]; exact hpos _
  have := sum_phi_interlace n k s s' phi hp i2 i1 h0 hle hdec hinc
  rwa [sum_sortedN, sum_sortedN] at this

end GaussianLean
