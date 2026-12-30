import GaussianLean.Eigenvalues.Pencil
import GaussianLean.Elementary.LogCosh

/-!
# Ostrowski-type comparison for a pencil close to a diagonal pencil, and the affinity bound

If `(1-ε) D_j ≤ A_j ≤ (1+ε) D_j` (Loewner order) with `D_j = diag d_j`, `d_j > 0`, and `B` diagonalizes the pencil
`(A₁, A₂)` with generalized eigenvalues `μ`, then the counts of `μ` and of the ratios `r = d₂/d₁` compare with the factors
`(1±ε)/(1∓ε)`. Consequently the sorted `log μ` and sorted `log r` differ by at most `log((1+ε)/(1-ε)) ≤ 3ε`, and
`½ ∑ min{ζ(log μᵢ),1} ≥ ¼ ∑ min{ζ(log rᵢ),1} - (9/16) m ε²`.
-/

namespace GaussianLean

open Matrix Module Submodule Finset

variable {n : ℕ}

lemma quad_diagonal (d x : Fin n → ℝ) : x ⬝ᵥ diagonal d *ᵥ x = ∑ i, d i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma quad_le_of_posSemidef {M N : Matrix (Fin n) (Fin n) ℝ} (h : (N - M).PosSemidef) (x : Fin n → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ x ⬝ᵥ N *ᵥ x := by
  have := h.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at this
  linarith

open Classical in
/-- Lower count: `#{ρᵢ ≥ t} ≤ #{μᵢ ≥ t}` with `ρᵢ = rᵢ (1-ε)/(1+ε)`, for `t ≥ 0`. -/
lemma ostrowski_lower (A₁ A₂ B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (mu d₁ d₂ : Fin n → ℝ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hd₁ : ∀ i, 0 < d₁ i) (h₁ : B * A₁ * Bᵀ = 1) (h₂ : B * A₂ * Bᵀ = diagonal mu)
    (hA₁ : ((1 + ε) • diagonal d₁ - A₁).PosSemidef) (hA₂ : (A₂ - (1 - ε) • diagonal d₂).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    (univ.filter fun i => t ≤ d₂ i / d₁ i * ((1 - ε) / (1 + ε))).card ≤ (univ.filter fun i => t ≤ mu i).card := by
  have hεp : 0 < 1 + ε := by linarith
  obtain ⟨W, hWdim, hW⟩ := exists_nonneg_subspace (LinearEquiv.refl ℝ (Fin n → ℝ))
    (fun i => (1 - ε) * d₂ i - t * ((1 + ε) * d₁ i))
  have hq : ∀ x ∈ W, 0 ≤ ∑ i, (mu i - t) * (coordEquiv B hB x i) ^ 2 := by
    intro x hx
    rw [← pencil_form A₁ A₂ B hB mu h₁ h₂ t x, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have a1 := quad_le_of_posSemidef hA₁ x
    have a2 := quad_le_of_posSemidef hA₂ x
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad_diagonal] at a1 a2
    have hw := hW x hx
    simp only [LinearEquiv.refl_apply] at hw
    have : ∑ i, ((1 - ε) * d₂ i - t * ((1 + ε) * d₁ i)) * x i ^ 2 =
        (1 - ε) * ∑ i, d₂ i * x i ^ 2 - t * ((1 + ε) * ∑ i, d₁ i * x i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this] at hw
    nlinarith
  have h1 := finrank_le_card_nonneg (coordEquiv B hB) (fun i => mu i - t) W hq
  simp only [sub_nonneg] at h1
  have e : (univ.filter fun i => t ≤ d₂ i / d₁ i * ((1 - ε) / (1 + ε))) =
      (univ.filter fun i => 0 ≤ (1 - ε) * d₂ i - t * ((1 + ε) * d₁ i)) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    have := hd₁ i
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  rw [e, ← hWdim]; exact h1


open Classical in
/-- Upper count: `#{μᵢ ≥ t} ≤ #{rᵢ (1+ε)/(1-ε) ≥ t}`, for `t ≥ 0`. -/
lemma ostrowski_upper (A₁ A₂ B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (mu d₁ d₂ : Fin n → ℝ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hd₁ : ∀ i, 0 < d₁ i) (h₁ : B * A₁ * Bᵀ = 1) (h₂ : B * A₂ * Bᵀ = diagonal mu)
    (hA₁ : (A₁ - (1 - ε) • diagonal d₁).PosSemidef) (hA₂ : ((1 + ε) • diagonal d₂ - A₂).PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) :
    (univ.filter fun i => t ≤ mu i).card ≤ (univ.filter fun i => t ≤ d₂ i / d₁ i * ((1 + ε) / (1 - ε))).card := by
  have hεm : 0 < 1 - ε := by linarith
  obtain ⟨W, hWdim, hW⟩ := exists_nonneg_subspace (coordEquiv B hB) (fun i => mu i - t)
  have hq : ∀ x ∈ W, 0 ≤ ∑ i, ((1 + ε) * d₂ i - t * ((1 - ε) * d₁ i)) * ((LinearEquiv.refl ℝ (Fin n → ℝ)) x i) ^ 2 := by
    intro x hx
    have hw := hW x hx
    rw [← pencil_form A₁ A₂ B hB mu h₁ h₂ t x, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at hw
    have a1 := quad_le_of_posSemidef hA₁ x
    have a2 := quad_le_of_posSemidef hA₂ x
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quad_diagonal] at a1 a2
    simp only [LinearEquiv.refl_apply]
    have : ∑ i, ((1 + ε) * d₂ i - t * ((1 - ε) * d₁ i)) * x i ^ 2 =
        (1 + ε) * ∑ i, d₂ i * x i ^ 2 - t * ((1 - ε) * ∑ i, d₁ i * x i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this]
    nlinarith
  have h1 := finrank_le_card_nonneg (LinearEquiv.refl ℝ (Fin n → ℝ)) _ W hq
  have e : (univ.filter fun i => t ≤ d₂ i / d₁ i * ((1 + ε) / (1 - ε))) =
      (univ.filter fun i => 0 ≤ (1 + ε) * d₂ i - t * ((1 - ε) * d₁ i)) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    have := hd₁ i
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  simp only [sub_nonneg] at hWdim
  rw [e, ← hWdim]; exact h1

/-- Counting a predicate along the sorted rearrangement. -/
lemma card_sortedN_pred {m : ℕ} (f : Fin m → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    ((range m).filter fun j => P (sortedN f j)).card = (univ.filter fun i => P (f i)).card := by
  have h1 := sum_sortedN f (fun x => if P x then (1 : ℝ) else 0)
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

open Classical in
/-- **Affinity bound for a pencil close to a diagonal pencil.** With `(1-ε)D_j ≤ A_j ≤ (1+ε)D_j`, `0 ≤ ε ≤ 1/3`, the
generalized eigenvalues `μ` of `(A₁, A₂)` and the ratios `rᵢ = d₂ᵢ/d₁ᵢ` satisfy
`½ ∑ min{ζ(log μᵢ),1} ≥ ¼ ∑ min{ζ(log rᵢ),1} - (9/16) n ε²`. -/
theorem affinity_bound (A₁ A₂ B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) (mu d₁ d₂ : Fin n → ℝ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) (hmu : ∀ i, 0 < mu i)
    (h₁ : B * A₁ * Bᵀ = 1) (h₂ : B * A₂ * Bᵀ = diagonal mu)
    (hA₁u : ((1 + ε) • diagonal d₁ - A₁).PosSemidef) (hA₁l : (A₁ - (1 - ε) • diagonal d₁).PosSemidef)
    (hA₂u : ((1 + ε) • diagonal d₂ - A₂).PosSemidef) (hA₂l : (A₂ - (1 - ε) • diagonal d₂).PosSemidef) :
    (1 / 4) * ∑ i, min (zeta (Real.log (d₂ i / d₁ i))) 1 - (9 / 16) * n * ε ^ 2 ≤
      (1 / 2) * ∑ i, min (zeta (Real.log (mu i))) 1 := by
  have hε1 : ε < 1 := by linarith
  set r : Fin n → ℝ := fun i => d₂ i / d₁ i
  have hr : ∀ i, 0 < r i := fun i => div_pos (hd₂ i) (hd₁ i)
  set cm := (1 - ε) / (1 + ε)
  set cp := (1 + ε) / (1 - ε)
  have hcm : 0 < cm := div_pos (by linarith) (by linarith)
  have hcp : 0 < cp := div_pos (by linarith) (by linarith)
  set ρ := sortedN r
  set σ := sortedN mu
  have hρpos : ∀ j < n, 0 < ρ j := by intro j hj; simp only [ρ, sortedN, extN, hj, dite_true]; exact hr _
  have hσpos : ∀ j < n, 0 < σ j := by intro j hj; simp only [σ, sortedN, extN, hj, dite_true]; exact hmu _
  have monoS : ∀ c : ℝ, 0 < c → MonotoneOn (fun j => c * ρ j) (Set.Iio n) := fun c hc a ha b hb hab =>
    mul_le_mul_of_nonneg_left (sortedN_mono r ha hb hab) hc.le
  -- lower: cm ρ ≤ σ
  have cl : ∀ t, ((range n).filter fun j => t ≤ cm * ρ j).card ≤ ((range n).filter fun j => t ≤ σ j).card + 0 := by
    intro t
    rw [card_sortedN_pred r (fun x => t ≤ cm * x), card_sortedN_pred mu (fun x => t ≤ x), add_zero]
    rcases le_or_gt 0 t with ht | ht
    · have := ostrowski_lower A₁ A₂ B hB mu d₁ d₂ ε hε0 hε1 hd₁ h₁ h₂ hA₁u hA₂l t ht
      simpa [r, cm, mul_comm] using this
    · have : (univ.filter fun i => t ≤ mu i) = univ := by
        ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; linarith [hmu i]
      rw [this]; exact Finset.card_le_univ _
  have cu : ∀ t, ((range n).filter fun j => t ≤ σ j).card ≤ ((range n).filter fun j => t ≤ cp * ρ j).card + 0 := by
    intro t
    rw [card_sortedN_pred r (fun x => t ≤ cp * x), card_sortedN_pred mu (fun x => t ≤ x), add_zero]
    rcases le_or_gt 0 t with ht | ht
    · have := ostrowski_upper A₁ A₂ B hB mu d₁ d₂ ε hε0 hε1 hd₁ h₁ h₂ hA₁l hA₂u t ht
      simpa [r, cp, mul_comm] using this
    · have : (univ.filter fun i => t ≤ cp * r i) = univ := by
        ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
        have := mul_pos hcp (hr i); linarith
      rw [this, card_univ, Fintype.card_fin]
      exact (Finset.card_le_univ _).trans (by simp)
  have il := sorted_interlace (fun j => cm * ρ j) σ (monoS cm hcm) (sortedN_mono mu) cl
  have iu := sorted_interlace σ (fun j => cp * ρ j) (sortedN_mono mu) (monoS cp hcp) cu
  -- logs
  set L := Real.log ((1 + ε) / (1 - ε))
  have hL : L ≤ 3 * ε := log_ratio_le ε hε0 hε
  have hcmL : Real.log cm = -L := by
    simp only [cm, L]; rw [← Real.log_inv, inv_div]
  have he : ∀ j ∈ range n, |Real.log (σ j) - Real.log (ρ j)| ≤ 3 * ε := by
    intro j hj
    rw [Finset.mem_range] at hj
    have a := il j (by simpa using hj)
    have b := iu j (by simpa using hj)
    simp only [add_zero] at a b
    have hρ := hρpos j hj; have hσ := hσpos j hj
    have la : Real.log cm + Real.log (ρ j) ≤ Real.log (σ j) := by
      rw [← Real.log_mul hcm.ne' hρ.ne']; exact Real.log_le_log (mul_pos hcm hρ) a
    have lb : Real.log (σ j) ≤ L + Real.log (ρ j) := by
      rw [show L = Real.log cp from rfl, ← Real.log_mul hcp.ne' hρ.ne']; exact Real.log_le_log hσ b
    rw [abs_le]; constructor <;> linarith
  have main := sum_min_zeta_ge (range n) (fun j => Real.log (ρ j)) (fun j => Real.log (σ j) - Real.log (ρ j)) ε he
  simp only [add_sub_cancel, card_range] at main
  have s1 := sum_sortedN r (fun x => min (zeta (Real.log x)) 1)
  have s2 := sum_sortedN mu (fun x => min (zeta (Real.log x)) 1)
  rw [s1, s2] at main
  exact main

end GaussianLean
