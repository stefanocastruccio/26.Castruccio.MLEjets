import Mathlib
import GaussianLean.Matrices.SimultaneousDiag

/-!
# Markov/affinity bounds and Gaussian Loewner brackets

* `markov_affinity`: for probability densities `p₀, q` (w.r.t. any reference measure `ν`), Markov's inequality for
  `(q/p₀)^{1/2}`: `P₀(q ≥ e^{-t} p₀) ≤ e^{t/2} ∫ (p₀ q)^{1/2} dν` (the right side is `e^{t/2}` times the Hellinger affinity).
* `far_markov_union`: brackets `q_θ ≤ K q⁺_Q` on a finite cover plus a union bound:
  `P₀(sup_θ q_θ ≥ e^{-t} p₀) ≤ ∑_Q e^{t/2} K^{1/2} ∫ (p₀ q⁺_Q)^{1/2}`.
* Gaussian brackets: `Σ⁻ ≤ Σ ≤ Σ⁺` (Loewner order) gives `det Σ⁻ ≤ det Σ` and `xᵀ(Σ⁺)⁻¹x ≤ xᵀΣ⁻¹x`, hence the Gaussian
  density bound `φ_Σ ≤ (det Σ⁺/det Σ⁻)^{1/2} φ_{Σ⁺}`, and `Σ⁺ ≤ e^δ Σ⁻` gives `(det Σ⁺/det Σ⁻)^{1/2} ≤ e^{nδ/2}`.
-/

namespace GaussianLean

open MeasureTheory Real Matrix
open scoped ENNReal

section Markov

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)

/-- Pointwise step: `e^{-t} p ≤ q` implies `p ≤ e^{t/2} (p q)^{1/2}`. -/
lemma le_exp_half_mul_sqrt {p q : ℝ≥0∞} (t : ℝ) (h : ENNReal.ofReal (exp (-t)) * p ≤ q) :
    p ≤ ENNReal.ofReal (exp (t / 2)) * (p * q) ^ (1 / 2 : ℝ) := by
  have hhalf : (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ := by norm_num
  have h1 : p ^ 2 ≤ ENNReal.ofReal (exp t) * (p * q) := by
    calc p ^ 2 = (ENNReal.ofReal (exp t) * ENNReal.ofReal (exp (-t))) * p * p := by
          rw [← ENNReal.ofReal_mul (exp_pos t).le, ← exp_add, add_neg_cancel, exp_zero, ENNReal.ofReal_one,
            one_mul, sq]
      _ = ENNReal.ofReal (exp t) * (p * (ENNReal.ofReal (exp (-t)) * p)) := by ring
      _ ≤ ENNReal.ofReal (exp t) * (p * q) := by gcongr
  calc p = (p ^ 2) ^ (1 / 2 : ℝ) := by rw [hhalf, ENNReal.pow_rpow_inv_natCast two_ne_zero]
    _ ≤ (ENNReal.ofReal (exp t) * (p * q)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal (exp (t / 2)) * (p * q) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (exp_pos t).le
          (by norm_num), ← exp_mul]
        ring_nf

/-- **Markov step** of `prop:far`: `P₀(q ≥ e^{-t} p₀) ≤ e^{t/2} ∫ (p₀ q)^{1/2} dν`, `P₀ = p₀ ν`. -/
theorem markov_affinity {p₀ q : Ω → ℝ≥0∞} (hp : Measurable p₀) (hq : Measurable q) (t : ℝ) :
    ν.withDensity p₀ {x | ENNReal.ofReal (exp (-t)) * p₀ x ≤ q x} ≤
      ENNReal.ofReal (exp (t / 2)) * ∫⁻ x, (p₀ x * q x) ^ (1 / 2 : ℝ) ∂ν := by
  set A := {x | ENNReal.ofReal (exp (-t)) * p₀ x ≤ q x}
  have hA : MeasurableSet A := measurableSet_le (measurable_const.mul hp) hq
  have hm : Measurable fun x => (p₀ x * q x) ^ (1 / 2 : ℝ) := (hp.mul hq).pow_const _
  rw [withDensity_apply _ hA, ← lintegral_const_mul _ hm]
  calc ∫⁻ x in A, p₀ x ∂ν ≤ ∫⁻ x in A, ENNReal.ofReal (exp (t / 2)) * (p₀ x * q x) ^ (1 / 2 : ℝ) ∂ν :=
        setLIntegral_mono (hm.const_mul _) fun x hx => le_exp_half_mul_sqrt t hx
    _ ≤ ∫⁻ x, ENNReal.ofReal (exp (t / 2)) * (p₀ x * q x) ^ (1 / 2 : ℝ) ∂ν := setLIntegral_le_lintegral _ _

/-- **Brackets and union bound** (proof of `prop:far`). Parameters `θ ∈ Θfar` are covered by finitely many cubes
`cube Q`, `Q ∈ s` (`s` nonempty, `#s = 𝒩ₙ`); on each cube the densities are dominated by a multiple `K` of an upper
bracket density `q⁺_Q`. Then, with `sup_θ L_n(θ) ≥ -t` written as `sup_θ q_θ ≥ e^{-t} p₀`,
`P₀(sup_θ q_θ ≥ e^{-t} p₀) ≤ ∑_Q e^{t/2} K^{1/2} ∫ (p₀ q⁺_Q)^{1/2}`. The event need not be measurable (outer measure). -/
theorem far_markov_union {Θ ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Θfar : Set Θ) (cube : ι → Set Θ)
    (hcover : ∀ θ ∈ Θfar, ∃ Q ∈ s, θ ∈ cube Q) {p₀ : Ω → ℝ≥0∞} (hp : Measurable p₀)
    (dens : Θ → Ω → ℝ≥0∞) (qplus : ι → Ω → ℝ≥0∞) (hq : ∀ Q, Measurable (qplus Q)) (K : ℝ≥0∞)
    (hbr : ∀ Q ∈ s, ∀ θ ∈ cube Q, ∀ x, dens θ x ≤ K * qplus Q x) (t : ℝ) :
    ν.withDensity p₀ {x | ENNReal.ofReal (exp (-t)) * p₀ x ≤ ⨆ θ ∈ Θfar, dens θ x} ≤
      ∑ Q ∈ s, ENNReal.ofReal (exp (t / 2)) * K ^ (1 / 2 : ℝ) *
        ∫⁻ x, (p₀ x * qplus Q x) ^ (1 / 2 : ℝ) ∂ν := by
  set A : ι → Set Ω := fun Q => {x | ENNReal.ofReal (exp (-t)) * p₀ x ≤ K * qplus Q x}
  have hsub : {x | ENNReal.ofReal (exp (-t)) * p₀ x ≤ ⨆ θ ∈ Θfar, dens θ x} ⊆ ⋃ Q ∈ s, A Q := by
    intro x hx
    obtain ⟨Q, hQ, hQe⟩ := Finset.exists_mem_eq_sup s hs fun Q => K * qplus Q x
    have hle : (⨆ θ ∈ Θfar, dens θ x) ≤ s.sup fun Q => K * qplus Q x := by
      refine iSup₂_le fun θ hθ => ?_
      obtain ⟨Q', hQ', hθQ'⟩ := hcover θ hθ
      exact (hbr Q' hQ' θ hθQ' x).trans (Finset.le_sup (f := fun Q => K * qplus Q x) hQ')
    exact Set.mem_biUnion hQ (show _ ≤ _ from (le_trans hx (hle.trans hQe.le)))
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le s A).trans (Finset.sum_le_sum fun Q _ => ?_))
  have := markov_affinity ν hp ((hq Q).const_mul K) t
  refine this.trans (le_of_eq ?_)
  have hm : Measurable fun x => (p₀ x * qplus Q x) ^ (1 / 2 : ℝ) := (hp.mul (hq Q)).pow_const _
  rw [mul_assoc, ← lintegral_const_mul _ hm]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  ring_nf

end Markov


section Matrix

variable {n : ℕ}

/-- Determinant monotonicity in the Loewner order: `S₀ ≤ S₁` (positive definite) gives `det S₀ ≤ det S₁`. -/
theorem det_le_det_of_loewner {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    (h : (S₁ - S₀).PosSemidef) : S₀.det ≤ S₁.det := by
  obtain ⟨B, -, hB0, lam, hlam, hB1⟩ := exists_simultaneous_diag S₀ S₁ h₀ h₁
  have hD : (diagonal lam - 1).PosSemidef := by
    have := h.mul_mul_conjTranspose_same B
    rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, hB0, hB1] at this
  have hl1 : ∀ i, 1 ≤ lam i := fun i => by
    have := hD.diag_nonneg (i := i)
    simp [Matrix.sub_apply] at this; linarith
  have e0 := congrArg det hB0
  have e1 := congrArg det hB1
  rw [det_mul, det_mul, det_transpose, det_one] at e0
  rw [det_mul, det_mul, det_transpose, det_diagonal] at e1
  have hp : (1 : ℝ) ≤ ∏ i, lam i := Finset.one_le_prod₀ fun i _ => hl1 i
  nlinarith [sq_nonneg B.det, h₀.det_pos, h₁.det_pos]

lemma dotProduct_congr_mulVec (B M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Bᵀ * M * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ (M *ᵥ (B *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Inverse antitonicity in the Loewner order, quadratic-form version: `S₀ ≤ S₁` gives `xᵀS₁⁻¹x ≤ xᵀS₀⁻¹x`. -/
theorem quad_inv_le_of_loewner {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef)
    (h : (S₁ - S₀).PosSemidef) (x : Fin n → ℝ) : x ⬝ᵥ S₁⁻¹ *ᵥ x ≤ x ⬝ᵥ S₀⁻¹ *ᵥ x := by
  obtain ⟨B, hBu, hB0, lam, hlam, hB1⟩ := exists_simultaneous_diag S₀ S₁ h₀ h₁
  have hD : (diagonal lam - 1).PosSemidef := by
    have := h.mul_mul_conjTranspose_same B
    rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, hB0, hB1] at this
  have hl1 : ∀ i, 1 ≤ lam i := fun i => by
    have := hD.diag_nonneg (i := i)
    simp [Matrix.sub_apply] at this; linarith
  have hBB : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).1 hBu)
  have hinv0 : S₀⁻¹ = Bᵀ * 1 * B := by
    apply inv_eq_right_inv
    calc S₀ * (Bᵀ * 1 * B) = (B⁻¹ * B) * S₀ * Bᵀ * B := by rw [hBB]; simp [Matrix.mul_assoc]
      _ = B⁻¹ * (B * S₀ * Bᵀ) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB0, Matrix.mul_one, hBB]
  have hinv1 : S₁⁻¹ = Bᵀ * diagonal (fun i => (lam i)⁻¹) * B := by
    apply inv_eq_right_inv
    calc S₁ * (Bᵀ * diagonal (fun i => (lam i)⁻¹) * B)
        = (B⁻¹ * B) * S₁ * Bᵀ * diagonal (fun i => (lam i)⁻¹) * B := by rw [hBB]; simp [Matrix.mul_assoc]
      _ = B⁻¹ * ((B * S₁ * Bᵀ) * diagonal (fun i => (lam i)⁻¹)) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hB1, diagonal_mul_diagonal]
        have : (fun i => lam i * (lam i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hlam i).ne'
        rw [this, diagonal_one, Matrix.mul_one, hBB]
  rw [hinv0, hinv1, dotProduct_congr_mulVec, dotProduct_congr_mulVec]
  set y := B *ᵥ x
  simp only [dotProduct, mulVec_diagonal, one_mulVec]
  refine Finset.sum_le_sum fun i _ => ?_
  have : (lam i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hl1 i)
  nlinarith [sq_nonneg (y i)]

/-- The centred Gaussian density on `ℝⁿ` with covariance `S` (formula; Mathlib does not yet identify it as the density of
`multivariateGaussian 0 S`). -/
noncomputable def gaussDens (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * exp (-(x ⬝ᵥ S⁻¹ *ᵥ x) / 2)

/-- **Gaussian brackets** (proof of `prop:far`): `Σ⁻ ≤ Σ ≤ Σ⁺` gives `φ_Σ ≤ (det Σ⁺/det Σ⁻)^{1/2} φ_{Σ⁺}`. -/
theorem gaussDens_le_bracket {Sm S Sp : Matrix (Fin n) (Fin n) ℝ} (hm : Sm.PosDef) (hS : S.PosDef) (hp : Sp.PosDef)
    (h1 : (S - Sm).PosSemidef) (h2 : (Sp - S).PosSemidef) (x : Fin n → ℝ) :
    gaussDens S x ≤ (Sp.det / Sm.det) ^ (1 / 2 : ℝ) * gaussDens Sp x := by
  have dm := hm.det_pos
  have dS := hS.det_pos
  have dp := hp.det_pos
  have hdet : Sm.det ≤ S.det := det_le_det_of_loewner hm hS h1
  have hq := quad_inv_le_of_loewner hS hp h2 x
  have hc : (Sp.det / Sm.det) ^ (1 / 2 : ℝ) * Sp.det ^ (-(1 : ℝ) / 2) = Sm.det ^ (-(1 : ℝ) / 2) := by
    rw [div_rpow dp.le dm.le, show (-(1 : ℝ) / 2) = -(1 / 2) by ring, rpow_neg dp.le, rpow_neg dm.le]
    have : 0 < Sp.det ^ (1 / 2 : ℝ) := rpow_pos_of_pos dp _
    field_simp
  have hr : S.det ^ (-(1 : ℝ) / 2) ≤ Sm.det ^ (-(1 : ℝ) / 2) := rpow_le_rpow_of_nonpos dm hdet (by norm_num)
  have he : exp (-(x ⬝ᵥ S⁻¹ *ᵥ x) / 2) ≤ exp (-(x ⬝ᵥ Sp⁻¹ *ᵥ x) / 2) := exp_le_exp.2 (by linarith)
  unfold gaussDens
  have h2π : 0 < (2 * π) ^ (-(n : ℝ) / 2) := rpow_pos_of_pos (by positivity) _
  calc (2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) * exp (-(x ⬝ᵥ S⁻¹ *ᵥ x) / 2)
      ≤ (2 * π) ^ (-(n : ℝ) / 2) * Sm.det ^ (-(1 : ℝ) / 2) * exp (-(x ⬝ᵥ Sp⁻¹ *ᵥ x) / 2) := by gcongr
    _ = _ := by rw [← hc]; ring

/-- `Σ⁺ ≤ e^δ Σ⁻` gives `(det Σ⁺/det Σ⁻)^{1/2} ≤ e^{nδ/2}`. -/
theorem det_ratio_le {Sm Sp : Matrix (Fin n) (Fin n) ℝ} (hm : Sm.PosDef) (hp : Sp.PosDef) {δ : ℝ}
    (h : (exp δ • Sm - Sp).PosSemidef) : (Sp.det / Sm.det) ^ (1 / 2 : ℝ) ≤ exp (n * δ / 2) := by
  have hd := det_le_det_of_loewner hp (hm.smul (exp_pos δ)) h
  rw [det_smul, Fintype.card_fin, ← exp_natCast_mul] at hd
  have dm := hm.det_pos
  have : Sp.det / Sm.det ≤ exp (n * δ) := by rw [div_le_iff₀ dm]; exact hd
  calc (Sp.det / Sm.det) ^ (1 / 2 : ℝ) ≤ exp (n * δ) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow (div_nonneg hp.det_pos.le dm.le) this (by norm_num)
    _ = exp (n * δ / 2) := by rw [← exp_mul]; ring_nf

end Matrix


/-- `|min{x²,1} - min{y²,1}| ≤ 2|x - y|` (proof of `prop:far`). -/
theorem abs_min_sq_one_sub_le (x y : ℝ) : |min (x ^ 2) 1 - min (y ^ 2) 1| ≤ 2 * |x - y| := by
  have hxy : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  rw [hx2, hy2]
  set a := |x|; set b := |y|
  have ha : 0 ≤ a := abs_nonneg x
  have hb : 0 ≤ b := abs_nonneg y
  rw [abs_le] at hxy ⊢
  obtain ⟨h1, h2⟩ := hxy
  rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1
  · rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    constructor <;> nlinarith
  · rw [min_eq_left (by nlinarith), min_eq_right (by nlinarith)]
    constructor <;> nlinarith
  · rw [min_eq_right (by nlinarith), min_eq_left (by nlinarith)]
    constructor <;> nlinarith
  · rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
    constructor <;> nlinarith [abs_nonneg (x - y)]

end GaussianLean
