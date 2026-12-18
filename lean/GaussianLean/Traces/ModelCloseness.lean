import Mathlib

/-!
# Normalized vectors close to a model (`lem:tv-close`, Hilbert-space part)

In a normed space `H` over `𝕜 = ℝ` or `ℂ` (the paper's `𝓗₁ = L²(f)`), let `p_k, q_k ∈ H`, `k ∈ K` finite, with
`‖p_k - q_k‖ ≤ ε‖q_k‖` and `‖∑ c_k (p_k - q_k)/‖q_k‖‖ ≤ ε|c|`, `0 ≤ ε ≤ 1/4`, and let `u_k = p_k/‖p_k‖`,
`ũ_k = q_k/‖q_k‖`, `δ_k = u_k - ũ_k`, `|c| = (∑|c_k|²)^{1/2}`.

* `normalize_sub_decomp`: `δ = (‖q‖/‖p‖)(p-q)/‖q‖ + α ũ` with `α = ‖q‖/‖p‖ - 1`, `‖q‖/‖p‖ ≤ 4/3`, `|α| ≤ (4/3)ε`;
* `norm_delta_le`: `‖δ_k‖ ≤ 3ε`;
* `epsU_le`: if `‖∑ c_k ũ_k‖ ≤ γ^{1/2}|c|` (`γ ≥ ‖G̃‖_op`), then `‖∑ c_k δ_k‖ ≤ 2(1 + γ^{1/2})ε|c|`
  (`ε_U ≤ 2(1+‖G̃‖_op^{1/2})ε`);
* `weighted_delta_le`: for any linear `T` (multiplication by `W^{1/2}`), `‖Tδ_k‖ ≤ (4/3)‖T(p_k-q_k)‖/‖q_k‖ + (4/3)ε‖Tũ_k‖`;
  with `‖T(p_k-q_k)‖² ≤ ε'²W_*f(k)`, `‖Tũ_k‖² ≤ C W_*`, `‖q_k‖² ≥ c f(k)` this is the weighted claim
  `‖Tδ_k‖² ≤ C'(ε'² + ε²)W_*` (`weighted_delta_sq_le`);
* `dk_le`: the step of (a)/(b): if `‖Xφ‖ ≤ B(‖Wφ‖ + w‖φ‖)` for all `φ` (the norm form of the pointwise bound
  `|g - g(k)| ≤ B(w_γ + w_γ(k))`, `X` = multiplication by `g - g(k)`, `W` by `w_γ`), `‖Wδ‖ ≤ C₁εw`, `‖Wũ‖ ≤ C₂w`,
  `‖δ‖ ≤ 3ε`, then `d_k = ‖Xδ‖ + ‖Xũ‖‖δ‖ ≤ B(C₁ + 6 + 3C₂)εw`.
-/

noncomputable section
set_option autoImplicit false

namespace GaussianLean.ModelClose

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

variable (𝕜) in
/-- `x/‖x‖`. -/
def nrmz (x : H) : H := ((‖x‖ : 𝕜))⁻¹ • x

/-- The `ℓ²` norm of a finite coefficient vector. -/
def l2 {K : Type*} [Fintype K] (c : K → 𝕜) : ℝ := Real.sqrt (∑ k, ‖c k‖ ^ 2)

lemma norm_nrmz {x : H} (hx : x ≠ 0) : ‖nrmz 𝕜 x‖ = 1 := by
  rw [nrmz, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma l2_nonneg {K : Type*} [Fintype K] (c : K → 𝕜) : 0 ≤ l2 c := Real.sqrt_nonneg _

/-- Scaling coefficients by factors of modulus `≤ b` scales `|c|` by at most `b`. -/
lemma l2_mul_le {K : Type*} [Fintype K] (c β : K → 𝕜) {b : ℝ} (hb : 0 ≤ b) (hβ : ∀ k, ‖β k‖ ≤ b) :
    l2 (fun k => c k * β k) ≤ b * l2 c := by
  unfold l2
  rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (sq_nonneg b)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hβ k) 2) (sq_nonneg _)

variable {p q : H} {ε : ℝ}

/-- **Decomposition** `u - ũ = (‖q‖/‖p‖)(p-q)/‖q‖ + α ũ`, with `‖q‖/‖p‖ ≤ 4/3`, `|α| ≤ (4/3)ε`. -/
theorem normalize_sub_decomp (hq : q ≠ 0) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hpq : ‖p - q‖ ≤ ε * ‖q‖) :
    p ≠ 0 ∧ nrmz 𝕜 p - nrmz 𝕜 q =
        ((‖q‖ / ‖p‖ : ℝ) : 𝕜) • (((‖q‖ : 𝕜))⁻¹ • (p - q)) + ((‖q‖ / ‖p‖ - 1 : ℝ) : 𝕜) • nrmz 𝕜 q ∧
      ‖q‖ / ‖p‖ ≤ 4 / 3 ∧ |‖q‖ / ‖p‖ - 1| ≤ 4 / 3 * ε := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hp_ge : (1 - ε) * ‖q‖ ≤ ‖p‖ := by
    have := norm_sub_norm_le q p
    rw [norm_sub_rev] at this
    nlinarith
  have hpn : 0 < ‖p‖ := lt_of_lt_of_le (by nlinarith) hp_ge
  have hp : p ≠ 0 := norm_pos_iff.mp hpn
  have hratio : ‖q‖ / ‖p‖ ≤ 4 / 3 := by
    rw [div_le_iff₀ hpn]; nlinarith
  refine ⟨hp, ?_, hratio, ?_⟩
  · have hpc : ((‖p‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hpn.ne'
    have hqc : ((‖q‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hqn.ne'
    simp only [nrmz, smul_smul, smul_sub]
    push_cast
    have e1 : (‖q‖ : 𝕜) / ‖p‖ * (‖q‖ : 𝕜)⁻¹ = (‖p‖ : 𝕜)⁻¹ := by field_simp
    have e2 : ((‖q‖ : 𝕜) / ‖p‖ - 1) * (‖q‖ : 𝕜)⁻¹ = (‖p‖ : 𝕜)⁻¹ - (‖q‖ : 𝕜)⁻¹ := by field_simp
    rw [e1, e2, sub_smul]
    abel
  · have hd : |‖q‖ - ‖p‖| ≤ ε * ‖q‖ := by
      have := abs_norm_sub_norm_le q p
      rw [norm_sub_rev] at this
      linarith
    rw [show ‖q‖ / ‖p‖ - 1 = (‖q‖ - ‖p‖) / ‖p‖ by field_simp, abs_div, abs_of_pos hpn,
      div_le_iff₀ hpn]
    have h34 : ‖q‖ ≤ 4 / 3 * ‖p‖ := by nlinarith [norm_nonneg q]
    have := mul_le_mul_of_nonneg_left h34 hε0
    linarith

/-- **`‖δ_k‖ ≤ 3ε`** (`lem:tv-close`, first claim). -/
theorem norm_delta_le (hq : q ≠ 0) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hpq : ‖p - q‖ ≤ ε * ‖q‖) :
    ‖nrmz 𝕜 p - nrmz 𝕜 q‖ ≤ 3 * ε := by
  obtain ⟨_, he, hr, ha⟩ := normalize_sub_decomp (𝕜 := 𝕜) hq hε0 hε hpq
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, norm_inv,
    RCLike.norm_ofReal, abs_norm, norm_nrmz hq, mul_one]
  have h1 : ‖q‖⁻¹ * ‖p - q‖ ≤ ε := by
    rw [inv_mul_le_iff₀ hqn]; linarith
  have hr0 : 0 ≤ ‖q‖ / ‖p‖ := by positivity
  rw [abs_of_nonneg hr0]
  have h2 : ‖q‖ / ‖p‖ * (‖q‖⁻¹ * ‖p - q‖) ≤ 4 / 3 * ε :=
    mul_le_mul hr h1 (by positivity) (by norm_num)
  linarith

/-- **`ε_U ≤ 2(1 + ‖G̃‖_op^{1/2})ε`** (`lem:tv-close`, second claim). -/
theorem epsU_le {K : Type*} [Fintype K] {P Q : K → H} (hQ : ∀ k, Q k ≠ 0) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hPQ : ∀ k, ‖P k - Q k‖ ≤ ε * ‖Q k‖)
    (hgram : ∀ c : K → 𝕜, ‖∑ k, c k • (((‖Q k‖ : 𝕜))⁻¹ • (P k - Q k))‖ ≤ ε * l2 c)
    {γ : ℝ} (hγ : 0 ≤ γ) (hGt : ∀ c : K → 𝕜, ‖∑ k, c k • nrmz 𝕜 (Q k)‖ ≤ Real.sqrt γ * l2 c)
    (c : K → 𝕜) :
    ‖∑ k, c k • (nrmz 𝕜 (P k) - nrmz 𝕜 (Q k))‖ ≤ 2 * (1 + Real.sqrt γ) * ε * l2 c := by
  have hd := fun k => normalize_sub_decomp (𝕜 := 𝕜) (hQ k) hε0 hε (hPQ k)
  set β : K → 𝕜 := fun k => ((‖Q k‖ / ‖P k‖ : ℝ) : 𝕜)
  set α : K → 𝕜 := fun k => ((‖Q k‖ / ‖P k‖ - 1 : ℝ) : 𝕜)
  have hsplit : ∑ k, c k • (nrmz 𝕜 (P k) - nrmz 𝕜 (Q k)) =
      ∑ k, (c k * β k) • (((‖Q k‖ : 𝕜))⁻¹ • (P k - Q k)) + ∑ k, (c k * α k) • nrmz 𝕜 (Q k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hd k).2.1]
    simp only [smul_add, smul_smul, α, β, mul_assoc]
  have hβ : ∀ k, ‖β k‖ ≤ 4 / 3 := fun k => by
    simp only [β, RCLike.norm_ofReal]
    rw [abs_of_nonneg (by positivity)]; exact (hd k).2.2.1
  have hα : ∀ k, ‖α k‖ ≤ 4 / 3 * ε := fun k => by
    simp only [α, RCLike.norm_ofReal]; exact (hd k).2.2.2
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 := (hgram fun k => c k * β k).trans
    (mul_le_mul_of_nonneg_left (l2_mul_le c β (by norm_num) hβ) hε0)
  have h2 := (hGt fun k => c k * α k).trans
    (mul_le_mul_of_nonneg_left (l2_mul_le c α (by positivity) hα) (Real.sqrt_nonneg γ))
  have hc := l2_nonneg c
  have hs := Real.sqrt_nonneg γ
  nlinarith [mul_nonneg hs (mul_nonneg hε0 hc)]

/-- **Weighted bound** (`lem:tv-close`, third claim, general form): for a linear `T`,
`‖Tδ‖ ≤ (4/3)‖T(p-q)‖/‖q‖ + (4/3)ε‖Tũ‖`. -/
theorem weighted_delta_le (hq : q ≠ 0) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hpq : ‖p - q‖ ≤ ε * ‖q‖)
    (T : H →ₗ[𝕜] H) :
    ‖T (nrmz 𝕜 p - nrmz 𝕜 q)‖ ≤ 4 / 3 * (‖T (p - q)‖ / ‖q‖) + 4 / 3 * ε * ‖T (nrmz 𝕜 q)‖ := by
  obtain ⟨_, he, hr, ha⟩ := normalize_sub_decomp (𝕜 := 𝕜) hq hε0 hε hpq
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [he, map_add, map_smul, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, norm_inv,
    RCLike.norm_ofReal, abs_norm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖q‖ / ‖p‖)]
  have e : ‖q‖⁻¹ * ‖T (p - q)‖ = ‖T (p - q)‖ / ‖q‖ := by rw [inv_mul_eq_div]
  rw [e]
  gcongr

/-- **Weighted claim of `lem:tv-close`**: if `‖T(p-q)‖² ≤ ε'² W f`, `‖Tũ‖² ≤ C W`, `‖q‖² ≥ c f` (`c, f > 0`,
`W, C ≥ 0`), then `‖Tδ‖² ≤ (32/9)(ε'²/c + C ε²) W`. -/
theorem weighted_delta_sq_le (hq : q ≠ 0) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hpq : ‖p - q‖ ≤ ε * ‖q‖)
    (T : H →ₗ[𝕜] H) {ε' W f c C : ℝ} (hc : 0 < c) (hf : 0 < f) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (h1 : ‖T (p - q)‖ ^ 2 ≤ ε' ^ 2 * W * f) (h2 : ‖T (nrmz 𝕜 q)‖ ^ 2 ≤ C * W)
    (h3 : c * f ≤ ‖q‖ ^ 2) :
    ‖T (nrmz 𝕜 p - nrmz 𝕜 q)‖ ^ 2 ≤ 32 / 9 * (ε' ^ 2 / c + C * ε ^ 2) * W := by
  have hb := weighted_delta_le hq hε0 hε hpq T
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  set x := ‖T (p - q)‖ / ‖q‖
  set y := ‖T (nrmz 𝕜 q)‖
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ^ 2 ≤ ε' ^ 2 / c * W := by
    simp only [x]
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc ‖T (p - q)‖ ^ 2 ≤ ε' ^ 2 * W * f := h1
      _ = ε' ^ 2 / c * W * (c * f) := by field_simp
      _ ≤ ε' ^ 2 / c * W * ‖q‖ ^ 2 := by gcongr
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hab : (4 / 3 * x + 4 / 3 * ε * y) ^ 2 ≤ 2 * (16 / 9) * (x ^ 2 + ε ^ 2 * y ^ 2) := by
    nlinarith [sq_nonneg (x - ε * y)]
  have hy2 : ε ^ 2 * y ^ 2 ≤ C * ε ^ 2 * W := by
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε); nlinarith
  nlinarith

/-- **The `d_k` step of `lem:tv-close`(a)–(b)**: if `‖Xφ‖ ≤ B(‖Wφ‖ + w‖φ‖)` for all `φ`, `‖Wδ‖ ≤ C₁εw`,
`‖Wũ‖ ≤ C₂w`, `‖δ‖ ≤ 3ε`, `‖ũ‖ = 1`, then `‖Xδ‖ + ‖Xũ‖‖δ‖ ≤ B(C₁ + 6 + 3C₂)εw`. -/
theorem dk_le (X Wm : H → H) {B w C1 C2 : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) (hε0 : 0 ≤ ε)
    (hX : ∀ φ, ‖X φ‖ ≤ B * (‖Wm φ‖ + w * ‖φ‖)) {δ ut : H} (hδ : ‖δ‖ ≤ 3 * ε) (hut : ‖ut‖ = 1)
    (hWδ : ‖Wm δ‖ ≤ C1 * ε * w) (hWu : ‖Wm ut‖ ≤ C2 * w) :
    ‖X δ‖ + ‖X ut‖ * ‖δ‖ ≤ B * (C1 + 6 + 3 * C2) * ε * w := by
  have h1 := hX δ
  have h2 := hX ut
  rw [hut, mul_one] at h2
  have hC2 : 0 ≤ C2 * w := (norm_nonneg _).trans hWu
  have e1 : ‖X δ‖ ≤ B * (C1 * ε * w + w * (3 * ε)) := h1.trans (by gcongr)
  have e2 : ‖X ut‖ ≤ B * (C2 * w + w) := h2.trans (by gcongr)
  have e3 : ‖X ut‖ * ‖δ‖ ≤ B * (C2 * w + w) * (3 * ε) :=
    mul_le_mul e2 hδ (norm_nonneg _) (by positivity)
  nlinarith

end GaussianLean.ModelClose
