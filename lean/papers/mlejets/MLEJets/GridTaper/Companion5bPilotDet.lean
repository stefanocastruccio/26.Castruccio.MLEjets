import MLEJets.GridTaper.Companion5bStatement
/-!
# Companion Theorem 5(b): the deterministic part of the gridded ratio pilot (algebraic core)

(companion paper: `supplement_aos_flat.tex`, proof of Lemma `lem:gridpilot`: with
`v^h_k = ‖χ̂‖²|k|^{-2β}{c_0(θ, k̂) + |u|^{2β}Ψ^c_0(u)}{1 + O(|k|^{-min(γ_1,2)})}`, `u = hk`, `c_0 ≥ c > 0` and `Ψ^c_0`
bounded on `{|u| ≤ c'π}`, "`log(v^h_{2k}/v^h_k) = -2β log 2 + O(|u|^{2β}) + O(|k|^{-min(γ_1,2)})`", since `k` and `2k`
have the same direction; then the average over `𝓡''_M`.)

* `abs_log_one_add_le`: `|log(1+x)| ≤ 2|x|` for `|x| ≤ 1/2`.
* `log_ratio_two_le`: the displayed estimate, for numbers of the displayed form (the factor `c_0(θ, k̂)` is the same at
  `k` and `2k`; `s = |u|`, `(2s)` at `2k`).
* `avg_ratio_sub_beta_le`: averaging, `|-(2 log 2)⁻¹ avg_k t_k - β| ≤ δ/(2 log 2)` when `|t_k + 2β log 2| ≤ δ`.
* `rate_window`: the exponent arithmetic of the last claim of Lemma `lem:gridpilot`: for `M ≍ h^{-(1-η)}` the three
  terms `h^{(1-η)d/2}`, `h^{(1-η)m}`, `h^{2βη}` are `o(h^{d/4} log(1/h)^{-3/2})` under the window
  `d/(8β) < η < min(1/2, 1 - d/(4m))`.
-/

open Filter Real
open scoped Topology

noncomputable section

namespace Microergodic.C5b

/-- `|log(1+x)| ≤ 2|x|` for `|x| ≤ 1/2`. -/
lemma abs_log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have h1 : 1 / 2 ≤ 1 + x := by have := neg_abs_le x; linarith
  have hp : 0 < 1 + x := by linarith
  have up : Real.log (1 + x) ≤ x := by have := Real.log_le_sub_one_of_pos hp; linarith
  have lo : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hp
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [e] at lo
  have lo' : -(2 * |x|) ≤ x / (1 + x) := by
    rw [le_div_iff₀ hp]
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_neg h]; nlinarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [le_abs_self x]

/-- **The log-ratio along a direction.** With `v₁ = A r^{-2β}(c + s^{2β}Ψ₁)(1+ε₁)` (frequency `k`, `|k| = r`,
`|hk| = s`) and `v₂ = A(2r)^{-2β}(c + (2s)^{2β}Ψ₂)(1+ε₂)` (frequency `2k`), `c ≥ c₀ > 0`, `|Ψᵢ| ≤ B`,
`(2s)^{2β}B ≤ c₀/2` and `|εᵢ| ≤ 1/2`:
`|log(v₂/v₁) + 2β log 2| ≤ 4B(2s)^{2β}/c₀ + 2(|ε₁| + |ε₂|)`. -/
theorem log_ratio_two_le {A r s c c₀ B Ψ₁ Ψ₂ ε₁ ε₂ β : ℝ} (hA : 0 < A) (hr : 0 < r) (hs : 0 ≤ s) (hβ : 0 ≤ β)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hΨ₁ : |Ψ₁| ≤ B) (hΨ₂ : |Ψ₂| ≤ B) (hsB : (2 * s) ^ (2 * β) * B ≤ c₀ / 2)
    (hε₁ : |ε₁| ≤ 1 / 2) (hε₂ : |ε₂| ≤ 1 / 2) :
    |Real.log ((A * (2 * r) ^ (-(2 * β)) * (c + (2 * s) ^ (2 * β) * Ψ₂) * (1 + ε₂)) /
        (A * r ^ (-(2 * β)) * (c + s ^ (2 * β) * Ψ₁) * (1 + ε₁))) + 2 * β * Real.log 2| ≤
      4 * B * (2 * s) ^ (2 * β) / c₀ + 2 * (|ε₁| + |ε₂|) := by
  have hcpos : 0 < c := lt_of_lt_of_le hc₀ hc
  have hB : 0 ≤ B := (abs_nonneg _).trans hΨ₁
  have hss : s ^ (2 * β) ≤ (2 * s) ^ (2 * β) :=
    Real.rpow_le_rpow hs (by linarith) (by positivity)
  set x₁ := s ^ (2 * β) * Ψ₁ / c
  set x₂ := (2 * s) ^ (2 * β) * Ψ₂ / c
  have hx₁ : |x₁| ≤ (2 * s) ^ (2 * β) * B / c₀ := by
    simp only [x₁]
    rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs _), abs_of_pos hcpos]
    rw [div_le_div_iff₀ hcpos hc₀]
    have : s ^ (2 * β) * |Ψ₁| ≤ (2 * s) ^ (2 * β) * B :=
      mul_le_mul hss hΨ₁ (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
    exact mul_le_mul this hc hc₀.le (mul_nonneg (Real.rpow_nonneg (by linarith) _) hB)
  have hx₂ : |x₂| ≤ (2 * s) ^ (2 * β) * B / c₀ := by
    simp only [x₂]
    rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos hcpos]
    rw [div_le_div_iff₀ hcpos hc₀]
    have h0 : 0 ≤ (2 * s) ^ (2 * β) := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΨ₂ h0) hc hc₀.le (mul_nonneg h0 hB)
  have hhalf : (2 * s) ^ (2 * β) * B / c₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hc₀]; linarith
  have e1 : c + s ^ (2 * β) * Ψ₁ = c * (1 + x₁) := by simp only [x₁]; field_simp
  have e2 : c + (2 * s) ^ (2 * β) * Ψ₂ = c * (1 + x₂) := by simp only [x₂]; field_simp
  have p1 : 0 < 1 + x₁ := by have := neg_abs_le x₁; linarith
  have p2 : 0 < 1 + x₂ := by have := neg_abs_le x₂; linarith
  have q1 : 0 < 1 + ε₁ := by have := neg_abs_le ε₁; linarith
  have q2 : 0 < 1 + ε₂ := by have := neg_abs_le ε₂; linarith
  have h2r : (2 * r) ^ (-(2 * β)) = 2 ^ (-(2 * β)) * r ^ (-(2 * β)) := Real.mul_rpow (by norm_num) hr.le
  have hr' : 0 < r ^ (-(2 * β)) := Real.rpow_pos_of_pos hr _
  have key : (A * (2 * r) ^ (-(2 * β)) * (c + (2 * s) ^ (2 * β) * Ψ₂) * (1 + ε₂)) /
      (A * r ^ (-(2 * β)) * (c + s ^ (2 * β) * Ψ₁) * (1 + ε₁)) =
      2 ^ (-(2 * β)) * ((1 + x₂) * (1 + ε₂)) / ((1 + x₁) * (1 + ε₁)) := by
    rw [e1, e2, h2r]; field_simp
  rw [key, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul p2.ne' q2.ne', Real.log_mul p1.ne' q1.ne', Real.log_rpow (by norm_num)]
  have l1 := abs_log_one_add_le (hx₁.trans hhalf)
  have l2 := abs_log_one_add_le (hx₂.trans hhalf)
  have l3 := abs_log_one_add_le hε₁
  have l4 := abs_log_one_add_le hε₂
  have : 4 * B * (2 * s) ^ (2 * β) / c₀ = 2 * ((2 * s) ^ (2 * β) * B / c₀) + 2 * ((2 * s) ^ (2 * β) * B / c₀) := by
    ring
  rw [this]
  have hsplit : -(2 * β) * Real.log 2 + (Real.log (1 + x₂) + Real.log (1 + ε₂)) -
      (Real.log (1 + x₁) + Real.log (1 + ε₁)) + 2 * β * Real.log 2 =
      Real.log (1 + x₂) - Real.log (1 + x₁) + (Real.log (1 + ε₂) - Real.log (1 + ε₁)) := by ring
  rw [hsplit]
  calc |Real.log (1 + x₂) - Real.log (1 + x₁) + (Real.log (1 + ε₂) - Real.log (1 + ε₁))|
      ≤ |Real.log (1 + x₂)| + |Real.log (1 + x₁)| + (|Real.log (1 + ε₂)| + |Real.log (1 + ε₁)|) := by
        refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
    _ ≤ _ := by nlinarith

/-- **Averaging**: if `|t_k + 2β log 2| ≤ δ` on a nonempty `R`, then
`|-(2 log 2)⁻¹ (#R)⁻¹ ∑_{k∈R} t_k - β| ≤ δ/(2 log 2)`. -/
theorem avg_ratio_sub_beta_le {ι : Type*} (R : Finset ι) (hR : R.Nonempty) (t : ι → ℝ) {β δ : ℝ}
    (ht : ∀ k ∈ R, |t k + 2 * β * Real.log 2| ≤ δ) :
    |-(2 * Real.log 2)⁻¹ * (R.card : ℝ)⁻¹ * ∑ k ∈ R, t k - β| ≤ δ / (2 * Real.log 2) := by
  have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith
  have hc : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  have e : -(2 * Real.log 2)⁻¹ * (R.card : ℝ)⁻¹ * ∑ k ∈ R, t k - β =
      -((2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹ * ∑ k ∈ R, (t k + 2 * β * Real.log 2))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hl), abs_mul, abs_of_pos (inv_pos.2 hc)]
  have hs : |∑ k ∈ R, (t k + 2 * β * Real.log 2)| ≤ R.card * δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ R, |t k + 2 * β * Real.log 2| ≤ ∑ _k ∈ R, δ := Finset.sum_le_sum ht
      _ = R.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hl).le
  rw [inv_mul_le_iff₀ hc]
  exact hs

/-! ### The exponent window -/

/-- `h^a = o(h^b log(1/h)^{-3/2})` as `h → 0⁺` when `b < a`, in ratio form. -/
theorem rpow_div_rate_tendsto {a b : ℝ} (hab : b < a) :
    Tendsto (fun h : ℝ => h ^ a / (h ^ b * Real.log (1 / h) ^ (-(3 / 2 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun x : ℝ => Real.log x ^ (3 / 2 : ℝ) / x ^ (a - b)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (3 / 2) (sub_pos.2 hab)).tendsto_div_nhds_zero
  have hinv : Tendsto (fun h : ℝ => 1 / h) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  refine (hx.comp hinv).congr' ?_
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  filter_upwards [self_mem_nhdsWithin, h1] with h hh h1
  have hh : 0 < h := hh
  have hL : 0 < Real.log (1 / h) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hh, h1⟩)
  simp only [Function.comp]
  rw [Real.rpow_neg hL.le, one_div h, Real.inv_rpow hh.le, Real.rpow_sub hh]
  field_simp

/-- **The window of Lemma `lem:gridpilot`** (exponent arithmetic): with `0 < d`, `0 < β`, `0 < m` and
`d/(8β) < η < min(1/2, 1 - d/(4m))`, each of `(1-η)d/2`, `(1-η)m`, `2βη` exceeds `d/4`, so the three terms
`h^{(1-η)d/2}`, `h^{(1-η)m}`, `h^{2βη}` are `o(h^{d/4} log(1/h)^{-3/2})`. -/
theorem window_exponents {d β m η : ℝ} (hd : 0 < d) (hβ : 0 < β) (hm : 0 < m)
    (h1 : d / (8 * β) < η) (h2 : η < min (1 / 2) (1 - d / (4 * m))) :
    d / 4 < (1 - η) * d / 2 ∧ d / 4 < (1 - η) * m ∧ d / 4 < 2 * β * η := by
  have hη2 : η < 1 / 2 := lt_of_lt_of_le h2 (min_le_left _ _)
  have hη3 : η < 1 - d / (4 * m) := lt_of_lt_of_le h2 (min_le_right _ _)
  refine ⟨by nlinarith, ?_, ?_⟩
  · have : d / (4 * m) < 1 - η := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith
  · rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith

end Microergodic.C5b
