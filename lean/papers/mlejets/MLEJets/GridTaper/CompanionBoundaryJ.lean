import MLEJets.GridTaper.CompanionLogShellJ
/-!
# Companion `thm:grid`(a), `J ≥ 1`: the boundary case `γ_J = d/2`, and `GridRegJ` for every model
(companion paper: `appendix.tex`, Section `app:grid`, "Riemann sums": `g_j(u) → ẽ_j(û) = e_j(û)/e_0(û)` as
`u → 0`; for `γ_j = d/2`, `D_{N,jj} ≍ log(1/h)`; the normalized cross terms with `j` vanish, and `G_c` has
`δ_{ij}` in row and column `j`)

* `GcHyp.gDir_sub_dir`: `|g_j(u) - ẽ_j(û)| ≤ K|u|^{2β}` on `{0 < |u| ≤ min(1, cπ)}`;
* `GridModelPaper.a_sq_lower`: `a_j(k)² ≥ |k|^{-2γ_j}(ẽ_j(k̂)²/2 - δ²)` for `|k| ≥ ρ`, `h|k| ≤ τ`;
* **`GridModelPaper.diag_rate_boundary`**: `D_{N,jj} ≥ c log(1/h)` when `γ_j = d/2` (dyadic shells,
  `dyadic_lower`; the error is controlled by `sum_rpow_neg_d_le`);
* `GridModelPaper.normGram_cross_tendsto`: `H̃_{N,ij} → 0` for `γ_i < d/2 = γ_j`;
* **`GridModelPaper.gridRegJ`**: `GridRegJ` for every model (interior and boundary).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d J : ℕ}

/-- The leading direction profile `ẽ_j(û) = e_j(û)/e_0(û)`. -/
def eDir (e : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) (y : Freq d) : ℝ := e j y / e 0 y

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

/-- `|g_j(u) - ẽ_j(û)| ≤ K|u|^{2β}` for `0 < |u| ≤ min(1, cπ)`. -/
theorem gDir_sub_dir (j : Fin (J + 1)) : ∃ K ≥ 0, ∀ u ∈ puncBall d (c * π), ‖u‖ ≤ 1 →
    |gDir e β γ j u - eDir e j (‖u‖⁻¹ • u)| ≤ K * ‖u‖ ^ (2 * β) := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  obtain ⟨y0, hy0, -⟩ := H.e_ne 0
  obtain ⟨ym, hym, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (H.e_cont 0)
  have hm0 := H.e0_pos ym hym
  obtain ⟨Mj, hMj⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont j)
  obtain ⟨M0, hM0⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont 0)
  obtain ⟨Pj, hPj⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias j _ (H.s_gt j))
  obtain ⟨P0, hP0⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias 0 (2 * β) H.two_beta)
  have hc0 : 0 ∈ closedBall (0 : Freq d) (c * π) := mem_closedBall_self H.r_pos.le
  have hMj0 : 0 ≤ Mj := (norm_nonneg _).trans (hMj y0 hy0)
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 y0 hy0)
  have hPj0 : 0 ≤ Pj := (norm_nonneg _).trans (hPj 0 hc0)
  have hP00 : 0 ≤ P0 := (norm_nonneg _).trans (hP0 0 hc0)
  refine ⟨(Pj * M0 + P0 * Mj) / (m * e 0 ym), by positivity, fun u hu hu1 => ?_⟩
  obtain ⟨hu0, -⟩ := mem_of_punc hu
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hs := normalize_mem_sphere hu0
  set n := e j (‖u‖⁻¹ • u)
  set E := e 0 (‖u‖⁻¹ • u)
  set t := ‖u‖ ^ (2 * β)
  set A := ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u
  set B := ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u
  have hE : e 0 ym ≤ E := hmin hs
  have hEp : 0 < E := lt_of_lt_of_le hm0 hE
  have hD : m ≤ E + B := hden u hu
  have hDp : 0 < E + B := lt_of_lt_of_le hm hD
  have ht0 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
  have hn : |n| ≤ Mj := by have := hMj _ hs; rwa [Real.norm_eq_abs] at this
  have hEb : |E| ≤ M0 := by have := hM0 _ hs; rwa [Real.norm_eq_abs] at this
  have hA : |A| ≤ Pj * t := by
    have h1 : ‖u‖ ^ (2 * β + γ j) ≤ t := by
      have h3 : ‖u‖ ^ γ j ≤ 1 := Real.rpow_le_one (norm_nonneg _) hu1 (H.gamma_nonneg j)
      calc ‖u‖ ^ (2 * β + γ j) = ‖u‖ ^ (2 * β) * ‖u‖ ^ γ j := Real.rpow_add hun _ _
        _ ≤ ‖u‖ ^ (2 * β) * 1 := mul_le_mul_of_nonneg_left h3 ht0
        _ = t := mul_one _
    have h2 : |aliasSum (e j) (2 * β + γ j) u| ≤ Pj := by have := hPj u hu.1; rwa [Real.norm_eq_abs] at this
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc _ ≤ t * Pj := mul_le_mul h1 h2 (abs_nonneg _) ht0
      _ = Pj * t := by ring
  have hB : |B| ≤ P0 * t := by
    have h2 : |aliasSum (e 0) (2 * β) u| ≤ P0 := by have := hP0 u hu.1; rwa [Real.norm_eq_abs] at this
    rw [abs_mul, abs_of_nonneg ht0, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 ht0
  have hg : gDir e β γ j u - eDir e j (‖u‖⁻¹ • u) = (A * E - B * n) / ((E + B) * E) := by
    simp only [gDir, eDir]
    rw [div_sub_div _ _ hDp.ne' hEp.ne']; ring
  rw [hg, abs_div, abs_of_pos (mul_pos hDp hEp), div_le_iff₀ (mul_pos hDp hEp)]
  have hnum : |A * E - B * n| ≤ (Pj * M0 + P0 * Mj) * t := by
    calc |A * E - B * n| ≤ |A| * |E| + |B| * |n| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ Pj * t * M0 + P0 * t * Mj := by
          gcongr
      _ = _ := by ring
  have hden2 : m * e 0 ym ≤ (E + B) * E := mul_le_mul hD hE hm0.le hDp.le
  have hK : (Pj * M0 + P0 * Mj) * t = (Pj * M0 + P0 * Mj) / (m * e 0 ym) * t * (m * e 0 ym) := by
    field_simp
  have hK0 : 0 ≤ (Pj * M0 + P0 * Mj) / (m * e 0 ym) * t := by positivity
  calc |A * E - B * n| ≤ _ := hnum
    _ = _ := hK
    _ ≤ (Pj * M0 + P0 * Mj) / (m * e 0 ym) * t * ((E + B) * E) := mul_le_mul_of_nonneg_left hden2 hK0

end GcHyp

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- `a_j(k)² ≥ |k|^{-2γ_j}(ẽ_j(k̂)²/2 - δ²)` for `|k| ≥ ρ` and `h|k| ≤ τ` (smoothing lemma plus
`g_j(u) → ẽ_j(û)`). -/
theorem a_sq_lower (j : Fin (J + 1)) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ∃ τ > 0, τ ≤ D.c * π ∧ ∀ N, ∀ k ∈ D.K N,
    ρ ≤ ‖freqPt D.L k‖ → D.h N * ‖freqPt D.L k‖ ≤ τ →
    ‖freqPt D.L k‖ ^ (-(2 * γ j)) * (eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k) ^ 2 / 2 - δ ^ 2) ≤
      D.a N k j ^ 2 := by
  have H := M.gcHyp
  have hr := H.r_pos
  obtain ⟨η, hη, hη'⟩ := M.a_smooth_eta j
  obtain ⟨K, hK0, hK⟩ := H.gDir_sub_dir j
  have hev : ∀ᶠ k in cofinite, |η k| ≤ δ / 2 := by
    have := hη.abs; rw [abs_zero] at this; exact this.eventually (ge_mem_nhds (half_pos hδ))
  obtain ⟨B, hB⟩ := ((Filter.eventually_cofinite.1 hev).image fun k => ‖freqPt D.L k‖).bddAbove
  have hβ : 0 < 2 * β := by linarith [H.beta_pos]
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), K * t ^ (2 * β) < δ / 2 := by
    have := (tendsto_rpow_zero hβ).const_mul K
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨τ, hτK, hτ⟩ := (ht.and (Ioo_mem_nhdsGT (lt_min one_pos hr))).exists
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : τ ≤ 1 := hτ.2.le.trans (min_le_left _ _)
  have hτc : τ ≤ D.c * π := hτ.2.le.trans (min_le_right _ _)
  refine ⟨max B 0 + 1, by positivity, τ, hτ0, hτc, fun N k hk hρk hτk => ?_⟩
  have hh := M.design.h_pos N
  have hkm := hk
  rw [GridDesign.K, mem_freqSet M.design.L_pos] at hkm
  have hkp : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.design.K0_pos hkm.2.1
  have hk0 : freqPt D.L k ≠ 0 := norm_pos_iff.1 hkp
  have hηk : |η k| ≤ δ / 2 := by
    by_contra hc
    have := hB ⟨k, hc, rfl⟩
    linarith [le_max_left B 0]
  set u := D.h N • freqPt D.L k
  have hun : ‖u‖ = D.h N * ‖freqPt D.L k‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
  have hu : u ∈ puncBall d (D.c * π) := by
    refine ⟨mem_closedBall_zero_iff.2 (by rw [hun]; linarith), ?_⟩
    simp only [Set.mem_singleton_iff, u, smul_eq_zero, not_or]; exact ⟨hh.ne', hk0⟩
  have hdir : ‖u‖⁻¹ • u = ‖freqPt D.L k‖⁻¹ • freqPt D.L k := normalize_smul hh _
  have hg := hK u hu (by rw [hun]; linarith)
  rw [hdir] at hg
  have hg2 : K * ‖u‖ ^ (2 * β) ≤ δ / 2 := by
    have : ‖u‖ ^ (2 * β) ≤ τ ^ (2 * β) := Real.rpow_le_rpow (norm_nonneg _) (by rw [hun]; exact hτk) hβ.le
    nlinarith
  set x := eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k)
  set p := ‖freqPt D.L k‖ ^ (-γ j)
  have hp : 0 < p := Real.rpow_pos_of_pos hkp _
  have hy : |D.a N k j - p * x| ≤ p * δ := by
    have h1 := hη' N k hk
    have h2 : |p * gDir e β γ j u - p * x| ≤ p * (δ / 2) := by
      rw [← mul_sub, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (hg.trans hg2) hp.le
    calc |D.a N k j - p * x| ≤ |D.a N k j - p * gDir e β γ j u| + |p * gDir e β γ j u - p * x| :=
          abs_sub_le _ _ _
      _ ≤ |η k| * p + p * (δ / 2) := add_le_add h1 h2
      _ ≤ δ / 2 * p + p * (δ / 2) := by gcongr
      _ = p * δ := by ring
  have hy2 : (D.a N k j - p * x) ^ 2 ≤ (p * δ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hpp : ‖freqPt D.L k‖ ^ (-(2 * γ j)) = p * p := by
    rw [show -(2 * γ j) = -γ j + -γ j by ring, Real.rpow_add hkp]
  rw [hpp]
  nlinarith [sq_nonneg (p * x + 2 * (D.a N k j - p * x))]

/-- **The logarithmic rate** `D_{N,jj} ≥ c log(1/h)` when `γ_j = d/2` (dyadic shells). -/
theorem diag_rate_boundary (j : Fin (J + 1)) (hj : γ j = d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * Real.log (1 / D.h N) ≤ gramDiag (D.K N) (D.a N) j := by
  classical
  have H := M.gcHyp
  have hd := M.d_pos
  have hL := M.design.L_pos
  have hK := M.design.K0_pos
  obtain ⟨y₀, hy₀, hey⟩ := H.e_ne j
  set w : Freq d → ℝ := fun y => eDir e j y ^ 2
  have hwc : ContinuousOn w (sphere 0 1) :=
    ((H.e_cont j).div (H.e_cont 0) fun y hy => (H.e0_pos y hy).ne').pow 2
  have hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y := fun y _ => sq_nonneg _
  have hwe : ∀ y, w (-y) = w y := fun y => by simp only [w, eDir, M.basis.e_even]
  have hwy : 0 < w y₀ := by
    have : eDir e j y₀ ≠ 0 := div_ne_zero hey (H.e0_pos y₀ hy₀).ne'
    simp only [w]; positivity
  obtain ⟨c₁, hc₁, r₀, hr₀, hdy⟩ := dyadic_lower hd hL hK hwc hw0 hwe hy₀ hwy
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_rpow_neg_d_le hd (a := 2 * π / D.L) (by positivity) hK
  set lam := Real.log 2
  have hlam : 0 < lam := Real.log_pos (by norm_num)
  set δ := Real.sqrt (c₁ / (4 * lam * (C₂ + 1)))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : δ ^ 2 = c₁ / (4 * lam * (C₂ + 1)) := Real.sq_sqrt (by positivity)
  have hδC : δ ^ 2 * C₂ ≤ c₁ / (4 * lam) := by
    rw [hδ2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc₁ hlam]
  obtain ⟨ρ, hρ, τ, hτ, hτc, hlow⟩ := M.a_sq_lower j hδ
  set a := max ρ r₀
  have ha0 : 0 < a := lt_of_lt_of_le hρ (le_max_left _ _)
  set X := c₁ / (2 * lam)
  have hX : 0 < X := by positivity
  have hXδ : δ ^ 2 * C₂ ≤ X / 2 := by
    calc δ ^ 2 * C₂ ≤ c₁ / (4 * lam) := hδC
      _ = X / 2 := by simp only [X]; field_simp; ring
  set Q := X * (Real.log τ - Real.log a) - c₁ / 2 - δ ^ 2 * C₂ * (1 + Real.log τ)
  refine ⟨X / 4, by positivity, ?_⟩
  have hb : Tendsto (fun N => τ / D.h N) atTop atTop := by
    have := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    simpa [div_eq_mul_inv] using this.const_mul_atTop hτ
  have hℓ : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT)
    exact this.congr fun N => by rw [Function.comp_apply, Function.comp_apply, one_div]
  filter_upwards [hb.eventually_ge_atTop (max (max D.K₀ 1) a), hℓ.eventually_ge_atTop (max 0 (-(4 * Q / X)))]
    with N hbN hℓN
  have hh := M.design.h_pos N
  set b := τ / D.h N
  set ℓ := Real.log (1 / D.h N)
  have hbK : D.K₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbN
  have hb1 : 1 ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbN
  have hba : a ≤ b := le_trans (le_max_right _ _) hbN
  have hℓ0 : 0 ≤ ℓ := le_trans (le_max_left _ _) hℓN
  have hℓQ : -(4 * Q / X) ≤ ℓ := le_trans (le_max_right _ _) hℓN
  set S := (GaussianLean.freqSet d D.L D.K₀ b).filter (fun k => a ≤ ‖freqPt D.L k‖)
  have hmemS : ∀ k ∈ S, k ∈ D.K N ∧ ρ ≤ ‖freqPt D.L k‖ ∧ D.h N * ‖freqPt D.L k‖ ≤ τ ∧
      D.K₀ ≤ ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ ≤ b := by
    intro k hk
    simp only [S, Finset.mem_filter, GaussianLean.mem_freqSet hL] at hk
    obtain ⟨⟨hlex, hK0, hkb⟩, hak⟩ := hk
    have hbc : b ≤ D.c * π / D.h N := div_le_div_of_nonneg_right hτc hh.le
    refine ⟨?_, le_trans (le_max_left _ _) hak, ?_, hK0, hkb⟩
    · rw [M.K_eq, GaussianLean.mem_freqSet hL]; exact ⟨hlex, hK0, hkb.trans hbc⟩
    · have := (le_div_iff₀' hh).1 hkb; exact this
  -- the main term
  have hexp : -(2 * γ j) = -(d : ℝ) := by rw [hj]; ring
  have h1 : (1 / 2) * ∑ k ∈ S, ‖freqPt D.L k‖ ^ (-(d : ℝ)) * w (‖freqPt D.L k‖⁻¹ • freqPt D.L k) -
      δ ^ 2 * ∑ k ∈ S, ‖freqPt D.L k‖ ^ (-(d : ℝ)) ≤ ∑ k ∈ S, D.a N k j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkK, hρk, hτk, -, -⟩ := hmemS k hk
    have := hlow N k hkK hρk hτk
    rw [hexp] at this
    calc _ = ‖freqPt D.L k‖ ^ (-(d : ℝ)) * (eDir e j (‖freqPt D.L k‖⁻¹ • freqPt D.L k) ^ 2 / 2 - δ ^ 2) := by
          simp only [w]; ring
      _ ≤ _ := this
  have h2 : ∑ k ∈ S, D.a N k j ^ 2 ≤ gramDiag (D.K N) (D.a N) j :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (hmemS k hk).1) fun _ _ _ => sq_nonneg _
  have h3 : ∑ k ∈ S, ‖freqPt D.L k‖ ^ (-(d : ℝ)) ≤ C₂ * (1 + Real.log b) :=
    hC₂ b hbK hb1 S fun k hk => ⟨(hmemS k hk).2.2.2.1, (hmemS k hk).2.2.2.2⟩
  -- the dyadic count
  set Mn := ⌊Real.logb 2 (b / a)⌋₊
  have hba1 : 1 ≤ b / a := (one_le_div ha0).2 hba
  have hlog0 : 0 ≤ Real.logb 2 (b / a) := Real.logb_nonneg (by norm_num) hba1
  have hMle : a * 2 ^ Mn ≤ b := by
    have : (2 : ℝ) ^ Mn ≤ b / a := by
      rw [← Real.rpow_natCast]
      calc (2 : ℝ) ^ (Mn : ℝ) ≤ 2 ^ Real.logb 2 (b / a) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlog0)
        _ = b / a := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [le_div_iff₀ ha0] at this; linarith
  have h4 := hdy a b (le_max_right _ _) Mn hMle
  have hMge : Real.logb 2 (b / a) - 1 ≤ Mn := by linarith [Nat.lt_floor_add_one (Real.logb 2 (b / a))]
  have hlogb : Real.logb 2 (b / a) = (Real.log τ + ℓ - Real.log a) / lam := by
    rw [Real.logb, Real.log_div (by positivity) ha0.ne', show b = τ * (1 / D.h N) by simp [b, div_eq_mul_inv],
      Real.log_mul hτ.ne' (by positivity)]
  have hlogb' : Real.log b = Real.log τ + ℓ := by
    rw [show b = τ * (1 / D.h N) by simp [b, div_eq_mul_inv], Real.log_mul hτ.ne' (by positivity)]
  rw [hlogb] at hMge
  rw [hlogb'] at h3
  -- assemble
  have h5 : c₁ / 2 * ((Real.log τ + ℓ - Real.log a) / lam - 1) ≤ c₁ / 2 * Mn :=
    mul_le_mul_of_nonneg_left hMge (by positivity)
  have h6 : c₁ / 2 * ((Real.log τ + ℓ - Real.log a) / lam - 1) =
      X * (Real.log τ - Real.log a) - c₁ / 2 + X * ℓ := by simp only [X]; field_simp; ring
  have h7 : δ ^ 2 * (C₂ * (1 + (Real.log τ + ℓ))) = δ ^ 2 * C₂ * (1 + Real.log τ) + δ ^ 2 * C₂ * ℓ := by ring
  have h8 : δ ^ 2 * C₂ * ℓ ≤ X / 2 * ℓ := mul_le_mul_of_nonneg_right hXδ hℓ0
  have h9 : δ ^ 2 * ∑ k ∈ S, ‖freqPt D.L k‖ ^ (-(d : ℝ)) ≤ δ ^ 2 * (C₂ * (1 + (Real.log τ + ℓ))) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h10 : -(4 * Q / X) * X ≤ ℓ * X := mul_le_mul_of_nonneg_right hℓQ hX.le
  have h11 : -(4 * Q / X) * X = -(4 * Q) := by field_simp
  have hQ : Q = X * (Real.log τ - Real.log a) - c₁ / 2 - δ ^ 2 * C₂ * (1 + Real.log τ) := rfl
  nlinarith

/-- `D_{N,jj} → ∞` when `γ_j = d/2`. -/
theorem gramDiag_boundary_tendsto (j : Fin (J + 1)) (hj : γ j = d / 2) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) j) atTop atTop := by
  obtain ⟨c, hc, h⟩ := M.diag_rate_boundary j hj
  have hℓ : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT)
    exact this.congr fun N => by rw [Function.comp_apply, Function.comp_apply, one_div]
  exact tendsto_atTop_mono' atTop h (hℓ.const_mul_atTop hc)

/-- **The normalized cross terms vanish**: `H̃_{N,ij} → 0` for `γ_i < d/2 = γ_j`. -/
theorem normGram_cross_tendsto (i j : Fin (J + 1)) (hi : γ i < d / 2) (hj : γ j = d / 2) :
    Tendsto (fun N => normGram (D.K N) (D.a N) i j) atTop (𝓝 0) := by
  have H := M.gcHyp
  have hr := H.r_pos
  have hL := M.design.L_pos
  obtain ⟨C, hC⟩ := M.C1
  have hs : γ i + γ j < d := by rw [hj]; linarith
  obtain ⟨C₃, hC₃0, hC₃⟩ := sum_rpow_ball_le (d := d) (a := 2 * π / D.L) (by positivity)
    (add_nonneg (M.gamma_nonneg i) (M.gamma_nonneg j)) hs
  obtain ⟨ci, hci, hri⟩ := M.diag_rate_interior i hi
  have hJ := M.gramDiag_boundary_tendsto j hj
  set K := C ^ 2 * C₃ * (D.c * π) ^ ((d : ℝ) / 2 - γ i) / Real.sqrt ci
  have hsq : Tendsto (fun N => K / Real.sqrt (gramDiag (D.K N) (D.a N) j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hJ)
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [hri, hJ.eventually_gt_atTop 0] with N hN hNj
  have hh := M.design.h_pos N
  set E := D.h N ^ (γ i - d / 2)
  have hE : 0 < E := Real.rpow_pos_of_pos hh _
  -- the numerator
  have hnum : |gramOn (D.K N) (D.a N) i j| ≤ C ^ 2 * C₃ * (D.c * π) ^ ((d : ℝ) / 2 - γ i) * E := by
    rw [gramOn_apply']
    have h1 : |∑ k ∈ D.K N, D.a N k i * D.a N k j| ≤ ∑ k ∈ D.K N, C ^ 2 * ‖freqPt D.L k‖ ^ (-(γ i + γ j)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hkm := hk
      rw [GridDesign.K, mem_freqSet hL] at hkm
      have hkp : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.design.K0_pos hkm.2.1
      have ha := hC N k hk i
      have hb := hC N k hk j
      rw [abs_mul, neg_add, Real.rpow_add hkp]
      calc |D.a N k i| * |D.a N k j| ≤ (C * ‖freqPt D.L k‖ ^ (-γ i)) * (C * ‖freqPt D.L k‖ ^ (-γ j)) :=
            mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
        _ = _ := by ring
    have h2 : ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(γ i + γ j)) ≤ C₃ * (D.c * π / D.h N) ^ ((d : ℝ) - (γ i + γ j)) := by
      refine hC₃ _ (by positivity) _ fun k hk => ?_
      rw [GridDesign.K, mem_freqSet hL] at hk
      exact ⟨ne_zero_of_norm_ge M.design.K0_pos hk.2.1, hk.2.2⟩
    have h3 : (D.c * π / D.h N) ^ ((d : ℝ) - (γ i + γ j)) = (D.c * π) ^ ((d : ℝ) / 2 - γ i) * E := by
      rw [hj, Real.div_rpow hr.le hh.le, show (d : ℝ) - (γ i + d / 2) = d / 2 - γ i by ring]
      simp only [E]
      rw [show γ i - (d : ℝ) / 2 = -(d / 2 - γ i) by ring, Real.rpow_neg hh.le, div_eq_mul_inv]
    rw [← Finset.mul_sum] at h1
    calc _ ≤ C ^ 2 * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(γ i + γ j)) := h1
      _ ≤ C ^ 2 * (C₃ * (D.c * π / D.h N) ^ ((d : ℝ) - (γ i + γ j))) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by rw [h3]; ring
  -- the denominator
  have hden : Real.sqrt ci * E ≤ Real.sqrt (gramDiag (D.K N) (D.a N) i) := by
    have e1 : D.h N ^ (2 * γ i - d) = E ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
    rw [← Real.sqrt_sq hE.le, ← Real.sqrt_mul hci.le, ← e1]
    exact Real.sqrt_le_sqrt hN
  have hsci : 0 < Real.sqrt ci := Real.sqrt_pos.2 hci
  have hsj : 0 < Real.sqrt (gramDiag (D.K N) (D.a N) j) := Real.sqrt_pos.2 hNj
  rw [normGram_apply', Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le (mul_pos hsci hE) hden) hsj),
    div_le_div_iff₀ (mul_pos (lt_of_lt_of_le (mul_pos hsci hE) hden) hsj) hsj]
  have hK : K * (Real.sqrt ci * E) = C ^ 2 * C₃ * (D.c * π) ^ ((d : ℝ) / 2 - γ i) * E := by
    simp only [K]; field_simp
  have hK0 : 0 ≤ K := by
    have := (abs_nonneg _).trans hnum
    have h' : 0 ≤ C ^ 2 * C₃ * (D.c * π) ^ ((d : ℝ) / 2 - γ i) := by positivity
    simp only [K]; positivity
  calc |gramOn (D.K N) (D.a N) i j| * Real.sqrt (gramDiag (D.K N) (D.a N) j)
      ≤ K * (Real.sqrt ci * E) * Real.sqrt (gramDiag (D.K N) (D.a N) j) := by
        rw [hK]; exact mul_le_mul_of_nonneg_right hnum hsj.le
    _ ≤ K * Real.sqrt (gramDiag (D.K N) (D.a N) i) * Real.sqrt (gramDiag (D.K N) (D.a N) j) := by
        gcongr
    _ = _ := by ring

/-- **`GridRegJ` for every model** (interior and boundary cases). -/
theorem gridRegJ : GridRegJ D e β γ where
  diag_rate_pos := fun j _ => by
    by_cases hj : γ j < d / 2
    · obtain ⟨c, hc, h⟩ := M.diag_rate_interior j hj
      exact ⟨c, hc, h.mono fun N hN => by simpa [hj] using hN⟩
    · obtain ⟨c, hc, h⟩ := M.diag_rate_boundary j (le_antisymm (M.gamma_le j) (not_lt.1 hj))
      exact ⟨c, hc, h.mono fun N hN => by simpa [hj] using hN⟩
  normGram_tendsto := by
    have hcase : ∀ i, γ i < d / 2 ∨ γ i = d / 2 := fun i => (M.gamma_le i).lt_or_eq
    have hsymm : ∀ N i j, normGram (D.K N) (D.a N) j i = normGram (D.K N) (D.a N) i j := fun N i j => by
      have := congrFun (congrFun (normGram_transpose (D.K N) (D.a N)) i) j
      rwa [Matrix.transpose_apply] at this
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rcases hcase i with hi | hi <;> rcases hcase j with hj | hj
    · exact M.normGram_entry_tendsto i j hi hj
    · have hij : i ≠ j := fun h => by rw [h] at hi; linarith
      have hG : gridGc e β γ D.c i j = 0 := by simp [gridGc, hj, hij]
      rw [hG]; exact M.normGram_cross_tendsto i j hi hj
    · have hij : i ≠ j := fun h => by rw [h] at hi; linarith
      have hG : gridGc e β γ D.c i j = 0 := by simp [gridGc, hi, hij]
      rw [hG]
      exact (M.normGram_cross_tendsto j i hj hi).congr fun N => hsymm N i j
    · have hij : i = j := M.gamma_mono.injective (hi.trans hj.symm)
      subst hij
      have hG : gridGc e β γ D.c i i = 1 := by simp [gridGc, hi]
      rw [hG]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(M.gramDiag_boundary_tendsto i hi).eventually_gt_atTop 0] with N hN
      exact (normGram_diag _ _ i hN).symm
  reg_slow := M.regSlow

end GridModelPaper

end Microergodic

namespace Microergodic

variable {d J : ℕ}

/-- **Theorem 5(a) for any `J`, from the model alone** (`GridRegJ` is now proved). -/
theorem thm_grid_a_J_full (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_J_reg D f μ e β γ γR M M.gridRegJ ξ hξ hY

end Microergodic

namespace MLEJets.Bridge.MaternGrid

open Real MLEJets.Bridge Microergodic GaussianLean.Poisson

variable {d : ℕ}

namespace MaternParams

variable (P : MaternParams d) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
  {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]

/-- **The range pilot for `d = 4`, unconditional**: `α̂² - α₀² = O_P(log(1/h)^{-1/2})`. -/
theorem matern_range_pilot_d4_uncond (hd : d = 4)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)
      (fun N => (Real.sqrt (Real.log (1 / P.h N)))⁻¹) :=
  P.matern_range_pilot_d4_reg hd hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (P.gridModel_matern_J1 (by omega) (by omega) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid).gridRegJ ξ hξ

/-- **The `log C` pilot with two basis functions, `4 ≤ d ≤ 7`, unconditional.** -/
theorem matern_logC_pilot_J1_uncond (hd4 : 4 ≤ d) (hd7 : d ≤ 7)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N)) :
    IsBigOP Pr atTop (fun N ω => (P.h N ^ ((d : ℝ) / 2))⁻¹ *
      ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).1 - P.ϑ0.ofLp 0)) 1 :=
  P.matern_logC_pilot_J1_reg hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
    (P.gridModel_matern_J1 hd4 hd7 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid).gridRegJ ξ hξ

end MaternParams

end MLEJets.Bridge.MaternGrid
