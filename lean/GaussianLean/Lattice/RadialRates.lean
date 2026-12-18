import Mathlib

/-!
# The rate function `e_a(N)` and radial integrals (paper: Supplement, Lemma `lem:lattice`, Lemma `lem:G`)

Lemma `lem:lattice` bounds lattice-sum errors for `F(ω) = |ω|^(-s) φ(ω)`, `s ≤ d`, by `C A e_{d-1-s}(N)`, where
`e_a(N) = N^a` for `a > 0`, `e_0(N) = log N`, `e_a(N) = 1` for `a < 0`. Each piece of the bound is a radial integral
`∫_{K₀}^N r^(a-1) dr` (in polar coordinates `r^(d-1) · r^(-s-1) = r^((d-1-s)-1)`), or a power of `N`.
Lemma `lem:G` then uses that the main term `∫_{K₀}^N r^(d-1-s) dr` is `≍ N^(d-s)` for `s < d` and `∼ log N` for `s = d`,
so that `e_{d-1-s}(N)` is negligible.

Here we prove, for the actual integrals `∫ r in K₀..N, r ^ (a - 1)`:
* exact values (`radialInt_eq`, `radialInt_zero`) and explicit bounds with explicit constants in the three cases;
* the asymptotics `∼ N^a / a` (`a > 0`), `∼ log N` (`a = 0`), `→ K₀^a/(-a)` (`a < 0`);
* `∫_{K₀}^N r^(a-1) dr = O(e_a(N))` and `= Θ(e_a(N))` for `a ≥ 0`;
* `e_b = o(e_a)` for `b < a`, `a ≥ 0` (so `e_{d-1-s}` and `e_{d-s-δ*}` are negligible against the main term);
* each piece of the right-hand side of `lem:lattice` (gradient sum, hyperplane layer, outer and inner spheres) is `O(e_{d-1-s}(N))`.
-/

open Real Filter Asymptotics Topology intervalIntegral

namespace GaussianLean

/-- The rate function `e_a(N)` of Lemma `lem:lattice`. -/
noncomputable def rateE (a N : ℝ) : ℝ := if 0 < a then N ^ a else if a = 0 then Real.log N else 1

/-- The radial integral `∫_{K₀}^N r^(a-1) dr`. -/
noncomputable def radialInt (K₀ a N : ℝ) : ℝ := ∫ r in K₀..N, r ^ (a - 1)

theorem rateE_of_pos {a : ℝ} (ha : 0 < a) : rateE a = fun N => N ^ a := by
  funext N; simp [rateE, ha]

theorem rateE_zero : rateE 0 = Real.log := by
  funext N; simp [rateE]

theorem rateE_of_neg {a : ℝ} (ha : a < 0) : rateE a = fun _ => 1 := by
  funext N; simp [rateE, not_lt.2 ha.le, ha.ne]

theorem zero_not_mem_uIcc {K₀ N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) : (0:ℝ) ∉ Set.uIcc K₀ N := by
  simp only [Set.mem_uIcc, not_or]; constructor <;> intro h <;> linarith [h.1, h.2]

/-- Exact value, `a ≠ 0`. -/
theorem radialInt_eq {K₀ a N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) (ha : a ≠ 0) :
    radialInt K₀ a N = (N ^ a - K₀ ^ a) / a := by
  unfold radialInt
  rw [integral_rpow (Or.inr ⟨fun h => ha (by linarith), zero_not_mem_uIcc hK hN⟩), sub_add_cancel]

/-- Exact value, `a = 0`. -/
theorem radialInt_zero {K₀ N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) :
    radialInt K₀ 0 N = Real.log N - Real.log K₀ := by
  unfold radialInt
  have h : ∀ r : ℝ, r ^ ((0:ℝ) - 1) = r⁻¹ := fun r => by norm_num [rpow_neg_one]
  simp_rw [h]
  rw [integral_inv_of_pos hK (by linarith), Real.log_div (by linarith) hK.ne']

/-- In polar coordinates, `r^(d-1) · r^(-s-1) = r^((d-1-s)-1)`: the gradient term of `lem:lattice`
is the radial integral with `a = d - 1 - s`. -/
theorem radial_gradient_integrand {K₀ N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) (d s : ℝ) :
    ∫ r in K₀..N, r ^ (d - 1) * r ^ (-s - 1) = radialInt K₀ (d - 1 - s) N := by
  unfold radialInt
  apply integral_congr
  intro r hr
  have hr' : 0 < r := by
    rw [Set.uIcc_of_le hN] at hr; linarith [hr.1]
  simp only
  rw [← rpow_add hr']; ring_nf

/-! ### Explicit bounds -/

/-- `a > 0`: `∫_{K₀}^N r^(a-1) dr ≤ N^a / a`. -/
theorem radialInt_le_of_pos {K₀ a N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) (ha : 0 < a) :
    radialInt K₀ a N ≤ N ^ a / a := by
  rw [radialInt_eq hK hN ha.ne']
  apply div_le_div_of_nonneg_right _ ha.le
  linarith [rpow_pos_of_pos hK a]

/-- `a = 0`: `∫_{K₀}^N r^(-1) dr = log N - log K₀ ≤ log N + |log K₀|`. -/
theorem radialInt_zero_le {K₀ N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) :
    radialInt K₀ 0 N ≤ Real.log N + |Real.log K₀| := by
  rw [radialInt_zero hK hN]; linarith [neg_abs_le (Real.log K₀)]

/-- `a < 0`: `∫_{K₀}^N r^(a-1) dr ≤ K₀^a / (-a)`, bounded in `N`. -/
theorem radialInt_le_of_neg {K₀ a N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) (ha : a < 0) :
    radialInt K₀ a N ≤ K₀ ^ a / (-a) := by
  rw [radialInt_eq hK hN ha.ne]
  have hN0 : 0 < N := lt_of_lt_of_le hK hN
  have h1 : 0 < N ^ a := rpow_pos_of_pos hN0 a
  rw [show (N ^ a - K₀ ^ a) / a = (K₀ ^ a - N ^ a) / (-a) by rw [div_neg, ← neg_div, neg_sub]]
  apply div_le_div_of_nonneg_right _ (by linarith); linarith

/-- The radial integral is nonnegative for `K₀ ≤ N`. -/
theorem radialInt_nonneg {K₀ a N : ℝ} (hK : 0 < K₀) (hN : K₀ ≤ N) : 0 ≤ radialInt K₀ a N := by
  unfold radialInt
  apply integral_nonneg hN
  intro r hr; exact rpow_nonneg (by linarith [hr.1]) _

/-! ### Asymptotics -/

/-- `a > 0`: `N^(-a) ∫_{K₀}^N r^(a-1) dr → 1/a`. -/
theorem radialInt_div_tendsto {K₀ a : ℝ} (hK : 0 < K₀) (ha : 0 < a) :
    Tendsto (fun N => radialInt K₀ a N / N ^ a) atTop (𝓝 (1 / a)) := by
  have hlim : Tendsto (fun N : ℝ => (1 - K₀ ^ a * N ^ (-a)) / a) atTop (𝓝 ((1 - K₀ ^ a * 0) / a)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop ha))).div_const a
  rw [mul_zero, sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop K₀] with N hN
  have hN0 : 0 < N := lt_of_lt_of_le hK hN
  rw [radialInt_eq hK hN ha.ne', rpow_neg hN0.le]
  have : 0 < N ^ a := rpow_pos_of_pos hN0 a
  field_simp

/-- `a > 0`: `∫_{K₀}^N r^(a-1) dr ∼ N^a / a`. -/
theorem radialInt_equiv_of_pos {K₀ a : ℝ} (hK : 0 < K₀) (ha : 0 < a) :
    radialInt K₀ a ~[atTop] fun N => N ^ a / a := by
  apply isEquivalent_of_tendsto_one
  have h := (radialInt_div_tendsto hK ha).mul_const a
  rw [one_div_mul_cancel ha.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : 0 < N ^ a := rpow_pos_of_pos hN a
  simp only [Pi.div_apply]; field_simp

/-- `a = 0`: `∫_{K₀}^N r^(-1) dr ∼ log N`. -/
theorem radialInt_equiv_zero {K₀ : ℝ} (hK : 0 < K₀) :
    radialInt K₀ 0 ~[atTop] Real.log := by
  apply isEquivalent_of_tendsto_one
  have h : Tendsto (fun N => 1 - Real.log K₀ / Real.log N) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_atTop)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop K₀, eventually_gt_atTop 1] with N hN hN1
  have hl : 0 < Real.log N := Real.log_pos hN1
  simp only [Pi.div_apply]
  rw [radialInt_zero hK hN]; field_simp

/-- `a < 0`: `∫_{K₀}^N r^(a-1) dr → K₀^a / (-a)`. -/
theorem radialInt_tendsto_of_neg {K₀ a : ℝ} (hK : 0 < K₀) (ha : a < 0) :
    Tendsto (radialInt K₀ a) atTop (𝓝 (K₀ ^ a / (-a))) := by
  have h0 : Tendsto (fun N : ℝ => N ^ a) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (neg_pos.2 ha); simpa using this
  have hlim : Tendsto (fun N : ℝ => (N ^ a - K₀ ^ a) / a) atTop (𝓝 ((0 - K₀ ^ a) / a)) :=
    (h0.sub tendsto_const_nhds).div_const a
  rw [show (0 - K₀ ^ a) / a = K₀ ^ a / (-a) by rw [zero_sub, neg_div, div_neg]] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop K₀] with N hN
  rw [radialInt_eq hK hN ha.ne]

/-- The three cases of `lem:lattice` at once: `∫_{K₀}^N r^(a-1) dr = O(e_a(N))`. -/
theorem radialInt_isBigO_rateE {K₀ : ℝ} (hK : 0 < K₀) (a : ℝ) :
    radialInt K₀ a =O[atTop] rateE a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [rateE_of_neg ha]; exact (radialInt_tendsto_of_neg hK ha).isBigO_one ℝ
  · subst ha; rw [rateE_zero]; exact (radialInt_equiv_zero hK).isBigO
  · rw [rateE_of_pos ha]
    refine (radialInt_equiv_of_pos hK ha).isBigO.trans ?_
    simp_rw [div_eq_inv_mul]
    exact isBigO_const_mul_self _ _ _

/-- For `a ≥ 0` the radial integral is of exact order `e_a(N)`. -/
theorem radialInt_isTheta_rateE {K₀ a : ℝ} (hK : 0 < K₀) (ha : 0 ≤ a) :
    radialInt K₀ a =Θ[atTop] rateE a := by
  rcases ha.lt_or_eq with ha | ha
  · rw [rateE_of_pos ha]
    refine (radialInt_equiv_of_pos hK ha).isTheta.trans ?_
    simp_rw [div_eq_inv_mul]
    exact (isTheta_const_mul_left (inv_ne_zero ha.ne')).2 (isTheta_refl _ _)
  · subst ha; rw [rateE_zero]; exact (radialInt_equiv_zero hK).isTheta

/-! ### Comparison of rates -/

/-- `e_b = o(e_a)` whenever `b < a` and `a ≥ 0`. -/
theorem rateE_isLittleO {a b : ℝ} (ha : 0 ≤ a) (hb : b < a) : rateE b =o[atTop] rateE a := by
  rcases ha.lt_or_eq with ha | ha
  · rw [rateE_of_pos ha]
    rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
    · rw [rateE_of_neg hb0, isLittleO_one_left_iff]
      exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop ha)
    · subst hb0; rw [rateE_zero]; exact isLittleO_log_rpow_atTop ha
    · rw [rateE_of_pos hb0]
      rw [isLittleO_iff_tendsto']
      · have h := tendsto_rpow_neg_atTop (sub_pos.2 hb)
        apply h.congr'
        filter_upwards [eventually_gt_atTop 0] with N hN
        rw [← rpow_sub hN]; ring_nf
      · filter_upwards [eventually_gt_atTop 0] with N hN h
        exact absurd h (rpow_pos_of_pos hN a).ne'
  · subst ha
    rw [rateE_of_neg hb, rateE_zero, isLittleO_one_left_iff]
    exact tendsto_norm_atTop_atTop.comp tendsto_log_atTop

/-- `lem:G`: for `s ≤ d` the error `e_{d-1-s}(N)` of `lem:lattice` is negligible against the main term
`∫_{K₀}^N r^(d-1-s) dr`. -/
theorem rateE_sub_one_isLittleO_radialInt {K₀ d s : ℝ} (hK : 0 < K₀) (hs : s ≤ d) :
    rateE (d - 1 - s) =o[atTop] radialInt K₀ (d - s) :=
  (rateE_isLittleO (sub_nonneg.2 hs) (by linarith)).trans_isBigO
    (radialInt_isTheta_rateE hK (sub_nonneg.2 hs)).isBigO_symm

/-- `lem:G`: the `O(|k|^(-γᵢ-γⱼ-δ*))` error of (C1) is negligible too: `e_{d-s-δ}(N) = o(∫_{K₀}^N r^(d-1-s) dr)`. -/
theorem rateE_sub_delta_isLittleO_radialInt {K₀ d s δ : ℝ} (hK : 0 < K₀) (hs : s ≤ d) (hδ : 0 < δ) :
    rateE (d - s - δ) =o[atTop] radialInt K₀ (d - s) :=
  (rateE_isLittleO (sub_nonneg.2 hs) (by linarith)).trans_isBigO
    (radialInt_isTheta_rateE hK (sub_nonneg.2 hs)).isBigO_symm

/-! ### The remaining pieces of the right-hand side of `lem:lattice` -/

/-- `N^a = O(e_a(N))` (the outer-sphere layer: `O(N^(d-1))` points of size `N^(-s)`). -/
theorem rpow_isBigO_rateE (a : ℝ) : (fun N : ℝ => N ^ a) =O[atTop] rateE a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [rateE_of_neg ha]
    have := tendsto_rpow_neg_atTop (neg_pos.2 ha); rw [neg_neg] at this
    exact this.isBigO_one ℝ
  · subst ha
    have h := (rateE_isLittleO (le_refl (0:ℝ)) (show (-1:ℝ) < 0 by norm_num)).isBigO
    rw [rateE_of_neg (show (-1:ℝ) < 0 by norm_num)] at h
    simpa using h
  · rw [rateE_of_pos ha]

/-- `1 = O(e_a(N))` (the inner-sphere layer contributes `O(A)`). -/
theorem one_isBigO_rateE (a : ℝ) : (fun _ : ℝ => (1:ℝ)) =O[atTop] rateE a := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [rateE_of_neg ha]
  · have h := (rateE_isLittleO ha (show (-1:ℝ) < a by linarith)).isBigO
    rwa [rateE_of_neg (show (-1:ℝ) < 0 by norm_num)] at h

/-- `e_a(1 + 2N) = O(e_a(N))`. -/
theorem rateE_comp_isBigO (a : ℝ) : (fun N => rateE a (1 + 2 * N)) =O[atTop] rateE a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [rateE_of_neg ha]
  · subst ha; rw [rateE_zero]
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop 3] with N hN
    have h1 : 0 < 1 + 2 * N := by linarith
    have hl3 : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    have hlN : 0 ≤ Real.log N := by linarith [Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)]
    have hl : Real.log (1 + 2 * N) ≤ Real.log 3 + Real.log N := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log h1 (by linarith)
    have hl0 : 0 ≤ Real.log (1 + 2 * N) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg hlN]; linarith
  · rw [rateE_of_pos ha]
    apply IsBigO.of_bound ((3:ℝ) ^ a)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : 0 ≤ 1 + 2 * N := by linarith
    rw [Real.norm_of_nonneg (rpow_nonneg h1 a), Real.norm_of_nonneg (rpow_nonneg (by linarith) a),
      ← mul_rpow (by norm_num) (by linarith)]
    exact rpow_le_rpow h1 (by linarith) ha.le

/-- The hyperplane layer of `lem:lattice`: lattice points of a `(d-1)`-dimensional lattice with `|k'| ≤ 2N`,
weighted by `(1+|k'|)^(-s)`, are bounded by `∫₀^{2N} (1+r)^(d-2-s) dr`, and this is `O(e_{d-1-s}(N))`.
(Stated with `a = d - 1 - s`, so the integrand is `(1+r)^(a-1)`.) -/
theorem hyperplane_isBigO_rateE (a : ℝ) :
    (fun N : ℝ => ∫ r in (0:ℝ)..2 * N, (1 + r) ^ (a - 1)) =O[atTop] rateE a := by
  have e : ∀ N : ℝ, (∫ r in (0:ℝ)..2 * N, (1 + r) ^ (a - 1)) = radialInt 1 a (1 + 2 * N) := by
    intro N; unfold radialInt
    rw [intervalIntegral.integral_comp_add_left (fun r => r ^ (a - 1)) (1:ℝ), add_zero]
  simp_rw [e]
  have ht : Tendsto (fun N : ℝ => 1 + 2 * N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  exact ((radialInt_isBigO_rateE one_pos a).comp_tendsto ht).trans (rateE_comp_isBigO a)

/-- `lem:lattice`, special case: the four pieces of the right-hand side
(gradient sum `∫_{K₀}^N r^(d-2-s) dr`, hyperplane layer, outer sphere `N^(d-1-s)`, inner sphere `O(1)`)
add up to `O(e_{d-1-s}(N))`. -/
theorem lattice_rhs_isBigO {K₀ : ℝ} (hK : 0 < K₀) (d s A₁ A₂ A₃ A₄ : ℝ) :
    (fun N : ℝ => A₁ * radialInt K₀ (d - 1 - s) N
        + A₂ * (∫ r in (0:ℝ)..2 * N, (1 + r) ^ ((d - 1 - s) - 1))
        + A₃ * N ^ (d - 1 - s) + A₄) =O[atTop] rateE (d - 1 - s) := by
  refine ((((radialInt_isBigO_rateE hK _).const_mul_left A₁).add
    ((hyperplane_isBigO_rateE _).const_mul_left A₂)).add
    ((rpow_isBigO_rateE _).const_mul_left A₃)).add ?_
  have := (one_isBigO_rateE (d - 1 - s)).const_mul_left A₄
  simpa using this

/-! ### Theorem `thm:clt`: growth of `D_{N,jj}` -/

/-- Generic step: if `F - C·I = o(W)` and `I ∼ W`, then `F ∼ C·W`. -/
theorem isEquivalent_of_main_term {F I W : ℝ → ℝ} {C : ℝ} (hC : C ≠ 0) (hI : I ~[atTop] W)
    (hF : (fun N => F N - C * I N) =o[atTop] W) : F ~[atTop] fun N => C * W N := by
  have h2 : (fun N => C * (I N - W N)) =o[atTop] W := hI.isLittleO.const_mul_left C
  have h3 := (hF.add h2).trans_isBigO (isBigO_self_const_mul hC W atTop)
  show (F - fun N => C * W N) =o[atTop] fun N => C * W N
  exact h3.congr_left (fun N => by simp only [Pi.sub_apply]; ring)

/-- `thm:clt`, `γ < d/2`: if `D_N = C ∫_{K₀}^N r^(d-1-2γ) dr + o(N^(d-2γ))` (as Lemma `lem:G` gives, with
`C = ½‖ẽ_j‖²(L/2π)^d`), then `D_N ∼ C N^(d-2γ)/(d-2γ)`. -/
theorem diag_equiv_of_lt {F : ℝ → ℝ} {C K₀ d γ : ℝ} (hK : 0 < K₀) (hC : C ≠ 0) (hγ : γ < d / 2)
    (hF : (fun N => F N - C * radialInt K₀ (d - 2 * γ) N) =o[atTop] rateE (d - 2 * γ)) :
    F ~[atTop] fun N => C * N ^ (d - 2 * γ) / (d - 2 * γ) := by
  have ha : 0 < d - 2 * γ := by linarith
  rw [rateE_of_pos ha] at hF
  have hW : (fun N : ℝ => N ^ (d - 2 * γ)) =O[atTop] fun N => N ^ (d - 2 * γ) / (d - 2 * γ) := by
    have := isBigO_self_const_mul (inv_ne_zero ha.ne') (fun N : ℝ => N ^ (d - 2 * γ)) atTop
    simpa [div_eq_inv_mul] using this
  have h := isEquivalent_of_main_term hC (radialInt_equiv_of_pos hK ha) (hF.trans_isBigO hW)
  refine h.congr_right (Eventually.of_forall fun N => ?_)
  simp only; ring

/-- `thm:clt`, boundary `γ = d/2`: if `D_N = C ∫_{K₀}^N r^(-1) dr + o(log N)`, then `D_N ∼ C log N`. -/
theorem diag_equiv_boundary {F : ℝ → ℝ} {C K₀ d γ : ℝ} (hK : 0 < K₀) (hC : C ≠ 0) (hγ : γ = d / 2)
    (hF : (fun N => F N - C * radialInt K₀ (d - 2 * γ) N) =o[atTop] rateE (d - 2 * γ)) :
    F ~[atTop] fun N => C * Real.log N := by
  have ha : d - 2 * γ = 0 := by rw [hγ]; ring
  rw [ha, rateE_zero] at hF
  exact isEquivalent_of_main_term hC (radialInt_equiv_zero hK) hF

/-- `thm:clt` with the error terms exactly as produced in the proof of `lem:G`: the lattice error
`O(e_{d-1-2γ}(N))` and the `(C1)` error `O(e_{d-2γ-δ*}(N))`. For `γ < d/2`, `D_N ∼ C N^(d-2γ)/(d-2γ)`. -/
theorem diag_equiv_of_lt' {F E₁ E₂ : ℝ → ℝ} {C K₀ d γ δ : ℝ} (hK : 0 < K₀) (hC : C ≠ 0)
    (hγ : γ < d / 2) (hδ : 0 < δ)
    (hE₁ : E₁ =O[atTop] rateE (d - 2 * γ - 1)) (hE₂ : E₂ =O[atTop] rateE (d - 2 * γ - δ))
    (hF : ∀ N, F N = C * radialInt K₀ (d - 2 * γ) N + E₁ N + E₂ N) :
    F ~[atTop] fun N => C * N ^ (d - 2 * γ) / (d - 2 * γ) := by
  have ha : 0 ≤ d - 2 * γ := by linarith
  apply diag_equiv_of_lt hK hC hγ
  have h := (hE₁.trans_isLittleO (rateE_isLittleO ha (by linarith))).add
    (hE₂.trans_isLittleO (rateE_isLittleO ha (by linarith)))
  refine h.congr_left (fun N => ?_)
  rw [hF N]; ring

/-- Same, boundary case `γ = d/2`: `D_N ∼ C log N`. -/
theorem diag_equiv_boundary' {F E₁ E₂ : ℝ → ℝ} {C K₀ d γ δ : ℝ} (hK : 0 < K₀) (hC : C ≠ 0)
    (hγ : γ = d / 2) (hδ : 0 < δ)
    (hE₁ : E₁ =O[atTop] rateE (d - 2 * γ - 1)) (hE₂ : E₂ =O[atTop] rateE (d - 2 * γ - δ))
    (hF : ∀ N, F N = C * radialInt K₀ (d - 2 * γ) N + E₁ N + E₂ N) :
    F ~[atTop] fun N => C * Real.log N := by
  have ha : 0 ≤ d - 2 * γ := by rw [hγ]; linarith
  apply diag_equiv_boundary hK hC hγ
  have h := (hE₁.trans_isLittleO (rateE_isLittleO ha (by linarith))).add
    (hE₂.trans_isLittleO (rateE_isLittleO ha (by linarith)))
  refine h.congr_left (fun N => ?_)
  rw [hF N]; ring

/-! ### Lemma `lem:G`: the limit of the normalized Gram matrix -/

/-- If `F - c·∫_{K₀}^N r^(a-1) dr = o(N^a)` with `a > 0`, then `F(N)/N^a → c/a`. -/
theorem div_rpow_tendsto_of_main {F : ℝ → ℝ} {c K₀ a : ℝ} (hK : 0 < K₀) (ha : 0 < a)
    (hF : (fun N => F N - c * radialInt K₀ a N) =o[atTop] fun N => N ^ a) :
    Tendsto (fun N => F N / N ^ a) atTop (𝓝 (c / a)) := by
  have h1 : Tendsto (fun N => (F N - c * radialInt K₀ a N) / N ^ a) atTop (𝓝 0) := by
    rw [← isLittleO_iff_tendsto']
    · exact hF
    · filter_upwards [eventually_gt_atTop 0] with N hN h
      exact absurd h (rpow_pos_of_pos hN a).ne'
  have h2 := (radialInt_div_tendsto hK ha).const_mul c
  have h3 := h1.add h2
  rw [zero_add, mul_one_div] at h3
  apply h3.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : 0 < N ^ a := rpow_pos_of_pos hN a
  field_simp; ring

/-- Normalization: if `H/N^m → h`, `Dₐ/N^a → p`, `D_b/N^b → q` with `m = (a+b)/2` and `pq > 0`, then
`H/√(Dₐ D_b) → h/√(pq)`. -/
theorem corr_tendsto {H Da Db : ℝ → ℝ} {m a b h p q : ℝ} (hm : m = (a + b) / 2)
    (hH : Tendsto (fun N => H N / N ^ m) atTop (𝓝 h))
    (hA : Tendsto (fun N => Da N / N ^ a) atTop (𝓝 p))
    (hB : Tendsto (fun N => Db N / N ^ b) atTop (𝓝 q)) (hpq : 0 < p * q) :
    Tendsto (fun N => H N / √(Da N * Db N)) atTop (𝓝 (h / √(p * q))) := by
  have hlim := hH.div (hA.mul hB).sqrt (sqrt_ne_zero'.2 hpq)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNm : 0 < N ^ m := rpow_pos_of_pos hN m
  have hNa : 0 < N ^ a := rpow_pos_of_pos hN a
  have hNb : 0 < N ^ b := rpow_pos_of_pos hN b
  have hsq : (N ^ m) ^ 2 = N ^ a * N ^ b := by
    rw [← rpow_natCast, ← rpow_mul hN.le, ← rpow_add hN, hm]; norm_num
  have e : Da N * Db N = (Da N / N ^ a * (Db N / N ^ b)) * (N ^ m) ^ 2 := by
    rw [hsq]; field_simp
  simp only [Pi.div_apply]
  rw [e, sqrt_mul' _ (sq_nonneg _), sqrt_sq hNm.le, div_mul_eq_div_div_swap]

/-- `lem:G` / `thm:clt`: for `γᵢ, γⱼ < d/2`, if `H_{N,ij} = c_{ij} ∫_{K₀}^N r^(d-1-γᵢ-γⱼ) dr + o(N^(d-γᵢ-γⱼ))` and
`D_{N,ii} = cᵢ ∫_{K₀}^N r^(d-1-2γᵢ) dr + o(N^(d-2γᵢ))` (same for `j`), then
`H_{N,ij}/√(D_{N,ii}D_{N,jj}) → (c_{ij}/√(cᵢcⱼ)) · √((d-2γᵢ)(d-2γⱼ))/(d-γᵢ-γⱼ)`.
With `c_{ij} = ½(L/2π)^d⟨ẽᵢ,ẽⱼ⟩`, `cᵢ = ½(L/2π)^d‖ẽᵢ‖²` this is `G_{ij} = Υ_{ij}√((d-2γᵢ)(d-2γⱼ))/(d-γᵢ-γⱼ)`. -/
theorem gram_entry_tendsto {H Di Dj : ℝ → ℝ} {K₀ d γi γj cij ci cj : ℝ} (hK : 0 < K₀)
    (hi : γi < d / 2) (hj : γj < d / 2) (hci : 0 < ci) (hcj : 0 < cj)
    (hH : (fun N => H N - cij * radialInt K₀ (d - γi - γj) N) =o[atTop] fun N => N ^ (d - γi - γj))
    (hDi : (fun N => Di N - ci * radialInt K₀ (d - 2 * γi) N) =o[atTop] fun N => N ^ (d - 2 * γi))
    (hDj : (fun N => Dj N - cj * radialInt K₀ (d - 2 * γj) N) =o[atTop] fun N => N ^ (d - 2 * γj)) :
    Tendsto (fun N => H N / √(Di N * Dj N)) atTop
      (𝓝 (cij / √(ci * cj) * (√((d - 2 * γi) * (d - 2 * γj)) / (d - γi - γj)))) := by
  have ha : 0 < d - 2 * γi := by linarith
  have hb : 0 < d - 2 * γj := by linarith
  have hm : 0 < d - γi - γj := by linarith
  have h := corr_tendsto (by ring) (div_rpow_tendsto_of_main hK hm hH)
    (div_rpow_tendsto_of_main hK ha hDi) (div_rpow_tendsto_of_main hK hb hDj)
    (mul_pos (div_pos hci ha) (div_pos hcj hb))
  convert h using 2
  have e : √(ci / (d - 2 * γi) * (cj / (d - 2 * γj)))
      = √(ci * cj) / √((d - 2 * γi) * (d - 2 * γj)) := by
    rw [div_mul_div_comm, sqrt_div' _ (mul_pos ha hb).le]
  rw [e]
  have h1 : 0 < √(ci * cj) := sqrt_pos.2 (mul_pos hci hcj)
  have h2 : 0 < √((d - 2 * γi) * (d - 2 * γj)) := sqrt_pos.2 (mul_pos ha hb)
  field_simp

/-- `lem:G`, boundary coordinate: if `|H_{N,iJ}| ≤ C N^(d/2-γᵢ)`, `D_{N,ii} ≥ c N^(d-2γᵢ)` and `D_{N,JJ} ≥ c' log N`
eventually, then `H̃_{N,iJ} = H_{N,iJ}/√(D_{N,ii} D_{N,JJ}) → 0`. -/
theorem gram_boundary_tendsto_zero {H Di DJ : ℝ → ℝ} {C c c' d γ : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hH : ∀ᶠ N in atTop, |H N| ≤ C * N ^ (d / 2 - γ))
    (hDi : ∀ᶠ N in atTop, c * N ^ (d - 2 * γ) ≤ Di N)
    (hDJ : ∀ᶠ N in atTop, c' * Real.log N ≤ DJ N) :
    Tendsto (fun N => H N / √(Di N * DJ N)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N => C / √(c * c' * Real.log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp (tendsto_log_atTop.const_mul_atTop (mul_pos hc hc')))
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hH, hDi, hDJ, eventually_gt_atTop 1] with N h1 h2 h3 hN
  have hN0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN
  have hx : 0 < N ^ (d / 2 - γ) := rpow_pos_of_pos hN0 _
  have hsq : N ^ (d - 2 * γ) = (N ^ (d / 2 - γ)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hN0.le]; norm_num; ring_nf
  rw [hsq] at h2
  have hP : 0 < c * c' * Real.log N := by positivity
  have hprod : c * c' * Real.log N * (N ^ (d / 2 - γ)) ^ 2 ≤ Di N * DJ N := by
    have := mul_le_mul h2 h3 (by positivity) (le_trans (by positivity) h2)
    nlinarith [this]
  have hs : √(c * c' * Real.log N) * N ^ (d / 2 - γ) ≤ √(Di N * DJ N) := by
    rw [← sqrt_sq hx.le, ← sqrt_mul hP.le]; exact sqrt_le_sqrt hprod
  have hspos : 0 < √(c * c' * Real.log N) * N ^ (d / 2 - γ) := mul_pos (sqrt_pos.2 hP) hx
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sqrt_nonneg _)]
  calc |H N| / √(Di N * DJ N) ≤ C * N ^ (d / 2 - γ) / (√(c * c' * Real.log N) * N ^ (d / 2 - γ)) :=
        div_le_div₀ (le_trans (abs_nonneg _) h1) h1 hspos hs
    _ = C / √(c * c' * Real.log N) := by field_simp

/-- `lem:G`, positive definiteness: the Cauchy kernel is a Gram kernel in `L²(0,∞)`:
`∫₀^∞ e^(-xs) e^(-ys) ds = 1/(x+y)` for `x, y > 0`. -/
theorem cauchy_gram {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ s in Set.Ioi (0:ℝ), Real.exp (-x * s) * Real.exp (-y * s) = 1 / (x + y) := by
  have h : ∀ s : ℝ, Real.exp (-x * s) * Real.exp (-y * s) = Real.exp (-(x + y) * s) := by
    intro s; rw [← Real.exp_add]; ring_nf
  simp_rw [h]
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div_neg_eq]

end GaussianLean
