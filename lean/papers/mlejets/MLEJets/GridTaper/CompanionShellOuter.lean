import MLEJets.GridTaper.CompanionShellCesaro
/-!
# Outer lattice shells are `o(log(1/h))`
(companion paper: `appendix.tex`, Section `app:grid`, case `γ_j = d/2`; cor:closedform (a), step (a)(iii))

* **`tendsto_log_ratio`**: `h → 0⁺`, `a > 0` ⟹ `log(a/h)/log(1/h) → 1`.
* **`tendsto_halfSum_scaled_div_log`**: `∑_{freqSet (a/h)} |k|^{-d} w(k̂) / log(1/h) → C_w/(2 log 2)`.
* **`tendsto_halfSum_shell_div_log`**: for `a, b > 0`,
  `(∑_{freqSet (a/h)} − ∑_{freqSet (b/h)}) |k|^{-d} w(k̂) / log(1/h) → 0`: the shell
  `b/h < |k| ≤ a/h` carries `o(log(1/h))` (used with `w = 1`, `a = cπ`, `b = τ`).

No `sorry`, no `axiom`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d : ℕ}

theorem tendsto_log_ratio {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => Real.log (a / h N) / Real.log (1 / h N)) atTop (𝓝 1) := by
  have hℓ : Tendsto (fun N => Real.log (1 / h N)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)
    exact this.congr fun N => by rw [Function.comp_apply, Function.comp_apply, one_div]
  have h0 : Tendsto (fun N => Real.log a / Real.log (1 / h N) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop hℓ).add tendsto_const_nhds
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [hh (self_mem_nhdsWithin), hℓ.eventually_gt_atTop 0] with N hN hℓN
  have hpos : 0 < h N := hN
  rw [show a / h N = a * (1 / h N) by ring, Real.log_mul ha.ne' (by positivity), add_div,
    div_self hℓN.ne']

theorem tendsto_halfSum_scaled_div_log (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    {w : Freq d → ℝ} (hwc : ContinuousOn w (sphere 0 1)) (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y)
    (hwe : ∀ y, w (-y) = w y) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => (∑ m ∈ GaussianLean.freqSet d L K₀ (a / h N),
        ‖freqPt L m‖ ^ (-(d : ℝ)) * w (‖freqPt L m‖⁻¹ • freqPt L m)) / Real.log (1 / h N)) atTop
      (𝓝 (((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * w (‖u‖⁻¹ • u))) / (2 * Real.log 2))) := by
  have hR : Tendsto (fun N => a / h N) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp hh).const_mul_atTop ha
    exact this.congr fun N => by simp [div_eq_mul_inv]
  have hS := (tendsto_halfSum_div_log hd hL hK hwc hw0 hwe).comp hR
  have hP := hS.mul (tendsto_log_ratio hh ha)
  rw [mul_one] at hP
  refine hP.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp hR).eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply] at hN ⊢
  rw [div_mul_div_cancel₀ hN.ne']

theorem tendsto_halfSum_shell_div_log (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    {w : Freq d → ℝ} (hwc : ContinuousOn w (sphere 0 1)) (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y)
    (hwe : ∀ y, w (-y) = w y) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    Tendsto (fun N => ((∑ m ∈ GaussianLean.freqSet d L K₀ (a / h N),
        ‖freqPt L m‖ ^ (-(d : ℝ)) * w (‖freqPt L m‖⁻¹ • freqPt L m)) -
      ∑ m ∈ GaussianLean.freqSet d L K₀ (b / h N),
        ‖freqPt L m‖ ^ (-(d : ℝ)) * w (‖freqPt L m‖⁻¹ • freqPt L m)) / Real.log (1 / h N)) atTop
      (𝓝 0) := by
  have h := (tendsto_halfSum_scaled_div_log hd hL hK hwc hw0 hwe hh ha).sub
    (tendsto_halfSum_scaled_div_log hd hL hK hwc hw0 hwe hh hb)
  rw [sub_self] at h
  exact h.congr fun N => by rw [sub_div]

end Microergodic

namespace Microergodic

/-- **Pointwise algebra for the boundary error** (step (a)(i)): with `p ≥ 0`,
`|a - pG| ≤ |η|p`, `|a| ≤ Cp`, `|E| ≤ Me`:  `|a² - (pE)²| ≤ (|η| + |G - E|)(C + Me) p²`. -/
theorem sq_sub_sq_err_le {a p G E η C Me : ℝ} (hp : 0 ≤ p) (ha : |a - p * G| ≤ |η| * p)
    (hC : |a| ≤ C * p) (hE : |E| ≤ Me) :
    |a ^ 2 - (p * E) ^ 2| ≤ (|η| + |G - E|) * (C + Me) * p ^ 2 := by
  have h1 : |a - p * E| ≤ (|η| + |G - E|) * p := by
    have : a - p * E = (a - p * G) + p * (G - E) := by ring
    rw [this]
    calc |(a - p * G) + p * (G - E)| ≤ |a - p * G| + |p * (G - E)| := abs_add_le _ _
      _ = |a - p * G| + p * |G - E| := by rw [abs_mul, abs_of_nonneg hp]
      _ ≤ (|η| + |G - E|) * p := by nlinarith
  have h2 : |a + p * E| ≤ (C + Me) * p := by
    calc |a + p * E| ≤ |a| + |p * E| := abs_add_le _ _
      _ = |a| + p * |E| := by rw [abs_mul, abs_of_nonneg hp]
      _ ≤ (C + Me) * p := by nlinarith
  have : a ^ 2 - (p * E) ^ 2 = (a - p * E) * (a + p * E) := by ring
  rw [this, abs_mul]
  calc |a - p * E| * |a + p * E| ≤ ((|η| + |G - E|) * p) * ((C + Me) * p) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (|η| + |G - E|) * (C + Me) * p ^ 2 := by ring

/-- The crude companion: `|a² - (pE)²| ≤ (C² + Me²) p²` when `|a| ≤ Cp`, `|E| ≤ Me`, `p ≥ 0`
(used on the finitely many `k` with `|η_k| > δ`). -/
theorem sq_sub_sq_crude_le {a p E C Me : ℝ} (hp : 0 ≤ p) (hC : |a| ≤ C * p) (hE : |E| ≤ Me) :
    |a ^ 2 - (p * E) ^ 2| ≤ (C ^ 2 + Me ^ 2) * p ^ 2 := by
  have ha2 : a ^ 2 ≤ (C * p) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) hC 2
  have hE2 : (p * E) ^ 2 ≤ (p * Me) ^ 2 := by
    rw [← sq_abs (p * E), abs_mul, abs_of_nonneg hp]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hE hp) 2
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg (p * E)]

end Microergodic

namespace Microergodic

variable {d : ℕ}

/-- **Error sums are `o(log(1/h))`** (step (a), abstract form): if `|r_N(k)| ≤ A|k|^{-d}` on
`freqSet(c/h)`, and for each `δ > 0` there are `τ > 0` and a finite exceptional set `F` with
`|r_N(k)| ≤ δ|k|^{-d}` whenever `k ∉ F`, `h|k| ≤ τ`, then `∑_{freqSet(c/h)} r_N(k) / log(1/h) → 0`. -/
theorem tendsto_errSum_div_log (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) {c : ℝ} (hc : 0 < c)
    {r : ℕ → (Fin d → ℤ) → ℝ} {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ N, ∀ k ∈ GaussianLean.freqSet d L K₀ (c / h N), |r N k| ≤ A * ‖freqPt L k‖ ^ (-(d : ℝ)))
    (hsmall : ∀ δ > 0, ∃ τ > 0, ∃ F : Finset (Fin d → ℤ), ∀ N, ∀ k ∈ GaussianLean.freqSet d L K₀ (c / h N),
      k ∉ F → h N * ‖freqPt L k‖ ≤ τ → |r N k| ≤ δ * ‖freqPt L k‖ ^ (-(d : ℝ))) :
    Tendsto (fun N => (∑ k ∈ GaussianLean.freqSet d L K₀ (c / h N), r N k) / Real.log (1 / h N))
      atTop (𝓝 0) := by
  classical
  set q : (Fin d → ℤ) → ℝ := fun k => ‖freqPt L k‖ ^ (-(d : ℝ)) with hq
  have hq0 : ∀ k, 0 ≤ q k := fun k => Real.rpow_nonneg (norm_nonneg _) _
  set w : Freq d → ℝ := fun _ => 1
  have hwc : ContinuousOn w (sphere 0 1) := continuousOn_const
  have hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y := fun _ _ => zero_le_one
  have hwe : ∀ y, w (-y) = w y := fun _ => rfl
  set S : ℝ → ℝ := fun R => ∑ m ∈ GaussianLean.freqSet d L K₀ R, q m with hS
  have hSe : ∀ R, (∑ m ∈ GaussianLean.freqSet d L K₀ R,
      ‖freqPt L m‖ ^ (-(d : ℝ)) * w (‖freqPt L m‖⁻¹ • freqPt L m)) = S R := fun R => by
    simp [S, q, w]
  have hℓ : Tendsto (fun N => Real.log (1 / h N)) atTop atTop := by
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)
    exact this.congr fun N => by rw [Function.comp_apply, Function.comp_apply, one_div]
  have hmain := tendsto_halfSum_scaled_div_log hd hL hK hwc hw0 hwe hh hc
  simp only [hSe] at hmain
  set C0 := ((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * w (‖u‖⁻¹ • u))) / (2 * Real.log 2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (4 * (|C0| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨τ0, hτ0, F, hF⟩ := hsmall δ hδ0
  set τ := min τ0 (c / 2)
  have hτ : 0 < τ := lt_min hτ0 (by positivity)
  have hτc : τ ≤ c := (min_le_right _ _).trans (by linarith)
  have hshell := tendsto_halfSum_shell_div_log hd hL hK hwc hw0 hwe hh hc hτ
  simp only [hSe] at hshell
  set B := ∑ k ∈ F, A * q k
  have hB : Tendsto (fun N => B / Real.log (1 / h N)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hℓ
  have e1 := (Metric.tendsto_atTop.1 hB) (ε / 4) (by positivity)
  have e2 := (Metric.tendsto_atTop.1 hshell) (ε / (4 * (A + 1))) (by positivity)
  have e3 := (Metric.tendsto_atTop.1 hmain) 1 one_pos
  obtain ⟨N1, h1⟩ := e1
  obtain ⟨N2, h2⟩ := e2
  obtain ⟨N3, h3⟩ := e3
  obtain ⟨N4, h4⟩ := (hℓ.eventually_gt_atTop 0).exists_forall_of_atTop
  obtain ⟨N5, h5⟩ := (hh.eventually self_mem_nhdsWithin).exists_forall_of_atTop
  refine ⟨max (max (max N1 N2) (max N3 N4)) N5, fun N hN => ?_⟩
  have hN1 := h1 N (by omega); have hN2 := h2 N (by omega); have hN3 := h3 N (by omega)
  have hN4 : 0 < Real.log (1 / h N) := h4 N (by omega)
  have hN5 : 0 < h N := h5 N (by omega)
  set ℓ := Real.log (1 / h N)
  set K := GaussianLean.freqSet d L K₀ (c / h N)
  -- the shell decomposition
  have hsub : GaussianLean.freqSet d L K₀ (τ / h N) = K.filter (fun k => ‖freqPt L k‖ ≤ τ / h N) := by
    ext k
    simp only [K, Finset.mem_filter, GaussianLean.mem_freqSet hL]
    constructor
    · rintro ⟨a, b, c'⟩
      exact ⟨⟨a, b, c'.trans (div_le_div_of_nonneg_right hτc hN5.le)⟩, c'⟩
    · rintro ⟨⟨a, b, _⟩, c'⟩; exact ⟨a, b, c'⟩
  have hshellEq : S (c / h N) - S (τ / h N) = ∑ k ∈ K, (if τ / h N < ‖freqPt L k‖ then q k else 0) := by
    simp only [S, hsub, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : ‖freqPt L k‖ ≤ τ / h N
    · simp only [hk, not_lt.2 hk, ↓reduceIte, sub_self]
    · simp only [hk, not_le.1 hk, ↓reduceIte, sub_zero]
  -- pointwise
  have hpt : ∀ k ∈ K, |r N k| ≤ (if k ∈ F then A * q k else 0) + δ * q k +
      A * (if τ / h N < ‖freqPt L k‖ then q k else 0) := by
    intro k hk
    have hAk := hA N k hk
    by_cases hkF : k ∈ F
    · simp only [hkF, ↓reduceIte]
      have : 0 ≤ A * (if τ / h N < ‖freqPt L k‖ then q k else 0) := by
        split_ifs <;> simp [mul_nonneg hA0 (hq0 k)]
      nlinarith [hq0 k]
    · simp only [hkF, ↓reduceIte]
      by_cases hkt : τ / h N < ‖freqPt L k‖
      · simp only [hkt, ↓reduceIte]; nlinarith [hq0 k]
      · simp only [hkt, ↓reduceIte]
        have hle : h N * ‖freqPt L k‖ ≤ τ0 := by
          have := not_lt.1 hkt
          rw [le_div_iff₀ hN5] at this
          linarith [min_le_left τ0 (c / 2)]
        have := hF N k hk hkF hle
        simp only [q]; linarith
  have hsum : |∑ k ∈ K, r N k| ≤ B + δ * S (c / h N) + A * (S (c / h N) - S (τ / h N)) := by
    calc |∑ k ∈ K, r N k| ≤ ∑ k ∈ K, |r N k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ K, ((if k ∈ F then A * q k else 0) + δ * q k +
            A * (if τ / h N < ‖freqPt L k‖ then q k else 0)) := Finset.sum_le_sum hpt
      _ = (∑ k ∈ K, if k ∈ F then A * q k else 0) + δ * S (c / h N) +
            A * (S (c / h N) - S (τ / h N)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hshellEq]
      _ ≤ B + δ * S (c / h N) + A * (S (c / h N) - S (τ / h N)) := by
          gcongr
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.1 hk).2)
            fun k _ _ => mul_nonneg hA0 (hq0 k)
  rw [Real.dist_eq, sub_zero] at hN1 hN2 ⊢
  rw [Real.dist_eq] at hN3
  rw [abs_div, abs_of_pos hN4]
  rw [abs_div, abs_of_pos hN4] at hN1 hN2
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => mul_nonneg hA0 (hq0 k)
  rw [abs_of_nonneg hB0] at hN1
  have hS3 : S (c / h N) / ℓ ≤ |C0| + 1 := by
    have := (abs_lt.1 hN3).2; linarith [le_abs_self C0]
  rw [div_lt_iff₀ hN4] at hN1 hN2 ⊢
  rw [div_le_iff₀ hN4] at hS3
  have hδS : δ * S (c / h N) ≤ δ * ((|C0| + 1) * ℓ) := mul_le_mul_of_nonneg_left hS3 hδ0.le
  have hδe : δ * ((|C0| + 1) * ℓ) = ε / 4 * ℓ := by
    rw [hδ]; field_simp
  have hAsh : A * |S (c / h N) - S (τ / h N)| ≤ ε / 4 * ℓ := by
    have hA1 : A * (ε / (4 * (A + 1)) * ℓ) ≤ ε / 4 * ℓ := by
      rw [show A * (ε / (4 * (A + 1)) * ℓ) = (A / (A + 1)) * (ε / 4 * ℓ) by field_simp]
      have : A / (A + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith [mul_pos hε hN4]
    calc A * |S (c / h N) - S (τ / h N)| ≤ A * (ε / (4 * (A + 1)) * ℓ) :=
          mul_le_mul_of_nonneg_left hN2.le hA0
      _ ≤ _ := hA1
  have : A * (S (c / h N) - S (τ / h N)) ≤ A * |S (c / h N) - S (τ / h N)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hA0
  nlinarith [mul_pos hε hN4]

end Microergodic
