import GaussianLean.Lattice.PowerShells

/-!
# Thin spherical shells and power weights

For an additive Haar measure `μ` on a space `E` of dimension `d` and `w_s(ω) = (1+|ω|)^{-s}`:

* `integral_wpow_shell_le`: `∫_{||ω|-t|≤r} w_s ≤ d|B₁|(2r+1)(2+t+r)^{max(d-1-s,0)}` for `0 ≤ r < t` (polar
  coordinates on the half-open annulus `t-r ≤ |ω| < t+r+1`);
* `setIntegral_union_le_of_nonneg`: `∫_{A∪B} f ≤ ∫_A f + ∫_B f` for `f ≥ 0` integrable on `A` and `B`;
* `bSq_wpow_ge`: `∫_{1≤|ω|≤K} w_{2γ} ≥ 2^{-2γ}d|B₁|(K^{d-2γ}-1)/(d-2γ)` for `0 ≤ 2γ < d`, `K ≥ 1`;
* `integral_wpow_crit_le_log`: `∫_{1≤|ω|≤K} w_d ≤ d|B₁| log(K+1)` for `K ≥ 1`.

These are the boundary-shell volume bounds and the critical order `b_J(K)² ≤ C log K` used in the proof of
`gd-thm:lower` (shells `N` of `lem:tv-sum`(c), of fixed width `r_L`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `∫_{A∪B} f ≤ ∫_A f + ∫_B f` for `f ≥ 0`, integrable on `A` and on `B` (measurable sets). -/
theorem setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α] (ν : Measure α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfA : IntegrableOn f A ν) (hfB : IntegrableOn f B ν) :
    ∫ x in A ∪ B, f x ∂ν ≤ (∫ x in A, f x ∂ν) + ∫ x in B, f x ∂ν := by
  rw [← integral_indicator (hA.union hB), ← integral_indicator hA, ← integral_indicator hB,
    ← integral_add ((integrable_indicator_iff hA).2 hfA) ((integrable_indicator_iff hB).2 hfB)]
  refine integral_mono ((integrable_indicator_iff (hA.union hB)).2 (hfA.union hfB))
    (((integrable_indicator_iff hA).2 hfA).add ((integrable_indicator_iff hB).2 hfB)) fun x => ?_
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [indicator, ha, hb, hf x]

set_option maxHeartbeats 1000000 in
/-- **Thin shell**: for `0 ≤ r < t`,
`∫_{||ω|-t|≤r} (1+|ω|)^{-s} ≤ d|B₁|((2r+1)(2+t+r)^{max(d-1-s,0)})`. -/
theorem integral_wpow_shell_le (s : ℝ) {t r : ℝ} (hr : 0 ≤ r) (htr : r < t) :
    ∫ x in {x : E | |‖x‖ - t| ≤ r}, (1 + ‖x‖) ^ (-s) ∂μ ≤
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) *
        ((2 * r + 1) * (2 + t + r) ^ max ((Module.finrank ℝ E : ℝ) - 1 - s) 0) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  set M : ℝ := (2 + t + r) ^ max ((d : ℝ) - 1 - s) 0
  have hsub : {x : E | |‖x‖ - t| ≤ r} ⊆ annulus (t - r) (t + r + 1) := fun x hx => by
    have h := abs_le.1 (show |‖x‖ - _| ≤ r from hx)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hsub2 : (annulus (t - r) (t + r + 1) : Set E) ⊆ closedAnnulus (t - r) (t + r + 1) :=
    fun x hx => ⟨hx.1, hx.2.le⟩
  have hint : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-s)) (annulus (t - r) (t + r + 1)) μ :=
    (integrableOn_wpow_closedAnnulus μ s _ _).mono_set hsub2
  have h1 : ∫ x in {x : E | |‖x‖ - t| ≤ r}, (1 + ‖x‖) ^ (-s) ∂μ ≤
      ∫ x in annulus (t - r) (t + r + 1), (1 + ‖x‖) ^ (-s) ∂μ :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => wpow_nonneg s x) (Eventually.of_forall hsub)
  have h2 := integral_annulus_radial μ (fun y : ℝ => (1 + y) ^ (-s)) (ρ := t - r) (R := t + r + 1)
    (by linarith)
  rw [h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hb : ∀ y ∈ Ico (t - r) (t + r + 1), ‖y ^ (d - 1) * (1 + y) ^ (-s)‖ ≤ M := fun y hy => by
    have hy0 : 0 < y := by linarith [hy.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have e1 : y ^ (d - 1) ≤ (1 + y) ^ ((d : ℝ) - 1) := by
      rw [show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hd, Nat.cast_one], Real.rpow_natCast]
      exact pow_le_pow_left₀ hy0.le (by linarith) _
    calc y ^ (d - 1) * (1 + y) ^ (-s) ≤ (1 + y) ^ ((d : ℝ) - 1) * (1 + y) ^ (-s) :=
          mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = (1 + y) ^ ((d : ℝ) - 1 - s) := by rw [← Real.rpow_add (by linarith)]; ring_nf
      _ ≤ (1 + y) ^ max ((d : ℝ) - 1 - s) 0 :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      _ ≤ M := Real.rpow_le_rpow (by linarith) (by linarith [hy.2]) (le_max_right _ _)
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico (t - r) (t + r + 1))
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) hb
  rw [Real.volume_real_Ico_of_le (by linarith)] at h3
  have h4 := le_of_abs_le h3
  rw [show t + r + 1 - (t - r) = 2 * r + 1 by ring, mul_comm] at h4
  exact h4

/-- **Subcritical lower order**: for `0 ≤ γ`, `2γ < d`, `K ≥ 1`,
`2^{-2γ}d|B₁|(K^{d-2γ}-1)/(d-2γ) ≤ ∫_{1≤|ω|≤K}(1+|ω|)^{-2γ}`. -/
theorem bSq_wpow_ge {γ K : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < Module.finrank ℝ E) (hK : 1 ≤ K) :
    2 ^ (-(2 * γ)) * (Module.finrank ℝ E * μ.real (ball (0 : E) 1) *
        ((K ^ ((Module.finrank ℝ E : ℝ) - 2 * γ) - 1 ^ ((Module.finrank ℝ E : ℝ) - 2 * γ)) /
          ((Module.finrank ℝ E : ℝ) - 2 * γ))) ≤
      ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ := by
  rw [← integral_annulus_rpow μ one_pos hK hγd.ne, ← integral_const_mul]
  simp_rw [show -2 * γ = -(2 * γ) by ring]
  have hsub : (annulus 1 K : Set E) ⊆ closedAnnulus 1 K := fun x hx => ⟨hx.1, hx.2.le⟩
  refine le_trans ?_ (setIntegral_mono_set (integrableOn_wpow_closedAnnulus μ _ _ _)
    (Eventually.of_forall fun x => wpow_nonneg _ x) (Eventually.of_forall hsub))
  refine setIntegral_mono_on ((integrableOn_annulus_rpow μ one_pos (by linarith)).const_mul _)
    ((integrableOn_wpow_closedAnnulus μ _ _ _).mono_set hsub) (measurableSet_annulus _ _) fun x hx => ?_
  have hx1 : (1 : ℝ) ≤ ‖x‖ := hx.1
  have hx0 : 0 < ‖x‖ := by linarith
  rw [← Real.mul_rpow (by norm_num) hx0.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- **Critical upper order**: `∫_{1≤|ω|≤K}(1+|ω|)^{-d} ≤ d|B₁| log(K+1)` for `K ≥ 1`. -/
theorem integral_wpow_crit_le_log {K : ℝ} (hK : 1 ≤ K) :
    ∫ x in closedAnnulus 1 K, (1 + ‖x‖) ^ (-(Module.finrank ℝ E : ℝ)) ∂μ ≤
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) * Real.log (K + 1) := by
  set d := Module.finrank ℝ E
  have hsub : (closedAnnulus 1 K : Set E) ⊆ annulus 1 (K + 1) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hint : IntegrableOn (fun x : E => ‖x‖ ^ (-(d : ℝ))) (annulus 1 (K + 1)) μ :=
    integrableOn_annulus_rpow μ one_pos (by positivity)
  have e := integral_annulus_inv_dim μ (ρ := 1) (R := K + 1) one_pos (by linarith)
  rw [div_one] at e
  rw [← e]
  refine le_trans (setIntegral_mono_on ((integrableOn_wpow_closedAnnulus μ _ _ _))
    (hint.mono_set hsub) (closedAnnulus_measurableSet _ _) fun x hx => ?_)
    (setIntegral_mono_set hint (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) _) (Eventually.of_forall hsub))
  have hx1 : (1 : ℝ) ≤ ‖x‖ := hx.1
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.2 (Nat.cast_nonneg _))

/-- **Two thin shells**: for `0 ≤ r < t₁ ≤ t₂`,
`∫_{||ω|-t₁|≤r or ||ω|-t₂|≤r} w_s ≤ 2d|B₁|((2r+1)(2+t₂+r)^{max(d-1-s,0)})`. -/
theorem integral_wpow_two_shells_le (s : ℝ) {t₁ t₂ r : ℝ} (hr : 0 ≤ r) (h1 : r < t₁) (h12 : t₁ ≤ t₂) :
    ∫ x in {x : E | |‖x‖ - t₁| ≤ r ∨ |‖x‖ - t₂| ≤ r}, (1 + ‖x‖) ^ (-s) ∂μ ≤
      2 * (Module.finrank ℝ E * μ.real (ball (0 : E) 1) *
        ((2 * r + 1) * (2 + t₂ + r) ^ max ((Module.finrank ℝ E : ℝ) - 1 - s) 0)) := by
  have hmeas : ∀ t : ℝ, MeasurableSet {x : E | |‖x‖ - t| ≤ r} := fun t =>
    (isClosed_le (continuous_norm.sub continuous_const).abs continuous_const).measurableSet
  have hint : ∀ t : ℝ, IntegrableOn (fun x : E => (1 + ‖x‖) ^ (-s)) {x : E | |‖x‖ - t| ≤ r} μ := fun t =>
    (integrableOn_wpow_closedAnnulus μ s (t - r) (t + r)).mono_set fun x hx => by
      have h := abs_le.1 (show |‖x‖ - _| ≤ r from hx)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [Set.ofPred_or]
  refine (setIntegral_union_le_of_nonneg μ (fun x => wpow_nonneg s x) (hmeas _) (hmeas _) (hint _)
    (hint _)).trans ?_
  have hA := integral_wpow_shell_le μ s hr h1
  have hB := integral_wpow_shell_le μ s hr (h1.trans_le h12)
  have hmono : (2 + t₁ + r) ^ max ((Module.finrank ℝ E : ℝ) - 1 - s) 0 ≤
      (2 + t₂ + r) ^ max ((Module.finrank ℝ E : ℝ) - 1 - s) 0 :=
    Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _)
  have hV : 0 ≤ (Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1) := by positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by linarith : (0 : ℝ) ≤ 2 * r + 1)) hV
  linarith

/-- `(c+K)^e/(K^q-1) → 0` as `K → ∞`, for `0 ≤ e < q`, `c ≥ 0`. -/
theorem tendsto_add_rpow_div_rpow_sub_one {e q c : ℝ} (he : 0 ≤ e) (heq : e < q) (hc : 0 ≤ c) :
    Tendsto (fun K : ℝ => (c + K) ^ e / (K ^ q - 1)) atTop (𝓝 0) := by
  have hq : 0 < q := he.trans_lt heq
  have hlim : Tendsto (fun K : ℝ => 2 ^ (e + 1) * K ^ (-(q - e))) atTop (𝓝 (2 ^ (e + 1) * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul _
  rw [mul_zero] at hlim
  have hq2 : ∀ᶠ K : ℝ in atTop, 2 ≤ K ^ q :=
    (tendsto_rpow_atTop hq).eventually_ge_atTop 2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hq2, eventually_ge_atTop (0 : ℝ)] with K hK hK0
    exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [hq2, eventually_ge_atTop (max c 1)] with K hK hKc
    have hK1 : 1 ≤ K := (le_max_right _ _).trans hKc
    have hK0 : 0 < K := by linarith
    have hcK : c ≤ K := (le_max_left _ _).trans hKc
    have h1 : (c + K) ^ e ≤ (2 * K) ^ e := Real.rpow_le_rpow (by linarith) (by linarith) he
    have h2 : (2 * K) ^ e = 2 ^ e * K ^ e := Real.mul_rpow (by norm_num) hK0.le
    have hKq : 0 < K ^ q := by positivity
    have h3 : K ^ (-(q - e)) = K ^ e / K ^ q := by
      rw [show -(q - e) = e - q by ring, Real.rpow_sub hK0]
    rw [h3, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), div_le_iff₀ (by linarith)]
    have hKe : 0 ≤ K ^ e := by positivity
    have : 2 ^ e * 2 * (K ^ e / K ^ q) * (K ^ q - 1) ≥ 2 ^ e * K ^ e := by
      have e4 : K ^ e / K ^ q * K ^ q = K ^ e := div_mul_cancel₀ _ hKq.ne'
      have h2e : (0 : ℝ) ≤ 2 ^ e := by positivity
      have hdiv : 0 ≤ K ^ e / K ^ q := by positivity
      nlinarith [mul_nonneg h2e hdiv]
    linarith

/-- **Subcritical upper order**: `∫_{1≤|ω|≤ρ}(1+|ω|)^{-2γ} ≤ d|B₁|((ρ+1)^{d-2γ} - 1)/(d-2γ)` for `0 ≤ γ`,
`2γ < d`, `ρ ≥ 1`. -/
theorem integral_wpow_sub_le {γ ρ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ < Module.finrank ℝ E) (hρ : 1 ≤ ρ) :
    ∫ x in closedAnnulus 1 ρ, (1 + ‖x‖) ^ (-(2 * γ)) ∂μ ≤
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) *
        (((ρ + 1) ^ ((Module.finrank ℝ E : ℝ) - 2 * γ) - 1 ^ ((Module.finrank ℝ E : ℝ) - 2 * γ)) /
          ((Module.finrank ℝ E : ℝ) - 2 * γ)) := by
  have hsub : (closedAnnulus 1 ρ : Set E) ⊆ annulus 1 (ρ + 1) := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hint : IntegrableOn (fun x : E => ‖x‖ ^ (-(2 * γ))) (annulus 1 (ρ + 1)) μ :=
    integrableOn_annulus_rpow μ one_pos (by linarith)
  rw [← integral_annulus_rpow μ one_pos (by linarith) hγd.ne]
  simp_rw [show -2 * γ = -(2 * γ) by ring]
  refine le_trans (setIntegral_mono_on ((integrableOn_wpow_closedAnnulus μ _ _ _))
    (hint.mono_set hsub) (closedAnnulus_measurableSet _ _) fun x hx => ?_)
    (setIntegral_mono_set hint (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) _)
      (Eventually.of_forall hsub))
  have hx1 : (1 : ℝ) ≤ ‖x‖ := hx.1
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

end GaussianLean
