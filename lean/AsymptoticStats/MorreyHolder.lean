import AsymptoticStats.MorreyWithin
import AsymptoticStats.ArgmaxSet

/-!
# Morrey's inequality, Hölder form, on a convex body; equicontinuity and Lipschitz bounds in probability

For a convex set `K` containing a ball `B(z₀, ρ)` and contained in `B̄(z₀, R)` of a finite-dimensional space of
dimension `k`, and `g` with derivative `g'` within `K`, continuous on `K`, Morrey's inequality on the convex pieces
`K ∩ B̄(x, |x - y|)` gives the Hölder bound
`|g(x) - g(y)|^s ≤ C |x - y|^{s-k} ∫_K ‖g'‖^s` (`s > max 1 k`), with `C` depending on `s, k, ρ, R` and the Haar
measure only. The volume of `K ∩ B̄(x, δ)` is bounded below by that of a ball of radius `δρ/(2(R+ρ))` inside it
(convexity, `ball_subset_convex_inter_closedBall`).

## Main results

* `measure_convex_inter_closedBall_ge`: `μ(K ∩ B̄(x,δ)) ≥ μ(B(0, δρ/(2(R+ρ))))` for `x ∈ K`, `0 < δ ≤ 2(R+ρ)`.
* `enorm_sub_rpow_le_holder_within`: the Hölder form of Morrey's inequality within `K`.
* `asymEquicontInProb_of_morrey_tight`: random fields with `C¹` paths within a convex compact `K` with nonempty
  interior and `∫_K ‖∇Xₙ‖^s = O_P(1)` (`s > max 1 k`) are asymptotically equicontinuous in probability on `K`
  (only the first derivative is used).
* `lipInProb_of_fderiv_tight`: `sup_K ‖∇Xₙ‖ = O_P(1)` on a convex `K` gives `LipInProb` (mean value inequality).
* `unifConv_and_argmax_of_expansion_equicont`: the general `thm:lk-field`(iv) argument with asymptotic
  equicontinuity of `η ↦ Lₙ(0,η)` in place of the Lipschitz part of (d3).

All class 1 (no `sorry`, no `axiom`).
-/

open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology

namespace AsymptoticStats

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A ball inside `K ∩ B̄(x, δ)`**: for `K` convex with `B(z₀,ρ) ⊆ K ⊆ B̄(z₀,R)`, `x ∈ K` and `0 < δ ≤ 2(R+ρ)`,
the ball of radius `tρ` about `x + t(z₀ - x)`, `t = δ/(2(R+ρ))`, lies in `K ∩ B̄(x, δ)`. -/
lemma ball_subset_convex_inter_closedBall {K : Set E} (hK : Convex ℝ K) {z₀ : E} {ρ R : ℝ} (hρ : 0 < ρ)
    (hball : ball z₀ ρ ⊆ K) (hR : ∀ x ∈ K, ‖x - z₀‖ ≤ R) {x : E} (hx : x ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (hδR : δ ≤ 2 * (R + ρ)) :
    ball (x + (δ / (2 * (R + ρ))) • (z₀ - x)) (δ / (2 * (R + ρ)) * ρ) ⊆ K ∩ closedBall x δ := by
  have hD : 0 < R + ρ := by have := hR x hx; linarith [norm_nonneg (x - z₀)]
  set t := δ / (2 * (R + ρ)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hδR
  intro w hw
  rw [mem_ball] at hw
  set z := x + t⁻¹ • (w - x) with hz
  have hwz : w = x + t • (z - x) := by simp [hz, smul_smul, ht0.ne']
  have hzb : z ∈ ball z₀ ρ := by
    rw [mem_ball, dist_eq_norm]
    have : z - z₀ = t⁻¹ • (w - (x + t • (z₀ - x))) := by
      simp only [hz, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]; abel
    rw [this, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    calc t⁻¹ * dist w (x + t • (z₀ - x)) < t⁻¹ * (t * ρ) := by gcongr
      _ = ρ := by field_simp
  have hzK := hball hzb
  refine ⟨?_, ?_⟩
  · have : w = (1 - t) • x + t • z := by
      rw [hwz, smul_sub, sub_smul, one_smul]; abel
    rw [this]; exact hK hx hzK (by linarith) ht0.le (by ring)
  · rw [mem_closedBall, dist_eq_norm, hwz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    have h1 : ‖z - x‖ ≤ ρ + R := by
      calc ‖z - x‖ = ‖(z - z₀) + (z₀ - x)‖ := by congr 1; abel
        _ ≤ ‖z - z₀‖ + ‖z₀ - x‖ := norm_add_le _ _
        _ ≤ ρ + R := by
          gcongr
          · exact (mem_ball_iff_norm.1 hzb).le
          · rw [norm_sub_rev]; exact hR x hx
    calc t * ‖z - x‖ ≤ t * (ρ + R) := by gcongr
      _ = δ / 2 := by rw [ht]; field_simp; ring
      _ ≤ δ := by linarith

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Volume of `K ∩ B̄(x, δ)`** for a convex `K` with `B(z₀,ρ) ⊆ K ⊆ B̄(z₀,R)`:
`μ(K ∩ B̄(x,δ)) ≥ (δρ/(2(R+ρ)))^k μ(B(0,1))` for `x ∈ K` and `0 < δ ≤ 2(R+ρ)`. -/
lemma measure_convex_inter_closedBall_ge {K : Set E} (hK : Convex ℝ K) {z₀ : E} {ρ R : ℝ} (hρ : 0 < ρ)
    (hball : ball z₀ ρ ⊆ K) (hR : ∀ x ∈ K, ‖x - z₀‖ ≤ R) {x : E} (hx : x ∈ K) {δ : ℝ} (hδ : 0 < δ)
    (hδR : δ ≤ 2 * (R + ρ)) :
    ENNReal.ofReal ((δ / (2 * (R + ρ)) * ρ) ^ finrank ℝ E) * μ (ball 0 1) ≤ μ (K ∩ closedBall x δ) := by
  have hD : 0 < R + ρ := by have := hR x hx; linarith [norm_nonneg (x - z₀)]
  rw [← Measure.addHaar_ball_of_pos μ (x + (δ / (2 * (R + ρ))) • (z₀ - x)) (by positivity)]
  exact measure_mono (ball_subset_convex_inter_closedBall hK hρ hball hR hx hδ hδR)

end Geometry

section Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The constant of the Hölder form of Morrey's inequality. -/
noncomputable def holderConst (μ : Measure E) (ρ R s : ℝ) : ℝ :=
  (4 * (s / (s - finrank ℝ E))) ^ s /
    ((ρ / (2 * (R + ρ))) ^ finrank ℝ E * (μ (ball (0 : E) 1)).toReal)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma holderConst_nonneg (ρ R s : ℝ) (hρ : 0 ≤ ρ) (hR : 0 ≤ R + ρ) (hs : (finrank ℝ E : ℝ) < s) :
    0 ≤ holderConst μ ρ R s := by
  unfold holderConst
  have : 0 ≤ s / (s - finrank ℝ E) := div_nonneg (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ finrank ℝ E)])
    (by linarith)
  positivity

/-- **Morrey's inequality, Hölder form, within a convex body.** `K` convex and measurable,
`B(z₀,ρ) ⊆ K ⊆ B̄(z₀,R)`, `g` with derivative `g'` within `K` at every point of `K`, `g'` continuous on `K`,
`s > max 1 k`: for `x, y ∈ K`, `|g(x) - g(y)|^s ≤ C |x - y|^{s-k} ∫_K ‖g'‖^s`, `C = holderConst μ ρ R s`. -/
theorem enorm_sub_rpow_le_holder_within {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {K : Set E} (hK : Convex ℝ K)
    (hKm : MeasurableSet K) (hg : ∀ y ∈ K, HasFDerivWithinAt g (g' y) K y) (hg' : ContinuousOn g' K)
    {z₀ : E} {ρ R : ℝ} (hρ : 0 < ρ) (hball : ball z₀ ρ ⊆ K) (hR : ∀ x ∈ K, ‖x - z₀‖ ≤ R)
    {s : ℝ} (hs1 : 1 < s) (hsk : (finrank ℝ E : ℝ) < s) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖g x - g y‖ₑ ^ s ≤
      ENNReal.ofReal (holderConst μ ρ R s * ‖x - y‖ ^ (s - finrank ℝ E)) * ∫⁻ z in K, ‖g' z‖ₑ ^ s ∂μ := by
  have hs0 : 0 < s := by linarith
  set k : ℕ := finrank ℝ E with hk
  set δ := ‖x - y‖ with hδdef
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hδ
  · have hxy : x = y := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    subst hxy; simp [ENNReal.zero_rpow_of_pos hs0]
  have hRρ : 0 < R + ρ := by have := hR x hx; linarith [norm_nonneg (x - z₀)]
  have hδR : δ ≤ 2 * (R + ρ) := by
    calc δ = ‖(x - z₀) - (y - z₀)‖ := by rw [hδdef]; congr 1; abel
      _ ≤ ‖x - z₀‖ + ‖y - z₀‖ := norm_sub_le _ _
      _ ≤ 2 * (R + ρ) := by linarith [hR x hx, hR y hy]
  set K' := K ∩ closedBall x δ with hK'
  have hK'c : Convex ℝ K' := hK.inter (convex_closedBall x δ)
  have hK'm : MeasurableSet K' := hKm.inter measurableSet_closedBall
  have hxK' : x ∈ K' := ⟨hx, mem_closedBall_self hδ.le⟩
  have hyK' : y ∈ K' := ⟨hy, by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]⟩
  have hgK' : ∀ z ∈ K', HasFDerivWithinAt g (g' z) K' z := fun z hz => (hg z hz.1).mono inter_subset_left
  have hg'K' : ContinuousOn g' K' := hg'.mono inter_subset_left
  have hdx : ∀ z ∈ K', ‖z - x‖ ≤ 2 * δ := fun z hz => by
    have := mem_closedBall_iff_norm.1 hz.2; linarith
  have hdy : ∀ z ∈ K', ‖z - y‖ ≤ 2 * δ := fun z hz => by
    have h1 := mem_closedBall_iff_norm.1 hz.2
    calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by congr 1; abel
      _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ 2 * δ := by linarith
  set c := ENNReal.ofReal (2 * δ * (s / (s - k)))
  set m := μ K'
  set A' := ∫⁻ z in K', ‖g' z‖ₑ ^ s ∂μ
  set A := ∫⁻ z in K, ‖g' z‖ₑ ^ s ∂μ
  have hA' : A' ≤ A := lintegral_mono_set inter_subset_left
  have h1 := setLIntegral_enorm_sub_le_morrey_within μ hK'c hK'm hgK' hg'K' hxK' hdx hs1 hsk
  have h2 := setLIntegral_enorm_sub_le_morrey_within μ hK'c hK'm hgK' hg'K' hyK' hdy hs1 hsk
  -- volume of `K'`
  have hm_lo := measure_convex_inter_closedBall_ge μ hK hρ hball hR hx hδ hδR
  have hB0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hlo0 : ENNReal.ofReal ((δ / (2 * (R + ρ)) * ρ) ^ k) * μ (ball 0 1) ≠ 0 :=
    mul_ne_zero (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) hB0
  have hm0 : m ≠ 0 := fun h => hlo0 (nonpos_iff_eq_zero.1 (h ▸ hm_lo))
  have hmt : m ≠ ⊤ := (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne
  -- `m |g x - g y| ≤ 2 c m^{1-1/s} A'^{1/s}`
  have hgc : ContinuousOn g K' := fun z hz => (hgK' z hz).continuousWithinAt
  have hmeas : AEMeasurable (fun z => ‖g z - g x‖ₑ) (μ.restrict K') :=
    ((hgc.sub continuousOn_const).eNorm).aemeasurable hK'm
  have hkey : m * ‖g x - g y‖ₑ ≤ 2 * (c * m ^ (1 - 1 / s) * A' ^ (1 / s)) := by
    calc m * ‖g x - g y‖ₑ = ∫⁻ _ in K', ‖g x - g y‖ₑ ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in K', (‖g z - g x‖ₑ + ‖g z - g y‖ₑ) ∂μ := by
          refine lintegral_mono fun z => ?_
          calc ‖g x - g y‖ₑ = ‖(g z - g y) - (g z - g x)‖ₑ := by congr 1; ring
            _ ≤ ‖g z - g y‖ₑ + ‖g z - g x‖ₑ := eNorm_sub_le
            _ = _ := add_comm _ _
      _ = ∫⁻ z in K', ‖g z - g x‖ₑ ∂μ + ∫⁻ z in K', ‖g z - g y‖ₑ ∂μ := lintegral_add_left' hmeas _
      _ ≤ c * m ^ (1 - 1 / s) * A' ^ (1 / s) + c * m ^ (1 - 1 / s) * A' ^ (1 / s) := add_le_add h1 h2
      _ = 2 * (c * m ^ (1 - 1 / s) * A' ^ (1 / s)) := by rw [two_mul]
  -- raise to the power `s`
  have hpow := ENNReal.rpow_le_rpow hkey hs0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one] at hpow
  have hms : m ^ s = m * m ^ (s - 1) := by
    calc m ^ s = m ^ ((1 : ℝ) + (s - 1)) := by ring_nf
      _ = m ^ (1 : ℝ) * m ^ (s - 1) := ENNReal.rpow_add _ _ hm0 hmt
      _ = m * m ^ (s - 1) := by rw [ENNReal.rpow_one]
  have hexp : (1 - s⁻¹) * s = s - 1 := by field_simp
  rw [hexp, hms] at hpow
  have hm1 : m ^ (s - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm0) hmt).ne'
  have hm1t : m ^ (s - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hmt
  have hcancel : m * ‖g x - g y‖ₑ ^ s ≤ 2 ^ s * c ^ s * A' := by
    have : m ^ (s - 1) * (m * ‖g x - g y‖ₑ ^ s) ≤ m ^ (s - 1) * (2 ^ s * c ^ s * A') := by
      calc m ^ (s - 1) * (m * ‖g x - g y‖ₑ ^ s) = m * m ^ (s - 1) * ‖g x - g y‖ₑ ^ s := by ring
        _ ≤ 2 ^ s * (c ^ s * m ^ (s - 1) * A') := hpow
        _ = m ^ (s - 1) * (2 ^ s * c ^ s * A') := by ring
    exact (ENNReal.mul_le_mul_iff_right hm1 hm1t).1 this
  have hdiv : ‖g x - g y‖ₑ ^ s ≤ m⁻¹ * (2 ^ s * c ^ s * A') := by
    rw [mul_comm m] at hcancel
    rw [← ENNReal.div_eq_inv_mul]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt)).2 hcancel
  refine hdiv.trans ?_
  -- the constant
  have hcoef : m⁻¹ * (2 ^ s * c ^ s) ≤ ENNReal.ofReal (holderConst μ ρ R s * δ ^ (s - k)) := by
    have hminv : m⁻¹ ≤ (ENNReal.ofReal ((δ / (2 * (R + ρ)) * ρ) ^ k) * μ (ball 0 1))⁻¹ :=
      ENNReal.inv_le_inv.2 hm_lo
    set b := (μ (ball (0 : E) 1)).toReal with hb
    have hb0 : 0 < b := ENNReal.toReal_pos hB0 hBt
    have hBeq : μ (ball (0 : E) 1) = ENNReal.ofReal b := (ENNReal.ofReal_toReal hBt).symm
    have hsk0 : 0 ≤ s / (s - k) := div_nonneg hs0.le (by linarith)
    have hP : 0 < (δ / (2 * (R + ρ)) * ρ) ^ k * b := by positivity
    have h2c : (2 : ℝ≥0∞) ^ s * c ^ s = ENNReal.ofReal ((4 * δ * (s / (s - k))) ^ s) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
        ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le]
      congr 2; ring
    rw [hBeq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hP] at hminv
    rw [h2c]
    refine (mul_le_mul_of_nonneg_right hminv (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold holderConst
    rw [← hk, ← hb]
    have hδk : δ ^ (s - k) = δ ^ s / δ ^ k := by
      rw [Real.rpow_sub hδ, Real.rpow_natCast]
    have h4 : (4 * δ * (s / (s - k))) ^ s = (4 * (s / (s - k))) ^ s * δ ^ s := by
      rw [show 4 * δ * (s / (s - k)) = 4 * (s / (s - k)) * δ by ring,
        Real.mul_rpow (by positivity) hδ.le]
    rw [hδk, h4]
    have : (0 : ℝ) < δ ^ k := by positivity
    have : (0 : ℝ) < (ρ / (2 * (R + ρ))) ^ k := by positivity
    rw [show δ / (2 * (R + ρ)) * ρ = δ * (ρ / (2 * (R + ρ))) by ring, mul_pow]
    field_simp
  calc m⁻¹ * (2 ^ s * c ^ s * A') = (m⁻¹ * (2 ^ s * c ^ s)) * A' := by ring
    _ ≤ ENNReal.ofReal (holderConst μ ρ R s * δ ^ (s - k)) * A := by gcongr

end Holder

section Random

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **Lipschitz in probability from a tight derivative** (mean value inequality on a convex set): if the paths
`η ↦ Xₙ(η)` have derivatives `Dₙ` within the convex set `K` at every point of `K`, eventually in `n`, and
`sup_K ‖Dₙ‖ = O_P(1)` (outer probability), then `LipInProb P X K`. -/
theorem lipInProb_of_fderiv_tight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, E → Ω n → ℝ} {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {K : Set E}
    (hK : Convex ℝ K) (hX : ∀ᶠ n in atTop, ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (fun η => X n η ω) (D n ω y) K y)
    (htight : ∀ γ > (0 : ℝ≥0∞), ∃ B : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ y ∈ K, B < ‖D n ω y‖} ≤ γ) :
    LipInProb P X K := by
  intro γ hγ
  obtain ⟨B, hB⟩ := htight γ hγ
  refine ⟨B, ?_⟩
  filter_upwards [hB, hX] with n hn hXn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  obtain ⟨η, hη, η', hη', hlt⟩ := hω
  by_contra hc
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hc
  have h := hK.norm_image_sub_le_of_norm_hasFDerivWithin_le (hXn ω) hc hη' hη
  rw [Real.norm_eq_abs, dist_eq_norm] at *
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Asymptotic equicontinuity in probability from Morrey's inequality** (first derivatives only): `K` convex
compact with nonempty interior, paths `η ↦ Xₙ(η)` with derivatives `Dₙ` within `K`, continuous on `K`, eventually in
`n`, and `∫_K ‖Dₙ‖^s dμ = O_P(1)` (outer probability) for one `s > max 1 k`. Then `X` is asymptotically
equicontinuous in probability on `K` (by `enorm_sub_rpow_le_holder_within`, with modulus `C δ^{1-k/s}`). -/
theorem asymEquicontInProb_of_morrey_tight {P : ∀ n, Measure (Ω n)} {X : ∀ n, E → Ω n → ℝ}
    {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty)
    (hX : ∀ᶠ n in atTop, ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (fun η => X n η ω) (D n ω y) K y)
    (hD : ∀ᶠ n in atTop, ∀ ω, ContinuousOn (D n ω) K) {s : ℝ} (hs1 : 1 < s)
    (hsk : (finrank ℝ E : ℝ) < s)
    (htight : ∀ γ > (0 : ℝ≥0∞), ∃ B : ℝ, ∀ᶠ n in atTop,
      P n {ω | ENNReal.ofReal B < ∫⁻ z in K, ‖D n ω z‖ₑ ^ s ∂μ} ≤ γ) :
    AsymEquicontInProb P X K := by
  obtain ⟨z₀, hz₀⟩ := hKi
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hz₀
  have hball' : ball z₀ ρ ⊆ K := hball.trans interior_subset
  obtain ⟨b, hb⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
  set R := b + ‖z₀‖
  have hR : ∀ x ∈ K, ‖x - z₀‖ ≤ R := fun x hx => (norm_sub_le _ _).trans (by linarith [hb x hx])
  have hR0 : 0 ≤ R + ρ := by
    have := hR z₀ (hball' (mem_ball_self hρ)); linarith [norm_nonneg (z₀ - z₀)]
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  set k : ℕ := finrank ℝ E
  have hsk' : 0 < s - k := by linarith
  set Cr := holderConst μ ρ R s
  have hCr : 0 ≤ Cr := holderConst_nonneg μ ρ R s hρ.le hR0 hsk
  intro ε hε γ hγ
  obtain ⟨B, hB⟩ := htight γ hγ
  set B' := max B 0
  have hεs : 0 < ε ^ s := Real.rpow_pos_of_pos hε s
  set δ := (ε ^ s / (2 * (Cr + 1) * (B' + 1))) ^ (1 / (s - k)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδs : δ ^ (s - k) = ε ^ s / (2 * (Cr + 1) * (B' + 1)) := by
    rw [hδ, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hsk'.ne', Real.rpow_one]
  refine ⟨δ, hδ0, ?_⟩
  filter_upwards [hB, hX, hD] with n hn hXn hDn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  obtain ⟨η, hη, η', hη', hd, hle⟩ := hω
  by_contra hc
  simp only [mem_ofPred_eq, not_lt] at hc
  have hH := enorm_sub_rpow_le_holder_within μ hK hKm (hXn ω) (hDn ω) hρ hball' hR hs1 hsk hη hη'
  have hdd : ‖η - η'‖ ^ (s - k) ≤ δ ^ (s - k) :=
    Real.rpow_le_rpow (norm_nonneg _) (by rw [← dist_eq_norm]; exact hd.le) hsk'.le
  have hup : ‖X n η ω - X n η' ω‖ₑ ^ s ≤ ENNReal.ofReal (Cr * δ ^ (s - k) * B') := by
    calc _ ≤ _ := hH
      _ ≤ ENNReal.ofReal (Cr * δ ^ (s - k)) * ENNReal.ofReal B' :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdd hCr))
            (hc.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hlo : ENNReal.ofReal (ε ^ s) ≤ ‖X n η ω - X n η' ω‖ₑ ^ s := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le hle (by linarith))
  have hlt : Cr * δ ^ (s - k) * B' < ε ^ s := by
    rw [hδs]
    have hB0 : 0 ≤ B' := le_max_right _ _
    calc Cr * (ε ^ s / (2 * (Cr + 1) * (B' + 1))) * B'
        = ε ^ s * (Cr / (Cr + 1)) * (B' / (B' + 1)) / 2 := by field_simp
      _ ≤ ε ^ s * 1 * 1 / 2 := by
          gcongr
          · exact (div_le_one (by linarith)).2 (by linarith)
          · exact (div_le_one (by linarith)).2 (by linarith)
      _ < ε ^ s := by linarith
  have := (hlo.trans hup)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith

end Random

section Argmax

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {E : Type*} [PseudoMetricSpace E]

/-- **`thm:lk-field`(iv), general form, with asymptotic equicontinuity in place of the Lipschitz bound**: as
`unifConv_and_argmax_of_expansion`, whose proof uses the Lipschitz part of (d3) only through
`LipInProb.asymEquicontInProb`; here `η ↦ Lₙ(0,η)` is only assumed asymptotically equicontinuous in probability on
`H` (as given by `asymEquicontInProb_of_morrey_tight` from first derivatives). -/
theorem unifConv_and_argmax_of_expansion_equicont {V : Type*} [NormedAddCommGroup V] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {Ln : ℕ → V → E → Ω₀ → ℝ} {Q : ℕ → V → Ω₀ → ℝ} {Lf : E → Ω₀ → ℝ}
    {H H₁ : Set E} {U : ℕ → Set V} (hH : IsCompact H) (hH₁c : IsClosed H₁) (hH₁H : H₁ ⊆ H)
    (hpt : ∀ η ∈ H, ConvP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => Ln n 0 η ω - Lf η ω))
    (hEq : AsymEquicontInProb (Ω := fun _ => Ω₀) (fun _ => μ) (fun n η ω => Ln n 0 η ω) H)
    (hmeas : ∀ η ∈ H, Measurable (Lf η)) (hcont : ∀ ω, ContinuousOn (fun η => Lf η ω) H)
    (hd3 : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ u : V, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |Ln n u η ω - Ln n 0 η ω - Q n u ω|}) atTop (𝓝 0))
    {uh : ℕ → Ω₀ → V} {eh : ℕ → Ω₀ → E}
    (htight : BddP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => ‖uh n ω‖))
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Ln n u η ω ≤ Ln n (uh n ω) (eh n ω) ω)}) atTop (𝓝 0)) :
    (∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H, ε ≤ |Ln n 0 η ω - Lf η ω|}) atTop (𝓝 0)) ∧
    (∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ε ≤ infDist (eh n ω) (argmaxSet Lf H₁ ω)}) atTop
      (𝓝 0)) := by
  have hunif := unifConvP_of_pointwise (Ω := fun _ => Ω₀) (P := fun _ => μ)
    (X := fun n η ω => Ln n 0 η ω) (Y := fun _ => Lf) hH hpt hEq
    (asymEquicontInProb_const hH hmeas hcont)
  refine ⟨hunif, ?_⟩
  have hH₁ : IsCompact H₁ := hH.of_isClosed_subset hH₁c hH₁H
  have hunif₁ : ∀ ε > (0 : ℝ), Tendsto (fun n => μ {ω | ∃ η ∈ H₁, ε ≤ |Ln n 0 η ω - Lf η ω|}) atTop
      (𝓝 0) := fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hunif ε hε) (fun _ => bot_le)
      fun n => measure_mono fun ω ⟨η, hη, h⟩ => ⟨η, hH₁H hη, h⟩
  exact tendsto_infDist_argmaxSet hH₁ (fun η hη => hmeas η (hH₁H hη)) (fun ω => (hcont ω).mono hH₁H)
    (nearMax_of_unifConv hunif₁ (nearMax_profile_of_expansion hd3 htight hmax))

end Argmax

end AsymptoticStats
