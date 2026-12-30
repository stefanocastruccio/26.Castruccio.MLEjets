import MLEJets.LowerUniform

/-!
# `gd-thm:lower`, Steps 4–5, at a reference frequency below the sampling frequency (`prop:nlboundary`)

In `prop:nlboundary` the test vectors live up to `K' = M⁻¹h^{-d/(2β)}` (the noise frequency) instead of
`K = h^{-(1-a_m)}`, `a_m → 0` (the sampling frequency), and Steps 1–2 lose the factor `1 − CM^{-β}` (`ε_W`, noise).
Writing `K' = h'^{-(1-a)}` with `a = 1 − d/(2β)` (fixed) and `h' = M^{2β/d}h`, the noiseless step inputs
(`lowerStepInputs_of_boundary`) apply at the fixed exponent `a`; this file turns them into step inputs at the real
"dimension" `d/(1−a) = 2β` and exponent `0`, to which the order of limits `gd_thm_lower_gen'` applies with the loss
`a'_M = CM^{-β} → 0`.

* `lowerStepInputs_rescale`: `LowerStepInputs … d a a' 0 …` with `0 ≤ a < 1`, `a' < 1`, `X_j ≥ 0`, `q_c ≥ 0`, `Iₙ ⪰ 0` gives
  `LowerStepInputs … (d/(1−a)) 0 a' 0 …` (`o ↦ |o|`).
* `gd_thm_lower_loss`: `gd_thm_lower'` with a loss `a'_m → 0` in Steps 1–2 (the `v_J = 1` form and the
  efficient information).
* `noiseFreq_design`: `K' = M⁻¹h^{-d/(2β)} = h'^{-(1-a)}`, `a = 1 − d/(2β)`, `h' = M^{2β/d}h`, and the design rate
  `log(1/h') ≥ (1/d − o')log n` (the input of `design_inputs` / `lowerStepInputs_of_boundary`).
* `noiseFreq_epsN`: `h^d(1+K')^{2β} ≤ 2^{2β}M^{-2β}` (`ε_N ≤ CM^{-β}`, the loss `a'_M` of Steps 1–2).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean
open scoped InnerProductSpace

/-- **Step inputs at a reference frequency `K = h^{-(1-a)}`, `a` fixed, rescaled to exponent `0` and dimension
`d/(1−a)`.** -/
theorem lowerStepInputs_rescale {q : ℕ} {I : ℕ → Matrix (Fin q) (Fin q) ℝ} {J : Fin q} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {V : Set (Fin q → ℝ)} {d a a' Xj A' c₁ qc CR T η : ℝ}
    (hd : 0 < d) (ha0 : 0 ≤ a) (ha : a < 1) (ha' : a' < 1) (hXj : 0 ≤ Xj) (hqc : 0 ≤ qc)
    (hPSD : ∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v))
    (h : LowerStepInputs I J H V d a a' 0 Xj A' c₁ qc CR T η) :
    LowerStepInputs I J H V (d / (1 - a)) 0 a' 0 Xj A' c₁ qc CR T η := by
  obtain ⟨o, L, sJ, w, b, Iv, Elat, Ediag, ho, hev⟩ := h
  have h1a : 0 < 1 - a := by linarith
  have hoa : Tendsto (fun n => |o n|) atTop (𝓝 0) := by simpa using ho.abs
  refine ⟨fun n => |o n|, L, sJ, w, b, Iv, Elat, Ediag, hoa, ?_⟩
  have hsm : ∀ᶠ n in atTop, |o n| ≤ min (1 / d) (1 - a') :=
    hoa.eventually (ge_mem_nhds (lt_min (by positivity) (by linarith)))
  filter_upwards [hev, hsm, eventually_ge_atTop 1] with n hn hsn hn1
  obtain ⟨hL, hA, hG, hc, hv⟩ := hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hoabs := abs_nonneg (o n)
  have hle := le_abs_self (o n)
  have hneg := neg_abs_le (o n)
  have hs1 : |o n| ≤ 1 / d := hsn.trans (min_le_left _ _)
  have hs2 : |o n| ≤ 1 - a' := hsn.trans (min_le_right _ _)
  -- `L ≥ 0`
  have hL0 : 0 ≤ L n := by
    have : 0 ≤ (1 - a) * (1 / d - o n) * Real.log n :=
      mul_nonneg (mul_nonneg h1a.le (by linarith)) hlog
    linarith
  refine ⟨?_, ?_, hG, fun i => (hc i).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)), fun v hV => ?_⟩
  · have e : 1 / (d / (1 - a)) = (1 - a) / d := by field_simp
    rw [e]
    have : (1 - 0) * ((1 - a) / d - |o n|) * Real.log n - 0 ≤ (1 - a) * (1 / d - o n) * Real.log n - 0 := by
      apply sub_le_sub_right
      rw [sub_zero, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ hlog
      have : (1 - a) * o n ≤ |o n| := by
        rcases le_or_gt 0 (o n) with h0 | h0
        · rw [abs_of_nonneg h0]; nlinarith
        · nlinarith
      have e2 : (1 - a) * (1 / d - o n) = (1 - a) / d - (1 - a) * o n := by ring
      rw [e2]; linarith
    linarith
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hL0) hA
  · obtain ⟨hIv, hlat, hdiag, hQ⟩ := hv v hV
    have hx0 : 0 ≤ xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v := dotProduct_self_star_nonneg _
    have hS0 : 0 ≤ L n + xco (J := J) (b n) v ⬝ᵥ xco (J := J) (b n) v := by linarith
    refine ⟨le_trans (by nlinarith) hIv, hlat.trans (by nlinarith), hdiag.trans ?_, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ hqc
      have := mul_le_mul_of_nonneg_right (by linarith : T + o n ≤ T + |o n|) hL0
      have := mul_le_mul_of_nonneg_right (by linarith : T + o n ≤ T + |o n|) hx0
      linarith
    · set X := (1 - η) * (Iv n v - Elat n v) - η⁻¹ * Ediag n v
      rcases le_or_gt 0 X with hX | hX
      · refine le_trans ?_ hQ
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hXj) hX
      · have : Xj * (1 - a' - |o n|) * X ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hXj (by linarith)) hX.le
        exact this.trans (hPSD n v)

set_option maxHeartbeats 1000000 in
/-- **`gd-thm:lower`, paper's order of limits, with a loss `a'_m → 0` in Steps 1–2**: the `v_J = 1` form and the
efficient information (`gd_thm_lower'` with `a'` in place of `0`). -/
theorem gd_thm_lower_loss {q : ℕ} (I : ℕ → Matrix (Fin q) (Fin q) ℝ) (J : Fin q) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d A' Xinf : ℝ} (hd : 0 < d) (hA' : 0 < A')
    (hXinf : 0 < Xinf) {a a' X : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha' : Tendsto a' atTop (𝓝 0))
    (hX : Tendsto X atTop (𝓝 Xinf))
    (hsteps : ∀ m j : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ c₁ > 0, ∃ qc ≥ (0 : ℝ), ∃ T CR : ℝ → ℝ,
      (∀ R, 0 ≤ T R) ∧ Tendsto T atTop (𝓝 0) ∧ ∀ R : ℝ, 1 ≤ R →
        LowerStepInputs I J H {v | v J = 1} d (a m) (a' m) 0 (X j) A' c₁ qc (CR R) (T R) η) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (∀ w : Fin q → ℝ, w J = 1 → (1 - ε) * (Xinf * A' / d * Real.log n) ≤ w ⬝ᵥ (I n *ᵥ w)) ∧
      (1 - ε) * (Xinf * A' / d * Real.log n) ≤ GaussianLean.Skeleton.P2effInfo (I n) J := by
  intro ε hε
  have h := gd_thm_lower_gen' I J H {v | v J = 1} (ℓ := fun _ => 0) hd hA' hXinf ha ha' hX hsteps ε hε
  filter_upwards [h] with n hn
  refine ⟨fun w hw => hn w hw, ?_⟩
  have : Nonempty {w : Fin q → ℝ // w J = 1} := ⟨⟨Pi.single J 1, by simp⟩⟩
  exact le_ciInf fun w => hn w.1 w.2

/-- **The noise frequency as a rescaled sampling frequency** (`prop:nlboundary`, *The construction*): with
`a = 1 − d/(2β)` and `h' = M^{2β/d}h`, `K' = M⁻¹h^{-d/(2β)} = h'^{-(1-a)}`, and `log(1/h) ≥ (1/d − o)log n` gives
`log(1/h') ≥ (1/d − o')log n` with `o' = o + (2β/d)log M/log n → 0`. -/
theorem noiseFreq_design {d : ℕ} (hd : 0 < d) {β M : ℝ} (hβ : 0 < β) (hM : 0 < M) {h oh : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hoh : Tendsto oh atTop (𝓝 0))
    (hdes : ∀ᶠ n in atTop, (1 / (d : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) :
    (∀ n, 0 < M ^ (2 * β / d) * h n) ∧
    (∀ n, M⁻¹ * h n ^ (-((d : ℝ) / (2 * β))) = (M ^ (2 * β / d) * h n) ^ (-(1 - (1 - (d : ℝ) / (2 * β))))) ∧
    ∃ oh' : ℕ → ℝ, Tendsto oh' atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (1 / (d : ℝ) - oh' n) * Real.log n ≤ Real.log (1 / (M ^ (2 * β / d) * h n)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hMp : 0 < M ^ (2 * β / d) := Real.rpow_pos_of_pos hM _
  refine ⟨fun n => mul_pos hMp (hh n), fun n => ?_, ?_⟩
  · rw [show -(1 - (1 - (d : ℝ) / (2 * β))) = -((d : ℝ) / (2 * β)) by ring,
      Real.mul_rpow hMp.le (hh n).le, ← Real.rpow_mul hM.le]
    congr 1
    rw [show 2 * β / d * -((d : ℝ) / (2 * β)) = -1 by field_simp, Real.rpow_neg_one]
  · set c := 2 * β / d * Real.log M
    refine ⟨fun n => oh n + c / Real.log n, ?_, ?_⟩
    · have : Tendsto (fun n : ℕ => c / Real.log n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using hoh.add this
    · filter_upwards [hdes, eventually_ge_atTop 2] with n hn hn2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have e1 : Real.log (1 / (M ^ (2 * β / d) * h n)) = Real.log (1 / h n) - c := by
        rw [one_div, Real.log_inv, Real.log_mul hMp.ne' (hh n).ne', Real.log_rpow hM, one_div, Real.log_inv]
        ring
      have e2 : (1 / (d : ℝ) - (oh n + c / Real.log n)) * Real.log n =
          (1 / (d : ℝ) - oh n) * Real.log n - c := by
        field_simp
        ring
      rw [e1, e2]; linarith

/-- **`lem:tv-noise` at the noise frequency**: for `K' = M⁻¹h^{-d/(2β)} ≥ 1`, `h^d(1+K')^{2β} ≤ 2^{2β}M^{-2β}`, so the
bound `ε_N² = C h^d(1+K')^{2β}` of `constr2HypCN_concrete` is `≤ C2^{2β}M^{-2β}`. -/
theorem noiseFreq_epsN {d : ℕ} {β M h : ℝ} (hβ : 0 < β) (hM : 0 < M) (hh : 0 < h)
    (hK1 : 1 ≤ M⁻¹ * h ^ (-((d : ℝ) / (2 * β)))) :
    h ^ d * (1 + M⁻¹ * h ^ (-((d : ℝ) / (2 * β)))) ^ (2 * β) ≤ 2 ^ (2 * β) * M ^ (-(2 * β)) := by
  set K := M⁻¹ * h ^ (-((d : ℝ) / (2 * β))) with hK
  have hK0 : 0 ≤ K := by linarith
  have h1 : (1 + K) ^ (2 * β) ≤ (2 * K) ^ (2 * β) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have h2 : (2 * K) ^ (2 * β) = 2 ^ (2 * β) * (M ^ (-(2 * β)) * h ^ (-(d : ℝ))) := by
    rw [Real.mul_rpow (by norm_num) hK0, hK, Real.mul_rpow (inv_nonneg.2 hM.le) (by positivity),
      Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, ← Real.rpow_mul hh.le]
    congr 3
    field_simp
  have h3 : h ^ d * h ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hh]; simp
  calc h ^ d * (1 + K) ^ (2 * β) ≤ h ^ d * (2 * K) ^ (2 * β) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ (2 * β) * M ^ (-(2 * β)) * (h ^ d * h ^ (-(d : ℝ))) := by rw [h2]; ring
    _ = 2 ^ (2 * β) * M ^ (-(2 * β)) := by rw [h3, mul_one]

end MLEJets.Part1Lower
