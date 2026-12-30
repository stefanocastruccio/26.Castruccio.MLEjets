import MLEJets.GridTaper.Companion5bFluctJet
/-!
# Companion Theorem 5(b), HSs step (d): uniform jets of the gridded bases on the pilot window

* `Bit`: `B^h(k; ∂^r_β b_j(·;x))`; `Bh_eq_Bit`, `hasDerivAt_Bit` (`r ≤ 2`, `AssD.hasDerivAt_gridB_iter'`),
  `dBh_eq_Bit`;
* **`env_window`**: eventually, on `|x-β| ≤ |r_N|`, `k ∈ 𝒦_N`: `x ∈ 𝓑`, `d < 2x`,
  `|Bit_r_j(x)| ≤ C X^{-(2β+γ_j)}(1+log X)^r` (`r ≤ 3`) and `B_0(k;x) ≥ cX^{-2β}`
  (`gridB_iter_upper_log3`, `Bh0_lower_log`, `rpow_pilot_le_two`);
* `logX_le_LN`: `1+log X ≤ 1+log(1+N)` on `𝒦_N`;
* **`rate_log3_le`**: `r_N²(1+N)^{d/2}(1+log(1+N))³` is eventually bounded (only bounded: this is the boundary of
  the pilot rate, cf. `Companion5bFluctSharp`);
* `rate_log2_tendsto`: `|r_N|(1+log(1+N))² → 0`; `logN_div_tendsto`: `(1+log(1+N))/N^{d/2} → 0`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `B^h(k; ∂^r_β b_j(·;x))`. -/
def Bit (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (N r : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ)
    (x : ℝ) : ℝ :=
  gridB (fun ω => iteratedDeriv r (fun b => bβ b j ω) x) D.χ (D.h N) (D.t N) (freqPt D.L k)

lemma Bh_eq_Bit (N : ℕ) (x : ℝ) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    Bh D bβ N x j k = Bit D bβ N 0 j k x := by
  simp only [Bh, Bit, iteratedDeriv_zero]

lemma hasDerivAt_Bit (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {x : ℝ} (hx : x ∈ Ioo lo hi)
    (hd : (d : ℝ) < 2 * x) (N r : ℕ) (hr : r ≤ 2) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    HasDerivAt (fun y => Bit D bβ N r j k y) (Bit D bβ N (r + 1) j k x) x :=
  A.hasDerivAt_gridB_iter' hγ hx hd r hr j D N k

lemma dBh_eq_Bit (A : AssD bβ eβ ℓ lo hi β γ γR) (hγ : ∀ j, 0 ≤ γ j) {x : ℝ} (hx : x ∈ Ioo lo hi)
    (hd : (d : ℝ) < 2 * x) (N : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    dBh D bβ N x j k = Bit D bβ N 1 j k x := by
  have h := hasDerivAt_Bit (D := D) A hγ hx hd N 0 (by norm_num) j k
  have e : (fun y => Bit D bβ N 0 j k y) = fun y => Bh D bβ N y j k := funext fun y => (Bh_eq_Bit N y j k).symm
  rw [e] at h
  exact h.deriv

/-- `1 + log X ≤ 1 + log(1+N)` on `𝒦_N`, `X = 1+|k|`. -/
lemma logX_le_LN (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) {N : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ D.K N) :
    1 + Real.log (1 + ‖freqPt D.L k‖) ≤ 1 + Real.log (1 + Nh D N) := by
  have hk' : ‖freqPt D.L k‖ ≤ D.c * π / D.h N := Mo.norm_freq_le hk
  have := Real.log_le_log (by positivity) (show 1 + ‖freqPt D.L k‖ ≤ 1 + Nh D N by simp only [Nh]; linarith)
  linarith

lemma one_le_logX (k : Fin d → ℤ) : 1 ≤ 1 + Real.log (1 + ‖freqPt D.L k‖) := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖freqPt D.L k‖ by linarith [norm_nonneg (freqPt D.L k)])
  linarith

lemma one_le_LN (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (N : ℕ) :
    1 ≤ 1 + Real.log (1 + Nh D N) := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Nh D N by linarith [Nh_pos Mo N])
  linarith

/-- **Uniform jets on the pilot window.** -/
theorem env_window (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ x, |x - β| ≤ |pilotRateH D N| →
      x ∈ Ioo lo hi ∧ (d : ℝ) < 2 * x ∧
      (∀ j r, r ≤ 3 → |Bit D bβ N r j k x| ≤
        C * (1 + ‖freqPt D.L k‖) ^ (-(2 * β + γ j)) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r) ∧
      c * (1 + ‖freqPt D.L k‖) ^ (-(2 * β)) ≤ Bh D bβ N x 0 k := by
  have hγ : ∀ j, 0 ≤ γ j := Mo.gamma_nonneg
  obtain ⟨hρ, hlo', hhi', hd, hdρ⟩ := rad_facts Mo A
  set ρ := rad lo hi β d
  have hd3 : (d : ℝ) < 2 * (β - ρ) - 3 * (ρ / 2) := by linarith
  choose C3 hC3 h3 using fun j => gridB_iter_upper_log3 Mo A hρ.le (half_pos hρ) hlo' hhi' hd3 j
  obtain ⟨c, hc, h₀, hh₀, hlow⟩ := Bh0_lower_log Mo A hρ.le hlo' hhi' hdρ
  set C := 2 * ∑ j, C3 j
  have hC : ∀ j, 2 * C3 j ≤ C := fun j => by
    have := Finset.single_le_sum (fun i _ => hC3 i) (Finset.mem_univ j); simp only [C]; linarith
  refine ⟨C, c / 2, (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => hC3 i)), half_pos hc, ?_⟩
  have hhc : 0 < min 1 ((2 - D.c) * π) := by
    have hc1 : D.c < 1 := Mo.design.c_lt_one
    exact lt_min one_pos (mul_pos (by linarith) Real.pi_pos)
  filter_upwards [pilot_small Mo hρ, rpow_pilot_le_two Mo,
    Mo.design.h_tendsto.eventually (Iic_mem_nhds hh₀),
    Mo.design.h_tendsto.eventually (Iic_mem_nhds hhc)] with N hsm h2N hN0 hN1 k hk x hx
  set X := 1 + ‖freqPt D.L k‖
  have hX0 : 0 < X := by simp only [X]; linarith [norm_nonneg (freqPt D.L k)]
  have hxI : x ∈ Icc (β - ρ) (β + ρ) := by
    have := abs_le.1 (hx.trans hsm); constructor <;> linarith
  have e2 : X ^ (2 * |x - β|) ≤ 2 := h2N _ (abs_nonneg _) hx k hk
  refine ⟨⟨by linarith [hxI.1], by linarith [hxI.2]⟩, by linarith [hxI.1], fun j r hr => ?_, ?_⟩
  · refine (h3 j N hN1 x hxI r hr k hk).trans ?_
    have e3 : 0 ≤ X ^ (2 * |x - β|) := Real.rpow_nonneg hX0.le _
    have hL : 0 ≤ (1 + Real.log X) ^ r := pow_nonneg (by linarith [one_le_logX (D := D) k]) r
    have hp : 0 ≤ X ^ (-(2 * β + γ j)) := Real.rpow_nonneg hX0.le _
    calc C3 j * (1 + ‖freqPt D.L k‖) ^ (-(2 * β + γ j)) *
          ((1 + ‖freqPt D.L k‖) ^ (2 * |x - β|) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r)
        = C3 j * X ^ (-(2 * β + γ j)) * (X ^ (2 * |x - β|) * (1 + Real.log X) ^ r) := rfl
      _ ≤ C3 j * X ^ (-(2 * β + γ j)) * (2 * (1 + Real.log X) ^ r) := by
          have := hC3 j; gcongr
      _ = 2 * C3 j * X ^ (-(2 * β + γ j)) * (1 + Real.log X) ^ r := by ring
      _ ≤ C * X ^ (-(2 * β + γ j)) * (1 + Real.log X) ^ r := by gcongr; exact hC j
  · refine le_trans ?_ (hlow N hN0 x hxI k)
    have e3 : 1 / 2 ≤ X ^ (-(2 * |x - β|)) := by
      rw [Real.rpow_neg hX0.le]
      have : 0 < X ^ (2 * |x - β|) := Real.rpow_pos_of_pos hX0 _
      rw [one_div]; exact inv_anti₀ this e2
    have : 0 < c * X ^ (-(2 * β)) := by positivity
    show c / 2 * X ^ (-(2 * β)) ≤ c * X ^ (-(2 * β)) * X ^ (-(2 * |x - β|))
    nlinarith

/-- **The boundary of the pilot rate**: `r_N²(1+N)^{d/2}(1+log(1+N))³` is eventually bounded. -/
theorem rate_log3_le (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    ∃ B, ∀ᶠ N in atTop, pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) *
      (1 + Real.log (1 + Nh D N)) ^ 3 ≤ B := by
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hc0 : 0 < D.c := Mo.design.c_pos
  have hc : 0 < D.c * π := mul_pos hc0 Real.pi_pos
  have h0 : Tendsto D.h atTop (𝓝 0) := Mo.design.h_tendsto
  have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have hh' : Tendsto D.h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hh⟩
    exact (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh')).congr fun N => by simp [one_div]
  set a := 1 + Real.log (1 + D.c * π)
  have ha : 1 ≤ a := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + D.c * π); simp only [a]; linarith
  refine ⟨(1 + D.c * π) ^ ((d : ℝ) / 2) * (a + 1) ^ 3, ?_⟩
  filter_upwards [hlog.eventually_ge_atTop 1, h0.eventually (Iic_mem_nhds one_pos)] with N hu hh1
  have hhN := hh N
  set u := Real.log (1 / D.h N)
  have hu0 : 0 < u := by linarith
  have hr2 : pilotRateH D N ^ 2 = D.h N ^ ((d : ℝ) / 2) / u ^ 3 := by
    unfold pilotRateH
    rw [mul_pow, ← Real.rpow_mul_natCast hhN.le, ← Real.rpow_mul_natCast hu0.le]
    have e1 : (d : ℝ) / 4 * ((2 : ℕ) : ℝ) = (d : ℝ) / 2 := by push_cast; ring
    have e2 : -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2, Real.rpow_neg hu0.le, Real.rpow_natCast, div_eq_mul_inv]
    ring_nf
  have hN1 : D.h N ^ ((d : ℝ) / 2) * (1 + Nh D N) ^ ((d : ℝ) / 2) ≤ (1 + D.c * π) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow hhN.le (by unfold Nh; positivity)]
    refine Real.rpow_le_rpow (by unfold Nh; positivity) ?_ (by positivity)
    unfold Nh
    have : D.h N * (1 + D.c * π / D.h N) = D.h N + D.c * π := by field_simp
    rw [this]; linarith
  have hL : 1 + Real.log (1 + Nh D N) ≤ a + u := by
    have e : 1 + Nh D N = (D.h N + D.c * π) * (1 / D.h N) := by unfold Nh; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have : Real.log (D.h N + D.c * π) ≤ Real.log (1 + D.c * π) :=
      Real.log_le_log (by positivity) (by linarith)
    simp only [a, u] at this ⊢; linarith
  have hL0 : 0 ≤ 1 + Real.log (1 + Nh D N) := by
    have := Real.log_nonneg (by unfold Nh; have : 0 ≤ D.c * π / D.h N := by positivity
                                linarith : (1 : ℝ) ≤ 1 + Nh D N)
    linarith
  have hau : a + u ≤ (a + 1) * u := by nlinarith
  calc pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N)) ^ 3
      = (D.h N ^ ((d : ℝ) / 2) * (1 + Nh D N) ^ ((d : ℝ) / 2)) * (1 + Real.log (1 + Nh D N)) ^ 3 / u ^ 3 := by
        rw [hr2]; ring
    _ ≤ (1 + D.c * π) ^ ((d : ℝ) / 2) * ((a + 1) * u) ^ 3 / u ^ 3 := by
        gcongr
        · exact hL.trans hau
    _ = _ := by field_simp

/-- `1 + log(1+x) ≤ (1+1/a)(1+x)^a` (`a > 0`). -/
lemma one_add_log_le_two_rpow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    1 + Real.log (1 + x) ≤ (1 + 1 / a) * (1 + x) ^ a := by
  have h1 : 0 < 1 + x := by linarith
  set y := (1 + x) ^ a
  have hy : 0 < y := Real.rpow_pos_of_pos h1 _
  have e : Real.log y = a * Real.log (1 + x) := by simp only [y]; rw [Real.log_rpow h1]
  have hl := Real.log_le_sub_one_of_pos hy
  have hy0 : 1 ≤ y := Real.one_le_rpow (by linarith) ha.le
  have h2 : Real.log (1 + x) ≤ (y - 1) / a := by rw [le_div_iff₀ ha]; linarith
  have h3 : (y - 1) / a ≤ y / a := div_le_div_of_nonneg_right (by linarith) ha.le
  have h4 : 1 / a * y = y / a := by ring
  nlinarith

/-- `|r_N|(1+log(1+N))² → 0`. -/
theorem rate_log2_tendsto (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    Tendsto (fun N => |pilotRateH D N| * (1 + Real.log (1 + Nh D N)) ^ 2) atTop (𝓝 0) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Mo.d_pos
  set Kd : ℝ := (1 + 1 / ((d : ℝ) / 4)) ^ 2
  have h := (rate_log_tendsto Mo).const_mul Kd
  rw [mul_zero] at h
  have hsq : Tendsto (fun N => (|pilotRateH D N| * (1 + Real.log (1 + Nh D N)) ^ 2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => sq_nonneg _) (fun N => ?_) h
    have hN0 := (Nh_pos Mo N).le
    have hL := one_add_log_le_two_rpow hN0 (show (0 : ℝ) < (d : ℝ) / 4 by linarith)
    have hL1 := one_le_LN Mo N
    rw [mul_pow, sq_abs, ← pow_mul]
    calc pilotRateH D N ^ 2 * (1 + Real.log (1 + Nh D N)) ^ (2 * 2)
        = pilotRateH D N ^ 2 * (1 + Real.log (1 + Nh D N)) ^ 2 * (1 + Real.log (1 + Nh D N)) ^ 2 := by ring
      _ ≤ pilotRateH D N ^ 2 * (1 + Real.log (1 + Nh D N)) ^ 2 * (Kd * (1 + Nh D N) ^ ((d : ℝ) / 2)) := by
          have : (1 + Real.log (1 + Nh D N)) ^ 2 ≤ Kd * (1 + Nh D N) ^ ((d : ℝ) / 2) := by
            have e : (1 + Nh D N) ^ ((d : ℝ) / 2) = ((1 + Nh D N) ^ ((d : ℝ) / 4)) ^ 2 := by
              rw [← Real.rpow_mul_natCast (by linarith)]; congr 1; push_cast; ring
            rw [e, show Kd = (1 + 1 / ((d : ℝ) / 4)) ^ 2 from rfl, ← mul_pow]
            exact pow_le_pow_left₀ (by linarith) hL 2
          gcongr
      _ = Kd * (pilotRateH D N ^ 2 * (1 + Nh D N) ^ ((d : ℝ) / 2) * (1 + Real.log (1 + Nh D N)) ^ 2) := by ring
  have := hsq.sqrt
  simp only [Real.sqrt_zero] at this
  refine this.congr fun N => ?_
  rw [Real.sqrt_sq (by positivity)]

/-- `(1+log(1+N))/N^{d/2} → 0`. -/
theorem logN_div_tendsto (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    Tendsto (fun N => (1 + Real.log (1 + Nh D N)) / Nh D N ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < (d : ℝ) / 2 := by have : (1 : ℝ) ≤ d := by exact_mod_cast Mo.d_pos
                                        linarith
  have hN : Tendsto (Nh D) atTop atTop := by
    have hh' : Tendsto D.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨Mo.design.h_tendsto, Eventually.of_forall Mo.design.h_pos⟩
    exact (tendsto_inv_nhdsGT_zero.comp hh').const_mul_atTop (mul_pos Mo.design.c_pos Real.pi_pos) |>.congr
      fun N => by simp only [Nh, div_eq_mul_inv]; rfl
  -- `log(1+x)/x^a → 0` and `1/x^a → 0`
  have h1 : Tendsto (fun x : ℝ => Real.log (1 + x) / x ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
    have hl := (isLittleO_log_rpow_atTop hd).comp_tendsto (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have hq : (fun x : ℝ => (1 + x) ^ ((d : ℝ) / 2)) =O[atTop] fun x : ℝ => x ^ ((d : ℝ) / 2) := by
      refine Asymptotics.IsBigO.of_bound (2 ^ ((d : ℝ) / 2)) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        ← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hd.le
    have := (hl.trans_isBigO hq).tendsto_div_nhds_zero
    exact this.congr fun x => by simp [Function.comp_def]
  have h2 : Tendsto (fun x : ℝ => 1 / x ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hd)
  have := (h2.add h1).comp hN
  simp only [add_zero] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply]
  rw [add_div]

end Microergodic.C5b
