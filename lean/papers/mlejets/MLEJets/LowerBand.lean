import MLEJets.LowerShells

/-!
# `gd-thm:lower`, step *Efficient information*: the band `1 ≤ |ω| ≤ ρ`, uniformly in the direction

Paper: `supp/part1.tex`, proof of Theorem `gd-thm:lower`: "the band `1≤|ω|≤ρ` changes this by at most
`C log ρ + C∑_j x_j²ρ^{d-2γ_j}/b_j(K)² = o(log K) + o(1)|x|²`".

* `rho_add_one_div_tendsto`: `(ρ+1)/K → 0` from `log ρ / log K → 0`, `ρ ≥ 1`, `K → ∞`;
* `bSqP_sub_ratio_tendsto`: `b_γ(ρ_n)²/b_γ(K_n)² → 0` for `0 ≤ γ < d/2`;
* `bSqP_crit_div_log_tendsto`: `b_{d/2}(ρ_n)²/log K_n → 0`;
* `band_integral_le`: `∫_{1≤|ω|≤ρ} s_v² ≤ qC²∑_a v_a² b_{γ_a}(ρ)²` for `|s_a| ≤ Cw_{γ_a}` (Cauchy–Schwarz);
* `lower_band_power`: one `o → 0` with, eventually, `∫_{1≤|ω|≤ρ_n} s_v² ≤ o_n(log K_n + |x|²)` for **all** `v` with
  `v_J = 1` (`x_a = v_ab̃_{n,a}`, `b̃_{n,a}² ≥ c_bb_{γ_a}(K_n)²`), under `log ρ_n = o(log K_n)`, `ρ_n ≥ 2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped Matrix

/-- `(ρ_n+1)/K_n → 0` when `ρ_n ≥ 1`, `K_n → ∞` and `log ρ_n / log K_n → 0`. -/
theorem rho_add_one_div_tendsto {K ρ : ℕ → ℝ} (hK : Tendsto K atTop atTop) (hρ : ∀ n, 1 ≤ ρ n)
    (hlog : Tendsto (fun n => Real.log (ρ n) / Real.log (K n)) atTop (𝓝 0)) :
    Tendsto (fun n => (ρ n + 1) / K n) atTop (𝓝 0) := by
  have hL : Tendsto (fun n => Real.log (K n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hexp : Tendsto (fun n => 2 * Real.exp (-(Real.log (K n) / 2))) atTop (𝓝 (2 * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul 2
  rw [mul_zero] at hexp
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [hK.eventually_gt_atTop 0] with n hn
    exact div_nonneg (by linarith [hρ n]) hn.le
  · filter_upwards [hK.eventually_gt_atTop 0, hL.eventually_gt_atTop 0,
      hlog.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hKn hLn hr
    have hρ0 : 0 < ρ n := by linarith [hρ n]
    have h1 : Real.log (ρ n) ≤ Real.log (K n) / 2 := by
      rw [div_le_iff₀ hLn] at hr; linarith
    have h2 : ρ n / K n = Real.exp (Real.log (ρ n) - Real.log (K n)) := by
      rw [Real.exp_sub, Real.exp_log hρ0, Real.exp_log hKn]
    have h3 : Real.exp (Real.log (ρ n) - Real.log (K n)) ≤ Real.exp (-(Real.log (K n) / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : (ρ n + 1) / K n ≤ 2 * (ρ n / K n) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hKn]; linarith [hρ n]
    rw [h2] at h4
    linarith

/-- **Subcritical band ratio**: `b_γ(ρ_n)²/b_γ(K_n)² → 0` for `0 ≤ γ < d/2`, `ρ_n ≥ 1`, `(ρ_n+1)/K_n → 0`,
`K_n → ∞`. -/
theorem bSqP_sub_ratio_tendsto {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : γ < (d : ℝ) / 2)
    {K ρ : ℕ → ℝ} (hK : Tendsto K atTop atTop) (hρ : ∀ n, 1 ≤ ρ n)
    (hρK : Tendsto (fun n => (ρ n + 1) / K n) atTop (𝓝 0)) :
    Tendsto (fun n => bSqP d γ (ρ n) / bSqP d γ (K n)) atTop (𝓝 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set q : ℝ := (d : ℝ) - 2 * γ
  have hq : 0 < q := by simp only [q]; linarith
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hV : 0 < Vd d := by
    unfold Vd
    have h1 : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have h2 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    positivity
  have hup : ∀ n, bSqP d γ (ρ n) ≤ Vd d * (ρ n + 1) ^ q / q := fun n => by
    have h := integral_wpow_sub_le (volume : Measure (EuclideanSpace ℝ (Fin d))) hγ
      (by rw [hfin]; linarith) (hρ n)
    rw [finrank_euclideanSpace_fin, Real.one_rpow] at h
    rw [bSqP_eq]
    refine h.trans ?_
    have : 0 ≤ Vd d / q := div_nonneg hV.le hq.le
    have e : (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        (((ρ n + 1) ^ ((d : ℝ) - 2 * γ) - 1) / ((d : ℝ) - 2 * γ)) = Vd d / q * ((ρ n + 1) ^ q - 1) := by
      simp only [Vd, q]; ring
    rw [e, show Vd d * (ρ n + 1) ^ q / q = Vd d / q * (ρ n + 1) ^ q by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) this
  set c : ℝ := 2 ^ (-(2 * γ)) * Vd d / q
  have hc : 0 < c := by simp only [c]; positivity
  have hlow : ∀ K : ℝ, 1 ≤ K → c * (K ^ q - 1) ≤ bSqP d γ K := fun K hK1 => by
    have h := bSq_wpow_ge (volume : Measure (EuclideanSpace ℝ (Fin d))) hγ
      (by rw [finrank_euclideanSpace_fin]; linarith) hK1
    rw [finrank_euclideanSpace_fin, Real.one_rpow] at h
    rw [bSqP_eq]
    refine le_trans (le_of_eq ?_) h
    simp only [c, Vd, q]; field_simp
  set B : ℝ := 2 * (Vd d / q) / c
  have hlim : Tendsto (fun n => B * ((ρ n + 1) / K n) ^ q) atTop (𝓝 (B * 0)) := by
    have := hρK.rpow_const (p := q) (Or.inr hq.le)
    rw [Real.zero_rpow hq.ne'] at this
    exact this.const_mul B
  rw [mul_zero] at hlim
  have hKq : ∀ᶠ n in atTop, 2 ≤ K n ^ q := ((tendsto_rpow_atTop hq).comp hK).eventually_ge_atTop 2
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hK.eventually_ge_atTop 1] with n hn
    exact div_nonneg (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
      (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _)
  · filter_upwards [hK.eventually_ge_atTop 1, hKq] with n hn hq2
    have hK0 : 0 < K n := by linarith
    have hden : 0 < c * (K n ^ q - 1) := mul_pos hc (by linarith)
    have hb := hlow (K n) hn
    have hS0 : 0 ≤ bSqP d γ (ρ n) :=
      setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
    have hρ1 : 0 ≤ ρ n + 1 := by linarith [hρ n]
    have hKqpos : 0 < K n ^ q := by positivity
    calc bSqP d γ (ρ n) / bSqP d γ (K n) ≤ bSqP d γ (ρ n) / (c * (K n ^ q - 1)) :=
          div_le_div_of_nonneg_left hS0 hden hb
      _ ≤ Vd d * (ρ n + 1) ^ q / q / (c * (K n ^ q - 1)) := div_le_div_of_nonneg_right (hup n) hden.le
      _ ≤ Vd d * (ρ n + 1) ^ q / q / (c * (K n ^ q / 2)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = B * ((ρ n + 1) / K n) ^ q := by
          rw [Real.div_rpow hρ1 hK0.le]
          simp only [B]
          field_simp

/-- **Critical band**: `b_{d/2}(ρ_n)²/log K_n → 0` when `ρ_n ≥ 2` eventually, `log ρ_n/log K_n → 0`, `K_n → ∞`. -/
theorem bSqP_crit_div_log_tendsto {d : ℕ} (hd : 0 < d) {K ρ : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (hρ2 : ∀ᶠ n in atTop, 2 ≤ ρ n)
    (hlog : Tendsto (fun n => Real.log (ρ n) / Real.log (K n)) atTop (𝓝 0)) :
    Tendsto (fun n => bSqP d ((d : ℝ) / 2) (ρ n) / Real.log (K n)) atTop (𝓝 0) := by
  have hL : Tendsto (fun n => Real.log (K n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hlim := hlog.const_mul (2 * Vd d)
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hL.eventually_gt_atTop 0] with n hn
    exact div_nonneg (setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _) hn.le
  · filter_upwards [hL.eventually_gt_atTop 0, hρ2] with n hn hρn
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (bSqP_crit_le_log hd hρn) hn.le

/-- **Band integral** (Cauchy–Schwarz): for `|s_a| ≤ Cw_{γ_a}` on `|ω| ≥ 1`,
`∫_{1≤|ω|≤ρ}(∑_av_as_a)² ≤ qC²∑_a v_a² b_{γ_a}(ρ)²`. -/
theorem band_integral_le {d q : ℕ} (γ : Fin q → ℝ) {C : ℝ} (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ∀ a ω, 1 ≤ ‖ω‖ → |s a ω| ≤ C * wP (γ a) ω) (v : Fin q → ℝ) (ρ : ℝ) :
    ∫ ω in (closedAnnulus 1 ρ : Set (EuclideanSpace ℝ (Fin d))), (∑ a, v a * s a ω) ^ 2 ≤
      ∑ a, v a ^ 2 * (q * C ^ 2 * bSqP d (γ a) ρ) := by
  set S : Set (EuclideanSpace ℝ (Fin d)) := closedAnnulus 1 ρ
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => ∑ a, v a ^ 2 * (q * C ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)))
  have hint : ∀ a, IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) =>
      v a ^ 2 * (q * C ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)))) S :=
    fun a => ((integrableOn_wpow_closedAnnulus (E := EuclideanSpace ℝ (Fin d)) volume _ _ _).const_mul _).const_mul _
  have hg : IntegrableOn g S := by
    simp only [g]
    exact integrable_finsetSum _ fun a _ => hint a
  have hval : ∫ ω in S, g ω = ∑ a, v a ^ 2 * (q * C ^ 2 * bSqP d (γ a) ρ) := by
    simp only [g]
    rw [integral_finsetSum _ fun a _ => hint a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_const_mul, bSqP_eq]
  rw [← hval]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hg
    ((ae_restrict_iff' (closedAnnulus_measurableSet _ _)).2 (Eventually.of_forall fun ω hω => ?_))
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => v a * s a ω)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ?_
  simp only [g, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsa := hs a ω hω.1
  have hsq : s a ω ^ 2 ≤ C ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a)) := by
    rw [← wP_sq, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsa 2
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hq (sq_nonneg (v a)))
  calc (q : ℝ) * (v a * s a ω) ^ 2 = q * v a ^ 2 * s a ω ^ 2 := by ring
    _ ≤ q * v a ^ 2 * (C ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a))) := this
    _ = v a ^ 2 * (q * C ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ a))) := by ring

/-- **The band `1 ≤ |ω| ≤ ρ` of the step *Efficient information*, uniformly in the direction**: for
`|s_a| ≤ Cw_{γ_a}` (`γ_J = d/2`, `0 ≤ γ_a < d/2` otherwise), `K_n → ∞`, `ρ_n ≥ 1`, `ρ_n ≥ 2` eventually,
`log ρ_n/log K_n → 0` and `c_bb_{γ_a}(K_n)² ≤ b̃_{n,a}²`, one `o → 0` gives eventually, for all `v` with `v_J = 1`,
`∫_{1≤|ω|≤ρ_n} s_v² ≤ o_n(log K_n + |x|²)`, `x_a = v_ab̃_{n,a}`. -/
theorem lower_band_power {d q : ℕ} (hd : 0 < d) (J : Fin q) (γ : Fin q → ℝ) (hγJ : γ J = (d : ℝ) / 2)
    (hγ : ∀ a, a ≠ J → 0 ≤ γ a ∧ γ a < (d : ℝ) / 2) {C : ℝ} (s : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ∀ a ω, 1 ≤ ‖ω‖ → |s a ω| ≤ C * wP (γ a) ω) (K ρ : ℕ → ℝ) (bt : ℕ → Fin q → ℝ) (cb : ℝ) (hcb : 0 < cb)
    (hK : Tendsto K atTop atTop) (hρ : ∀ n, 1 ≤ ρ n) (hρ2 : ∀ᶠ n in atTop, 2 ≤ ρ n)
    (hlog : Tendsto (fun n => Real.log (ρ n) / Real.log (K n)) atTop (𝓝 0))
    (hbt : ∀ᶠ n in atTop, ∀ a, a ≠ J → cb * bSqP d (γ a) (K n) ≤ bt n a ^ 2) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ v : Fin q → ℝ, v J = 1 →
      ∫ ω in (closedAnnulus 1 (ρ n) : Set (EuclideanSpace ℝ (Fin d))), (∑ a, v a * s a ω) ^ 2 ≤
        o n * (Real.log (K n) + xco (J := J) (bt n) v ⬝ᵥ xco (J := J) (bt n) v) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  set P : ℕ → Fin q → ℝ := fun n a => q * C ^ 2 * bSqP d (γ a) (ρ n)
  set bs : ℕ → Fin q → ℝ := fun n a => bSqP d (γ a) (K n)
  have hL : Tendsto (fun n => Real.log (K n)) atTop atTop := Real.tendsto_log_atTop.comp hK
  have hbsT : ∀ a, a ≠ J → Tendsto (fun n => bs n a) atTop atTop := fun a ha => by
    have h := integral_wpow_tendsto_atTop (volume : Measure (EuclideanSpace ℝ (Fin d))) (hγ a ha).1
      (by rw [hfin]; linarith [(hγ a ha).2])
    have e : (fun n => bs n a) = (fun K => ∫ x in closedAnnulus 1 K,
        (1 + ‖x‖) ^ (-(2 * γ a)) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ∘ K := by
      funext n; simp only [bs, Function.comp, bSqP_eq]
    rw [e]; exact h.comp hK
  have hbspos : ∀ᶠ n in atTop, ∀ a, a ≠ J → 0 < bs n a := by
    rw [eventually_all]
    intro a
    by_cases ha : a = J
    · exact Eventually.of_forall fun _ h => absurd ha h
    · exact ((hbsT a ha).eventually_gt_atTop 0).mono fun n hn _ => hn
  have hP0 : ∀ n a, 0 ≤ P n a := fun n a => by
    have : 0 ≤ bSqP d (γ a) (ρ n) :=
      setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    simp only [P]; positivity
  have hPJ : Tendsto (fun n => P n J / Real.log (K n)) atTop (𝓝 0) := by
    have h := (bSqP_crit_div_log_tendsto hd hK hρ2 hlog).const_mul ((q : ℝ) * C ^ 2)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [P, hγJ, mul_div_assoc]
  have hρK := rho_add_one_div_tendsto hK hρ hlog
  have hPa : ∀ a, a ≠ J → Tendsto (fun n => P n a / bt n a ^ 2) atTop (𝓝 0) := fun a ha => by
    have h := (bSqP_sub_ratio_tendsto hd (hγ a ha).1 (hγ a ha).2 hK hρ hρK).const_mul ((q : ℝ) * C ^ 2 * cb⁻¹)
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hP0 n a) (sq_nonneg _)) ?_ h
    filter_upwards [hbt, hbspos] with n hbn hbpn
    have hb := hbpn a ha
    have hle : P n a / bt n a ^ 2 ≤ P n a / (cb * bs n a) :=
      div_le_div_of_nonneg_left (hP0 n a) (by positivity) (hbn a ha)
    refine hle.trans (le_of_eq ?_)
    simp only [P, bs]
    field_simp
  have hbt0 : ∀ᶠ n in atTop, ∀ a, a ≠ J → bt n a ≠ 0 := by
    filter_upwards [hbt, hbspos] with n hbn hbpn a ha h
    have := hbn a ha; have := hbpn a ha; rw [h] at *; nlinarith
  obtain ⟨o, ho, hE⟩ := dir_sum_le_littleO J P bt (fun n => Real.log (K n)) (hL.eventually_gt_atTop 0)
    hPJ hPa hbt0
  refine ⟨o, ho, ?_⟩
  filter_upwards [hE] with n hn v hv
  exact (band_integral_le γ s hs v (ρ n)).trans (hn v hv)

end MLEJets.Part1Lower
