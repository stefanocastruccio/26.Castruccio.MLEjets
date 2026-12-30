import MLEJets.NlBetaQuBall

/-!
# A slowly growing inner radius for Construction 3 (the excision of `band_of_ball`)

For scales `h_n → 0⁺` and exponents `0 ≤ 2γ_b ≤ d` there is `ρ_n → ∞` with `ρ_n ≤ c/h_n` eventually (every `c > 0`),
and, for every `t > 0` and `K = t/h_n`, `ρ_n^d(1 + log(1+K))²/K^d → 0` and `ρ_n^d/b_{γ_b}(K)² → 0`
(**`exists_rho`**). Construction: `ρ_n^{2d} = m_n = (Σ_b b_{γ_b}(1/h_n)^{-2} + h_n)⁻¹`.

General lemmas: `bSqP_mono` (monotone in `K`), `bSqP_scale` (`(t/2)^db_γ(y)² − V_γ ≤ b_γ(ty)²`, `t ≤ 1 ≤ ty`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma bSqP_mono {γ K K' : ℝ} (hKK : K ≤ K') : bSqP d γ K ≤ bSqP d γ K' := by
  unfold bSqP
  simp_rw [wP_sq]
  exact setIntegral_mono_set (integrableOn_wpow_closedAnnulus volume _ _ _)
    (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun ω (hω : ω ∈ (closedAnnulus 1 K : Set E)) =>
      (show ω ∈ (closedAnnulus 1 K' : Set E) from ⟨hω.1, hω.2.trans hKK⟩))

lemma bSqP_scale {γ : ℝ} (hγ : 0 ≤ γ) {t y : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hty : 1 ≤ t * y) :
    (t / 2) ^ d * bSqP d γ y - ∫ ω in (closedAnnulus 0 1 : Set E), wP γ ω ^ 2 ≤ bSqP d γ (t * y) := by
  have hy : 0 < y := by
    by_contra h; push Not at h; nlinarith
  have h1 := bSqP_le_ball (d := d) hγ hy
  have hl : 1 ≤ 2 / t := by rw [le_div_iff₀ ht0]; linarith
  have h2 := ball_scale_le_bSqP (d := d) hγ hl hty
  have e : 2 / t * (t * y) = 2 * y := by field_simp
  rw [e] at h2
  have h3 : bSqP d γ y ≤ (2 / t) ^ d * ((∫ ω in (closedAnnulus 0 1 : Set E), wP γ ω ^ 2) + bSqP d γ (t * y)) :=
    h1.trans h2
  have hp : (t / 2) ^ d * (2 / t) ^ d = 1 := by
    rw [← mul_pow]; field_simp; simp
  have hV : 0 ≤ ∫ ω in (closedAnnulus 0 1 : Set E), wP γ ω ^ 2 :=
    setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
  have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (t / 2) ^ d)
  rw [← mul_assoc, hp, one_mul] at this
  linarith

set_option maxHeartbeats 2000000 in
/-- **A slowly growing inner radius** (see the module docstring). -/
theorem exists_rho (hd : 1 ≤ d) {p : ℕ} (γ : Fin p → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ (∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρ n ≤ c / h n) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun n => ρ n ^ d * (1 + Real.log (1 + t / h n)) ^ 2 / (t / h n) ^ d)
        atTop (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t → ∀ a, Tendsto (fun n => ρ n ^ d / bSqP d (γ a) (t / h n)) atTop (𝓝 0)) := by
  classical
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  set y : ℕ → ℝ := fun n => (h n)⁻¹ with hydef
  have hy : Tendsto y atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hh⟩)
  have hy0 : ∀ n, 0 < y n := fun n => inv_pos.2 (hh n)
  have hB : ∀ a, Tendsto (fun n => bSqP d (γ a) (y n)) atTop atTop := fun a =>
    (bSqP_tendsto_atTop hd0 (hγ a).1 (hγ a).2).comp hy
  set s : ℕ → ℝ := fun n => ∑ b, (bSqP d (γ b) (y n))⁻¹ + (y n)⁻¹
  have hs0 : ∀ n, 0 < s n := fun n => add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun b _ => inv_nonneg.2 (bSqP_nonneg' _ _)) (inv_pos.2 (hy0 n))
  have hs : Tendsto s atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ b, (bSqP d (γ b) (y n))⁻¹) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin p)) fun b _ => (hB b).inv_tendsto_atTop
      simpa using this
    simpa using h1.add hy.inv_tendsto_atTop
  set m : ℕ → ℝ := fun n => (s n)⁻¹
  have hm0 : ∀ n, 0 < m n := fun n => inv_pos.2 (hs0 n)
  have hm : Tendsto m atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hs, Eventually.of_forall hs0⟩)
  have hmy : ∀ n, m n ≤ y n := fun n => by
    simp only [m]
    rw [inv_le_comm₀ (hs0 n) (hy0 n)]
    have : 0 ≤ ∑ b, (bSqP d (γ b) (y n))⁻¹ := Finset.sum_nonneg fun b _ => inv_nonneg.2 (bSqP_nonneg' _ _)
    simp only [s]; linarith
  have hmB : ∀ n a, 0 < bSqP d (γ a) (y n) → m n ≤ bSqP d (γ a) (y n) := fun n a ha => by
    simp only [m]
    rw [inv_le_comm₀ (hs0 n) ha]
    have : (bSqP d (γ a) (y n))⁻¹ ≤ ∑ b, (bSqP d (γ b) (y n))⁻¹ :=
      Finset.single_le_sum (f := fun b => (bSqP d (γ b) (y n))⁻¹) (fun b _ => inv_nonneg.2 (bSqP_nonneg' _ _))
        (Finset.mem_univ a)
    have := inv_pos.2 (hy0 n)
    simp only [s]; linarith
  set e : ℝ := (2 * (d : ℝ))⁻¹
  have he : 0 < e := by positivity
  refine ⟨fun n => m n ^ e, (tendsto_rpow_atTop he).comp hm, ?_, ?_, ?_⟩
  · -- `ρ ≤ c/h`
    intro c hc
    have hpow : Tendsto (fun n => y n ^ (e - 1)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by
        have : e ≤ 1 / 2 := by
          simp only [e]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
        linarith : 0 < 1 - e)).comp hy
      refine this.congr fun n => ?_
      simp only [Function.comp]; congr 1; ring
    filter_upwards [hpow.eventually (ge_mem_nhds hc)] with n hn
    have hyn := hy0 n
    have h1 : m n ^ e ≤ y n ^ e := Real.rpow_le_rpow (hm0 n).le (hmy n) he.le
    have h2 : y n ^ e = y n ^ (e - 1) * y n := by
      rw [← Real.rpow_add_one hyn.ne']; ring_nf
    have h3 : c / h n = c * y n := by simp only [y, div_eq_mul_inv]
    rw [h3]
    calc m n ^ e ≤ y n ^ (e - 1) * y n := h2 ▸ h1
      _ ≤ c * y n := mul_le_mul_of_nonneg_right hn hyn.le
  · -- the log term
    intro t ht
    have hρd : ∀ n, (m n ^ e) ^ d = m n ^ (1 / 2 : ℝ) := fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hm0 n).le]
      congr 1; simp only [e]; field_simp
    -- `(1 + log(1+ty))/y^{1/4} → 0`
    set Ct := 1 + Real.log (1 + t) + Real.log 2
    have hf : Tendsto (fun n => (Ct + Real.log (y n)) / y n ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have h1 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero).comp hy
      have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hy
      have h3 := (h2.const_mul Ct).add h1
      simp only [mul_zero, zero_add] at h3
      refine h3.congr' ?_
      filter_upwards [Eventually.of_forall hy0] with n hn
      simp only [Function.comp]
      rw [Real.rpow_neg hn.le, add_div, div_eq_mul_inv Ct]
    have hle : ∀ᶠ n in atTop, (m n ^ e) ^ d * (1 + Real.log (1 + t / h n)) ^ 2 / (t / h n) ^ d ≤
        ((Ct + Real.log (y n)) / y n ^ (1 / 4 : ℝ)) ^ 2 / t ^ d := by
      filter_upwards [hy.eventually_ge_atTop 1] with n hn1
      have hyn := hy0 n
      have hth : t / h n = t * y n := by simp only [y, div_eq_mul_inv]
      rw [hρd, hth]
      have hlog0 : 0 ≤ Real.log (1 + t * y n) := Real.log_nonneg (by nlinarith)
      have hlog : 1 + Real.log (1 + t * y n) ≤ Ct + Real.log (y n) := by
        have h1 : 1 + t * y n ≤ (1 + t) * (2 * y n) := by nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hyn.ne'] at h2
        simp only [Ct]; linarith
      have hm1 : m n ^ (1 / 2 : ℝ) ≤ y n ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (hm0 n).le (hmy n) (by norm_num)
      have hyd : y n ≤ y n ^ d := by
        calc y n = y n ^ 1 := (pow_one _).symm
          _ ≤ y n ^ d := pow_le_pow_right₀ hn1 hd
      have hq : (y n ^ (1 / 4 : ℝ)) ^ 2 = y n ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hyn.le]; norm_num
      have hsq : y n ^ (1 / 2 : ℝ) * y n ^ (1 / 2 : ℝ) = y n := by
        rw [← Real.rpow_add hyn]; norm_num
      have hy4 : 0 < y n ^ (1 / 4 : ℝ) := by positivity
      have hy2 : 0 < y n ^ (1 / 2 : ℝ) := by positivity
      rw [div_pow, hq, mul_pow, div_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hA : (1 + Real.log (1 + t * y n)) ^ 2 ≤ (Ct + Real.log (y n)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog 2
      have hB2 : m n ^ (1 / 2 : ℝ) * (y n ^ (1 / 2 : ℝ) * t ^ d) ≤ y n ^ d * t ^ d := by
        have : m n ^ (1 / 2 : ℝ) * y n ^ (1 / 2 : ℝ) ≤ y n :=
          (mul_le_mul_of_nonneg_right hm1 hy2.le).trans (le_of_eq hsq)
        have := mul_le_mul_of_nonneg_right (this.trans hyd) (pow_pos ht d).le
        nlinarith
      have hm2 : 0 ≤ m n ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hm0 n).le _
      calc m n ^ (1 / 2 : ℝ) * (1 + Real.log (1 + t * y n)) ^ 2 * (y n ^ (1 / 2 : ℝ) * t ^ d) =
          (1 + Real.log (1 + t * y n)) ^ 2 * (m n ^ (1 / 2 : ℝ) * (y n ^ (1 / 2 : ℝ) * t ^ d)) := by ring
        _ ≤ (Ct + Real.log (y n)) ^ 2 * (y n ^ d * t ^ d) :=
          mul_le_mul hA hB2 (mul_nonneg hm2 (mul_nonneg hy2.le (pow_pos ht d).le)) (sq_nonneg _)
        _ = _ := by ring
    have hlim : Tendsto (fun n => ((Ct + Real.log (y n)) / y n ^ (1 / 4 : ℝ)) ^ 2 / t ^ d) atTop (𝓝 0) := by
      have := (hf.pow 2).div_const (t ^ d)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ hle
    exact Eventually.of_forall fun n =>
      div_nonneg (mul_nonneg (pow_nonneg (Real.rpow_nonneg (hm0 n).le _) d) (sq_nonneg _))
        (pow_nonneg (div_pos ht (hh n)).le d)
  · -- the power terms
    intro t ht a
    have hρd : ∀ n, (m n ^ e) ^ d = m n ^ (1 / 2 : ℝ) := fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hm0 n).le]
      congr 1; simp only [e]; field_simp
    set t' := min t 1
    have ht' : 0 < t' := lt_min ht one_pos
    have ht'1 : t' ≤ 1 := min_le_right _ _
    set V := ∫ ω in (closedAnnulus 0 1 : Set E), wP (γ a) ω ^ 2
    have hV : 0 ≤ V := setIntegral_nonneg (closedAnnulus_measurableSet _ _) fun ω _ => sq_nonneg _
    set c := (t' / 2) ^ d
    have hc : 0 < c := by positivity
    -- `B^{1/2}/(cB − V) ≤ (2/c)B^{-1/2}` for large `B`
    have hBinv : Tendsto (fun n => 2 / c * (bSqP d (γ a) (y n)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (hB a)).const_mul (2 / c)
      simpa using this
    have hle : ∀ᶠ n in atTop, (m n ^ e) ^ d / bSqP d (γ a) (t / h n) ≤
        2 / c * (bSqP d (γ a) (y n)) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [(hB a).eventually_ge_atTop (2 * V / c + 1), hy.eventually_ge_atTop (1 / t')] with n hn hyn1
      have hyn := hy0 n
      have hBpos : 0 < bSqP d (γ a) (y n) := by
        have : 0 ≤ 2 * V / c := by positivity
        linarith
      have hty : 1 ≤ t' * y n := by
        rw [div_le_iff₀ ht'] at hyn1; linarith
      have hsc := bSqP_scale (d := d) (hγ a).1 ht' ht'1 hty
      have hmono : bSqP d (γ a) (t' * y n) ≤ bSqP d (γ a) (t / h n) := by
        apply bSqP_mono
        have : t / h n = t * y n := by simp only [y, div_eq_mul_inv]
        rw [this]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hyn.le
      have hhalf : c * bSqP d (γ a) (y n) / 2 ≤ bSqP d (γ a) (t / h n) := by
        have : 2 * V ≤ c * bSqP d (γ a) (y n) := by
          have := mul_le_mul_of_nonneg_left hn hc.le
          have e2 : c * (2 * V / c + 1) = 2 * V + c := by field_simp
          linarith
        linarith
      have hden : 0 < c * bSqP d (γ a) (y n) / 2 := by positivity
      rw [hρd]
      have hm1 : m n ^ (1 / 2 : ℝ) ≤ bSqP d (γ a) (y n) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (hm0 n).le (hmB n a hBpos) (by norm_num)
      calc m n ^ (1 / 2 : ℝ) / bSqP d (γ a) (t / h n) ≤
          bSqP d (γ a) (y n) ^ (1 / 2 : ℝ) / (c * bSqP d (γ a) (y n) / 2) :=
            div_le_div₀ (by positivity) hm1 hden hhalf
        _ = 2 / c * bSqP d (γ a) (y n) ^ (-(1 / 2 : ℝ)) := by
            have hBp : bSqP d (γ a) (y n) ^ (1 / 2 : ℝ) * bSqP d (γ a) (y n) ^ (1 / 2 : ℝ) =
                bSqP d (γ a) (y n) := by rw [← Real.rpow_add hBpos]; norm_num
            rw [Real.rpow_neg hBpos.le]
            field_simp
            nlinarith [hBp]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBinv ?_ hle
    filter_upwards [Eventually.of_forall fun n => hm0 n] with n hn
    exact div_nonneg (by positivity) (bSqP_nonneg' _ _)

end MLEJets.NlBeta
