import MLEJets.Constr2NoiseLog

/-!
# the logarithmic closeness of the test vectors under the degree condition `2β < 2m + 2 + d`

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(a): "take `λ = n^c` ... `d_k(s_β) ≤ Cϵ log(2+Ω)` by `lem:tv-close`(b)
with the logarithmic weight of `gd-lem:close`(a)". `lem_quclose_c_log_paper` (the route of `lem:quclose`) needs
`2β < 2m + 2`; `ass:nlregular` has only `2m + 2 + d > 2β`. Here the paper's route is used:

* **`tv_close_log_rate_55f`**: for weights at bandwidth `h`, `|k| ≤ h^{-(1-a)}` (`a = closeExp d m`) and
  `|g(ω) - g(k)| ≤ 2BW_k(ω)^{1/2}`: `d_k(g) ≤ ϵ(h)B`, with `ϵ(h)log(1/h) → 0`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.R1 GaussianLean.Taper GaussianLean.L2CosSin
  GaussianLean.WeightedL2 GaussianLean.WaveCoords GaussianLean.ModelCoords GaussianLean.L2Compression MLEJets.TvClose
  MLEJets.QuClose MLEJets.QuCloseC

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `W_k(ω) ≤ (3 + 2log(1+K))² log²(2+|ω|)` for `|k| ≤ K`. -/
lemma logW_le_55f {k ω : E} {K : ℝ} (hk : ‖k‖ ≤ K) :
    logW k ω ≤ (3 + 2 * Real.log (1 + K)) ^ 2 * Real.log (2 + ‖ω‖) ^ 2 := by
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have h2 : 0 < 1 + ‖k‖ := by positivity
  have hK : 0 ≤ K := (norm_nonneg _).trans hk
  have l1 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  have l2 : 0 ≤ Real.log (1 + ‖k‖) := Real.log_nonneg (by linarith [norm_nonneg k])
  have l3 : Real.log (1 + ‖k‖) ≤ Real.log (1 + K) := Real.log_le_log h2 (by linarith)
  have l4 : Real.log (1 + ‖ω‖) ≤ Real.log (2 + ‖ω‖) := Real.log_le_log h1 (by linarith)
  have l5 : Real.log 2 ≤ Real.log (2 + ‖ω‖) := Real.log_le_log (by norm_num) (by linarith [norm_nonneg ω])
  have l6 := Real.log_two_gt_d9
  have habs : |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ Real.log (1 + ‖ω‖) + Real.log (1 + ‖k‖) := by
    rw [Real.log_div h1.ne' h2.ne', abs_le]; constructor <;> linarith
  unfold logW
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have hA : 0 ≤ Real.log (1 + K) := l2.trans l3
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **`lem:tv-close`(b) with the logarithmic weight of `gd-lem:close`(a)**, degree condition `2β < 2m + 2 + d`. -/
theorem tv_close_log_rate_55f (CW : ℝ) (m : ℕ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (h1 : ∀ x, |χ x| ≤ 1) (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {f₀ : E → ℝ} {Cr Mr : ℝ} (hf : DensityRatio f₀ Cr Mr) (hfi : Integrable f₀) {β cf Cf : ℝ}
    (hd : 1 ≤ d) (hmd : d ≤ m) (hβ : (d : ℝ) < 2 * β) (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) (hcf : 0 < cf)
    (hCf : 0 < Cf) (hfl : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f₀ ω)
    (hfu : ∀ ω, f₀ ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) :
    ∃ ϵ : ℝ → ℝ, (∀ h, 0 ≤ ϵ h) ∧ Tendsto ϵ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ϵ h * Real.log (1 / h)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {ι : Type} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (κ : ℝ),
        IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
        ∀ k : E, ‖k‖ ≤ h ^ (-(1 - closeExp d m)) →
        ∀ {B : ℝ} {g : E → ℝ}, 0 ≤ B → Measurable g → (∀ ω, |g ω - g k| ≤ 2 * B * Real.sqrt (logW k ω)) →
          dqTV f₀ χ (lprM t u (modul k (cplx χ))) k g ≤ ϵ h * B := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β := by linarith
  obtain ⟨c, hc, hlow⟩ := qnorm_sq_ge hf hfi hχ hne
  obtain ⟨C', hC', HC⟩ := gd_lem_close.{0} hχ hne h1 a0 hL hsupp (CW := CW) (m := m) hcf hCf hd hβ hβm
  obtain ⟨C2, hC2, hTV⟩ := MLEJets.Partials.tv_close_b_taper hf hfi hχ hne
  set a := closeExp d m with ha
  have hpos : (0 : ℝ) < (m : ℝ) + 1 + d := by positivity
  have ha0 : 0 < a := by simp only [a, closeExp]; positivity
  have ha1 : a < 1 := by
    have hmd' : (d : ℝ) ≤ m := by exact_mod_cast hmd
    simp only [a, closeExp]; rw [div_lt_one hpos]; linarith
  -- `λ = h^{-s}`
  have hM : (0 : ℝ) < 2 * (m : ℝ) + 2 + d := by positivity
  set s : ℝ := min (a / 2) (d / (2 * (m : ℝ) + 2 + d)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsa : s ≤ a / 2 := min_le_left _ _
  have hsd : s * (2 * (m : ℝ) + 2 + d) ≤ d := by
    have := min_le_right (a / 2) (d / (2 * (m : ℝ) + 2 + d))
    rwa [← hs, le_div_iff₀ hM] at this
  set σ : ℝ := min ((d : ℝ) / 2) (β * s) with hσ
  have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
  set lK : ℝ → ℝ := fun h => 3 + 2 * Real.log (1 + h ^ (-(1 - a))) with hlK
  set lO : ℝ → ℝ := fun h => Real.log (2 + h ^ (-s) * h ^ (-(1 - a))) with hlO
  set M0 : ℝ := Real.sqrt (2 * C' / c) with hM0
  have hM02 : M0 ^ 2 = 2 * C' / c := Real.sq_sqrt (by positivity)
  have hM00 : 0 ≤ M0 := Real.sqrt_nonneg _
  -- the majorant `ϵ₁`
  set ϵ1 : ℝ → ℝ := fun h => M0 * (3 + |lK h|) * (1 + |lO h|) * |h| ^ σ with hϵ1
  have hϵ10 : ∀ h, 0 ≤ ϵ1 h := fun h => by positivity
  have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), ϵ1 h ≤ M0 * 200 * (Real.log (1 / h) ^ 2 * h ^ σ) := by
    have hlog : Tendsto (fun h : ℝ => Real.log (1 / h)) (𝓝[>] 0) atTop := by
      refine (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).congr fun h => ?_
      simp [one_div]
    filter_upwards [self_mem_nhdsWithin, hlog.eventually_ge_atTop 2, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
      with h (hh : 0 < h) hl hh1
    set l := Real.log (1 / h) with hldef
    have hhinv : h ^ (-(1 - a)) ≤ 1 / h := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1.2.le (by linarith)
    have hp1 : 1 ≤ h ^ (-(1 - a)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.2.le (by linarith)
    have hOm : h ^ (-s) * h ^ (-(1 - a)) ≤ 1 / h := by
      rw [← Real.rpow_add hh, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1.2.le (by linarith)
    have h1h : 1 ≤ 1 / h := hp1.trans hhinv
    have hl2 := Real.log_two_lt_d9
    have e1 : Real.log (1 + h ^ (-(1 - a))) ≤ 1 + l := by
      calc Real.log (1 + h ^ (-(1 - a))) ≤ Real.log (2 * (1 / h)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + l := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 1 + l := by linarith
    have e1' : 0 ≤ Real.log (1 + h ^ (-(1 - a))) := Real.log_nonneg (by linarith)
    have hOm0 : 0 ≤ h ^ (-s) * h ^ (-(1 - a)) := by positivity
    have e2 : lO h ≤ 2 + l := by
      calc lO h ≤ Real.log (2 * 2 * (1 / h)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log 2 + l := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
        _ ≤ 2 + l := by linarith
    have e2' : 0 ≤ lO h := Real.log_nonneg (by linarith)
    have e3 : |lK h| ≤ 5 + 2 * l := by
      rw [abs_of_nonneg (by simp only [lK]; linarith)]; simp only [lK]; linarith
    have hhs : 0 ≤ h ^ σ := by positivity
    simp only [ϵ1]
    rw [abs_of_pos hh, abs_of_nonneg e2']
    have e4 : (3 + |lK h|) * (1 + lO h) ≤ 200 * l ^ 2 := by
      calc (3 + |lK h|) * (1 + lO h) ≤ (8 + 2 * l) * (3 + l) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        _ ≤ 200 * l ^ 2 := by nlinarith
    calc M0 * (3 + |lK h|) * (1 + lO h) * h ^ σ = M0 * ((3 + |lK h|) * (1 + lO h)) * h ^ σ := by ring
      _ ≤ M0 * (200 * l ^ 2) * h ^ σ := by gcongr
      _ = _ := by ring
  have hlogpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ Real.log (1 / h) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
    exact Real.log_nonneg (by rw [le_div_iff₀ hh.1]; linarith [hh.2])
  have hT1 : Tendsto ϵ1 (𝓝[>] 0) (𝓝 0) := by
    have h2 := (tendsto_rpow_mul_log_pow hσ0 2).const_mul (M0 * 200)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall hϵ10) ?_
    filter_upwards [hle] with h hh
    exact hh.trans (le_of_eq (by ring))
  have hT2 : Tendsto (fun h => ϵ1 h * Real.log (1 / h)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (tendsto_rpow_mul_log_pow hσ0 3).const_mul (M0 * 200)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [hlogpos] with h hh using mul_nonneg (hϵ10 h) hh
    · filter_upwards [hle, hlogpos] with h hh hl
      exact (mul_le_mul_of_nonneg_right hh hl).trans (le_of_eq (by ring))
  set C3 : ℝ := 2 * (4 / 3 * (1 + C2) + 6 + 3 * C2) with hC3
  have hC30 : 0 ≤ C3 := by positivity
  refine ⟨fun h => C3 * ϵ1 h, fun h => mul_nonneg hC30 (hϵ10 h), by simpa using hT1.const_mul C3, ?_, ?_⟩
  · have := hT2.const_mul C3
    rw [mul_zero] at this
    exact this.congr fun h => by ring
  have hlam : ∀ᶠ h in 𝓝[>] (0 : ℝ), (2 : ℝ) ≤ h ^ (-s) := by
    have h1 := (tendsto_rpow_atTop hs0).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    filter_upwards [h1.eventually_ge_atTop 2, self_mem_nhdsWithin] with h hh (hh0 : 0 < h)
    rwa [Function.comp, Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le] at hh
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hlam,
    hT1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with h (hh : 0 < h) hh1 hlam2 hϵ4
  intro ι _ t u K₁ κ hW hχK k hk B g hB hg hgB
  have hh1' := hh1.2.le
  set K : ℝ := h ^ (-(1 - a)) with hK
  set lam : ℝ := h ^ (-s) with hlamd
  have hK1 : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1' (by linarith)
  have hlK1 : lam * K * h ≤ 1 := by
    have e : lam * K * h = h ^ (a - s) := by
      simp only [lam, K]
      rw [← Real.rpow_add hh]
      nth_rewrite 2 [← Real.rpow_one h]
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [e]; exact Real.rpow_le_one hh.le hh1' (by linarith)
  obtain ⟨Ha, Hl, -⟩ := HC t u K₁ h κ hW hχK hK1 hlam2 hlK1 hf.meas hfl hfu
  -- the bound on `ε²`
  have hε : closeEpsSq d C' β h K lam m ≤ 2 * C' * (h ^ σ) ^ 2 := by
    have hKe : K = h ^ (-1 + a) := by simp only [K]; congr 1; ring
    have hid := close_exponent_identity d m hh
    have e1 : lam ^ (2 * (m : ℝ) + 2 + d) * h ^ (2 * (d : ℝ)) ≤ (h ^ σ) ^ 2 := by
      simp only [lam]
      rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh, ← Real.rpow_natCast (h ^ σ) 2, ← Real.rpow_mul hh.le]
      refine Real.rpow_le_rpow_of_exponent_ge hh hh1' ?_
      have := min_le_left ((d : ℝ) / 2) (β * s)
      push_cast; nlinarith
    have e2 : lam ^ (-(2 * β)) ≤ (h ^ σ) ^ 2 := by
      simp only [lam]
      rw [← Real.rpow_mul hh.le, ← Real.rpow_natCast (h ^ σ) 2, ← Real.rpow_mul hh.le]
      refine Real.rpow_le_rpow_of_exponent_ge hh hh1' ?_
      have := min_le_right ((d : ℝ) / 2) (β * s)
      push_cast; nlinarith
    unfold closeEpsSq
    have e3 : (h * K) ^ (2 * m + 2) * lam ^ (2 * (m : ℝ) + 2 + d) * K ^ (2 * (d : ℝ)) =
        lam ^ (2 * (m : ℝ) + 2 + d) * h ^ (2 * (d : ℝ)) := by
      rw [← hid, ← ha, ← hKe]; ring
    rw [e3]
    nlinarith
  have hε0 : 0 ≤ closeEpsSq d C' β h K lam m := by
    unfold closeEpsSq
    have : 0 < K := by linarith
    have : 0 < lam := by linarith
    positivity
  set p : E → ℂ := lprM t u (modul k (cplx χ))
  set q : E → ℂ := fun ω => angFT (cplx χ) (ω - k)
  set ν := wμ volume f₀
  set Q := (eLpNorm q 2 ν).toReal
  set ϵ := ϵ1 h with hϵdef
  have hϵ0 : 0 ≤ ϵ := hϵ10 h
  have hlowk : c * f₀ k ≤ Q ^ 2 := hlow k
  have hfk := (hf.pos k).le
  have hfQ : f₀ k ≤ Q ^ 2 / c := by rw [le_div_iff₀ hc]; linarith
  have hp : MemLp p 2 ν := memLp_p hfi χ t u k
  have hlO0 : 0 ≤ lO h := Real.log_nonneg (by have : 0 ≤ h ^ (-s) * h ^ (-(1 - a)) := by positivity
                                              linarith)
  have hlK3 : 3 ≤ lK h := by
    have : 0 ≤ Real.log (1 + h ^ (-(1 - a))) := Real.log_nonneg (by linarith)
    simp only [lK]; linarith
  -- comparison `F² 2C'h^{2σ} f(k) ≤ (ϵQ)²`
  have hcmp : ∀ F : ℝ, 0 ≤ F → F ≤ (3 + |lK h|) * (1 + |lO h|) →
      F ^ 2 * (closeEpsSq d C' β h K lam m * f₀ k) ≤ (ϵ * Q) ^ 2 := by
    intro F hF hF1
    have e : (ϵ * Q) ^ 2 = ((3 + |lK h|) * (1 + |lO h|)) ^ 2 * (2 * C' * (h ^ σ) ^ 2 * (Q ^ 2 / c)) := by
      simp only [hϵdef, ϵ1]
      rw [abs_of_pos hh]
      calc (M0 * (3 + |lK h|) * (1 + |lO h|) * h ^ σ * Q) ^ 2
          = M0 ^ 2 * (((3 + |lK h|) * (1 + |lO h|)) ^ 2 * (h ^ σ) ^ 2 * Q ^ 2) := by ring
        _ = _ := by rw [hM02]; ring
    rw [e]
    have := pow_le_pow_left₀ hF hF1 2
    gcongr
  have ha1' : ∫⁻ ω, ENNReal.ofReal (f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) := by
    have h0 := Ha 0 le_rfl (by rw [mul_zero]; positivity) k hk
    simp only [mul_zero, neg_zero, Real.rpow_zero, one_mul, angFT_modul] at h0
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    have := hcmp 1 zero_le_one (by nlinarith [abs_nonneg (lK h), abs_nonneg (lO h)])
    simpa using this
  have hWle : ∀ ω, logW k ω * f₀ ω ≤ lK h ^ 2 * (Real.log (2 + ‖ω‖) ^ 2 * f₀ ω) := fun ω => by
    have := mul_le_mul_of_nonneg_right (logW_le_55f (ω := ω) hk) (hf.pos ω).le
    exact this.trans (le_of_eq (by simp only [lK]; ring))
  have haW : ∫⁻ ω, ENNReal.ofReal (logW k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) := by
    have h0 := Hl k hk
    simp only [angFT_modul] at h0
    calc ∫⁻ ω, ENNReal.ofReal (logW k ω * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2
        ≤ ∫⁻ ω, ENNReal.ofReal (lK h ^ 2) *
            (ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2) := by
          refine lintegral_mono fun ω => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hWle ω)) _
      _ = ENNReal.ofReal (lK h ^ 2) *
            ∫⁻ ω, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f₀ ω) * ‖p ω - q ω‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (lK h ^ 2) *
            ENNReal.ofReal (Real.log (2 + lam * K) ^ 2 * closeEpsSq d C' β h K lam m * f₀ k) := by
          gcongr
      _ ≤ ENNReal.ofReal ((ϵ * Q) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hcmp (lK h * lO h) (mul_nonneg (by linarith) hlO0) (by
            rw [abs_of_nonneg hlO0, abs_of_nonneg (by linarith : 0 ≤ lK h)]; nlinarith)
          refine (le_of_eq ?_).trans this
          simp only [lO, lam, K]; ring
  -- `W_k^{1/2} p ∈ L²(f₀)`
  have hWm : Measurable fun ω : E => 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by fun_prop
  have hq := memLp_q hfi hχ k
  have hWq : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • q ω) 2 ν := by
    obtain ⟨C2', -, h4⟩ := taper_weighted_log_le hf hfi hχ hne
    refine memLp_wμ_of_lintegral_lt_top hf.meas (hWm.aestronglyMeasurable.smul hq.aestronglyMeasurable) ?_
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (h4 k) ENNReal.ofReal_lt_top)
    refine lintegral_congr fun ω => ?_
    have h0 : 0 ≤ 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by positivity
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0, ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f₀ ω)]
  have hWpq : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • (p ω - q ω)) 2 ν := by
    refine memLp_wμ_of_lintegral_lt_top hf.meas (hWm.aestronglyMeasurable.smul (hp.sub hq).aestronglyMeasurable) ?_
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) (lt_of_le_of_lt haW ENNReal.ofReal_lt_top)
    have h0 : 0 ≤ 1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| := by positivity
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal h0, ← ENNReal.ofReal_pow h0, ← mul_assoc,
      ← ENNReal.ofReal_mul (hf.pos ω).le, mul_comm (f₀ ω)]
    rfl
  have hWp : MemLp (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • p ω) 2 ν := by
    have e : (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • p ω) =
        (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • (p ω - q ω)) +
          (fun ω => (1 + |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))|) • q ω) := by
      ext ω; simp [smul_sub]
    rw [e]; exact hWpq.add hWq
  have := hTV k hB hϵ0 hϵ4 hg hgB p hp hWp ha1' haW
  refine this.trans (le_of_eq ?_)
  simp only [hC3, hϵdef]; ring

end MLEJets.Part1Lower
