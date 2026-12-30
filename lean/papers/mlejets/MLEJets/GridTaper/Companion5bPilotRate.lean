import MLEJets.GridTaper.Companion5bPilotStoch
import GaussianLean.Moments.LogMeanPseudo
import AsymptoticStats.Rates.GridPilotRate
/-!
# Companion Theorem 5(b): the ratio pilot condition, modulo the deterministic bias

(companion paper: `supplement_aos_flat.tex`, Section `app:gridbeta`, Lemma `gridpilot`: "the centred pilot is
`O_P(M^{-d/2})`; its mean is `-(2 log 2 #𝓡)⁻¹ ∑ log(v_{2k}/v_k) + O(max |Π_kk|/v_k)`; the deterministic part is
`β + O(M^{-min(γ_1,2)} + (hM)^{2β})`; hence the pilot condition for `η` in the window".)

* `ratioT`: `𝓡''_M ∪ 2𝓡''_M`; `ratioDet`: the deterministic pilot `-(2 log 2 #𝓡)⁻¹ ∑_{k∈𝓡} log(v_{2k}/v_k)`.
* `ratioPilot_ae_eq`, `ratioPilot_memLp`, `integral_ratioPilot_eq`: off the null set `{X_k = 0}` the pilot is a finite
  log-periodogram sum, hence in `L²`, with mean `κ∑_{k∈𝓡}(E log|X_{2k}|² - E log|X_k|²)`.
* `abs_integral_ratioPilot_sub_le`: `|E β̃ - ratioDet| ≤ 2τ/log 2` when `|Π_kk| ≤ τ v_k ≤ v_k/2` on `𝓡 ∪ 2𝓡`
  (`abs_integral_logNormSqCoef_sub_le`, the general Gaussian mean lemma of `GaussianLean.Moments.LogMeanPseudo`).
* `Mpil_tendsto`, `Mpil_le_eventually`: `M → ∞` and `M ≤ cπ/h` eventually (`0 < η < 1`).
* `GM.ratioPilot_centred_isBigOP`: `β̃ - Eβ̃ = O_P(M^{-d/2})` (Chebyshev with `GM.ratioPilot_var_le`, `ratioSet_card_lower`).
* `GM.ratioPilot_mean_sub_det`: `|Eβ̃ - ratioDet| ≤ C M^{-m}` eventually, any `m ≥ 0` (uniform `lem:loc`, `loc_bound`).
* **`GM.thm5b_pilot_of_det`**: conclusion (4) of `Thm5b`, under the deterministic bias bound
  `|ratioDet - β| ≤ C(M^{-min(γ_1,2)} + (hM)^{2β})` (the remaining analytic input, P2).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Finset Matrix
open scoped Real Topology ENNReal

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J}

/-- `𝓡''_M ∪ 2𝓡''_M`. -/
def ratioT (D : GridDesign d J) (η : ℝ) (N : ℕ) : Finset (Fin d → ℤ) :=
  ratioSet D η N ∪ (ratioSet D η N).image (fun m => 2 • m)

/-- The deterministic pilot `-(2 log 2 #𝓡)⁻¹ ∑_{k∈𝓡} log(v^h_{2k}/v^h_k)`. -/
def ratioDet (D : GridDesign d J) (f : Freq d → ℝ) (η : ℝ) (N : ℕ) : ℝ :=
  -(2 * Real.log 2)⁻¹ * ((ratioSet D η N).card : ℝ)⁻¹ *
    ∑ m ∈ ratioSet D η N, Real.log (coefVar (D.S f N) (D.w N) (2 • m) / coefVar (D.S f N) (D.w N) m)

variable {f : Freq d → ℝ}

/-- Off the null set, the pilot is a log-periodogram sum. -/
lemma ratioPilot_ae_eq (hL : 0 < D.L) (η : ℝ) (N : ℕ) (hS : (D.S f N).PosSemidef)
    (hT : ∀ k ∈ ratioT D η N, ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ < (coefCov (D.S f N) (D.w N k) (D.w N k)).re) :
    (fun y : EuclideanSpace ℝ (Fin (D.n N)) => ratioPilot D η N y.ofLp) =ᵐ[multivariateGaussian 0 (D.S f N)]
      fun y => -(2 * Real.log 2)⁻¹ * ((ratioSet D η N).card : ℝ)⁻¹ *
        ∑ k ∈ ratioT D η N, (if k ∈ ratioSet D η N then (-1 : ℝ) else 1) * logNormSqCoef (D.w N k) y := by
  filter_upwards [(Filter.eventually_all_finset (ratioT D η N)).2 fun k hk =>
    ae_coefVal_ne_zero hS (D.w N k) (hT k hk)] with y hy
  exact ratioPilot_eq_of_ne hL η N y hy

lemma ratioPilot_memLp (hL : 0 < D.L) (η : ℝ) (N : ℕ) (hS : (D.S f N).PosSemidef)
    (hT : ∀ k ∈ ratioT D η N, ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ < (coefCov (D.S f N) (D.w N k) (D.w N k)).re) :
    MemLp (fun y : EuclideanSpace ℝ (Fin (D.n N)) => ratioPilot D η N y.ofLp) 2
      (multivariateGaussian 0 (D.S f N)) := by
  refine MemLp.ae_eq (ratioPilot_ae_eq hL η N hS hT).symm ?_
  refine MemLp.const_mul ?_ _
  exact memLp_finsetSum _ fun k _ => (memLp_logNormSqCoef _ _).const_mul _

/-- `E β̃ = κ ∑_{k∈𝓡} (E log|X_{2k}|² - E log|X_k|²)`. -/
lemma integral_ratioPilot_eq (hL : 0 < D.L) (η : ℝ) (N : ℕ) (hS : (D.S f N).PosSemidef)
    (hT : ∀ k ∈ ratioT D η N, ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ < (coefCov (D.S f N) (D.w N k) (D.w N k)).re) :
    ∫ y, ratioPilot D η N (y : EuclideanSpace ℝ (Fin (D.n N))).ofLp ∂(multivariateGaussian 0 (D.S f N)) =
      -(2 * Real.log 2)⁻¹ * ((ratioSet D η N).card : ℝ)⁻¹ *
        ∑ m ∈ ratioSet D η N, ((∫ y, logNormSqCoef (D.w N (2 • m)) y ∂(multivariateGaussian 0 (D.S f N))) -
          ∫ y, logNormSqCoef (D.w N m) y ∂(multivariateGaussian 0 (D.S f N))) := by
  rw [integral_congr_ae (ratioPilot_ae_eq hL η N hS hT), integral_const_mul,
    integral_finsetSum _ fun k _ => ((memLp_logNormSqCoef _ _).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul]
  rw [sum_ratio_eq hL η N (fun k => ∫ y, logNormSqCoef (D.w N k) y ∂(multivariateGaussian 0 (D.S f N)))]
  rfl

/-- **The mean of the pilot vs the deterministic pilot**: `|E β̃ - ratioDet| ≤ 2τ/log 2` when
`0 < v_k` and `|Π_kk| ≤ τ v_k`, `τ ≤ 1/2`, on `𝓡 ∪ 2𝓡`. -/
theorem abs_integral_ratioPilot_sub_le (hL : 0 < D.L) (η : ℝ) (N : ℕ) (hS : (D.S f N).PosSemidef) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hT : ∀ k ∈ ratioT D η N, 0 < coefVar (D.S f N) (D.w N) k ∧
      ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ τ * coefVar (D.S f N) (D.w N) k) :
    |∫ y, ratioPilot D η N (y : EuclideanSpace ℝ (Fin (D.n N))).ofLp ∂(multivariateGaussian 0 (D.S f N)) -
        ratioDet D f η N| ≤ 2 * τ / Real.log 2 := by
  set G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (D.n N))) (D.S f N)
  set v := coefVar (D.S f N) (D.w N)
  set F : (Fin d → ℤ) → ℝ := fun k => ∫ y, logNormSqCoef (D.w N k) y ∂G
  have hT' : ∀ k ∈ ratioT D η N,
      ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ < (coefCov (D.S f N) (D.w N k) (D.w N k)).re := by
    intro k hk
    obtain ⟨h1, h2⟩ := hT k hk
    have : τ * v k < v k := by nlinarith
    exact lt_of_le_of_lt h2 this
  -- each ordinate
  have hF : ∀ k ∈ ratioT D η N, |F k - Real.log (v k / 2) - logChiTwoMean| ≤ 2 * τ := by
    intro k hk
    obtain ⟨h1, h2⟩ := hT k hk
    have h2' : ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ (coefCov (D.S f N) (D.w N k) (D.w N k)).re / 2 := by
      have : τ * v k ≤ v k / 2 := by nlinarith
      exact h2.trans this
    have H := abs_integral_logNormSqCoef_sub_le hS (D.w N k) h1 h2'
    refine H.trans ?_
    rw [div_le_iff₀ (show 0 < (coefCov (D.S f N) (D.w N k) (D.w N k)).re from h1)]
    change 2 * ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ 2 * τ * v k
    nlinarith
  have hterm : ∀ m ∈ ratioSet D η N, |(F (2 • m) - F m) - Real.log (v (2 • m) / v m)| ≤ 4 * τ := by
    intro m hm
    have h2m : 2 • m ∈ ratioT D η N := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    have hm' : m ∈ ratioT D η N := Finset.mem_union_left _ hm
    have a1 := hF _ h2m
    have a2 := hF _ hm'
    have v1 := (hT _ h2m).1
    have v2 := (hT _ hm').1
    have e : Real.log (v (2 • m) / v m) = Real.log (v (2 • m) / 2) - Real.log (v m / 2) := by
      rw [Real.log_div v1.ne' v2.ne', Real.log_div v1.ne' two_ne_zero, Real.log_div v2.ne' two_ne_zero]; ring
    rw [e]
    have : (F (2 • m) - F m) - (Real.log (v (2 • m) / 2) - Real.log (v m / 2)) =
        (F (2 • m) - Real.log (v (2 • m) / 2) - logChiTwoMean) - (F m - Real.log (v m / 2) - logChiTwoMean) := by
      ring
    rw [this]
    calc _ ≤ |F (2 • m) - Real.log (v (2 • m) / 2) - logChiTwoMean| + |F m - Real.log (v m / 2) - logChiTwoMean| :=
          abs_sub _ _
      _ ≤ 2 * τ + 2 * τ := add_le_add a1 a2
      _ = 4 * τ := by ring
  rw [integral_ratioPilot_eq hL η N hS hT', ratioDet, ← mul_sub, ← Finset.sum_sub_distrib]
  set R := ratioSet D η N
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.eq_zero_or_pos R.card with h0 | hpos
  · simp only [h0, Nat.cast_zero, _root_.inv_zero, mul_zero, zero_mul, abs_zero]
    positivity
  · have hR : (0 : ℝ) < R.card := by exact_mod_cast hpos
    have hs : |∑ m ∈ R, ((F (2 • m) - F m) - Real.log (v (2 • m) / v m))| ≤ R.card * (4 * τ) := by
      calc _ ≤ ∑ m ∈ R, |(F (2 • m) - F m) - Real.log (v (2 • m) / v m)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ R, 4 * τ := Finset.sum_le_sum hterm
        _ = R.card * (4 * τ) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_inv, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.log 2),
      abs_of_pos (by positivity : (0:ℝ) < R.card)]
    calc (2 * Real.log 2)⁻¹ * (↑R.card)⁻¹ * |∑ m ∈ R, ((F (2 • m) - F m) - Real.log (v (2 • m) / v m))|
        ≤ (2 * Real.log 2)⁻¹ * (↑R.card)⁻¹ * (R.card * (4 * τ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * τ / Real.log 2 := by field_simp; ring

/-! ### The regime `M → ∞`, `M ≤ cπ/h` -/

lemma Mpil_tendsto (HD : GridDesignPaper D) {η : ℝ} (hη : η < 1) :
    Tendsto (fun N => (Mpil D η N : ℝ)) atTop atTop := by
  have hh : Tendsto D.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨HD.h_tendsto, Eventually.of_forall HD.h_pos⟩
  have h1 : Tendsto (fun N => D.h N ^ (-(1 - η))) atTop atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp hh
  exact tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp h1)

/-- Eventually `A ≤ M/4`, `M ≤ cπ/h`, `h ≤ h₀`, `1 ≤ M` and `M ≤ h⁻¹`. -/
lemma eventually_regime (HD : GridDesignPaper D) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (A : ℝ) {h₀ : ℝ}
    (hh₀ : 0 < h₀) : ∀ᶠ N in atTop, A ≤ (Mpil D η N : ℝ) / 4 ∧ (Mpil D η N : ℝ) ≤ D.c * π / D.h N ∧
      D.h N ≤ h₀ ∧ 1 ≤ (Mpil D η N : ℝ) ∧ (Mpil D η N : ℝ) ≤ (D.h N)⁻¹ := by
  have hM := Mpil_tendsto HD hη1
  have hcp : 0 < D.c * π := mul_pos HD.c_pos Real.pi_pos
  have hpow : Tendsto (fun N => D.h N ^ η) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 η (Or.inr hη0.le)).tendsto).comp HD.h_tendsto
    rwa [Function.comp_def, Real.zero_rpow hη0.ne'] at this
  filter_upwards [hM.eventually_ge_atTop (4 * A), hM.eventually_ge_atTop 1,
    HD.h_tendsto.eventually (gt_mem_nhds hh₀), HD.h_tendsto.eventually (gt_mem_nhds one_pos),
    hpow.eventually (gt_mem_nhds hcp)] with N hA h1 hh hh1 hp
  have hpos := HD.h_pos N
  have hfl : (Mpil D η N : ℝ) ≤ D.h N ^ (-(1 - η)) := Nat.floor_le (by positivity)
  refine ⟨by linarith, ?_, hh.le, h1, ?_⟩
  · have e : D.h N ^ (-(1 - η)) = D.h N ^ η / D.h N := by
      rw [show -(1 - η) = η - 1 by ring, Real.rpow_sub_one hpos.ne']
    rw [e] at hfl
    exact hfl.trans (div_le_div_of_nonneg_right hp.le hpos.le)
  · refine hfl.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hh1.le (by linarith)

/-- `𝓡 ∪ 2𝓡 ⊆ 𝒦_N`, and its frequencies have `|k| > M/4`. -/
lemma ratioT_mem (hL : 0 < D.L) {η : ℝ} {N : ℕ} (hK : D.K₀ ≤ (Mpil D η N : ℝ) / 4)
    (hMc : (Mpil D η N : ℝ) ≤ D.c * π / D.h N) {k : Fin d → ℤ} (hk : k ∈ ratioT D η N) :
    k ∈ D.K N ∧ (Mpil D η N : ℝ) / 4 < ‖freqPt D.L k‖ := by
  rcases Finset.mem_union.1 hk with hk | hk
  · exact ⟨(ratioSet_subset hL hK hMc hk).1, ((mem_ratioSet (hL := hL)).1 hk).2.2.2⟩
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hk
    have := ((mem_ratioSet (hL := hL)).1 hm).2.2.2
    refine ⟨(ratioSet_subset hL hK hMc hm).2, ?_⟩
    rw [norm_freqPt_two_smul]; linarith [norm_nonneg (freqPt D.L m)]

variable {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- `‖Π_kk‖ ≤ τ v_k` on `𝓡 ∪ 2𝓡` with `τ = C(2^m+1)M^{-m}`, in the regime. -/
lemma GM.ratioT_pcov_le (Mo : GridModelPaper D f μ e β γ γR) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C, 0 ≤ C ∧ ∃ h₀ > 0, ∀ η N, D.K₀ ≤ (Mpil D η N : ℝ) / 4 → (Mpil D η N : ℝ) ≤ D.c * π / D.h N →
      D.h N ≤ h₀ → 1 ≤ (Mpil D η N : ℝ) → (Mpil D η N : ℝ) ≤ (D.h N)⁻¹ → ∀ k ∈ ratioT D η N,
        0 < coefVar (D.S f N) (D.w N) k ∧ ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤
          (C * (2 ^ m + 1) * (Mpil D η N : ℝ) ^ (-m)) * coefVar (D.S f N) (D.w N) k := by
  have hL : 0 < D.L := Mo.design.L_pos
  obtain ⟨C, hC, h0, hh0, -, H⟩ := Mo.loc_bound m hm
  refine ⟨C, hC, h0, hh0, fun η N hK hMc hh hM1 hMh k hk => ?_⟩
  obtain ⟨hkK, hkM⟩ := ratioT_mem hL hK hMc hk
  have hv := Mo.positivity.var_pos N k hkK
  refine ⟨hv, ?_⟩
  have h1 := (H N hh k hkK k hkK).2
  rw [Real.sqrt_mul_self hv.le, div_le_iff₀ hv] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hv.le)
  set Mr := (Mpil D η N : ℝ)
  have hMr : 0 < Mr := by linarith
  have hk2 : ‖freqPt D.L k + freqPt D.L k‖ = 2 * ‖freqPt D.L k‖ := by
    rw [← two_smul ℝ (freqPt D.L k), norm_smul]; norm_num
  rw [hk2]
  have t1 : (1 + 2 * ‖freqPt D.L k‖) ^ (-m) ≤ 2 ^ m * Mr ^ (-m) := by
    have hle : Mr / 2 ≤ 1 + 2 * ‖freqPt D.L k‖ := by linarith
    calc (1 + 2 * ‖freqPt D.L k‖) ^ (-m) ≤ (Mr / 2) ^ (-m) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = 2 ^ m * Mr ^ (-m) := by
          rw [Real.div_rpow hMr.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; field_simp
  have hpos := Mo.design.h_pos N
  have t2 : D.h N ^ m ≤ Mr ^ (-m) := by
    have e : D.h N ^ m = (D.h N)⁻¹ ^ (-m) := by
      rw [Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv]
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos hMr hMh (by linarith)
  calc C * (1 + 2 * ‖freqPt D.L k‖) ^ (-m) + C * D.h N ^ m ≤ C * (2 ^ m * Mr ^ (-m)) + C * Mr ^ (-m) :=
        add_le_add (mul_le_mul_of_nonneg_left t1 hC) (mul_le_mul_of_nonneg_left t2 hC)
    _ = C * (2 ^ m + 1) * Mr ^ (-m) := by ring

/-- **The mean of the pilot**: `|Eβ̃ - ratioDet| ≤ C M^{-m}` eventually (`0 < m`). -/
theorem GM.ratioPilot_mean_sub_det (Mo : GridModelPaper D f μ e β γ γR) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {m : ℝ} (hm : 0 < m) : ∃ C, ∀ᶠ N in atTop,
      |∫ y, ratioPilot D η N (y : EuclideanSpace ℝ (Fin (D.n N))).ofLp ∂(multivariateGaussian 0 (D.S f N)) -
        ratioDet D f η N| ≤ C * (Mpil D η N : ℝ) ^ (-m) := by
  have hL : 0 < D.L := Mo.design.L_pos
  obtain ⟨C, hC, h₀, hh₀, H⟩ := GM.ratioT_pcov_le Mo hm.le
  refine ⟨2 * (C * (2 ^ m + 1)) / Real.log 2, ?_⟩
  have hsmall : Tendsto (fun N => C * (2 ^ m + 1) * (Mpil D η N : ℝ) ^ (-m)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hm).comp (Mpil_tendsto Mo.design hη1)
    simpa using this.const_mul (C * (2 ^ m + 1))
  filter_upwards [eventually_regime Mo.design hη0 hη1 D.K₀ hh₀, hsmall.eventually (ge_mem_nhds (by norm_num :
    (0:ℝ) < 1 / 2))] with N ⟨hK, hMc, hh, hM1, hMh⟩ hτ
  have hτ0 : 0 ≤ C * (2 ^ m + 1) * (Mpil D η N : ℝ) ^ (-m) := by positivity
  have := abs_integral_ratioPilot_sub_le hL η N (GM.S_posSemidef Mo N) hτ0 hτ (H η N hK hMc hh hM1 hMh)
  refine this.trans (le_of_eq ?_)
  ring

/-- **The centred pilot is `O_P(M^{-d/2})`** (Chebyshev with `Var(β̃) ≤ C/#𝓡''_M ≤ C'M^{-d}`). -/
theorem GM.ratioPilot_centred_isBigOP (Mo : GridModelPaper D f μ e β γ γR) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} (P : (N : ℕ) → Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    AsymptoticStats.IsBigOP P atTop
      (fun N ω => ratioPilot D η N (ξ N ω).ofLp -
        ∫ y, ratioPilot D η N (y : EuclideanSpace ℝ (Fin (D.n N))).ofLp ∂(multivariateGaussian 0 (D.S f N)))
      (fun N => ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-((d : ℝ) / 2))) := by
  have hL : 0 < D.L := Mo.design.L_pos
  obtain ⟨C, R₀, h₀, hC, hh₀, hvar⟩ := GM.ratioPilot_var_le Mo η
  obtain ⟨c, hc, M₀, hcard⟩ := ratioSet_card_lower Mo.d_pos hL η
  obtain ⟨R₁, h₁, hh₁, hsm⟩ := GM.pcov_diag_small Mo (ε := 1 / 2) (by norm_num)
  intro δ hδ
  obtain ⟨ε, -, hε0, hεδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hε : 0 < ε := ENNReal.ofReal_pos.1 hε0
  set K := Real.sqrt (C / c / ε) + 1
  refine ⟨K, ?_⟩
  filter_upwards [eventually_regime Mo.design hη0 hη1 (max (max D.K₀ R₀) (max R₁ (M₀ / 4))) (lt_min hh₀ hh₁)]
    with N ⟨hA, hMc, hh, hM1, _⟩
  have hK : D.K₀ ≤ (Mpil D η N : ℝ) / 4 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have hR : R₀ ≤ (Mpil D η N : ℝ) / 4 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have hR1 : R₁ ≤ (Mpil D η N : ℝ) / 4 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hM0 : M₀ ≤ (Mpil D η N : ℝ) := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA; linarith
  set Mr := (Mpil D η N : ℝ)
  have hMr : 0 < Mr := by linarith
  set G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (D.n N))) (D.S f N)
  set X : EuclideanSpace ℝ (Fin (D.n N)) → ℝ := fun y => ratioPilot D η N y.ofLp
  -- `X ∈ L²`
  have hT : ∀ k ∈ ratioT D η N,
      ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ < (coefCov (D.S f N) (D.w N k) (D.w N k)).re := by
    intro k hk
    obtain ⟨hkK, hkM⟩ := ratioT_mem hL hK hMc hk
    have hv := Mo.positivity.var_pos N k hkK
    have := hsm N (hh.trans (min_le_right _ _)) k hkK (by linarith)
    change _ < coefVar (D.S f N) (D.w N) k
    linarith
  have hX : MemLp X 2 G := ratioPilot_memLp hL η N (GM.S_posSemidef Mo N) hT
  -- the variance bound `Var ≤ (C/c) M^{-d}`
  have hV : Var[X; G] ≤ C / c * (Mr ^ d)⁻¹ := by
    have h1 := hvar N hK hMc (hh.trans (min_le_left _ _)) hR
    have h2 := hcard N hM0
    have hcM : 0 < c * Mr ^ d := by positivity
    refine h1.trans ?_
    rw [div_le_iff₀ (lt_of_lt_of_le hcM h2)]
    calc C ≤ C / c * (Mr ^ d)⁻¹ * (c * Mr ^ d) := by field_simp; rfl
      _ ≤ C / c * (Mr ^ d)⁻¹ * (ratioSet D η N).card :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  set r : ℝ := Mr ^ (-((d : ℝ) / 2))
  have hr : 0 < r := Real.rpow_pos_of_pos hMr _
  have hr2 : r ^ 2 = (Mr ^ d)⁻¹ := by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMr.le, ← Real.rpow_natCast, ← Real.rpow_neg hMr.le]
    congr 1; push_cast; ring
  have hKpos : 0 < K := by positivity
  have hKr : 0 < K * r := mul_pos hKpos hr
  show P N {ω | K * ‖r‖ < ‖X (ξ N ω) - ∫ y, X y ∂G‖} ≤ δ
  rw [Real.norm_of_nonneg hr.le]
  calc P N {ω | K * r < ‖X (ξ N ω) - ∫ y, X y ∂G‖}
      ≤ P N (ξ N ⁻¹' {y | K * r ≤ |X y - ∫ y, X y ∂G|}) := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
        exact hω.le
    _ ≤ (P N).map (ξ N) {y | K * r ≤ |X y - ∫ y, X y ∂G|} := Measure.le_map_apply (hξ N).aemeasurable _
    _ = G {y | K * r ≤ |X y - ∫ y, X y ∂G|} := by rw [(hξ N).map_eq]
    _ ≤ ENNReal.ofReal (Var[X; G] / (K * r) ^ 2) := meas_ge_le_variance_div_sq hX hKr
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (by positivity), mul_pow, hr2]
        refine hV.trans ?_
        have hK2 : C / c / ε ≤ K ^ 2 := by
          have hs := Real.sq_sqrt (show 0 ≤ C / c / ε by positivity)
          have : Real.sqrt (C / c / ε) ≤ K := by simp only [K]; linarith
          nlinarith [Real.sqrt_nonneg (C / c / ε)]
        have hMd : 0 < (Mr ^ d)⁻¹ := by positivity
        rw [div_div, div_le_iff₀ (by positivity)] at hK2
        have h3 : C / c ≤ K ^ 2 * ε := by rw [div_le_iff₀ hc]; linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hMd.le
        linarith
    _ ≤ δ := hεδ.le

lemma gam1_pos (Mo : GridModelPaper D f μ e β γ γR) : 0 < gam1 γ γR := by
  unfold gam1
  split_ifs with hJ
  · have := Mo.gammaR; have : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
    linarith
  · have h01 : (0 : Fin (J + 1)) < 1 := by
      rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.val_one']
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have := Mo.gamma_mono h01
    rw [Mo.gamma_zero] at this; exact this

/-- **Conclusion (4) of `Thm5b`, modulo the deterministic bias** (Lemma `gridpilot`): if
`|ratioDet - β| ≤ C(M^{-min(γ_1,2)} + (hM)^{2β})` eventually, then for `η` in the window the gridded ratio pilot
satisfies the pilot condition `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`. -/
theorem GM.pilot_condition_of_det (Mo : GridModelPaper D f μ e β γ γR) {η : ℝ} (hw1 : (d : ℝ) / (8 * β) < η)
    (hw2 : η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)))
    (hdet : ∃ C, ∀ᶠ N in atTop, |ratioDet D f η N - β| ≤
      C * ((Mpil D η N : ℝ) ^ (-min (gam1 γ γR) 2) + (D.h N * Mpil D η N) ^ (2 * β)))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} (P : (N : ℕ) → Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    AsymptoticStats.IsLittleOP P atTop (fun N ω => ratioPilot D η N (ξ N ω).ofLp - β) (pilotRateH D) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Mo.d_pos
  have hβ : 0 < β := by have := Mo.two_beta; linarith
  have hη0 : 0 < η := lt_trans (by positivity) hw1
  have hη1 : η < 1 := lt_of_lt_of_le hw2 (min_le_left _ _) |>.trans (by norm_num)
  set m := min (gam1 γ γR) 2
  have hm : 0 < m := lt_min (gam1_pos Mo) two_pos
  obtain ⟨C₂, hC₂⟩ := GM.ratioPilot_mean_sub_det Mo hη0 hη1 hm
  obtain ⟨C, hC⟩ := hdet
  set EX : ℕ → ℝ := fun N =>
    ∫ y, ratioPilot D η N (y : EuclideanSpace ℝ (Fin (D.n N))).ofLp ∂(multivariateGaussian 0 (D.S f N))
  have hrate : (fun N => AsymptoticStats.gridRate (d : ℝ) (D.h N)) = pilotRateH D := by
    funext N; rw [AsymptoticStats.gridRate_eq (Mo.design.h_pos N)]; rfl
  rw [← hrate]
  refine AsymptoticStats.gridPilot_condition_of_bound (U := fun N ω => ratioPilot D η N (ξ N ω).ofLp - EX N)
    (V := fun N => EX N - β) Mo.design.h_pos Mo.design.h_tendsto hd hβ hm ⟨hw1, hw2⟩
    (fun N ω => by ring) (GM.ratioPilot_centred_isBigOP Mo hη0 hη1 P ξ hξ) ⟨max C₂ 0 + C, ?_⟩
  filter_upwards [hC₂, hC] with N h1 h2
  have hMpos : 0 ≤ ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hX2 : 0 ≤ (D.h N * ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ)) ^ (2 * β) :=
    Real.rpow_nonneg (mul_nonneg (Mo.design.h_pos N).le (Nat.cast_nonneg _)) _
  change |EX N - ratioDet D f η N| ≤ C₂ * ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m) at h1
  change |ratioDet D f η N - β| ≤ C * (((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m) +
    (D.h N * ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ)) ^ (2 * β)) at h2
  calc |EX N - β| ≤ |EX N - ratioDet D f η N| + |ratioDet D f η N - β| := abs_sub_le _ _ _
    _ ≤ max C₂ 0 * (((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m) +
          (D.h N * ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ)) ^ (2 * β)) +
        C * (((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m) +
          (D.h N * ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ)) ^ (2 * β)) := by
        refine add_le_add (h1.trans ?_) h2
        calc C₂ * _ ≤ max C₂ 0 * ((⌊D.h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hMpos
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    _ = _ := by ring

/-- **Conclusion (4) of `Thm5b`** (exactly as stated there), under the deterministic bias bound for each `η` in the
window (input P2). -/
theorem thm5b_pilot_of_det {bβ eβ : ℝ → Fin (J + 1) → Freq d → ℝ}
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (hdet : ∀ η : ℝ, (d : ℝ) / (8 * β) < η → η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)) →
      ∃ C, ∀ᶠ N in atTop, |ratioDet D f η N - β| ≤
        C * ((Mpil D η N : ℝ) ^ (-min (gam1 γ γR) 2) + (D.h N * Mpil D η N) ^ (2 * β))) :
    ∀ η : ℝ, (d : ℝ) / (8 * β) < η → η < min (1 / 2) (1 - d / (4 * min (gam1 γ γR) 2)) →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        AsymptoticStats.IsLittleOP P atTop (fun N ω => ratioPilot D η N (ξ N ω).ofLp - β) (pilotRateH D) :=
  fun η h1 h2 _ _ P _ ξ hξ => GM.pilot_condition_of_det (D := withBasis D (bβ β)) Mo h1 h2 (hdet η h1 h2) P ξ hξ

end Microergodic.C5b
