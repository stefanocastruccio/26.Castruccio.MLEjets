import MLEJets.GridTaper.CompanionRiemannJ
/-!
# Companion `thm:grid`(a), boundary case `γ_J = d/2`: logarithmic lower bounds by dyadic shells
(companion paper: `appendix.tex`, Section `app:grid`, "Riemann sums", the case `γ_j = d/2`:
`∑_{k∈𝒦_N}|k|^{-d} g_j(hk)² ≍ log(1/h)`)

General lattice lemmas (any continuous, even, nonnegative angular weight `w` that is positive somewhere):
* `continuous_bump_dir`: `u ↦ annBump(1/2,1)(u) w(u/|u|)` is continuous;
* `shell_lower`: one dyadic shell carries `∑_{r/2<|k|<r} |k|^{-d} w(k̂) ≥ c` for all `r ≥ r₀`
  (Riemann sums `tendsto_main_sum` along any sequence `r_n → ∞`);
* `dyadic_lower`: `∑_{a ≤ |k| ≤ b} |k|^{-d} w(k̂) ≥ c (log₂(b/a) - 1)` for `r₀ ≤ a ≤ b`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d : ℕ}

lemma normalize_smul {t : ℝ} (ht : 0 < t) (v : Freq d) : ‖t • v‖⁻¹ • (t • v) = ‖v‖⁻¹ • v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv]
  congr 1; field_simp

lemma annBump_half_zero_of_lt {u : Freq d} (hu : ‖u‖ < 1 / 2) : annBump (1 / 2) 1 u = 0 := by
  refine le_antisymm (not_lt.1 fun hp => ?_) (annBump_nonneg _ _ _)
  have := ((annBump_pos_iff u).1 hp).1; linarith

lemma continuous_bump_dir {w : Freq d → ℝ} (hw : ContinuousOn w (sphere 0 1)) :
    Continuous (fun u : Freq d => annBump (1 / 2) 1 u * w (‖u‖⁻¹ • u)) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have h0 : (fun u : Freq d => annBump (1 / 2) 1 u * w (‖u‖⁻¹ • u)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : Freq d) (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
      rw [mem_ball_zero_iff] at hv
      rw [annBump_half_zero_of_lt hv, zero_mul]
    have hz : annBump (d := d) (1 / 2) 1 0 * w (‖(0 : Freq d)‖⁻¹ • 0) = 0 := by
      rw [annBump_half_zero_of_lt (by norm_num), zero_mul]
    unfold ContinuousAt
    rw [show (fun u : Freq d => annBump (1 / 2) 1 u * w (‖u‖⁻¹ • u)) 0 = 0 from hz]
    exact tendsto_const_nhds.congr' h0.symm
  · have hn : ContinuousAt (fun u : Freq d => ‖u‖⁻¹ • u) u :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hu)).smul continuousAt_id
    have hmaps : Set.MapsTo (fun u : Freq d => ‖u‖⁻¹ • u) ({0}ᶜ : Set (Freq d)) (sphere 0 1) :=
      fun v hv => normalize_mem_sphere hv
    have hw' : ContinuousWithinAt (fun u => w (‖u‖⁻¹ • u)) ({0}ᶜ : Set (Freq d)) u :=
      ContinuousWithinAt.comp (g := w) (f := fun u : Freq d => ‖u‖⁻¹ • u)
        (hw _ (normalize_mem_sphere hu)) hn.continuousWithinAt hmaps
    exact (annBump_cont _ _).continuousAt.mul (hw'.continuousAt (compl_singleton_mem_nhds hu))

variable {L K₀ : ℝ}

/-- **One dyadic shell**: `∑_{k ∈ 𝒦_r, r/2<|k|<r} |k|^{-d} w(k̂) ≥ c` for all `r ≥ r₀`. -/
theorem shell_lower (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {w : Freq d → ℝ}
    (hwc : ContinuousOn w (sphere 0 1)) (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y) (hwe : ∀ y, w (-y) = w y)
    {y₀ : Freq d} (hy₀ : y₀ ∈ sphere (0 : Freq d) 1) (hwy : 0 < w y₀) :
    ∃ c > 0, ∃ r₀ > 0, ∀ r ≥ r₀, c ≤ ∑ k ∈ (GaussianLean.freqSet d L K₀ r).filter
      (fun k => r / 2 < ‖freqPt L k‖ ∧ ‖freqPt L k‖ < r), ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k) := by
  classical
  set φ : Freq d → ℝ := fun u => annBump (1 / 2) 1 u * w (‖u‖⁻¹ • u)
  have hφc : Continuous φ := continuous_bump_dir hwc
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => by
    by_cases hu : u = 0
    · simp only [φ]; rw [annBump_half_zero_of_lt (by rw [hu]; norm_num), zero_mul]
    · exact mul_nonneg (annBump_nonneg _ _ _) (hw0 _ (normalize_mem_sphere hu))
  obtain ⟨Mw, hMw⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn hwc
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw y₀ hy₀)
  have hφb : ∀ u, |φ u| ≤ Mw := fun u => by
    by_cases hu : u = 0
    · simp only [φ]; rw [annBump_half_zero_of_lt (by rw [hu]; norm_num), zero_mul, abs_zero]; exact hMw0
    · rw [abs_of_nonneg (hφ0 u)]
      calc φ u ≤ 1 * w (‖u‖⁻¹ • u) :=
            mul_le_mul_of_nonneg_right (annBump_le le_rfl u) (hw0 _ (normalize_mem_sphere hu))
        _ ≤ Mw := by rw [one_mul]; exact (le_abs_self _).trans (hMw _ (normalize_mem_sphere hu))
  have hsupp : ∀ u : Freq d, 1 ≤ ‖u‖ → φ u = 0 := fun u hu => by
    simp only [φ]; rw [annBump_eq_zero_of hu, zero_mul]
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Freq d) 1) fun u hu => by
      rw [mem_closedBall, dist_zero_right, not_le] at hu
      exact hsupp u hu.le
  have hy1 : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.1 hy₀
  have hV' : 0 < ∫ u, φ u := by
    refine hφc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs hφ0 (x := (3 / 4 : ℝ) • y₀) (ne_of_gt ?_)
    have hn : ‖(3 / 4 : ℝ) • y₀‖ = 3 / 4 := by rw [norm_smul, hy1]; norm_num
    simp only [φ]
    rw [normalize_smul (by norm_num) y₀, hy1, inv_one, one_smul]
    refine mul_pos ((annBump_pos_iff _).2 ⟨by rw [hn]; norm_num, by rw [hn]; norm_num⟩) hwy
  set V := (L / (2 * π)) ^ d * ∫ u, φ u
  have hV : 0 < V := mul_pos (by positivity) hV'
  refine ⟨V / 8, by positivity, ?_⟩
  by_contra hcon
  push Not at hcon
  have hex : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) + 1 ≤ r ∧ ∑ k ∈ (GaussianLean.freqSet d L K₀ r).filter
      (fun k => r / 2 < ‖freqPt L k‖ ∧ ‖freqPt L k‖ < r),
        ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k) < V / 8 := by
    intro n
    obtain ⟨r, hr, hlt⟩ := hcon ((n : ℝ) + 1) (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨r, hr, hlt⟩
  choose R hR1 hRs using hex
  have hRp : ∀ N, 0 < R N := fun N => by linarith [hR1 N, (N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun N => le_trans (by linarith) (hR1 N)) tendsto_natCast_atTop_atTop
  have hcc : π⁻¹ < 2 * π⁻¹ := by have := Real.pi_pos; nlinarith [inv_pos.2 this]
  have hT := tendsto_main_sum (d := d) hL hK (inv_pos.2 Real.pi_pos) hcc hd (s := 0) le_rfl
    (by exact_mod_cast hd) (φ := φ) (A := Mw) hMw0 hφc.continuousOn (fun u _ => hφb u)
    (h := fun N => (R N)⁻¹) (fun N => inv_pos.2 (hRp N)) (tendsto_inv_atTop_zero.comp hRt)
  have e : ∫ u in closedBall (0 : Freq d) (π⁻¹ * π), ‖u‖ ^ (-(0 : ℝ)) * φ u = ∫ u, φ u := by
    rw [inv_mul_cancel₀ Real.pi_ne_zero]
    simp only [neg_zero, Real.rpow_zero, one_mul]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hu
    exact hsupp u hu.le
  rw [e] at hT
  obtain ⟨N, hN⟩ := (hT.eventually (lt_mem_nhds (half_lt_self hV))).exists
  have hRN := hRp N
  have hrad : π⁻¹ * π / (R N)⁻¹ = R N := by rw [inv_mul_cancel₀ Real.pi_ne_zero, one_div, inv_inv]
  simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, hrad] at hN
  have hhalf := sum_freqSet_half (d := d) hL hK (R := R N) (F := fun m => φ ((R N)⁻¹ • freqPt L m))
    (fun m => by simp only [φ, annBump, freqPt_neg, smul_neg, norm_neg, hwe])
  have hcount : ∑ m ∈ GaussianLean.freqSet d L K₀ (R N), φ ((R N)⁻¹ • freqPt L m) ≤
      R N ^ d * ∑ k ∈ (GaussianLean.freqSet d L K₀ (R N)).filter
        (fun k => R N / 2 < ‖freqPt L k‖ ∧ ‖freqPt L k‖ < R N),
          ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun m _ => ?_
    have hn : ‖(R N)⁻¹ • freqPt L m‖ = ‖freqPt L m‖ / R N := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hRN).le, inv_mul_eq_div]
    split_ifs with h
    · have hm0 : freqPt L m ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h; linarith [h.1]
      have hmp : 0 < ‖freqPt L m‖ := norm_pos_iff.2 hm0
      have hw := hw0 _ (normalize_mem_sphere hm0)
      simp only [φ]
      rw [normalize_smul (inv_pos.2 hRN)]
      have h1 : 1 ≤ R N ^ d * ‖freqPt L m‖ ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg hmp.le, Real.rpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hmp.le h.2.le d
      calc annBump (1 / 2) 1 ((R N)⁻¹ • freqPt L m) * w (‖freqPt L m‖⁻¹ • freqPt L m)
          ≤ 1 * w (‖freqPt L m‖⁻¹ • freqPt L m) := mul_le_mul_of_nonneg_right (annBump_le le_rfl _) hw
        _ ≤ (R N ^ d * ‖freqPt L m‖ ^ (-(d : ℝ))) * w (‖freqPt L m‖⁻¹ • freqPt L m) :=
          mul_le_mul_of_nonneg_right h1 hw
        _ = _ := by ring
    · refine le_of_eq ?_
      simp only [φ]
      rw [show annBump (1 / 2) 1 ((R N)⁻¹ • freqPt L m) = 0 from
        le_antisymm (not_lt.1 fun hp => h ?_) (annBump_nonneg _ _ _), zero_mul]
      rw [annBump_pos_iff, hn, lt_div_iff₀ hRN, div_lt_iff₀ hRN] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hRd : 0 < R N ^ d := by positivity
  have hRd' : (R N)⁻¹ ^ ((d : ℝ)) = (R N ^ d)⁻¹ := by
    rw [Real.inv_rpow hRN.le, Real.rpow_natCast]
  rw [hRd'] at hN
  have h2 : V / 2 * R N ^ d < ∑ m ∈ fullSet d L K₀ (R N), φ ((R N)⁻¹ • freqPt L m) := by
    have := mul_lt_mul_of_pos_left hN hRd
    rwa [← mul_assoc, mul_inv_cancel₀ hRd.ne', one_mul, mul_comm] at this
  rw [hhalf] at hcount
  have h3 := hRs N
  nlinarith

/-- **Dyadic shells**: `M` disjoint shells inside `{a ≤ |k| ≤ b}` (`a 2^M ≤ b`) carry `≥ cM`. -/
theorem dyadic_lower (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {w : Freq d → ℝ}
    (hwc : ContinuousOn w (sphere 0 1)) (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y) (hwe : ∀ y, w (-y) = w y)
    {y₀ : Freq d} (hy₀ : y₀ ∈ sphere (0 : Freq d) 1) (hwy : 0 < w y₀) :
    ∃ c > 0, ∃ r₀ > 0, ∀ a b : ℝ, r₀ ≤ a → ∀ M : ℕ, a * 2 ^ M ≤ b →
      c * M ≤ ∑ k ∈ (GaussianLean.freqSet d L K₀ b).filter (fun k => a ≤ ‖freqPt L k‖),
        ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k) := by
  classical
  obtain ⟨c, hc, r₀, hr₀, hsh⟩ := shell_lower hd hL hK hwc hw0 hwe hy₀ hwy
  refine ⟨c, hc, r₀, hr₀, fun a b ha M hM => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le hr₀ ha
  set F : (Fin d → ℤ) → ℝ := fun k => ‖freqPt L k‖ ^ (-(d : ℝ)) * w (‖freqPt L k‖⁻¹ • freqPt L k)
  set sh : ℕ → Finset (Fin d → ℤ) := fun m => (GaussianLean.freqSet d L K₀ (a * 2 ^ (m + 1))).filter
    (fun k => a * 2 ^ (m + 1) / 2 < ‖freqPt L k‖ ∧ ‖freqPt L k‖ < a * 2 ^ (m + 1))
  have hF0 : ∀ k ∈ GaussianLean.freqSet d L K₀ b, 0 ≤ F k := fun k hk => by
    rw [GaussianLean.mem_freqSet hL] at hk
    have hk0 : freqPt L k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hK hk.2.1)
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 _ (normalize_mem_sphere hk0))
  have hsub : (Finset.range M).biUnion sh ⊆ (GaussianLean.freqSet d L K₀ b).filter (fun k => a ≤ ‖freqPt L k‖) := by
    intro k hk
    simp only [Finset.mem_biUnion, Finset.mem_range, sh, Finset.mem_filter, GaussianLean.mem_freqSet hL] at hk
    obtain ⟨m, hm, ⟨hlex, hK0, -⟩, h1, h2⟩ := hk
    have hpow : (2 : ℝ) ^ (m + 1) ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hm
    have hpow1 : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [Finset.mem_filter, GaussianLean.mem_freqSet hL]
    refine ⟨⟨hlex, hK0, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M)) sh := by
    intro m _ m' _ hmm'
    refine Finset.disjoint_left.2 fun k hk hk' => ?_
    simp only [sh, Finset.mem_filter] at hk hk'
    rcases lt_or_gt_of_ne hmm' with h | h
    · have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ m' := pow_le_pow_right₀ (by norm_num) h
      have e : a * 2 ^ (m' + 1) / 2 = a * 2 ^ m' := by rw [pow_succ]; ring
      linarith [hk.2.2, hk'.2.1, mul_le_mul_of_nonneg_left this ha0.le]
    · have : (2 : ℝ) ^ (m' + 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
      have e : a * 2 ^ (m + 1) / 2 = a * 2 ^ m := by rw [pow_succ]; ring
      linarith [hk'.2.2, hk.2.1, mul_le_mul_of_nonneg_left this ha0.le]
  calc c * M = ∑ m ∈ Finset.range M, c := by simp [mul_comm]
    _ ≤ ∑ m ∈ Finset.range M, ∑ k ∈ sh m, F k := by
        refine Finset.sum_le_sum fun m _ => hsh _ ?_
        have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
        nlinarith
    _ = ∑ k ∈ (Finset.range M).biUnion sh, F k := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hF0 k (Finset.mem_filter.1 hk).1

end Microergodic
