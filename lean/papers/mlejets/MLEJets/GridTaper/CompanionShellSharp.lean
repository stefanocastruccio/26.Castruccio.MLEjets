import MLEJets.GridTaper.CompanionShellBump
/-!

* `rampCut a δ t = max 0 (min 1 ((t - a)/δ))`, `cutDir`: radial ramp times the angular weight `w(û)`;
* `continuous_radial_dir`: `u ↦ g(|u|) w(û)` is continuous if `g` is continuous and vanishes near `0`;
* **`tendsto_shellSum`**: for `w` continuous on the sphere,
  `∑_{k ∈ 𝒦, R/2 < |k| ≤ R} |k|^{-d} w(k̂) → (L/2π)^d ∫_{|u| ≤ 1} |u|^{-d} 1_{|u|>1/2} w(û) du`
  (sandwich between the ramps `cutDir (1/2) δ` and `cutDir (1/2 - δ) δ`, `shellSum_lower/upper`,
  dominated convergence as `δ → 0`).
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

noncomputable section

namespace Microergodic

variable {d : ℕ} {L K₀ : ℝ}

/-- Radial ramp `0` for `t ≤ a`, `1` for `t ≥ a + δ`. -/
def rampCut (a δ t : ℝ) : ℝ := max 0 (min 1 ((t - a) / δ))

lemma rampCut_cont (a δ : ℝ) : Continuous (rampCut a δ) := by
  unfold rampCut; fun_prop

lemma rampCut_nonneg (a δ t : ℝ) : 0 ≤ rampCut a δ t := le_max_left _ _

lemma rampCut_le_one (a δ t : ℝ) : rampCut a δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma rampCut_of_le {a δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) : rampCut a δ t = 0 := by
  unfold rampCut
  have : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  exact le_antisymm (max_le le_rfl ((min_le_right _ _).trans this)) (le_max_left _ _)

lemma rampCut_of_ge {a δ t : ℝ} (hδ : 0 < δ) (ht : a + δ ≤ t) : rampCut a δ t = 1 := by
  unfold rampCut
  have : 1 ≤ (t - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

/-- `u ↦ g(|u|) w(û)` is continuous when `g` is continuous and vanishes on `[0, ρ]`. -/
lemma continuous_radial_dir {g : ℝ → ℝ} (hg : Continuous g) {ρ : ℝ} (hρ : 0 < ρ)
    (hg0 : ∀ t, t ≤ ρ → g t = 0) {w : Freq d → ℝ} (hw : ContinuousOn w (sphere 0 1)) :
    Continuous (fun u : Freq d => g ‖u‖ * w (‖u‖⁻¹ • u)) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    have h0 : (fun u : Freq d => g ‖u‖ * w (‖u‖⁻¹ • u)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : Freq d) hρ] with v hv
      rw [mem_ball_zero_iff] at hv
      rw [hg0 _ hv.le, zero_mul]
    have hz : g ‖(0 : Freq d)‖ * w (‖(0 : Freq d)‖⁻¹ • 0) = 0 := by
      rw [norm_zero, hg0 0 hρ.le, zero_mul]
    unfold ContinuousAt
    rw [show (fun u : Freq d => g ‖u‖ * w (‖u‖⁻¹ • u)) 0 = 0 from hz]
    exact tendsto_const_nhds.congr' h0.symm
  · have hn : ContinuousAt (fun u : Freq d => ‖u‖⁻¹ • u) u :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hu)).smul continuousAt_id
    have hmaps : Set.MapsTo (fun u : Freq d => ‖u‖⁻¹ • u) ({0}ᶜ : Set (Freq d)) (sphere 0 1) :=
      fun v hv => normalize_mem_sphere hv
    have hw' : ContinuousWithinAt (fun u => w (‖u‖⁻¹ • u)) ({0}ᶜ : Set (Freq d)) u :=
      ContinuousWithinAt.comp (g := w) (f := fun u : Freq d => ‖u‖⁻¹ • u)
        (hw _ (normalize_mem_sphere hu)) hn.continuousWithinAt hmaps
    exact (hg.comp continuous_norm).continuousAt.mul (hw'.continuousAt (compl_singleton_mem_nhds hu))

/-- Dominated convergence for radial profiles `g_n(|u|)` with values in `[0,1]`, vanishing on `[0,1/4]`, and
converging off the sphere `|u| = 1/2` to `1_{t > 1/2}`. -/
lemma tendsto_int_radial (hd : 0 < d) {w : Freq d → ℝ} (hw : ContinuousOn w (sphere 0 1))
    {Mw : ℝ} (hMw0 : 0 ≤ Mw) (hMw : ∀ y ∈ sphere (0 : Freq d) 1, |w y| ≤ Mw) {g : ℕ → ℝ → ℝ} (hgc : ∀ n, Continuous (g n))
    (hg01 : ∀ n t, 0 ≤ g n t ∧ g n t ≤ 1) (hg0 : ∀ n t, t ≤ 1 / 4 → g n t = 0)
    (hlim : ∀ t, t ≠ 1 / 2 → Tendsto (fun n => g n t) atTop (𝓝 (if 1 / 2 < t then 1 else 0))) :
    Tendsto (fun n => ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-(d : ℝ)) * (g n ‖u‖ * w (‖u‖⁻¹ • u)))
      atTop (𝓝 (∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * w (‖u‖⁻¹ • u)))) := by
  have := nontrivial_freq' hd
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 / 4 : ℝ) ^ (-(d : ℝ)) * Mw) (fun n => ?_)
    ?_ (fun n => ?_) ?_
  · exact ((measurable_norm.pow_const _).mul
      (continuous_radial_dir (hgc n) hq (hg0 n) hw).measurable).aestronglyMeasurable
  · exact integrableOn_const measure_closedBall_lt_top.ne
  · refine Eventually.of_forall fun u => ?_
    by_cases hu : ‖u‖ ≤ 1 / 4
    · rw [hg0 n _ hu, zero_mul, mul_zero, norm_zero]
      positivity
    · push Not at hu
      have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
      have hp : 0 ≤ ‖u‖ ^ (-(d : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp, abs_mul, abs_of_nonneg (hg01 n _).1]
      refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hq hu.le (by simp)) ?_
        (mul_nonneg (hg01 n _).1 (abs_nonneg _)) (by positivity)
      calc g n ‖u‖ * |w (‖u‖⁻¹ • u)| ≤ 1 * Mw :=
            mul_le_mul (hg01 n _).2 (hMw _ (normalize_mem_sphere hu0)) (abs_nonneg _) zero_le_one
        _ = Mw := one_mul _
  · have hs : (volume : Measure (Freq d)) (sphere 0 (1 / 2)) = 0 := Measure.addHaar_sphere volume _ _
    have hae : ∀ᵐ u ∂(volume : Measure (Freq d)), u ∉ sphere (0 : Freq d) (1 / 2) :=
      measure_eq_zero_iff_ae_notMem.1 hs
    filter_upwards [ae_restrict_of_ae hae] with u hu
    rw [mem_sphere_zero_iff_norm] at hu
    exact ((hlim _ hu).mul_const _).const_mul _

lemma radial_dir_bound {g : ℝ → ℝ} (hg01 : ∀ t, 0 ≤ g t ∧ g t ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hg0 : ∀ t, t ≤ ρ → g t = 0) {w : Freq d → ℝ} {Mw : ℝ} (hMw0 : 0 ≤ Mw)
    (hMw : ∀ y ∈ sphere (0 : Freq d) 1, |w y| ≤ Mw) (u : Freq d) : |g ‖u‖ * w (‖u‖⁻¹ • u)| ≤ Mw := by
  by_cases hu : u = 0
  · rw [hu, norm_zero, hg0 0 hρ.le, zero_mul, abs_zero]; exact hMw0
  · rw [abs_mul, abs_of_nonneg (hg01 _).1]
    calc g ‖u‖ * |w (‖u‖⁻¹ • u)| ≤ 1 * Mw :=
          mul_le_mul (hg01 _).2 (hMw _ (normalize_mem_sphere hu)) (abs_nonneg _) zero_le_one
      _ = Mw := one_mul _

/-- **Sharp dyadic shell, Riemann limit**: for `w ≥ 0` continuous on the unit sphere,
`∑_{k ∈ 𝒦, R/2 < |k| ≤ R} |k|^{-d} w(k̂) → (L/2π)^d ∫_{|u| ≤ 1} |u|^{-d} 1_{|u| > 1/2} w(û) du`. -/
theorem tendsto_shellSum (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ} (hRp : ∀ N, 0 < R N)
    (hRt : Tendsto R atTop atTop) {w : Freq d → ℝ} (hwc : ContinuousOn w (sphere 0 1))
    (hw0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ w y) :
    Tendsto (fun N => shellSum d L K₀ (R N) w) atTop
      (𝓝 ((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1,
        ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * w (‖u‖⁻¹ • u)))) := by
  obtain ⟨Mw, hMw'⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn hwc
  have hMw : ∀ y ∈ sphere (0 : Freq d) 1, |w y| ≤ Mw := fun y hy => by
    have := hMw' y hy; rwa [Real.norm_eq_abs] at this
  have := nontrivial_freq' hd
  obtain ⟨y₀, hy₀⟩ : (sphere (0 : Freq d) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hMw0 : 0 ≤ Mw := (abs_nonneg _).trans (hMw y₀ hy₀)
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  set δ : ℕ → ℝ := fun n => 1 / 4 * (1 / ((n : ℝ) + 1))
  have hδp : ∀ n, 0 < δ n := fun n => by simp only [δ]; positivity
  have hδq : ∀ n, δ n ≤ 1 / 4 := fun n => by
    simp only [δ]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    nlinarith
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)
    rwa [mul_zero] at this
  set gl : ℕ → ℝ → ℝ := fun n => rampCut (1 / 2) (δ n)
  set gu : ℕ → ℝ → ℝ := fun n => rampCut (1 / 2 - δ n) (δ n)
  have hgl01 : ∀ n t, 0 ≤ gl n t ∧ gl n t ≤ 1 := fun n t => ⟨rampCut_nonneg _ _ _, rampCut_le_one _ _ _⟩
  have hgu01 : ∀ n t, 0 ≤ gu n t ∧ gu n t ≤ 1 := fun n t => ⟨rampCut_nonneg _ _ _, rampCut_le_one _ _ _⟩
  have hgl0 : ∀ n t, t ≤ 1 / 4 → gl n t = 0 := fun n t ht => rampCut_of_le (hδp n) (by linarith)
  have hgu0 : ∀ n t, t ≤ 1 / 4 → gu n t = 0 := fun n t ht => rampCut_of_le (hδp n) (by linarith [hδq n])
  have hgl_half : ∀ n t, t ≤ 1 / 2 → gl n t = 0 := fun n t ht => rampCut_of_le (hδp n) ht
  have hgu_one : ∀ n t, 1 / 2 ≤ t → gu n t = 1 := fun n t ht => rampCut_of_ge (hδp n) (by linarith)
  have hgl_lim : ∀ t, t ≠ 1 / 2 → Tendsto (fun n => gl n t) atTop (𝓝 (if 1 / 2 < t then 1 else 0)) := by
    intro t ht
    split_ifs with h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδt.eventually (gt_mem_nhds (sub_pos.2 h))] with n hn
      exact (rampCut_of_ge (hδp n) (by linarith)).symm
    · push Not at h
      exact tendsto_const_nhds.congr fun n => (hgl_half n t h).symm
  have hgu_lim : ∀ t, t ≠ 1 / 2 → Tendsto (fun n => gu n t) atTop (𝓝 (if 1 / 2 < t then 1 else 0)) := by
    intro t ht
    split_ifs with h
    · exact tendsto_const_nhds.congr fun n => (hgu_one n t h.le).symm
    · push Not at h
      have h' : t < 1 / 2 := lt_of_le_of_ne h ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδt.eventually (gt_mem_nhds (sub_pos.2 h'))] with n hn
      exact (rampCut_of_le (hδp n) (by linarith)).symm
  have hIl := (tendsto_int_radial hd hwc hMw0 hMw (fun n => rampCut_cont _ _) hgl01 hgl0
    hgl_lim).const_mul ((L / (2 * π)) ^ d)
  have hIu := (tendsto_int_radial hd hwc hMw0 hMw (fun n => rampCut_cont _ _) hgu01 hgu0
    hgu_lim).const_mul ((L / (2 * π)) ^ d)
  have hwn : ∀ u : Freq d, 1 / 2 < ‖u‖ → 0 ≤ w (‖u‖⁻¹ • u) := fun u hu =>
    hw0 _ (normalize_mem_sphere (by intro h; rw [h, norm_zero] at hu; linarith))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨n, hn⟩ := (hIl.eventually (lt_mem_nhds ha)).exists
    have hlow := shellSum_lower hd hL hK hRp hRt (w := w) (ψ := fun u => gl n ‖u‖ * w (‖u‖⁻¹ • u))
      (continuous_radial_dir (rampCut_cont _ _) hq (hgl0 n) hwc) hMw0 hq
      (radial_dir_bound (hgl01 n) hq (hgl0 n) hMw0 hMw) (fun u hu => by rw [hgl0 n _ hu, zero_mul])
      (fun u hu => by rw [hgl_half n _ hu, zero_mul])
      (fun u hu _ => by
        calc gl n ‖u‖ * w (‖u‖⁻¹ • u) ≤ 1 * w (‖u‖⁻¹ • u) :=
              mul_le_mul_of_nonneg_right (hgl01 n _).2 (hwn u hu)
          _ = _ := one_mul _) (sub_pos.2 hn)
    filter_upwards [hlow] with N hN
    linarith
  · obtain ⟨n, hn⟩ := (hIu.eventually (gt_mem_nhds hb)).exists
    have hup := shellSum_upper hd hL hK hRp hRt (w := w) (φ := fun u => gu n ‖u‖ * w (‖u‖⁻¹ • u))
      (continuous_radial_dir (rampCut_cont _ _) hq (hgu0 n) hwc) hMw0 hq
      (radial_dir_bound (hgu01 n) hq (hgu0 n) hMw0 hMw) (fun u hu => by rw [hgu0 n _ hu, zero_mul])
      (fun u => by
        by_cases hu : u = 0
        · rw [hu, norm_zero, hgu0 n 0 (by norm_num), zero_mul]
        · exact mul_nonneg (hgu01 n _).1 (hw0 _ (normalize_mem_sphere hu)))
      (fun u hu _ => by rw [hgu_one n _ hu.le, one_mul]) (sub_pos.2 hn)
    filter_upwards [hup] with N hN
    linarith

end Microergodic
