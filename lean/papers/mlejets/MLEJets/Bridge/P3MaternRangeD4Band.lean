import MLEJets.Bridge.P3MaternRangeD4
import MLEJets.Bridge.P3MaternRangeSharp

/-!
# `cor:closedform`(a) for the Matérn range in `d = 4`: the band integral (`hdiff` discharged)

`supp/part3.tex`, proof of `M-cor:closedform`(a) (Section `sec:proofs-cor`): the spectral moment estimator of the
boundary coefficient uses the frequencies `1 ≤ |ω| ≤ cπ/h`, `0 < c < 1`; its variance is
`2(2π)^d/{|D|eff(χ)∫_{1≤|ω|≤cπ/h} s_J²}{1+o(1)}`, while `J̃_{h,JJ} = |D|/{2(2π)^d}∫_{C_h}s_J²`, and "the two integrals
differ by `O(1)`" (the regions differ by `|ω| ≤ 1` and by the shell between `cπ/h` and the boundary of `C_h`, on
which `s_J² ≤ C|ω|^{-d}`).

* `Jband`: `c_D/2 · ∫_{S_h} s_{h,2}²`, `S_h = {ω ∈ C_h : 1 ≤ |ω|₂² ≤ (cπ/h)²}` (the band integral, same normalisation
  as `J_{h,22}`).
* `abs_Jband_sub_J_le`: `|Jband_h − J_{h,22}| ≤ B` for every `n` (the paper's `O(1)` claim, with an explicit `B`).
* `closedform_a_d4_band`: `closedform_a_d4` with `hdiff` proved; the only remaining input is `hvar`, the spectral
  moment estimator's asymptotic variance `var_h·eff·Jband_h → 1` (Theorem 5(a) of Castruccio (2026), which the
  corollary assumes: "under the conditions under which the spectral moment estimator has a central limit theorem").

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge.MaternRange

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.MaternKernel
open MLEJets.Bridge GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

namespace RangeParams

/-- The band `S_h = {ω ∈ C_h : 1 ≤ |ω|₂² ≤ (cπ/h)²}` of the spectral moment estimator. -/
noncomputable def bandSet (P : RangeParams 4) (c : ℝ) (n : ℕ) : Set (Fin 4 → ℝ) :=
  gridCube (d := 4) (P.h n) 0 ∩ MaternKernel.sq ⁻¹' Icc 1 ((c * π / P.h n) ^ 2)

/-- The band integral `c_D/2 · ∫_{S_h} s_{h,2}²` (the spectral moment estimator's information, Whittle scale). -/
noncomputable def Jband (P : RangeParams 4) (cD c : ℝ) (n : ℕ) : ℝ :=
  cD / 2 * ∫ ω in P.bandSet c n, P.model.sym0 n 1 ω * P.model.sym0 n 1 ω

lemma continuous_sq4 : Continuous (MaternKernel.sq (d := 4)) := by unfold MaternKernel.sq; fun_prop

lemma bandSet_measurable (P : RangeParams 4) (c : ℝ) (n : ℕ) : MeasurableSet (P.bandSet c n) :=
  (gridCube_measurable _ _).inter (continuous_sq4.measurable measurableSet_Icc)

/-- Pointwise `s_{h,2}² ≤ p²(t₀+|ω|₂²)^{-2}` on the cell. -/
lemma sym1_sq_le_inv (P : RangeParams 4) (n : ℕ) {ω : Fin 4 → ℝ} (hω : ω ∈ gridCube (d := 4) (P.h n) 0) :
    P.model.sym0 n 1 ω * P.model.sym0 n 1 ω ≤ P.pw ^ 2 * ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2 := by
  rw [P.sym0_one, neg_mul_neg, ← _root_.sq]
  have h0 : 0 ≤ foldSum (P.h n) P.g0 ω / foldSum (P.h n) (P.fθ (P.ϑ0, 0)) ω :=
    div_nonneg (tsum_nonneg fun q => P.g0_nonneg _) (P.foldF_pos n ω).le
  rw [← mul_pow]
  exact pow_le_pow_left₀ h0 (P.sym1_le_inv n hω) 2

lemma sq_coord_le (ω : Fin 4 → ℝ) (i : Fin 4) : ω i ^ 2 ≤ MaternKernel.sq ω := by
  unfold MaternKernel.sq
  exact Finset.single_le_sum (f := fun j => ω j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- `{|ω|₂² < 1} ⊆ C_1`. -/
lemma lt_one_subset_cube : MaternKernel.sq (d := 4) ⁻¹' Iio 1 ⊆ gridCube (d := 4) 1 0 := by
  intro ω hω
  simp only [mem_preimage, mem_Iio] at hω
  have hp := pi_gt_three
  have hb : ∀ i, |ω i| < 1 := fun i => (sq_lt_one_iff_abs_lt_one _).1 ((sq_coord_le ω i).trans_lt hω)
  simp only [gridCube, mem_Icc, Pi.le_def, sub_zero, one_mul, div_one]
  exact ⟨fun i => by linarith [(abs_lt.1 (hb i)).1], fun i => by linarith [(abs_lt.1 (hb i)).2]⟩

/-- **The band and the cell integrals differ by `O(1)`** (`d = 4`, `0 < c < 1`): for every `n`,
`|Jband_h − J_{h,22}| ≤ c_D/2 · p²(I₁ + 4(π² log(((2π+1)/(cπ))²) + 17π²/2))`, `I₁ = ∫_{C_1}(t₀+|ω|₂²)^{-2}`. -/
theorem abs_Jband_sub_J_le (P : RangeParams 4) {cD c : ℝ} (hcD : 0 < cD) (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) :
    |P.Jband cD c n - P.model.Jmat cD n 1 1| ≤
      cD / 2 * (P.pw ^ 2 * ((∫ ω in gridCube (d := 4) 1 0, ((P.ϑ0.ofLp 1 + MaternKernel.sq ω)⁻¹) ^ 2) +
        4 * (π ^ 2 * Real.log (((2 * π + 1) / (c * π)) ^ 2) + 17 * π ^ 2 / 2))) := by
  have hhn := P.hh n
  have ht := P.t0_pos
  have hp := pi_pos
  set t := P.ϑ0.ofLp 1
  set Ch := gridCube (d := 4) (P.h n) 0
  set S := P.bandSet c n
  set f : (Fin 4 → ℝ) → ℝ := fun ω => P.model.sym0 n 1 ω * P.model.sym0 n 1 ω
  set r := c * π / P.h n
  set R := (2 * π + 1) / P.h n
  have hr : 0 < r := by positivity
  have hR : 0 < R := by positivity
  have hSC : S ⊆ Ch := inter_subset_left
  have hSm := P.bandSet_measurable c n
  have hfi := P.sym1_sq_integrableOn (d := 4) n
  have hJ : P.model.Jmat cD n 1 1 = cD / 2 * ∫ ω in Ch, f ω := rfl
  have hdiff : P.model.Jmat cD n 1 1 - P.Jband cD c n = cD / 2 * ∫ ω in Ch \ S, f ω := by
    rw [hJ, Jband, setIntegral_sdiff hSm hfi hSC]; ring
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => mul_self_nonneg _
  have hnn : 0 ≤ ∫ ω in Ch \ S, f ω := setIntegral_nonneg ((gridCube_measurable _ _).diff hSm) fun ω _ => hf0 ω
  rw [abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
  gcongr
  -- the two envelopes
  set φ : (Fin 4 → ℝ) → ℝ := fun ω => ((t + MaternKernel.sq ω)⁻¹) ^ 2
  set ψ : (Fin 4 → ℝ) → ℝ := fun ω => ((r ^ 2 + MaternKernel.sq ω)⁻¹) ^ 2
  have hsq := continuous_sq4
  have hφc : Continuous φ := ((continuous_const.add hsq).inv₀ fun ω => (baseT_pos ht ω).ne').pow 2
  have hψc : Continuous ψ := ((continuous_const.add hsq).inv₀ fun ω => (baseT_pos (pow_pos hr 2) ω).ne').pow 2
  set T := MaternKernel.sq (d := 4) ⁻¹' Iio 1
  have hTm : MeasurableSet T := hsq.measurable measurableSet_Iio
  have hDm : MeasurableSet (Ch \ S) := (gridCube_measurable _ _).diff hSm
  -- pointwise
  have hpt : ∀ ω ∈ Ch \ S, f ω ≤ P.pw ^ 2 * (T.indicator φ ω + 4 * ψ ω) := by
    intro ω hω
    refine (P.sym1_sq_le_inv n hω.1).trans ?_
    gcongr
    have hs0 : 0 ≤ MaternKernel.sq ω := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hψ0 : 0 ≤ ψ ω := sq_nonneg _
    by_cases hT : ω ∈ T
    · rw [indicator_of_mem hT]; linarith [show φ ω = ((t + MaternKernel.sq ω)⁻¹) ^ 2 from rfl]
    · rw [indicator_of_notMem hT, zero_add]
      have h1 : 1 ≤ MaternKernel.sq ω := by simpa [T] using hT
      have h2 : r ^ 2 < MaternKernel.sq ω := by
        by_contra hcon
        exact hω.2 ⟨hω.1, ⟨h1, le_of_not_gt hcon⟩⟩
      have hb : 0 < r ^ 2 + MaternKernel.sq ω := by positivity
      have hle : (t + MaternKernel.sq ω)⁻¹ ≤ 2 * (r ^ 2 + MaternKernel.sq ω)⁻¹ := by
        rw [inv_le_comm₀ (baseT_pos ht ω) (by positivity), mul_inv, inv_inv]
        nlinarith
      simp only [φ, ψ]
      have := pow_le_pow_left₀ (inv_nonneg.2 (baseT_pos ht ω).le) hle 2
      nlinarith
  have hφT : IntegrableOn (T.indicator φ) (Ch \ S) := by
    have : IntegrableOn φ (gridCube (d := 4) 1 0) := integrableOn_gridCube hφc _ _
    have h2 : IntegrableOn (T.indicator φ) (gridCube (d := 4) 1 0) := this.indicator hTm
    have h3 : (T.indicator φ) = (gridCube (d := 4) 1 0).indicator (T.indicator φ) := by
      rw [indicator_indicator, inter_eq_right.2 lt_one_subset_cube]
    rw [h3]
    exact (h2.integrable_indicator (gridCube_measurable _ _)).integrableOn
  have hψi : IntegrableOn ψ Ch := integrableOn_gridCube hψc _ _
  have hint : IntegrableOn (fun ω => P.pw ^ 2 * (T.indicator φ ω + 4 * ψ ω)) (Ch \ S) :=
    ((hφT.add ((hψi.mono_set sdiff_subset).const_mul 4)).const_mul _)
  refine (setIntegral_mono_on (hfi.mono_set sdiff_subset) hint hDm hpt).trans ?_
  rw [integral_const_mul, integral_add hφT ((hψi.mono_set sdiff_subset).const_mul 4), integral_const_mul]
  gcongr
  · -- the inner disc
    rw [setIntegral_indicator hTm]
    refine setIntegral_mono_set (integrableOn_gridCube hφc _ _)
      (Eventually.of_forall fun ω => sq_nonneg _) (Eventually.of_forall ?_)
    intro ω hω; exact lt_one_subset_cube hω.2
  · -- the outer shell
    have hψ0 : ∀ ω, 0 ≤ ψ ω := fun ω => sq_nonneg _
    have h1 : ∫ ω in Ch \ S, ψ ω ≤ ∫ ω in Ch, ψ ω :=
      setIntegral_mono_set hψi (Eventually.of_forall hψ0) (Eventually.of_forall sdiff_subset)
    have hRgt : 2 * π / P.h n < R := by simp only [R]; rw [div_lt_div_iff_of_pos_right hhn]; linarith
    have h2 := integral_cube_le_ball (P.h n) (r ^ 2) R hhn (by positivity) hRgt
    have hrR : r ^ 2 ≤ R ^ 2 := by
      have : r ≤ R := by
        simp only [r, R]; rw [div_le_div_iff_of_pos_right hhn]; nlinarith
      exact pow_le_pow_left₀ hr.le this 2
    have h3 := (abs_le.1 (GaussianLean.abs_integral_ball_four_sub_log_le (pow_pos hr 2) hR hrR)).2
    have hlog : R ^ 2 / r ^ 2 = ((2 * π + 1) / (c * π)) ^ 2 := by
      simp only [R, r]; field_simp
    rw [hlog] at h3
    linarith

/-- **`cor:closedform`(a), Matérn range, `d = 4`, with the band integral**: the spectral moment estimator uses the
band `1 ≤ |ω| ≤ cπ/h` (`0 < c < 1`); if its variance is `{eff·Jband_h}⁻¹{1+o(1)}` (its central limit theorem,
Theorem 5(a) of Castruccio (2026), assumed by the corollary), then `bound/variance → eff`: the taper is the only
loss. `hdiff` of `closedform_a_d4` is proved (`abs_Jband_sub_J_le`). -/
theorem closedform_a_d4_band (P : RangeParams 4) {cD c : ℝ} (hcD : 0 < cD) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto P.h atTop (𝓝 0)) {var : ℕ → ℝ} {eff : ℝ} (heff : 0 < eff)
    (hvar : Tendsto (fun n => var n * (eff * P.Jband cD c n)) atTop (𝓝 1)) :
    Tendsto (fun n => (P.model.withJNorm cD).Δ n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 / var n) atTop
      (𝓝 eff) :=
  P.closedform_a_d4 hcD hh0 heff hvar (P.abs_Jband_sub_J_le hcD hc0 hc1)

/-- `Jband_h / J_{h,22} → 1` (the band loses only `O(1)` of an information growing like `log(1/h)`). -/
theorem Jband_div_J_tendsto (P : RangeParams 4) {cD c : ℝ} (hcD : 0 < cD) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto P.h atTop (𝓝 0)) :
    Tendsto (fun n => P.Jband cD c n / P.model.Jmat cD n 1 1) atTop (𝓝 1) := by
  have hJ := P.J11_tendsto_atTop hcD hh0
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, |P.Jband cD c n - P.model.Jmat cD n 1 1| ≤ B := ⟨_, P.abs_Jband_sub_J_le hcD hc0 hc1⟩
  have h1 : Tendsto (fun n => (P.Jband cD c n - P.model.Jmat cD n 1 1) / P.model.Jmat cD n 1 1) atTop (𝓝 0) := by
    have hb : ∀ᶠ n in atTop, ‖(P.Jband cD c n - P.model.Jmat cD n 1 1) / P.model.Jmat cD n 1 1‖ ≤
        B * (P.model.Jmat cD n 1 1)⁻¹ := by
      filter_upwards [hJ.eventually_gt_atTop 0] with n hn
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hB n) (inv_nonneg.mpr hn.le)
    exact squeeze_zero_norm' hb (by simpa using hJ.inv_tendsto_atTop.const_mul B)
  have := h1.add_const 1
  simp only [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hJ.eventually_gt_atTop 0] with n hn
  field_simp; ring

/-- **`cor:closedform`(a) with `cor:matern`(b), explicit (`d = 4`)**: with `c_D = |D̄|/(2π)⁴`, if the spectral moment
estimator's variance is `{eff·Jband_h}⁻¹{1+o(1)}` (its CLT), then it equals `16π²/{|D̄|β²eff·log(1/h)}{1+o(1)}`
(`β = p = ν + 2`): the bound of `cor:matern`(b) inflated by the factor `1/eff`. -/
theorem closedform_a_d4_explicit (P : RangeParams 4) {V c : ℝ} (hV : 0 < V) (hc0 : 0 < c) (hc1 : c < 1)
    (hh0 : Tendsto P.h atTop (𝓝 0)) {var : ℕ → ℝ} {eff : ℝ}
    (hvar : Tendsto (fun n => var n * (eff * P.Jband (V / (2 * π) ^ 4) c n)) atTop (𝓝 1)) :
    Tendsto (fun n => var n * (eff * (V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2)))) atTop (𝓝 1) := by
  have hcD : 0 < V / (2 * π) ^ 4 := by positivity
  set cD := V / (2 * π) ^ 4
  have hJ := P.J11_tendsto_atTop hcD hh0
  have hs := J11_sharp_paper P hV hh0
  have hb := P.Jband_div_J_tendsto hcD hc0 hc1 hh0
  have hq : Tendsto (fun n => (P.Jband cD c n / P.model.Jmat cD n 1 1) *
      (P.model.Jmat cD n 1 1 / (V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2)))) atTop (𝓝 1) := by
    simpa using hb.mul hs
  have := hvar.div hq one_ne_zero
  simp only [div_one] at this
  refine this.congr' ?_
  filter_upwards [hJ.eventually_gt_atTop 0, hq.eventually (isOpen_ne.mem_nhds one_ne_zero)] with n hn hqn
  have hJb : P.Jband cD c n ≠ 0 := by
    intro h0; apply hqn; rw [h0, zero_div, zero_mul]
  have hS : V * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2) ≠ 0 := by
    intro h0; apply hqn; rw [h0, div_zero, mul_zero]
  have hJn : P.model.Jmat cD n 1 1 ≠ 0 := hn.ne'
  simp only [Pi.div_apply]
  field_simp

end RangeParams

end MLEJets.Bridge.MaternRange
