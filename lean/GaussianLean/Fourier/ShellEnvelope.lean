import GaussianLean.Fourier.ChristoffelRate
import GaussianLean.Fourier.ChristoffelPeriodic
import GaussianLean.Lattice.BoxCells

/-!
# The envelope `m_γ` on the cell `C_h`: shell and total masses

Paper: `supp/notation.tex` (`m_γ(ω) = (1+|ω|)^{-γ}` on `C_h`), used in the proof of `prop:nuisbias`(b)
(`supp/part3.tex`): "`m_{γ'} ≤ Ch^{γ'}` there, the volume is `O(δh^{-d})`, and `∫_{C_h} m_{γ'} ≥ ch^{γ'-d}`".

* `menv γ ω = (1+|ω|)^{-γ}`; `menv_le_one`, `menv_nonneg`, `continuous_menv`;
* `volume_Ch_sdiff_Chd_le`: `vol(C_h \ C_h^δ) ≤ (2π/h)^d dδ`;
* `menv_le_of_shell`: on `C_h \ C_h^δ` (`δ ≤ 1/2`), `m_γ ≤ (2/π)^γ h^γ`;
* `integral_menv_Ch_ge`: `∫_{C_h} m_γ ≥ (1+√dπ)^{-γ}(2π)^d h^{γ-d}` for `0 < h ≤ 1`;
* `integral_menv_shell_le`: **the shell estimate** `∫_{C_h\C_h^δ} m_γ ≤ C_s δ ∫_{C_h} m_γ`, `C_s` depending only on
  `γ, d`;
* `measurable_gridChrist`: the grid Christoffel density is measurable (lower semicontinuous supremum).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.ShellEnvelope

open MeasureTheory Set Metric GaussianLean.TaperGrid
open scoped Real ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The envelope `m_γ(ω) = (1+|ω|)^{-γ}` (equal to the periodic envelope on `C_h`). -/
def menv (γ : ℝ) (ω : E) : ℝ := (1 + ‖ω‖) ^ (-γ)

lemma menv_pos (γ : ℝ) (ω : E) : 0 < menv γ ω :=
  Real.rpow_pos_of_pos (by positivity) _

lemma menv_nonneg (γ : ℝ) (ω : E) : 0 ≤ menv γ ω := (menv_pos γ ω).le

lemma menv_le_one {γ : ℝ} (hγ : 0 ≤ γ) (ω : E) : menv γ ω ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)

lemma continuous_menv (γ : ℝ) : Continuous (menv (d := d) γ) :=
  (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (show (0 : ℝ) < 1 + ‖ω‖ by positivity).ne'

lemma integrableOn_menv (γ : ℝ) (hγ : 0 ≤ γ) (h : ℝ) : IntegrableOn (menv (d := d) γ) (Ch h) := by
  refine Measure.integrableOn_of_bounded (M := 1) (volume_Ch_ne_top h)
    (continuous_menv γ).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (menv_nonneg γ ω)]; exact menv_le_one hγ ω

/-- `vol(C_h \ C_h^δ) ≤ (2π/h)^d dδ` for `0 ≤ δ ≤ 1`. -/
lemma volume_Ch_sdiff_Chd_le {h δ : ℝ} (hh : 0 < h) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    volume.real ((Ch h : Set E) \ Chd h δ) ≤ (2 * π / h) ^ d * (d * δ) := by
  have hp := Real.pi_pos
  have e1 : (Chd h δ : Set E) = sbox d (π / h - δ * π / h) := by
    rw [show π / h - δ * π / h = (1 - δ) * π / h by ring]; rfl
  have key := volume_sbox_diff_le (d := d) (T := π / h) (b := δ * π / h) (by positivity)
    (div_le_div_of_nonneg_right (by nlinarith) hh.le)
  rw [show (Ch h : Set E) = sbox d (π / h) from rfl, e1]
  refine key.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp

/-- On the shell `C_h \ C_h^δ`, `δ ≤ 1/2`: `m_γ(ω) ≤ (2/π)^γ h^γ`. -/
lemma menv_le_of_shell {γ h δ : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h) (hδ : δ ≤ 1 / 2) {ω : E}
    (hω : ω ∈ (Ch h : Set E) \ Chd h δ) : menv γ ω ≤ (2 / π) ^ γ * h ^ γ := by
  have hp := Real.pi_pos
  obtain ⟨i, hi⟩ : ∃ i, (1 - δ) * π / h < |ω i| := by
    by_contra H; push Not at H; exact hω.2 H
  have h1 : π / (2 * h) ≤ ‖ω‖ := by
    have : π / (2 * h) ≤ (1 - δ) * π / h := by
      rw [div_le_div_iff₀ (by positivity) hh]
      nlinarith [mul_le_mul_of_nonneg_left hδ (mul_pos hp hh).le]
    have h2 : |ω i| ≤ ‖ω‖ := by
      have := PiLp.norm_apply_le ω i; rwa [Real.norm_eq_abs] at this
    linarith
  have h3 : π / (2 * h) ≤ 1 + ‖ω‖ := by linarith
  calc menv γ ω = (1 + ‖ω‖) ^ (-γ) := rfl
    _ ≤ (π / (2 * h)) ^ (-γ) := Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
    _ = (2 / π) ^ γ * h ^ γ := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          show 2 * h / π = 2 / π * h by ring, Real.mul_rpow (by positivity) hh.le]

/-- `∫_{C_h} m_γ ≥ (1+√dπ)^{-γ}(2π)^d h^{γ-d}` for `0 < h ≤ 1`, `γ ≥ 0`. -/
lemma integral_menv_Ch_ge {γ h : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h) (hh1 : h ≤ 1) :
    (1 + √d * π) ^ (-γ) * (2 * π) ^ d * h ^ (γ - d) ≤ ∫ ω in Ch h, menv (d := d) γ ω := by
  have hp := Real.pi_pos
  set a := 1 + √d * π with ha
  have ha0 : 0 < a := by positivity
  have hpt : ∀ ω ∈ (Ch h : Set E), a ^ (-γ) * h ^ γ ≤ menv γ ω := by
    intro ω hω
    have hn := GaussianLean.Christoffel.norm_le_of_mem_Ch hh hω
    have hle : 1 + ‖ω‖ ≤ a / h := by
      rw [ha, add_div, mul_div_assoc]
      have : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
      linarith
    calc a ^ (-γ) * h ^ γ = (a / h) ^ (-γ) := by
          rw [Real.div_rpow ha0.le hh.le, Real.rpow_neg hh.le, div_inv_eq_mul]
      _ ≤ (1 + ‖ω‖) ^ (-γ) := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  have key := setIntegral_ge_of_const_le (measurableSet_Ch h) (volume_Ch_ne_top h) hpt
    (integrableOn_menv γ hγ h)
  have hvol : volume.real (Ch h : Set E) = (2 * π / h) ^ d := by
    rw [show (Ch h : Set E) = sbox d (π / h) from rfl, volume_sbox (by positivity)]; ring_nf
  rw [hvol, smul_eq_mul] at key
  refine le_trans (le_of_eq ?_) key
  rw [div_pow, Real.rpow_sub hh, Real.rpow_natCast]; field_simp

/-- **The shell estimate of `prop:nuisbias`(b)**: for `0 < h ≤ 1`, `0 ≤ δ ≤ 1/2`, `γ ≥ 0`,
`∫_{C_h\C_h^δ} m_γ ≤ C_s δ ∫_{C_h} m_γ` with `C_s = (2/π)^γ d (1+√dπ)^γ`. -/
theorem integral_menv_shell_le {γ h δ : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h) (hh1 : h ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    ∫ ω in (Ch h : Set E) \ Chd h δ, menv γ ω ≤
      ((2 / π) ^ γ * d * (1 + √d * π) ^ γ) * δ * ∫ ω in Ch h, menv (d := d) γ ω := by
  have hp := Real.pi_pos
  have hS : MeasurableSet ((Ch h : Set E) \ Chd h δ) :=
    (measurableSet_Ch h).diff (by
      have : (Chd h δ : Set E) = sbox d ((1 - δ) * π / h) := rfl
      rw [this]; exact sbox_measurableSet _)
  have hSf : volume ((Ch h : Set E) \ Chd h δ) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset (volume_Ch_ne_top h)
  have h1 : ∫ ω in (Ch h : Set E) \ Chd h δ, menv γ ω ≤
      ∫ ω in (Ch h : Set E) \ Chd h δ, (2 / π) ^ γ * h ^ γ :=
    setIntegral_mono_on ((integrableOn_menv γ hγ h).mono_set sdiff_subset) (integrableOn_const hSf) hS
      fun ω hω => menv_le_of_shell hγ hh hδ hω
  rw [setIntegral_const, smul_eq_mul] at h1
  have h2 := volume_Ch_sdiff_Chd_le (d := d) hh hδ0 (hδ.trans (by norm_num))
  have h3 := integral_menv_Ch_ge (d := d) hγ hh hh1
  set a := 1 + √d * π
  have ha0 : 0 < a := by positivity
  have hA : 0 ≤ (2 / π) ^ γ * h ^ γ := by positivity
  have hcomb : (2 / π) ^ γ * h ^ γ * ((2 * π / h) ^ d * (d * δ)) =
      ((2 / π) ^ γ * d * a ^ γ) * δ * (a ^ (-γ) * (2 * π) ^ d * h ^ (γ - d)) := by
    rw [Real.rpow_neg ha0.le, Real.rpow_sub hh, Real.rpow_natCast, div_pow]
    field_simp
  calc ∫ ω in (Ch h : Set E) \ Chd h δ, menv γ ω ≤ volume.real ((Ch h : Set E) \ Chd h δ) * ((2 / π) ^ γ * h ^ γ) := h1
    _ ≤ (2 * π / h) ^ d * (d * δ) * ((2 / π) ^ γ * h ^ γ) := mul_le_mul_of_nonneg_right h2 hA
    _ = ((2 / π) ^ γ * d * a ^ γ) * δ * (a ^ (-γ) * (2 * π) ^ d * h ^ (γ - d)) := by rw [← hcomb]; ring
    _ ≤ ((2 / π) ^ γ * d * a ^ γ) * δ * ∫ ω in Ch h, menv (d := d) γ ω :=
        mul_le_mul_of_nonneg_left h3 (by positivity)


/-- The grid Christoffel density `gridChrist F h T` is measurable when `F_h` is: the supremum part is a supremum of
continuous functions, hence lower semicontinuous. -/
theorem measurable_gridChrist {F : ℝ → E → ℝ} {h : ℝ} (hF : Measurable (F h)) (T : Finset E) :
    Measurable (GaussianLean.Christoffel.gridChrist F h T) := by
  unfold GaussianLean.Christoffel.gridChrist
  refine (ENNReal.measurable_ofReal.comp hF).mul ?_
  refine LowerSemicontinuous.measurable ?_
  refine lowerSemicontinuous_iSup fun a => lowerSemicontinuous_iSup fun _ => ?_
  exact ((ENNReal.continuous_pow 2).comp
    (continuous_eNorm.comp (GaussianLean.Christoffel.continuous_trigPoly T a))).lowerSemicontinuous

lemma integrableOn_of_bound_on {f : E → ℝ} {s : Set E} (hs : MeasurableSet s) (hsf : volume s ≠ ⊤)
    (hf : Measurable f) {M : ℝ} (hM : ∀ ω ∈ s, |f ω| ≤ M) : IntegrableOn f s :=
  Measure.integrableOn_of_bounded (M := M) hsf hf.aestronglyMeasurable
    ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun ω hω => by
      rw [Real.norm_eq_abs]; exact hM ω hω))

/-- **Christoffel-weighted integrals against the envelope** (the bookkeeping of the proof of `prop:nuisbias`(b), in
integral form). Let `0 ≤ P_h`, `P_h ≤ C₀` on `C_h` (`h ≤ 1`), `P_h ≤ c+ε` on `C_h ∩ {|ω| ≥ ρ₀(ε)}` and `P_h ≥ c-ε` on
`C_h^δ ∩ {|ω| ≥ ρ₁(ε,δ)}` for small `h`, and `|r_h| ≤ C_r m_γ` on `C_h`. Then for every `ε > 0` there is `K` with
`|∫_{C_h} r_hP_h - c∫_{C_h} r_h| ≤ ε∫_{C_h} m_γ + K` for small `h`. The shell `C_h \ C_h^δ` (estimate
`integral_menv_shell_le`) and the low frequencies (`m_γ ≤ 1`, `K = C_r(C₀+c)|B(0,ρ)|`) are handled inside. -/
theorem integral_weight_sub_le {γ c C₀ Cr : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hCr : 0 ≤ Cr)
    (P r : ℝ → E → ℝ) (hPm : ∀ h, Measurable (P h)) (hP0 : ∀ h ω, 0 ≤ P h ω)
    (hPC : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ (Ch h : Set E), P h ω ≤ C₀)
    (hrm : ∀ h, Measurable (r h)) (hr : ∀ h, ∀ ω ∈ (Ch h : Set E), |r h ω| ≤ Cr * menv γ ω)
    (hup : ∀ ε > 0, ∃ ρ₀ h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ ω ∈ (Ch h : Set E), ρ₀ ≤ ‖ω‖ →
      P h ω ≤ c + ε)
    (hlow : ∀ ε > 0, ∀ δ > 0, ∃ ρ₁ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ ω ∈ (Chd h δ : Set E),
      ρ₁ ≤ ‖ω‖ → c - ε ≤ P h ω) :
    ∀ ε > 0, ∃ K h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      |(∫ ω in (Ch h : Set E), r h ω * P h ω) - c * (∫ ω in (Ch h : Set E), r h ω)| ≤ ε * (∫ ω in (Ch h : Set E), menv γ ω) + K := by
  intro ε hε
  have hp := Real.pi_pos
  set A := |C₀| + c with hA
  have hA0 : 0 ≤ A := by positivity
  set Cs : ℝ := (2 / π) ^ γ * d * (1 + √d * π) ^ γ with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set ε' := ε / (2 * (Cr + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  set δ := min (ε / (2 * (Cr + 1) * (A + 1) * (Cs + 1))) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ρ₀, h₀, hh₀, hu⟩ := hup ε' hε'0
  obtain ⟨ρ₁, h₁, hh₁, hl⟩ := hlow ε' hε'0 δ hδ0
  set ρ := max ρ₀ ρ₁
  set B : Set E := Metric.closedBall 0 ρ
  refine ⟨Cr * A * volume.real B, min (min h₀ h₁) 1, lt_min (lt_min hh₀ hh₁) one_pos, ?_⟩
  intro h hh hhm
  have hh0 : h ≤ h₀ := hhm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh1' : h ≤ h₁ := hhm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh1 : h ≤ 1 := hhm.trans (min_le_right _ _)
  set S : Set E := (Ch h : Set E) \ Chd h δ
  have hChm : MeasurableSet (Ch h : Set E) := measurableSet_Ch h
  have hChf : volume (Ch h : Set E) ≠ ⊤ := volume_Ch_ne_top h
  have hChdm : MeasurableSet (Chd h δ : Set E) := by
    have : (Chd h δ : Set E) = sbox d ((1 - δ) * π / h) := rfl
    rw [this]; exact sbox_measurableSet _
  have hSm : MeasurableSet S := hChm.diff hChdm
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hmm : Measurable (menv (d := d) γ) := (continuous_menv γ).measurable
  -- pointwise bound
  set g : E → ℝ := fun ω => Cr * (ε' * menv γ ω + A * S.indicator (menv γ) ω + A * B.indicator 1 ω)
  have hpt : ∀ ω ∈ (Ch h : Set E), |r h ω * P h ω - c * r h ω| ≤ g ω := by
    intro ω hω
    have hm0 := menv_nonneg γ ω
    have hm1 := menv_le_one hγ ω
    have hPc : |P h ω - c| ≤ A := by
      have := hPC h hh hh1 ω hω; have := hP0 h ω; have := le_abs_self C₀
      rw [abs_le]; constructor <;> linarith
    have e1 : |r h ω * P h ω - c * r h ω| = |r h ω| * |P h ω - c| := by
      rw [← abs_mul]; ring_nf
    rw [e1]
    have hr' := hr h ω hω
    have hi1 : 0 ≤ S.indicator (menv γ) ω := Set.indicator_nonneg (fun x _ => menv_nonneg γ x) ω
    have hi2 : 0 ≤ B.indicator (1 : E → ℝ) ω := Set.indicator_nonneg (fun x _ => zero_le_one) ω
    by_cases hS : ω ∈ S
    · have e := Set.indicator_of_mem hS (menv γ)
      calc |r h ω| * |P h ω - c| ≤ Cr * menv γ ω * A :=
            mul_le_mul hr' hPc (abs_nonneg _) (by positivity)
        _ ≤ g ω := by simp only [g]; rw [e]; nlinarith [mul_nonneg hA0 hi2, mul_nonneg hε'0.le hm0]
    · have hωd : ω ∈ (Chd h δ : Set E) := by
        by_contra H; exact hS ⟨hω, H⟩
      by_cases hρ : ρ ≤ ‖ω‖
      · have hup' := hu h hh hh0 ω hω ((le_max_left _ _).trans hρ)
        have hlo' := hl h hh hh1' ω hωd ((le_max_right _ _).trans hρ)
        have hPe : |P h ω - c| ≤ ε' := by rw [abs_le]; constructor <;> linarith
        calc |r h ω| * |P h ω - c| ≤ Cr * menv γ ω * ε' :=
              mul_le_mul hr' hPe (abs_nonneg _) (by positivity)
          _ ≤ g ω := by simp only [g]; nlinarith [mul_nonneg hA0 hi2, mul_nonneg hA0 hi1]
      · have hB : ω ∈ B := by
          simp only [B, Metric.mem_closedBall, dist_zero_right]; linarith
        have e := Set.indicator_of_mem hB (1 : E → ℝ)
        calc |r h ω| * |P h ω - c| ≤ Cr * 1 * A :=
              mul_le_mul (hr'.trans (by nlinarith)) hPc (abs_nonneg _) (by positivity)
          _ ≤ g ω := by simp only [g]; rw [e, Pi.one_apply]; nlinarith [mul_nonneg hA0 hi1, mul_nonneg hε'0.le hm0]
  -- integrability
  have hPCh : ∀ ω ∈ (Ch h : Set E), |P h ω| ≤ |C₀| := fun ω hω => by
    rw [abs_of_nonneg (hP0 h ω)]; exact (hPC h hh hh1 ω hω).trans (le_abs_self _)
  have hrb : ∀ ω ∈ (Ch h : Set E), |r h ω| ≤ Cr := fun ω hω =>
    (hr h ω hω).trans (by have := menv_le_one hγ ω; have := menv_nonneg γ ω; nlinarith)
  have hIr : IntegrableOn (r h) (Ch h) := integrableOn_of_bound_on hChm hChf (hrm h) fun ω hω => hrb ω hω
  have hIrP : IntegrableOn (fun ω => r h ω * P h ω) (Ch h) :=
    integrableOn_of_bound_on hChm hChf ((hrm h).mul (hPm h)) (M := Cr * |C₀|) fun ω hω => by
      rw [abs_mul]; exact mul_le_mul (hrb ω hω) (hPCh ω hω) (abs_nonneg _) hCr
  have hIm : IntegrableOn (menv (d := d) γ) (Ch h) := integrableOn_menv γ hγ h
  have hIS : IntegrableOn (S.indicator (menv (d := d) γ)) (Ch h) :=
    hIm.indicator hSm
  have hIB : IntegrableOn (B.indicator (1 : E → ℝ)) (Ch h) :=
    (integrableOn_const hChf).indicator hBm
  -- the integral of `g`
  have hgint : ∫ ω in (Ch h : Set E), g ω = Cr * (ε' * (∫ ω in (Ch h : Set E), menv γ ω) + A * (∫ ω in S, menv γ ω) +
      A * volume.real ((Ch h : Set E) ∩ B)) := by
    have i1 : IntegrableOn (fun ω => ε' * menv γ ω + A * S.indicator (menv γ) ω) (Ch h : Set E) :=
      (hIm.const_mul _).add (hIS.const_mul _)
    have e1 : ∫ ω in (Ch h : Set E), (ε' * menv γ ω + A * S.indicator (menv γ) ω + A * B.indicator 1 ω) =
        (∫ ω in (Ch h : Set E), (ε' * menv γ ω + A * S.indicator (menv γ) ω)) +
          ∫ ω in (Ch h : Set E), A * B.indicator (1 : E → ℝ) ω :=
      integral_add i1 (hIB.const_mul _)
    have e2 : ∫ ω in (Ch h : Set E), (ε' * menv γ ω + A * S.indicator (menv γ) ω) =
        (∫ ω in (Ch h : Set E), ε' * menv γ ω) + ∫ ω in (Ch h : Set E), A * S.indicator (menv γ) ω :=
      integral_add (hIm.const_mul _) (hIS.const_mul _)
    simp only [g]
    rw [integral_const_mul, e1, e2, integral_const_mul, integral_const_mul, integral_const_mul,
      setIntegral_indicator hSm, setIntegral_indicator hBm,
      Set.inter_eq_self_of_subset_right (sdiff_subset : S ⊆ (Ch h : Set E))]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hIg : IntegrableOn g (Ch h) :=
    ((hIm.const_mul _ |>.add (hIS.const_mul _)).add (hIB.const_mul _)).const_mul _
  have hmain : |(∫ ω in (Ch h : Set E), r h ω * P h ω) - c * (∫ ω in (Ch h : Set E), r h ω)| ≤ ∫ ω in (Ch h : Set E), g ω := by
    have i2 : IntegrableOn (fun ω => c * r h ω) (Ch h : Set E) := hIr.const_mul c
    have e3 : ∫ ω in (Ch h : Set E), (r h ω * P h ω - c * r h ω) =
        (∫ ω in (Ch h : Set E), r h ω * P h ω) - c * (∫ ω in (Ch h : Set E), r h ω) := by
      rw [integral_sub hIrP i2, integral_const_mul]
    rw [← e3]
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_on (hIrP.sub (hIr.const_mul c)).abs hIg hChm hpt
  have hshell := integral_menv_shell_le (d := d) hγ hh hh1 hδ0.le hδ2
  have hvolB : volume.real ((Ch h : Set E) ∩ B) ≤ volume.real B :=
    measureReal_mono inter_subset_right (measure_closedBall_lt_top (x := (0 : E)) (r := ρ)).ne
  have hM0 : 0 ≤ ∫ ω in (Ch h : Set E), menv (d := d) γ ω :=
    setIntegral_nonneg hChm fun ω _ => menv_nonneg γ ω
  have hδε : Cr * A * Cs * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (Cr + 1) * (A + 1) * (Cs + 1)) := min_le_left _ _
    have h2 : Cr * A * Cs ≤ (Cr + 1) * (A + 1) * (Cs + 1) := by
      have := mul_le_mul (mul_le_mul (le_add_of_nonneg_right zero_le_one : Cr ≤ Cr + 1)
        (le_add_of_nonneg_right zero_le_one : A ≤ A + 1) hA0 (by linarith))
        (le_add_of_nonneg_right zero_le_one : Cs ≤ Cs + 1) hCs0 (by positivity)
      linarith
    calc Cr * A * Cs * δ ≤ (Cr + 1) * (A + 1) * (Cs + 1) * (ε / (2 * (Cr + 1) * (A + 1) * (Cs + 1))) :=
          mul_le_mul h2 h1 hδ0.le (by positivity)
      _ = ε / 2 := by field_simp
  have hCrε : Cr * ε' ≤ ε / 2 := by
    rw [hε', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc |(∫ ω in (Ch h : Set E), r h ω * P h ω) - c * (∫ ω in (Ch h : Set E), r h ω)| ≤ ∫ ω in (Ch h : Set E), g ω := hmain
    _ = Cr * ε' * (∫ ω in (Ch h : Set E), menv γ ω) + Cr * A * (∫ ω in S, menv γ ω) +
        Cr * A * volume.real ((Ch h : Set E) ∩ B) := by rw [hgint]; ring
    _ ≤ Cr * ε' * (∫ ω in (Ch h : Set E), menv γ ω) + Cr * A * (Cs * δ * (∫ ω in (Ch h : Set E), menv γ ω)) +
        Cr * A * volume.real B :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hshell (by positivity)))
          (mul_le_mul_of_nonneg_left hvolB (by positivity))
    _ = (Cr * ε' + Cr * A * Cs * δ) * (∫ ω in (Ch h : Set E), menv γ ω) + Cr * A * volume.real B := by ring
    _ ≤ ε * (∫ ω in (Ch h : Set E), menv γ ω) + Cr * A * volume.real B :=
        add_le_add (mul_le_mul_of_nonneg_right (show Cr * ε' + Cr * A * Cs * δ ≤ ε by linarith) hM0) le_rfl

end GaussianLean.ShellEnvelope
