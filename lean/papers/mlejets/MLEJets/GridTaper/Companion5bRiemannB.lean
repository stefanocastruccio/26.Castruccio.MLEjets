import MLEJets.GridTaper.Companion5bLamSmall
import MLEJets.GridTaper.CompanionRiemannJ
/-!
# Companion Theorem 5(b): the smoothness regressor as a Riemann-sum profile

(`app:gridbeta`, Riemann sums with the log weight.) With `R = cπ/h`, the smoothness regressor is
`λ^h_N(k) = F_β(k/R) + r^h_k`, `F_β(v) = μ_0Φ_β(cπv)` (`profB`, clamped outside the unit ball). This file proves
the inputs of the library's `cross_tendsto_ev` for `λ^h_N`: `F_β` is continuous, even and `O(|v|^{-d/4})` on the
punctured ball of radius 2 (`profB_props`), and the remainder satisfies the required weighted bound
`|r^h_k| ≤ |η(k)||k|^{-d/4}R^{d/4}` eventually, with `η → 0` cofinitely (`lamErr_eta`, from `GM.lamErr_rate` and
`GM.lamErr_log`).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- The profile of `λ^h_N`: `F_β(v) = μ_0Φ_β(cπ v)` (with `v` clamped to the unit ball). -/
def profB (D : GridDesign d J) (eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)
    (v : Freq d) : ℝ :=
  μ 0 * profS (D.c * π) (PhiB (eβ β 0) (ℓ β 0) β D.c) v

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `F_β` is continuous, even and `O(|v|^{-d/4})` on `{0 < |v| ≤ 2}`. -/
lemma profB_props (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) : ∃ Aβ ≥ 0,
    ContinuousOn (profB D eβ ℓ μ β) (closedBall 0 2 \ {0}) ∧
      (∀ v ∈ closedBall (0 : Freq d) 2 \ {0}, |profB D eβ ℓ μ β v| ≤ Aβ * ‖v‖ ^ (-((d : ℝ) / 4))) ∧
      ∀ v, profB D eβ ℓ μ β (-v) = profB D eβ ℓ μ β v := by
  have H : GcHyp (eβ β) β γ D.c := Mo.gcHyp
  have hℓ := A.ell_continuousOn 0
  have hr := H.r_pos
  obtain ⟨CΦ, hCΦ0, hΦ⟩ := GcHyp'.PhiB_bound H hℓ
  have hd : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
  obtain ⟨hc, hb⟩ := profS_props hr hCΦ0 hd (GcHyp'.continuousOn_PhiB H hℓ) hΦ
  refine ⟨|μ 0| * (CΦ * (D.c * π) ^ (-((d : ℝ) / 4)) * 2 ^ ((d : ℝ) / 4)), by positivity,
    continuousOn_const.mul hc, fun v hv => ?_, fun v => ?_⟩
  · rw [profB, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb v hv) (abs_nonneg _)
  · simp only [profB, profS_neg (PhiB_neg (Mo.basis.e_even 0) (A.ell_even β 0) β D.c)]

/-- `C x^{-κ}(1 + log x) → 0` as `x → ∞`. -/
lemma tendsto_rpow_neg_mul_one_add_log {κ : ℝ} (hκ : 0 < κ) (C : ℝ) :
    Tendsto (fun x : ℝ => C * x ^ (-κ) * (1 + Real.log x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-κ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hκ
  have h2 := tendsto_rpow_neg_mul_abs_log hκ
  have h3 : Tendsto (fun x : ℝ => x ^ (-κ) + x ^ (-κ) * |Real.log x|) atTop (𝓝 0) := by
    simpa using h1.add h2
  have h4 := h3.const_mul C
  rw [mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [abs_of_nonneg (Real.log_nonneg hx)]; ring

set_option maxHeartbeats 1000000 in
/-- **The remainder of `λ^h_N` in the form required by `cross_tendsto_ev`** (`α = 0`, `a = d/4`). -/
theorem lamErr_eta (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ m ∈ GaussianLean.freqSet d D.L D.K₀ (D.c * π / D.h N),
        |aE D bβ N μ β m (Fin.last _) - (D.c * π / D.h N)⁻¹ ^ (0 : ℝ) *
            profB D eβ ℓ μ β ((D.c * π / D.h N)⁻¹ • freqPt D.L m)| ≤
          |η m| * ‖freqPt D.L m‖ ^ (-((d : ℝ) / 4)) * (D.c * π / D.h N)⁻¹ ^ ((0 : ℝ) - (d : ℝ) / 4) := by
  classical
  obtain ⟨κ, hκ, C, ρ₁, h₁, hh₁, hrate⟩ := GM.lamErr_rate Mo A R
  obtain ⟨Cl, hl⟩ := GM.lamErr_log Mo A R
  have hdN := Mo.d_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast hdN
  have hL : 0 < D.L := Mo.design.L_pos
  have hc : 0 < D.c := Mo.design.c_pos
  have hr : 0 < D.c * π := mul_pos hc Real.pi_pos
  have hh : ∀ N, 0 < D.h N := Mo.design.h_pos
  have hh0 : Tendsto D.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Mo.design.h_tendsto, Eventually.of_forall hh⟩
  set ρ : ℝ := max ρ₁ 1
  set η : (Fin d → ℤ) → ℝ := fun m =>
    if ρ ≤ ‖freqPt D.L m‖ then C * ‖freqPt D.L m‖ ^ (-κ) * (1 + Real.log ‖freqPt D.L m‖) else 1
  refine ⟨η, ?_, ?_⟩
  · have hn : Tendsto (fun m : Fin d → ℤ => ‖freqPt D.L m‖) cofinite atTop :=
      tendsto_norm_latticePt_cofinite (by positivity)
    have h := (tendsto_rpow_neg_mul_one_add_log hκ C).comp hn
    refine h.congr' ?_
    filter_upwards [hn.eventually_ge_atTop ρ] with m hm
    simp only [η, Function.comp_apply, ite_eq_left hm]
  -- the small `|k|`: `Cl(1 + log(1/h)) ≤ (R/ρ)^{d/4}` eventually
  have hsmall : ∀ᶠ N in atTop, |Cl| * (1 + Real.log (1 / D.h N)) ≤ (D.c * π / (D.h N * ρ)) ^ ((d : ℝ) / 4) := by
    have t := (tendsto_rpow_mul_one_add_log_sq (show (0 : ℝ) < d / 2 by positivity)).comp hh0
    have t' := ((Real.continuous_sqrt.tendsto 0).comp t).const_mul |Cl|
    rw [Real.sqrt_zero, mul_zero] at t'
    have hpos : 0 < (D.c * π / ρ) ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
    filter_upwards [t'.eventually (gt_mem_nhds hpos), Mo.design.h_tendsto.eventually (ge_mem_nhds one_pos)]
      with N hN hN1
    have hhN := hh N
    have hlog0 : 0 ≤ 1 + Real.log (1 / D.h N) := by
      have : 0 ≤ Real.log (1 / D.h N) := Real.log_nonneg (one_le_one_div hhN hN1); linarith
    simp only [Function.comp_apply] at hN
    have e : Real.sqrt (D.h N ^ ((d : ℝ) / 2) * (1 + Real.log (1 / D.h N)) ^ 2) =
        D.h N ^ ((d : ℝ) / 4) * (1 + Real.log (1 / D.h N)) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hhN.le _), Real.sqrt_sq hlog0, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hhN.le]; ring_nf
    rw [e] at hN
    have e2 : (D.c * π / (D.h N * ρ)) ^ ((d : ℝ) / 4) = (D.c * π / ρ) ^ ((d : ℝ) / 4) / D.h N ^ ((d : ℝ) / 4) := by
      rw [show D.c * π / (D.h N * ρ) = (D.c * π / ρ) / D.h N by field_simp, Real.div_rpow (by positivity) hhN.le]
    rw [e2, le_div_iff₀ (Real.rpow_pos_of_pos hhN _)]
    nlinarith [Real.rpow_pos_of_pos hhN ((d : ℝ) / 4)]
  filter_upwards [hl, hsmall, Mo.design.h_tendsto.eventually (ge_mem_nhds hh₁),
    Mo.design.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hlN hsN hh1N hN1 m hm
  have hhN := hh N
  have hmK : m ∈ D.K N := by rw [show D.K N = _ from Mo.K_eq N]; exact hm
  have hk0 : 0 < ‖freqPt D.L m‖ := Mo.norm_freq_pos hmK
  have hku : ‖freqPt D.L m‖ ≤ D.c * π / D.h N := Mo.norm_freq_le hmK
  set Rn := D.c * π / D.h N
  have hRn : 0 < Rn := div_pos hr hhN
  -- the main part is the profile
  have hle1 : ‖Rn⁻¹ • freqPt D.L m‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hRn.le), inv_mul_le_iff₀ hRn, mul_one]; exact hku
  have hprof : Rn⁻¹ ^ (0 : ℝ) * profB D eβ ℓ μ β (Rn⁻¹ • freqPt D.L m) =
      μ 0 * PhiB (eβ β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L m) := by
    rw [Real.rpow_zero, one_mul, profB, profS_of_le hle1, smul_smul]
    congr 3
    simp only [Rn]; field_simp
  have e := aE_last_sub (μ := μ) (eβ := eβ) (ℓ := ℓ) (bβ := bβ) (β := β) N m hhN hc hk0
  have hdiff : aE D bβ N μ β m (Fin.last _) - Rn⁻¹ ^ (0 : ℝ) * profB D eβ ℓ μ β (Rn⁻¹ • freqPt D.L m) =
      lamErr D bβ eβ ℓ μ β N m := by rw [hprof, e]; rfl
  rw [hdiff]
  -- the weight `|k|^{-d/4}R^{d/4} = (R/|k|)^{d/4} ≥ 1`
  have hw : ‖freqPt D.L m‖ ^ (-((d : ℝ) / 4)) * Rn⁻¹ ^ ((0 : ℝ) - (d : ℝ) / 4) =
      (Rn / ‖freqPt D.L m‖) ^ ((d : ℝ) / 4) := by
    rw [zero_sub, Real.inv_rpow hRn.le, ← Real.rpow_neg hRn.le, neg_neg, Real.rpow_neg hk0.le,
      Real.div_rpow hRn.le hk0.le]; ring
  have hw1 : 1 ≤ (Rn / ‖freqPt D.L m‖) ^ ((d : ℝ) / 4) :=
    Real.one_le_rpow ((one_le_div hk0).2 hku) (by positivity)
  rw [mul_assoc, hw]
  by_cases hmρ : ρ ≤ ‖freqPt D.L m‖
  · have hρ₁ : ρ₁ ≤ ‖freqPt D.L m‖ := (le_max_left _ _).trans hmρ
    have h := hrate N hh1N m hmK hρ₁
    simp only [η, ite_eq_left hmρ]
    calc |lamErr D bβ eβ ℓ μ β N m| ≤ C * ‖freqPt D.L m‖ ^ (-κ) * (1 + Real.log ‖freqPt D.L m‖) := h
      _ ≤ |C * ‖freqPt D.L m‖ ^ (-κ) * (1 + Real.log ‖freqPt D.L m‖)| := le_abs_self _
      _ ≤ |C * ‖freqPt D.L m‖ ^ (-κ) * (1 + Real.log ‖freqPt D.L m‖)| *
            (Rn / ‖freqPt D.L m‖) ^ ((d : ℝ) / 4) := le_mul_of_one_le_right (abs_nonneg _) hw1
  · simp only [η, ite_eq_right hmρ, abs_one, one_mul]
    push Not at hmρ
    have hlog0 : 0 ≤ 1 + Real.log (1 / D.h N) := by
      have : 0 ≤ Real.log (1 / D.h N) := Real.log_nonneg (one_le_one_div hhN hN1); linarith
    calc |lamErr D bβ eβ ℓ μ β N m| ≤ Cl * (1 + Real.log (1 / D.h N)) := hlN m hmK
      _ ≤ |Cl| * (1 + Real.log (1 / D.h N)) := mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
      _ ≤ (D.c * π / (D.h N * ρ)) ^ ((d : ℝ) / 4) := hsN
      _ ≤ (Rn / ‖freqPt D.L m‖) ^ ((d : ℝ) / 4) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          rw [show D.c * π / (D.h N * ρ) = Rn / ρ by simp only [Rn]; field_simp]
          exact div_le_div_of_nonneg_left hRn.le hk0 hmρ.le

end Microergodic.C5b
