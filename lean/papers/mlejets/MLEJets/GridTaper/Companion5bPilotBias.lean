import MLEJets.GridTaper.Companion5bFold2
import MLEJets.GridTaper.Companion5bPilotRate
import MLEJets.GridTaper.Companion5bPilotDet
/-!
# Companion Theorem 5(b), conclusion (4): the deterministic bias of the ratio pilot (P2)

(companion paper: `supplement_aos_flat.tex`, proof of Lemma `gridpilot`:
`v^h_k = ‖χ̂‖²|k|^{-2β}{c_0(k̂) + |u|^{2β}Ψ^c_0(u)}{1 + O(|k|^{-min(γ_1,2)})}`, then
`log(v^h_{2k}/v^h_k) = -2β log 2 + O(|u|^{2β}) + O(|k|^{-min(γ_1,2)})` and the average over `𝓡''_M`.)

* `GM.gam1_le_gamma`, `GM.gam1_le_gammaR`, `GM.abs_f_sub_b0_le`: `|f - μ_0 b_0| ≤ A(1+|ω|)^{-2β-γ_1}`.
* `GM.v_approx`: `|v^h_k - (2π)^d‖χ‖²μ_0|k|^{-2β}g^{num}_0(hk)| ≤ C|k|^{-2β-min(γ_1,2)}`, given the second-order
  smoothing lemma for `b_0` (`gridB_smooth_rate2`).
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace Microergodic.C5b

open GridModelPaper CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

lemma GM.gam1_le_gamma (Mo : GridModelPaper D f μ e β γ γR) (i : Fin (J + 1)) (hi : 0 < i) :
    γ 0 + gam1 γ γR ≤ γ i := by
  rw [Mo.gamma_zero, zero_add]
  unfold gam1
  split_ifs with hJ
  · exfalso; subst hJ; exact absurd hi (by rw [Fin.lt_def]; omega)
  · refine Mo.gamma_mono.monotone ?_
    rw [Fin.le_def, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.lt_def, Fin.val_zero] at hi; omega

lemma GM.gam1_le_gammaR (Mo : GridModelPaper D f μ e β γ γR) : gam1 γ γR ≤ γR - γ 0 := by
  rw [Mo.gamma_zero, sub_zero]
  unfold gam1
  split_ifs with hJ
  · exact le_rfl
  · linarith [Mo.gamma_le 1, Mo.gammaR]

/-- `|f - μ_0 b_0| ≤ A(1+|ω|)^{-2β-γ_1}`. -/
lemma GM.abs_f_sub_b0_le (Mo : GridModelPaper D f μ e β γ γR) :
    ∃ A, ∀ ω, |f ω - μ 0 * D.b 0 ω| ≤ A * (1 + ‖ω‖) ^ (-(2 * β + gam1 γ γR)) := by
  obtain ⟨K, hK⟩ := Mo.abs_rem_le
  have hb := fun j => Mo.abs_b_le_gamma j
  choose Ab hAb using hb
  refine ⟨|K| + ∑ i : Fin J, |μ i.succ| * |Ab i.succ|, fun ω => ?_⟩
  have hp : ∀ t, gam1 γ γR ≤ t → (1 + ‖ω‖) ^ (-(2 * β + t)) ≤ (1 + ‖ω‖) ^ (-(2 * β + gam1 γ γR)) :=
    fun t ht => Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)
  have hX : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β + gam1 γ γR)) := by positivity
  have e1 : f ω - μ 0 * D.b 0 ω = (f - ∑ j, μ j • D.b j) ω + ∑ i : Fin J, μ i.succ * D.b i.succ ω := by
    simp only [Pi.sub_apply, Fin.sum_univ_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1]
  have hR : |(f - ∑ j, μ j • D.b j) ω| ≤ |K| * (1 + ‖ω‖) ^ (-(2 * β + gam1 γ γR)) := by
    refine (hK ω).trans ?_
    have := hp γR (by linarith [GM.gam1_le_gammaR Mo, Mo.gamma_zero])
    exact mul_le_mul (le_abs_self _) this (by positivity) (abs_nonneg _)
  have hS : |∑ i : Fin J, μ i.succ * D.b i.succ ω| ≤
      (∑ i : Fin J, |μ i.succ| * |Ab i.succ|) * (1 + ‖ω‖) ^ (-(2 * β + gam1 γ γR)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (hAb i.succ ω).trans ?_
    have h1 := GM.gam1_le_gamma Mo i.succ (Fin.succ_pos i)
    rw [Mo.gamma_zero, zero_add] at h1
    exact mul_le_mul (le_abs_self _) (hp _ h1) (by positivity) (abs_nonneg _)
  calc _ ≤ |(f - ∑ j, μ j • D.b j) ω| + |∑ i : Fin J, μ i.succ * D.b i.succ ω| := abs_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add hR hS

/-- **The variances of the pilot, with rate** (P2, first half): given the second-order smoothing lemma for `b_0`,
`|v^h_k - (2π)^d‖χ‖²μ_0|k|^{-2β}g^{num}_0(hk)| ≤ C|k|^{-2β-min(γ_1,2)}` for `h_N ≤ h₁`, `k ∈ 𝒦_N`, `|k| ≥ X`. -/
theorem GM.v_approx (Mo : GridModelPaper D f μ e β γ γR)
    (H2 : ∃ C X, ∀ N, D.h N ≤ 1 → ∀ k ∈ D.K N, X ≤ ‖freqPt D.L k‖ →
      |gridB (D.b 0) D.χ (D.h N) (D.t N) (freqPt D.L k) -
        (2 * π) ^ d * (∫ x, D.χ x ^ 2) * foldE (D.h N) (gE (D.b 0)) (freqPt D.L k)| ≤
          C * ‖freqPt D.L k‖ ^ (-(2 * β + 2))) :
    ∃ C X h₁ : ℝ, 0 < h₁ ∧ ∀ N, D.h N ≤ h₁ → ∀ k ∈ D.K N, X ≤ ‖freqPt D.L k‖ →
      |gridB f D.χ (D.h N) (D.t N) (freqPt D.L k) - (2 * π) ^ d * (∫ x, D.χ x ^ 2) * μ 0 *
        (‖freqPt D.L k‖ ^ (-(2 * β)) * gNum e β γ 0 (D.h N • freqPt D.L k))| ≤
        C * ‖freqPt D.L k‖ ^ (-(2 * β) - min (gam1 γ γR) 2) := by
  obtain ⟨C1, X1, H2⟩ := H2
  have hg1 := gam1_pos Mo
  obtain ⟨C2, hC2, hr⟩ := Mo.b_sub_jet_of 0 hg1 (fun i hi => GM.gam1_le_gamma Mo i hi) (GM.gam1_le_gammaR Mo)
  obtain ⟨C3, h3, hh3, H3⟩ := Mo.fold_b_approx_of 0 hg1 hC2 hr
  obtain ⟨A, hA⟩ := GM.abs_f_sub_b0_le Mo
  have hβ : 0 ≤ β := Mo.beta_nonneg
  obtain ⟨Cu, hCu0, hCu⟩ := Mo.gridB_upper (s := 2 * β + gam1 γ γR) (by linarith [Mo.two_beta])
  set cχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2) with hcχ
  have hcχ0 : 0 ≤ cχ := by positivity
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  set m := min (gam1 γ γR) 2
  have hm1 : m ≤ gam1 γ γR := min_le_left _ _
  have hm2 : m ≤ 2 := min_le_right _ _
  have hc1 := Mo.design.c_lt_one
  refine ⟨A * Cu + |μ 0| * |C1| + |μ 0| * cχ * |C3|, max X1 1, min (min 1 ((2 - D.c) * π)) h3,
    lt_min (lt_min one_pos (by nlinarith [Real.pi_pos])) hh3, fun N hN k hk hkX => ?_⟩
  set kk := freqPt D.L k
  set r := ‖kk‖
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hkX
  have hr0 : 0 < r := by linarith
  have hf := Mo.density.integrable Mo.two_beta
  have hb0 := Mo.b_int 0
  have hg : Integrable (fun ω => f ω - μ 0 * D.b 0 ω) := hf.sub (hb0.const_mul _)
  have eB : gridB f D.χ (D.h N) (D.t N) kk =
      gridB (fun ω => f ω - μ 0 * D.b 0 ω) D.χ (D.h N) (D.t N) kk + μ 0 * gridB (D.b 0) D.χ (D.h N) (D.t N) kk := by
    rw [← gridB_add_smul hg hb0 (μ 0)]
    congr 1; funext ω; ring
  have hB1 : |gridB (fun ω => f ω - μ 0 * D.b 0 ω) D.χ (D.h N) (D.t N) kk| ≤
      A * Cu * r ^ (-(2 * β + gam1 γ γR)) := by
    refine (hCu N (hN.trans (min_le_left _ _)) _ A hg hA kk (Mo.norm_freq_le hk)).trans ?_
    exact mul_le_mul_of_nonneg_left (bracket_le_norm_rpow hr0 (by linarith)) (by positivity)
  have hB2 := H2 N ((hN.trans (min_le_left _ _)).trans (min_le_left _ _)) k hk ((le_max_left _ _).trans hkX)
  have hB3 := H3 N (hN.trans (min_le_right _ _)) k hk hr1
  rw [Mo.gamma_zero, add_zero] at hB3
  have hp : ∀ x, 2 * β + m ≤ x → r ^ (-x) ≤ r ^ (-(2 * β) - m) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have p1 := hp _ (by linarith : 2 * β + m ≤ 2 * β + gam1 γ γR)
  have p2 := hp _ (by linarith : 2 * β + m ≤ 2 * β + 2)
  have p3 : r ^ (-(2 * β) - gam1 γ γR) ≤ r ^ (-(2 * β) - m) := by
    have := hp (2 * β + gam1 γ γR) (by linarith); rwa [neg_add] at this
  set F0 := foldE (D.h N) (gE (D.b 0)) kk
  set B0 := gridB (D.b 0) D.χ (D.h N) (D.t N) kk
  set Bg := gridB (fun ω => f ω - μ 0 * D.b 0 ω) D.χ (D.h N) (D.t N) kk
  set P := r ^ (-(2 * β)) * gNum e β γ 0 (D.h N • kk)
  have e1 : Bg + μ 0 * B0 - cχ * μ 0 * P = Bg + μ 0 * (B0 - cχ * F0) + μ 0 * cχ * (F0 - P) := by ring
  rw [eB, e1]
  have hX : 0 ≤ r ^ (-(2 * β) - m) := Real.rpow_nonneg hr0.le _
  calc |Bg + μ 0 * (B0 - cχ * F0) + μ 0 * cχ * (F0 - P)|
      ≤ |Bg| + |μ 0| * |B0 - cχ * F0| + |μ 0| * cχ * |F0 - P| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
        · rw [abs_mul]
        · rw [abs_mul, abs_mul, abs_of_nonneg hcχ0]
    _ ≤ A * Cu * r ^ (-(2 * β) - m) + |μ 0| * (|C1| * r ^ (-(2 * β) - m)) +
        |μ 0| * cχ * (|C3| * r ^ (-(2 * β) - m)) := by
        gcongr
        · exact hB1.trans (mul_le_mul_of_nonneg_left p1 (by positivity))
        · exact hB2.trans (mul_le_mul (le_abs_self _) p2 (Real.rpow_nonneg hr0.le _) (abs_nonneg _))
        · exact hB3.trans (mul_le_mul (le_abs_self _) p3 (Real.rpow_nonneg hr0.le _) (abs_nonneg _))
    _ = _ := by ring

/-- The direction is invariant under positive dilations. -/
lemma dir_smul_pos {t : ℝ} (ht : 0 < t) (v : Freq d) : ‖t • v‖⁻¹ • (t • v) = ‖v‖⁻¹ • v := by
  by_cases hv : v = 0
  · subst hv; simp
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  field_simp

/-- Writing `v = A r^{-2β} g (1 + ε)` with `|ε| ≤ (2C/(Ac₀)) r^{-m}`. -/
lemma form_aux {v A r g c₀ Cv m β : ℝ} (hA : 0 < A) (hr : 0 < r) (hc₀ : 0 < c₀) (hg : c₀ / 2 ≤ g)
    (hv : |v - A * (r ^ (-(2 * β)) * g)| ≤ Cv * r ^ (-(2 * β) - m)) :
    ∃ ε, v = A * r ^ (-(2 * β)) * g * (1 + ε) ∧ |ε| ≤ 2 * Cv / (A * c₀) * r ^ (-m) := by
  have hg0 : 0 < g := by linarith
  have hrp : 0 < r ^ (-(2 * β)) := Real.rpow_pos_of_pos hr _
  set P := A * r ^ (-(2 * β)) * g
  have hP : 0 < P := by positivity
  refine ⟨(v - P) / P, by field_simp; ring, ?_⟩
  have hsplit : r ^ (-(2 * β) - m) = r ^ (-(2 * β)) * r ^ (-m) := by
    rw [sub_eq_add_neg, Real.rpow_add hr]
  rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
  have hv' : |v - P| ≤ Cv * (r ^ (-(2 * β)) * r ^ (-m)) := by
    rw [← hsplit]; simpa [P, mul_assoc] using hv
  have hCv : 0 ≤ Cv := by
    have := (abs_nonneg _).trans hv'
    exact nonneg_of_mul_nonneg_left this (by positivity)
  refine hv'.trans ?_
  have hrm : 0 ≤ r ^ (-m) := Real.rpow_nonneg hr.le _
  have : 2 * Cv / (A * c₀) * r ^ (-m) * P = Cv * (r ^ (-(2 * β)) * r ^ (-m)) * (2 * g / c₀) := by
    simp only [P]; field_simp
  rw [this]
  have h1 : 1 ≤ 2 * g / c₀ := by rw [le_div_iff₀ hc₀]; linarith
  have h0 : 0 ≤ Cv * (r ^ (-(2 * β)) * r ^ (-m)) := by positivity
  nlinarith

/-- `g^{num}_0(t v) = e_0(v̂) + (t|v|)^{2β}Ψ_0(t v)` for `t > 0`. -/
lemma gNum0_smul (Mo : GridModelPaper D f μ e β γ γR) {t : ℝ} (ht : 0 < t) (v : Freq d) :
    gNum e β γ 0 (t • v) = e 0 (‖v‖⁻¹ • v) + (t * ‖v‖) ^ (2 * β) * aliasSum (e 0) (2 * β) (t • v) := by
  simp only [gNum, Mo.gamma_zero, add_zero]
  rw [dir_smul_pos ht, norm_smul, Real.norm_of_nonneg ht.le]

set_option maxHeartbeats 1000000 in
/-- **The deterministic bias of the ratio pilot** (P2): given the second-order smoothing lemma for `b_0`,
`|ratioDet - β| ≤ C(M^{-min(γ_1,2)} + (hM)^{2β})` eventually, for every `η ∈ (0,1)`. -/
theorem GM.ratioDet_bias (Mo : GridModelPaper D f μ e β γ γR)
    (H2 : ∃ C X, ∀ N, D.h N ≤ 1 → ∀ k ∈ D.K N, X ≤ ‖freqPt D.L k‖ →
      |gridB (D.b 0) D.χ (D.h N) (D.t N) (freqPt D.L k) -
        (2 * π) ^ d * (∫ x, D.χ x ^ 2) * foldE (D.h N) (gE (D.b 0)) (freqPt D.L k)| ≤
          C * ‖freqPt D.L k‖ ^ (-(2 * β + 2)))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C, ∀ᶠ N in atTop, |ratioDet D f η N - β| ≤
      C * ((Mpil D η N : ℝ) ^ (-min (gam1 γ γR) 2) + (D.h N * Mpil D η N) ^ (2 * β)) := by
  obtain ⟨Cv, X, h₁, hh₁, Hv⟩ := GM.v_approx Mo H2
  have hL := Mo.design.L_pos
  have hd := Mo.d_pos
  have hβ : 0 < β := by
    have h2 := Mo.two_beta
    have h0 : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hc := Mo.design.c_pos
  have hc1 := Mo.design.c_lt_one
  set m := min (gam1 γ γR) 2
  have hm : 0 < m := lt_min (gam1_pos Mo) two_pos
  -- the direction function and the alias sum
  obtain ⟨y0, hy0, -⟩ := Mo.basis.e_ne 0
  obtain ⟨ym, hym, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (Mo.basis.e_cont 0)
  set c₀ := e 0 ym
  have hc₀ : 0 < c₀ := Mo.basis.e0_pos ym hym
  have he0 : ∀ y ∈ sphere (0 : Freq d) 1, c₀ ≤ e 0 y := fun y hy => hmin hy
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall (0 : Freq d) (D.c * π)).exists_bound_of_continuousOn
    (Microergodic.continuousOn_aliasSum (Mo.basis.e_cont 0) Mo.two_beta (r := D.c * π)
      (by nlinarith [Real.pi_pos]))
  set B := |MΨ|
  have hB : 0 ≤ B := abs_nonneg _
  have hΨ : ∀ u ∈ closedBall (0 : Freq d) (D.c * π), |aliasSum (e 0) (2 * β) u| ≤ B := fun u hu => by
    have := hMΨ u hu; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  -- the constants
  have hI2 : 0 < ∫ x, D.χ x ^ 2 := by
    have hN0 := TaperGrid.integral_norm_sq_chiHat_pos Mo.isTaper (GridModelPaper.chi_ne Mo)
    rw [TaperGrid.integral_norm_sq_chiHat Mo.isTaper] at hN0
    exact pos_of_mul_pos_right hN0 (by positivity)
  set Aχ := (2 * π) ^ d * (∫ x, D.χ x ^ 2) * μ 0
  have hAχ : 0 < Aχ := mul_pos (by positivity) Mo.density.mu0_pos
  set Cv' := max Cv 0
  have hCv' : 0 ≤ Cv' := le_max_right _ _
  set Ke := 2 * Cv' / (Aχ * c₀)
  have hKe : 0 ≤ Ke := by positivity
  obtain ⟨cR, hcR, M₀, hcard⟩ := ratioSet_card_lower hd hL η
  obtain ⟨ρ, hρ1, hρ⟩ := GridModelPaper.exists_rpow_neg_le hm (by positivity : (0:ℝ) < 1 / (2 * (Ke + 1)))
  -- `hM → 0`
  have hpow : Tendsto (fun N => D.h N ^ η) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 η (Or.inr hη0.le)).tendsto).comp Mo.design.h_tendsto
    rwa [Function.comp_def, Real.zero_rpow hη0.ne'] at this
  have hhM : ∀ N, 0 ≤ D.h N * Mpil D η N ∧ D.h N * Mpil D η N ≤ D.h N ^ η := by
    intro N
    have hp := Mo.design.h_pos N
    have hfl : (Mpil D η N : ℝ) ≤ D.h N ^ (-(1 - η)) := Nat.floor_le (by positivity)
    refine ⟨by positivity, ?_⟩
    calc D.h N * Mpil D η N ≤ D.h N * D.h N ^ (-(1 - η)) := mul_le_mul_of_nonneg_left hfl hp.le
      _ = D.h N ^ η := by
        rw [show -(1 - η) = η - 1 by ring, Real.rpow_sub_one hp.ne']; field_simp
  have hT0 : Tendsto (fun N => D.h N * Mpil D η N) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun N => (hhM N).1) (fun N => (hhM N).2)
  have hT : Tendsto (fun N => (D.h N * Mpil D η N) ^ (2 * β)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (2 * β) (Or.inr (by positivity))).tendsto).comp hT0
    rwa [Function.comp_def, Real.zero_rpow (by positivity)] at this
  set δc := 4 * B / c₀ + 4 * Ke * 4 ^ m
  refine ⟨δc / (2 * Real.log 2), ?_⟩
  filter_upwards [eventually_regime Mo.design hη0 hη1 (max (max D.K₀ X) (max ρ (max (M₀ / 4) 1))) hh₁,
    hT.eventually (ge_mem_nhds (by positivity : (0:ℝ) < c₀ / (2 * (B + 1))))]
    with N ⟨hA, hMc, hh, hM1, hMh⟩ hsm
  set Mr := (Mpil D η N : ℝ)
  have hMr : 0 < Mr := by linarith
  have hhp := Mo.design.h_pos N
  have hK : D.K₀ ≤ Mr / 4 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA
  have hXM : X ≤ Mr / 4 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have hρM : ρ ≤ Mr / 4 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hM₀ : M₀ ≤ Mr := by
    have := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hA
    linarith
  have hsmB : (D.h N * Mr) ^ (2 * β) * B ≤ c₀ / 2 := by
    have h1 : (D.h N * Mr) ^ (2 * β) ≤ c₀ / (2 * (B + 1)) := hsm
    have h0 : 0 ≤ (D.h N * Mr) ^ (2 * β) := by positivity
    calc (D.h N * Mr) ^ (2 * β) * B ≤ c₀ / (2 * (B + 1)) * (B + 1) := by nlinarith
      _ = c₀ / 2 := by field_simp
  have hne : (ratioSet D η N).Nonempty := by
    have := hcard N hM₀
    have hc' : (0 : ℝ) < cR * Mr ^ d := by positivity
    exact Finset.card_pos.1 (by exact_mod_cast hc'.trans_le this)
  -- one frequency
  have hone : ∀ k ∈ D.K N, Mr / 4 < ‖freqPt D.L k‖ → ‖freqPt D.L k‖ ≤ Mr →
      ∃ ε, gridB f D.χ (D.h N) (D.t N) (freqPt D.L k) =
        Aχ * ‖freqPt D.L k‖ ^ (-(2 * β)) * gNum e β γ 0 (D.h N • freqPt D.L k) * (1 + ε) ∧
        |ε| ≤ 1 / 2 ∧ |ε| ≤ Ke * 4 ^ m * Mr ^ (-m) := by
    intro k hk hk4 hkM
    set r := ‖freqPt D.L k‖
    have hr0 : 0 < r := by linarith
    have hv := Hv N hh k hk (by linarith)
    have hu : D.h N • freqPt D.L k ∈ closedBall (0 : Freq d) (D.c * π) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hhp.le]
      have := Mo.norm_freq_le hk
      rw [le_div_iff₀ hhp] at this; linarith
    have hg : c₀ / 2 ≤ gNum e β γ 0 (D.h N • freqPt D.L k) := by
      rw [gNum0_smul Mo hhp]
      have h1 := he0 _ (normalize_mem_sphere (norm_pos_iff.1 hr0))
      have h2 := hΨ _ hu
      have h3 : (D.h N * r) ^ (2 * β) ≤ (D.h N * Mr) ^ (2 * β) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hkM hhp.le) (by positivity)
      have h4 : |(D.h N * r) ^ (2 * β) * aliasSum (e 0) (2 * β) (D.h N • freqPt D.L k)| ≤ c₀ / 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc _ ≤ (D.h N * Mr) ^ (2 * β) * B := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
          _ ≤ c₀ / 2 := hsmB
      have := neg_abs_le ((D.h N * r) ^ (2 * β) * aliasSum (e 0) (2 * β) (D.h N • freqPt D.L k))
      linarith
    have hv' : |gridB f D.χ (D.h N) (D.t N) (freqPt D.L k) - Aχ * (r ^ (-(2 * β)) *
        gNum e β γ 0 (D.h N • freqPt D.L k))| ≤ Cv' * r ^ (-(2 * β) - m) :=
      hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _))
    obtain ⟨ε, he, hε⟩ := form_aux hAχ hr0 hc₀ hg hv'
    have hrm : r ^ (-m) ≤ (Mr / 4) ^ (-m) := Real.rpow_le_rpow_of_nonpos (by positivity) hk4.le (by linarith)
    refine ⟨ε, he, ?_, ?_⟩
    · have hrρ : r ^ (-m) ≤ 1 / (2 * (Ke + 1)) := hρ r (by linarith)
      calc |ε| ≤ Ke * r ^ (-m) := hε
        _ ≤ Ke * (1 / (2 * (Ke + 1))) := mul_le_mul_of_nonneg_left hrρ hKe
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · have e4 : (Mr / 4) ^ (-m) = 4 ^ m * Mr ^ (-m) := by
        rw [Real.div_rpow hMr.le (by norm_num), Real.rpow_neg hMr.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
        field_simp
      calc |ε| ≤ Ke * r ^ (-m) := hε
        _ ≤ Ke * (Mr / 4) ^ (-m) := mul_le_mul_of_nonneg_left hrm hKe
        _ = Ke * 4 ^ m * Mr ^ (-m) := by rw [e4]; ring
  have hfin := avg_ratio_sub_beta_le (ratioSet D η N) hne
    (fun k => Real.log (coefVar (D.S f N) (D.w N) (2 • k) / coefVar (D.S f N) (D.w N) k))
    (β := β) (δ := 4 * B / c₀ * (D.h N * Mr) ^ (2 * β) + 2 * (2 * (Ke * 4 ^ m * Mr ^ (-m)))) ?_
  · unfold ratioDet
    refine hfin.trans ?_
    have hX1 : 0 ≤ Mr ^ (-m) := Real.rpow_nonneg hMr.le _
    have hX2 : 0 ≤ (D.h N * Mr) ^ (2 * β) := by positivity
    have hl : 0 < 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith
    have hB' : 0 ≤ 4 * B / c₀ := by positivity
    have hK' : 0 ≤ 4 * Ke * 4 ^ m := by positivity
    have key : 4 * B / c₀ * (D.h N * Mr) ^ (2 * β) + 2 * (2 * (Ke * 4 ^ m * Mr ^ (-m))) ≤
        δc * (Mr ^ (-m) + (D.h N * Mr) ^ (2 * β)) := by
      simp only [δc]
      nlinarith [mul_nonneg hB' hX1, mul_nonneg hK' hX2]
    calc _ ≤ δc * (Mr ^ (-m) + (D.h N * Mr) ^ (2 * β)) / (2 * Real.log 2) :=
          div_le_div_of_nonneg_right key hl.le
      _ = _ := by ring
  intro k hk
  obtain ⟨hk1, hk1M⟩ := ratioT_mem hL hK hMc (Finset.mem_union_left _ hk)
  obtain ⟨hk2, hk2M⟩ := ratioT_mem hL hK hMc (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  have hkM2 := ((mem_ratioSet (hL := hL)).1 hk).2.2.1
  set r := ‖freqPt D.L k‖
  have hr0 : 0 < r := by linarith
  have h2r : ‖freqPt D.L (2 • k)‖ = 2 * r := norm_freqPt_two_smul D.L k
  obtain ⟨ε₁, he₁, hε₁, hε₁'⟩ := hone k hk1 hk1M (by linarith)
  obtain ⟨ε₂, he₂, hε₂, hε₂'⟩ := hone (2 • k) hk2 hk2M (by rw [h2r]; linarith)
  change |Real.log (gridB f D.χ (D.h N) (D.t N) (freqPt D.L (2 • k)) /
    gridB f D.χ (D.h N) (D.t N) (freqPt D.L k)) + 2 * β * Real.log 2| ≤ _
  set c := e 0 (‖freqPt D.L k‖⁻¹ • freqPt D.L k)
  have hcc : c₀ ≤ c := he0 _ (normalize_mem_sphere (norm_pos_iff.1 hr0))
  set Ψ₁ := aliasSum (e 0) (2 * β) (D.h N • freqPt D.L k)
  set Ψ₂ := aliasSum (e 0) (2 * β) ((D.h N * 2) • freqPt D.L k)
  have g1 : gNum e β γ 0 (D.h N • freqPt D.L k) = c + (D.h N * r) ^ (2 * β) * Ψ₁ := gNum0_smul Mo hhp _
  have g2 : gNum e β γ 0 (D.h N • freqPt D.L (2 • k)) = c + (2 * (D.h N * r)) ^ (2 * β) * Ψ₂ := by
    rw [freqPt_two_smul, smul_smul, gNum0_smul Mo (by positivity),
      show D.h N * 2 * ‖freqPt D.L k‖ = 2 * (D.h N * r) by simp only [r]; ring]
  have hMc' : D.h N * Mr ≤ D.c * π := by rw [le_div_iff₀ hhp] at hMc; linarith
  have hΨ₁ : |Ψ₁| ≤ B := hΨ _ (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hhp.le]; nlinarith)
  have hΨ₂ : |Ψ₂| ≤ B := hΨ _ (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith)
  have h2s : (2 * (D.h N * r)) ^ (2 * β) ≤ (D.h N * Mr) ^ (2 * β) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
  have hsB : (2 * (D.h N * r)) ^ (2 * β) * B ≤ c₀ / 2 :=
    (mul_le_mul_of_nonneg_right h2s hB).trans hsmB
  rw [he₁, he₂, h2r, g1, g2]
  refine (log_ratio_two_le hAχ hr0 (by positivity) hβ.le hc₀ hcc hΨ₁ hΨ₂ hsB hε₁ hε₂).trans ?_
  have t1 : 4 * B * (2 * (D.h N * r)) ^ (2 * β) / c₀ ≤ 4 * B / c₀ * (D.h N * Mr) ^ (2 * β) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc₀]
    exact mul_le_mul_of_nonneg_left h2s (by positivity)
  linarith

end Microergodic.C5b
