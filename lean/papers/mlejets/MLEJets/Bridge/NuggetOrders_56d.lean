import MLEJets.Bridge.NuggetInfo_56d
import MLEJets.Bridge.NuggetInt_56d
import MLEJets.Bridge.StratCells_53i

/-!
# `thm:nugget`(a), (b): orders of `Ĩ^ε_h` and decoupling of the noise variance

Paper: `supp/part2.tex` l.21–26.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton Metric
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel MLEJets.StratInfoR53i

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "V" => (Fin d → ℝ)

/-- `|∫ab| ≤ η(∫a² + ∫b²)/2 + (∫_Ba² + ∫_{B^c}b²)/(2η)`. -/
lemma cross_split_56d {μ : Measure V} {a b : V → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) {B : Set V} (hB : MeasurableSet B)
    {η : ℝ} (hη : 0 < η) : |∫ ω, a ω * b ω ∂μ| ≤ η / 2 * (∫ ω, a ω ^ 2 ∂μ + ∫ ω, b ω ^ 2 ∂μ) +
      1 / (2 * η) * (∫ ω in B, a ω ^ 2 ∂μ + ∫ ω in Bᶜ, b ω ^ 2 ∂μ) := by
  have hab : Integrable (fun ω => a ω * b ω) μ := ha.integrable_mul hb
  have ha2 := ha.integrable_sq
  have hb2 := hb.integrable_sq
  have key : ∀ x y : ℝ, |x * y| ≤ η / 2 * y ^ 2 + 1 / (2 * η) * x ^ 2 := fun x y => by
    have h1 : 0 ≤ (|x| - η * |y|) ^ 2 / (2 * η) := by positivity
    have e : (|x| - η * |y|) ^ 2 / (2 * η) = η / 2 * y ^ 2 + 1 / (2 * η) * x ^ 2 - |x| * |y| := by
      rw [sub_sq, mul_pow, sq_abs, sq_abs]; field_simp; ring
    rw [abs_mul]; linarith
  have h1 : |∫ ω, a ω * b ω ∂μ| ≤ ∫ ω, |a ω * b ω| ∂μ := abs_integral_le_integral_abs
  have h2 : ∫ ω, |a ω * b ω| ∂μ = ∫ ω in B, |a ω * b ω| ∂μ + ∫ ω in Bᶜ, |a ω * b ω| ∂μ :=
    (integral_add_compl hB hab.abs).symm
  have h3 : ∫ ω in B, |a ω * b ω| ∂μ ≤ η / 2 * ∫ ω in B, b ω ^ 2 ∂μ + 1 / (2 * η) * ∫ ω in B, a ω ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hb2.integrableOn.const_mul _) (ha2.integrableOn.const_mul _)]
    exact integral_mono hab.abs.integrableOn ((hb2.integrableOn.const_mul _).add (ha2.integrableOn.const_mul _)) fun ω => key _ _
  have h4 : ∫ ω in Bᶜ, |a ω * b ω| ∂μ ≤ η / 2 * ∫ ω in Bᶜ, a ω ^ 2 ∂μ + 1 / (2 * η) * ∫ ω in Bᶜ, b ω ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ha2.integrableOn.const_mul _) (hb2.integrableOn.const_mul _)]
    exact integral_mono hab.abs.integrableOn ((ha2.integrableOn.const_mul _).add (hb2.integrableOn.const_mul _)) fun ω => by
      show |a ω * b ω| ≤ _
      rw [mul_comm]; exact key _ _
  have h5 : ∫ ω in B, b ω ^ 2 ∂μ ≤ ∫ ω, b ω ^ 2 ∂μ := setIntegral_le_integral hb2 (Eventually.of_forall fun ω => sq_nonneg _)
  have h6 : ∫ ω in Bᶜ, a ω ^ 2 ∂μ ≤ ∫ ω, a ω ^ 2 ∂μ := setIntegral_le_integral ha2 (Eventually.of_forall fun ω => sq_nonneg _)
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ η / 2)
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ η / 2)
  rw [h2] at h1
  linarith

/-- The number of grid points tends to infinity. -/
lemma card_grid_56d (hd : 1 ≤ d) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (htend : Tendsto h atTop (𝓝 0)) {K : ℕ → ℕ}
    {m : ∀ n, Fin (K n) → Fin d → ℤ} {Dd : Set E} (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k) :
    Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := by
  have h1 := (tendsto_card_mul_53i hDd hDf).comp (tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n => hh n⟩)
  have h2 : Tendsto (fun n => (h n ^ d)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => pow_pos (hh n) d⟩)
    have h0 := htend.pow d
    rw [zero_pow (by omega : d ≠ 0)] at h0; exact h0
  have h3 := h1.pos_mul_atTop hDd0 h2
  refine tendsto_atTop_mono (fun n => ?_) h3
  have hhd := pow_pos (hh n) d
  simp only [Function.comp_apply]
  rw [mul_inv_cancel_right₀ hhd.ne']
  have hsub : stratCells_53i Dd (h n) ⊆ Set.range (m n) := fun j hj => by
    have h5 := hj (corner_mem_cube_53i (hh n) j)
    have e : corner_53i (h n) j = h n • zE j := by ext i; simp [corner_53i, zE, zvec]
    rw [e] at h5
    exact (hgrid n j).1 h5
  have h6 := Set.ncard_le_ncard hsub (Set.finite_range _)
  have h7 : (Set.range (m n)).ncard ≤ K n := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
  exact_mod_cast h6.trans h7

namespace P1ScoreFamily

variable (P : P1ScoreFamily q (P2Vec r) d)

/-- `|s_a| ≤ CM_a`, measurability. -/
lemma symN_env_56d (hB : GradB2_56d (P.ℓ P.θ0 P.η0) P.sc P.γ) {σ : ℝ} (hσ : 0 < σ)
    {h N : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {c₁ c₂ : ℝ} (hN : NoiseFreq_56d d P.s h N c₁ c₂) :
    ∃ Kb ≥ (0 : ℝ), (∀ n a ω, |symN_56d P.f0R P.g0R σ (h n) a ω| ≤ Kb * envN_56d P.γ P.s (N n) (h n) a ω) ∧
      (∀ n a, Measurable (symN_56d P.f0R P.g0R σ (h n) a)) ∧ (∀ n ω, 0 < symN_56d P.f0R P.g0R σ (h n) (Fin.last q) ω) ∧
      ∀ n ω, symN_56d P.f0R P.g0R σ (h n) (Fin.last q) ω ≤ σ⁻¹ := by
  classical
  obtain ⟨A, hA, ⟨f', hf, hf'⟩, hg⟩ := P.gradR_56d hB
  choose hgb g' hg' hg'b using hg
  have hc0 := P.c0sup_pos
  have hsym := fun j => symJ_bounds_56d hc0 P.f0R_lo_sup P.f0R_hi_sup P.s_gt hσ hA hf hf' (P.γ_nonneg j) hA (fun η _ => hg' j η) (hgb j)
      (fun η _ => hg'b j η) hN.c₁_pos
  choose Kj hKj0 hKj using hsym
  have hE := fun n ω => symE_bounds_56d (ω := ω) hc0 P.f0R_lo_sup P.f0R_hi_sup P.s_gt hσ hA hf hf' (hh n)
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  have hsumK : 0 ≤ ∑ j, Kj j := Finset.sum_nonneg fun j _ => hKj0 j
  refine ⟨∑ j, Kj j + σ⁻¹, by positivity, fun n a ω => ?_, fun n a => ?_, fun n ω => ?_, fun n ω => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) a
    · simp only [symN_last_56d, envN_last_56d, mul_one]
      rw [abs_of_pos (hE n ω).1]; linarith [(hE n ω).2.1]
    · simp only [symN_jet_56d, envN_jet_56d]
      refine ((hKj j (h n) (N n) (hh n) (hh1 n) (hN.pos n) (hN.lo n)).1 ω).trans
        (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mEnv_nonneg _ _ _) (phi_nonneg_56d (hN.pos n).le _)))
      exact (Finset.single_le_sum (fun j _ => hKj0 j) (Finset.mem_univ j)).trans (le_add_of_nonneg_right hσi.le)
  · have hmG : Measurable (gh_56d P.f0R σ (h n)) := (measurable_foldSum P.f0R_meas_56d _).add_const _
    refine Fin.lastCases ?_ (fun j => ?_) a
    · rw [show symN_56d P.f0R P.g0R σ (h n) (Fin.last q) = fun ω => kap_56d d (h n) / gh_56d P.f0R σ (h n) ω from
        funext fun ω => symN_last_56d _ _ _ _ _]
      exact measurable_const.div hmG
    · rw [show symN_56d P.f0R P.g0R σ (h n) (Fin.castSucc j) = fun ω => foldSum (h n) (P.g0R j) ω / gh_56d P.f0R σ (h n) ω from
        funext fun ω => symN_jet_56d _ _ _ _ _ _]
      exact (measurable_foldSum (P.g0R_meas_56d j) _).div hmG
  · rw [symN_last_56d]; exact (hE n ω).1
  · rw [symN_last_56d]; exact (hE n ω).2.1

section Setting

variable (hB : GradB2_56d (P.ℓ P.θ0 P.η0) P.sc P.γ) (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ)
    {h N : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0)) {c₁ c₂ : ℝ}
    (hN : NoiseFreq_56d d P.s h N c₁ c₂) {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hC1 : ∃ C : ℝ, ∀ n (j : Fin q), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 ≤
      C * whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j))

include hB hσ hh hh1 hN hDd0

lemma whit_upper_56d : ∃ C ≥ (0 : ℝ), ∀ n (j : Fin q), whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) ≤
    C * ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 := by
  obtain ⟨Kb, hKb, hS, hSm, -, -⟩ := P.symN_env_56d hB hσ hh hh1 hN
  refine ⟨(volume (closure Dd)).toReal / (2 * π) ^ d / 2 * Kb ^ 2, by positivity, fun n j => ?_⟩
  simp only [whitN_56d, of_apply]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  have hc : Continuous fun ω : V => (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 :=
    ((continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)).pow 2
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_self_nonneg _)
    ((integrableOn_gridCube hc (h n) 0).const_mul _) (Eventually.of_forall fun ω => ?_)
  have h1 := hS n (Fin.castSucc j) ω
  rw [envN_jet_56d] at h1
  show _ * _ ≤ Kb ^ 2 * _
  rw [← sq, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

include hd hC1

/-- **(a), `γ_j < d/2`**: `Ĩ^ε_{h,jj} ≍ N_h^{d-2γ_j}` (`≍ N_h^d` for the leading coefficient, `γ_τ = 0`). -/
theorem nugget_order_56d {j : Fin q} (hj : 2 * P.γ j < d) : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ n,
    c * N n ^ ((d : ℝ) - 2 * P.γ j) ≤ whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) ∧
    whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) ≤ C * N n ^ ((d : ℝ) - 2 * P.γ j) := by
  obtain ⟨C1, hC1⟩ := hC1
  obtain ⟨cL, hcL, hL⟩ := int_env_pow_56d hN P.s_gt hh hh1 (P.γ_nonneg j)
  obtain ⟨CU, hCU, hU⟩ := env_upper_56d hN P.s_gt hh hh1 hd (P.γ_nonneg j) hj
  obtain ⟨C2, hC2, hW⟩ := P.whit_upper_56d hB hσ hh hh1 hN hDd0
  set Cm := max C1 1
  have hCm : 0 < Cm := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨cL / Cm, by positivity, C2 * CU, fun n => ⟨?_, ?_⟩⟩
  · have h0 : 0 ≤ whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) := by
      simp only [whitN_56d, of_apply]
      exact mul_nonneg (by positivity) (integral_nonneg fun ω => mul_self_nonneg _)
    have h1 := (hL n).trans ((hC1 n j).trans (mul_le_mul_of_nonneg_right (le_max_left C1 1) h0))
    rw [div_mul_eq_mul_div, div_le_iff₀ hCm]; linarith
  · rw [mul_assoc]; exact (hW n j).trans (mul_le_mul_of_nonneg_left (hU n) hC2)

include htend

/-- The noise frequency is far below the sampling frequency: `N_hh → 0`. -/
lemma Nh_tendsto_56d : Tendsto (fun n => N n * h n) atTop (𝓝 0) := by
  have hs0 : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  have hds : 0 < P.s - d := by linarith [P.s_gt]
  have h1 : Tendsto (fun n => (c₂ * h n ^ (P.s - d)) ^ (1 / P.s)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => c₂ * h n ^ (P.s - d)) atTop (𝓝 0) := by
      have := (htend.rpow_const (p := P.s - d) (Or.inr hds.le)).const_mul c₂
      rwa [zero_rpow hds.ne', mul_zero] at this
    have := h2.rpow_const (p := 1 / P.s) (Or.inr (by positivity))
    rwa [zero_rpow (by positivity)] at this
  refine squeeze_zero (fun n => mul_nonneg (hN.pos n).le (hh n).le) (fun n => ?_) h1
  have hNh : 0 < N n * h n := mul_pos (hN.pos n) (hh n)
  calc N n * h n = ((N n * h n) ^ P.s) ^ (1 / P.s) := by rw [← rpow_mul hNh.le, mul_one_div_cancel hs0.ne', rpow_one]
    _ ≤ _ := by
        refine rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [mul_rpow (hN.pos n).le (hh n).le, show h n ^ P.s = h n ^ d * h n ^ (P.s - d) by
          rw [← rpow_natCast, ← rpow_add (hh n)]; congr 1; ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hN.hi n) (rpow_nonneg (hh n).le _)

/-- **(a), `γ_J = d/2`**: `Ĩ^ε_{h,JJ} ∼ |D|/(2(2π)^d)∫_{1≤|ω|≤N_h}s_J² ≍ log N_h`. -/
theorem nugget_boundary_56d {j : Fin q} (hj : 2 * P.γ j = d) :
    Tendsto (fun n => whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) /
      ((volume (closure Dd)).toReal / (2 * (2 * π) ^ d) * ∫ ω in {ω : V | 1 ≤ ‖(WithLp.toLp 2 ω : E)‖ ∧
        ‖(WithLp.toLp 2 ω : E)‖ ≤ N n}, symN_56d P.f0R P.g0R σ (h n) (Fin.castSucc j) ω ^ 2)) atTop (𝓝 1) ∧
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n in atTop,
      c * Real.log (N n) ≤ whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) ∧
      whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j) ≤ C * Real.log (N n) := by
  have hNh := P.Nh_tendsto_56d hB hd hσ hh hh1 htend hN hDd0 hC1
  obtain ⟨C1, hC1⟩ := hC1
  obtain ⟨cL, hcL, hL⟩ := env_lower_crit_56d hN P.s_gt hh hh1 hd htend hj
  obtain ⟨CU, hCU, hU⟩ := env_upper_crit_56d hN P.s_gt hh hh1 hd hj
  obtain ⟨C2, hC2, hW⟩ := P.whit_upper_56d hB hσ hh hh1 hN hDd0
  obtain ⟨Kb, hKb, hS, hSm, -, -⟩ := P.symN_env_56d hB hσ hh hh1 hN
  obtain ⟨CT, hCT, hT⟩ := env_tail_56d hN P.s_gt hh hh1 hd (P.γ_nonneg j)
  have hNt := hN.tendsto P.s_gt hh hh1 hd htend
  set Cm := max C1 1
  have hCm : 0 < Cm := lt_of_lt_of_le one_pos (le_max_right _ _)
  set J := fun n => whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j)
  have hJ0 : ∀ n, 0 ≤ J n := fun n => by
    simp only [J, whitN_56d, of_apply]
    exact mul_nonneg (by positivity) (integral_nonneg fun ω => mul_self_nonneg _)
  have hlow : ∀ᶠ n in atTop, cL / Cm * Real.log (N n) ≤ J n := hL.mono fun n hn => by
    have h1 := hn.trans ((hC1 n j).trans (mul_le_mul_of_nonneg_right (le_max_left C1 1) (hJ0 n)))
    rw [div_mul_eq_mul_div, div_le_iff₀ hCm]; linarith
  refine ⟨?_, cL / Cm, by positivity, C2 * CU * 2, ?_⟩
  swap
  · filter_upwards [hlow, hNt.eventually_ge_atTop (Real.exp 1)] with n h1 h2
    refine ⟨h1, ?_⟩
    have h3 : 1 ≤ N n := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h2
    have h4 : 1 ≤ Real.log (N n) := by rw [Real.le_log_iff_exp_le (hN.pos n)]; exact h2
    refine (hW n j).trans ((mul_le_mul_of_nonneg_left (hU n h3) hC2).trans ?_)
    have : 0 ≤ C2 * CU := by positivity
    nlinarith
  -- the ratio
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d / 2 with hcD
  have hcD0 : 0 < cD := by positivity
  set s : ℕ → V → ℝ := fun n => symN_56d P.f0R P.g0R σ (h n) (Fin.castSucc j)
  set An : ℕ → Set V := fun n => {ω | 1 ≤ ‖(WithLp.toLp 2 ω : E)‖ ∧ ‖(WithLp.toLp 2 ω : E)‖ ≤ N n}
  have hcn : Continuous fun ω : V => ‖(WithLp.toLp 2 ω : E)‖ := (PiLp.continuous_toLp 2 _).norm
  have hAm : ∀ n, MeasurableSet (An n) := fun n =>
    (measurableSet_le measurable_const hcn.measurable).inter (measurableSet_le hcn.measurable measurable_const)
  have hle : ∀ η : V, ‖η‖ ≤ ‖(WithLp.toLp 2 η : E)‖ := fun η => by
    simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : E)
  have hup : ∀ η : V, ‖(WithLp.toLp 2 η : E)‖ ≤ (1 + d) * ‖η‖ := fun η => by
    have := Microergodic.CompanionLoc.norm_toLp_le η
    nlinarith [norm_nonneg η, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hsMe : ∀ n ω, s n ω ^ 2 ≤ Kb ^ 2 * (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 := fun n ω => by
    have h1 := hS n (Fin.castSucc j) ω
    rw [envN_jet_56d] at h1
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcM : ∀ n, IntegrableOn (fun ω : V => Kb ^ 2 * (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2) (gridCube (h n) 0) := fun n =>
    (integrableOn_gridCube (((continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)).pow 2) (h n) 0).const_mul _
  have hsi : ∀ n, IntegrableOn (fun ω => s n ω ^ 2) (gridCube (d := d) (h n) 0) := fun n =>
    (hcM n).mono' ((hSm n _).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsMe n ω)
  set X := fun n => ∫ ω in gridCube (d := d) (h n) 0, s n ω ^ 2
  set T := fun n => ∫ ω in An n, s n ω ^ 2
  have hJX : ∀ n, J n = cD * X n := fun n => by
    simp only [J, X, whitN_56d, of_apply, s, ← sq]; rfl
  set R0 : ℝ := 1 / (1 + d)
  have hR0 : 0 < R0 := by positivity
  set B1 := ∫ ω in closedBall (0 : V) 1, (1 + ‖ω‖) ^ (-(2 * P.γ j))
  set C3 := Kb ^ 2 * (B1 + CT * R0 ^ ((d : ℝ) - 2 * P.γ j - 2 * P.s))
  have hdiff : ∀ᶠ n in atTop, 0 ≤ X n - T n ∧ X n - T n ≤ C3 := by
    filter_upwards [hNh.eventually (gt_mem_nhds pi_pos)] with n h1
    have hsub : An n ⊆ gridCube (h n) 0 := fun ω hω => by
      have := hh n
      rw [mem_gridCube (by simp; positivity)]
      simp only [sub_zero, one_mul]
      rw [le_div_iff₀ this]
      exact (mul_le_mul_of_nonneg_right ((hle ω).trans hω.2) this.le).trans h1.le
    have e : X n - T n = ∫ ω in gridCube (d := d) (h n) 0 \ An n, s n ω ^ 2 := by
      have := integral_inter_add_sdiff (hAm n) (hsi n)
      rw [inter_eq_self_of_subset_right hsub] at this
      simp only [X, T]; linarith
    rw [e]
    refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
    have hcov : gridCube (d := d) (h n) 0 \ An n ⊆ (gridCube (h n) 0 ∩ closedBall 0 1) ∪ (gridCube (h n) 0 ∩ {ω | R0 * N n < ‖ω‖}) := by
      rintro ω ⟨h2, h3⟩
      by_cases h4 : 1 ≤ ‖(WithLp.toLp 2 ω : E)‖
      · right; refine ⟨h2, ?_⟩
        have h5 : N n < ‖(WithLp.toLp 2 ω : E)‖ := not_le.1 fun h => h3 ⟨h4, h⟩
        have h6 := h5.trans_le (hup ω)
        show R0 * N n < ‖ω‖
        simp only [R0]; rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]; linarith
      · left; exact ⟨h2, mem_closedBall_zero_iff.2 ((hle ω).trans (not_le.1 h4).le)⟩
    have m1 : MeasurableSet (gridCube (d := d) (h n) 0 ∩ closedBall 0 1) := (gridCube_measurable _ _).inter isClosed_closedBall.measurableSet
    have m2 : MeasurableSet (gridCube (d := d) (h n) 0 ∩ {ω : V | R0 * N n < ‖ω‖}) :=
      (gridCube_measurable _ _).inter (measurableSet_lt measurable_const measurable_norm)
    have hiu : IntegrableOn (fun ω => s n ω ^ 2) ((gridCube (d := d) (h n) 0 ∩ closedBall 0 1) ∪ (gridCube (h n) 0 ∩ {ω | R0 * N n < ‖ω‖})) :=
      (hsi n).mono_set (union_subset inter_subset_left inter_subset_left)
    have g1 : ∫ ω in gridCube (d := d) (h n) 0 \ An n, s n ω ^ 2 ≤ ∫ ω in (gridCube (d := d) (h n) 0 ∩ closedBall 0 1) ∪
        (gridCube (h n) 0 ∩ {ω | R0 * N n < ‖ω‖}), s n ω ^ 2 :=
      setIntegral_mono_set hiu (Eventually.of_forall fun ω => sq_nonneg _) (Eventually.of_forall hcov)
    have g2 : ∫ ω in (gridCube (d := d) (h n) 0 ∩ closedBall 0 1) ∪ (gridCube (h n) 0 ∩ {ω | R0 * N n < ‖ω‖}), s n ω ^ 2 ≤
        (∫ ω in gridCube (d := d) (h n) 0 ∩ closedBall 0 1, s n ω ^ 2) + ∫ ω in gridCube (h n) 0 ∩ {ω | R0 * N n < ‖ω‖}, s n ω ^ 2 := by
      have i1 := (hsi n).mono_set (inter_subset_left (t := closedBall (0 : V) 1))
      have i2 := (hsi n).mono_set (inter_subset_left (t := {ω : V | R0 * N n < ‖ω‖}))
      rw [← integral_add_measure i1 i2]
      exact integral_mono_measure (Measure.restrict_union_le _ _) (Eventually.of_forall fun ω => sq_nonneg _) (Integrable.add_measure (show Integrable _ (volume.restrict _) from i1) i2)
    have g3 : ∀ S : Set V, S ⊆ gridCube (h n) 0 → ∫ ω in S, s n ω ^ 2 ≤
        Kb ^ 2 * ∫ ω in S, (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 := fun S hS' => by
      rw [← integral_const_mul]
      exact integral_mono ((hsi n).mono_set hS') ((hcM n).mono_set hS') fun ω => hsMe n ω
    have g4 := env_ball_56d hN P.s_gt hh hh1 (P.γ_nonneg j) 1 n
    have g5 := hT R0 hR0 n
    rw [show N n ^ ((d : ℝ) - 2 * P.γ j) = 1 by rw [hj, sub_self, rpow_zero], mul_one] at g5
    refine g1.trans (g2.trans ((add_le_add ((g3 _ inter_subset_left).trans (mul_le_mul_of_nonneg_left g4 (sq_nonneg _)))
      ((g3 _ inter_subset_left).trans (mul_le_mul_of_nonneg_left g5 (sq_nonneg _)))).trans (le_of_eq ?_)))
    simp only [C3, B1]; ring
  have hXt : Tendsto X atTop atTop := by
    have h1 : Tendsto (fun n => cL / Cm / cD * Real.log (N n)) atTop atTop :=
      (Real.tendsto_log_atTop.comp hNt).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop (hlow.mono fun n hn => ?_) h1
    rw [hJX] at hn
    rw [div_mul_eq_mul_div, div_le_iff₀ hcD0]; linarith
  have hr : Tendsto (fun n => T n / X n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => (X n - T n) / X n) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (hXt.const_div_atTop C3)
      · filter_upwards [hdiff, hXt.eventually_gt_atTop 0] with n h1 h2; exact div_nonneg h1.1 h2.le
      · filter_upwards [hdiff, hXt.eventually_gt_atTop 0] with n h1 h2; exact div_le_div_of_nonneg_right h1.2 h2.le
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hXt.eventually_gt_atTop 0] with n h3; field_simp; ring
  have h4 := hr.inv₀ one_ne_zero
  rw [inv_one] at h4
  refine h4.congr fun n => ?_
  rw [inv_div]
  show X n / T n = J n / ((volume (closure Dd)).toReal / (2 * (2 * π) ^ d) * T n)
  rw [hJX, show (volume (closure Dd)).toReal / (2 * (2 * π) ^ d) = cD by simp only [hcD]; rw [div_div, mul_comm 2], mul_div_mul_left _ _ hcD0.ne']

/-- **(b)**: `(Δ_hĨ^ε_hΔ_h)_{εa} → 0` for every jet coordinate `a`. -/
theorem nugget_decouple_56d (hpos : ∀ n a, 0 < whitN_56d Dd P.f0R P.g0R σ (h n) a a)
    (hε : ∃ C : ℝ, ∀ n, delN_56d Dd P.f0R P.g0R σ (h n) (Fin.last q) ^ 2 ≤ C * h n ^ d) (j : Fin q) (hj : 2 * P.γ j ≤ d) :
    Tendsto (fun n => P3norm (delN_56d Dd P.f0R P.g0R σ (h n)) (whitN_56d Dd P.f0R P.g0R σ (h n)) (Fin.last q) (Fin.castSucc j))
      atTop (𝓝 0) := by
  have hNh := P.Nh_tendsto_56d hB hd hσ hh hh1 htend hN hDd0 hC1
  obtain ⟨C1, hC1⟩ := hC1
  obtain ⟨Kb, hKb, hS, hSm, hSe0, hSe⟩ := P.symN_env_56d hB hσ hh hh1 hN
  obtain ⟨cL, hcL, hL⟩ := int_env_pow_56d hN P.s_gt hh hh1 (P.γ_nonneg j)
  obtain ⟨CT, hCT, hT⟩ := env_tail_56d hN P.s_gt hh hh1 hd (P.γ_nonneg j)
  obtain ⟨Cε, hε⟩ := hε
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d / 2 with hcD
  have hcD0 : 0 < cD := by positivity
  set J := fun n => whitN_56d Dd P.f0R P.g0R σ (h n)
  set Δ := fun n => delN_56d Dd P.f0R P.g0R σ (h n)
  set S := fun n => symN_56d P.f0R P.g0R σ (h n)
  have hΔpos : ∀ n a, 0 < Δ n a := fun n a => rpow_pos_of_pos (hpos n a) _
  have hΔsq : ∀ n a, Δ n a ^ 2 * J n a a = 1 := fun n a => by
    have : Δ n a ^ 2 = (J n a a)⁻¹ := by
      simp only [Δ, delN_56d]
      rw [← rpow_natCast, ← rpow_mul (hpos n a).le, show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
    rw [this, inv_mul_cancel₀ (hpos n a).ne']
  have hC1p : 0 < C1 := by
    by_contra h0; push Not at h0
    have h1 := lt_of_lt_of_le (mul_pos hcL (rpow_pos_of_pos (hN.pos 0) _)) ((hL 0).trans (hC1 0 j))
    exact absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h0 (hpos 0 (Fin.castSucc j)).le))
  -- `Δ_a²N^{d-2γ} ≤ C`
  have hΔN : ∀ n, Δ n (Fin.castSucc j) ^ 2 * N n ^ ((d : ℝ) - 2 * P.γ j) ≤ C1 / cL := fun n => by
    rw [le_div_iff₀ hcL]
    have h1 := (hL n).trans (hC1 n j)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Δ n (Fin.castSucc j)))
    have h3 := hΔsq n (Fin.castSucc j)
    simp only [J] at h3
    calc _ = Δ n (Fin.castSucc j) ^ 2 * (cL * N n ^ ((d : ℝ) - 2 * P.γ j)) := by ring
      _ ≤ _ := h2
      _ = C1 * (Δ n (Fin.castSucc j) ^ 2 * whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j)) := by ring
      _ = C1 := by rw [h3, mul_one]
  have hmem : ∀ n a, MemLp (S n a) 2 (volume.restrict (gridCube (d := d) (h n) 0)) := fun n a =>
    memLp_two_gridCube_of_bound (hSm n a) (B := Kb) fun ω => (hS n a ω).trans (mul_le_of_le_one_right hKb (by
      refine Fin.lastCases ?_ (fun j => ?_) a
      · simp
      · rw [envN_jet_56d]
        exact mul_le_one₀ (mEnv_le_one (P.γ_nonneg j) ω) (phi_nonneg_56d (hN.pos n).le _) (phi_le_one_56d _ _ _ _)))
  set μ := fun n => volume.restrict (gridCube (d := d) (h n) 0)
  have hself : ∀ n a, ∫ ω, (Δ n a * S n a ω) ^ 2 ∂μ n = 1 / cD := fun n a => by
    have h1 := hΔsq n a
    simp only [J, whitN_56d, of_apply] at h1
    have e : ∀ ω, (Δ n a * S n a ω) ^ 2 = Δ n a ^ 2 * (symN_56d P.f0R P.g0R σ (h n) a ω * symN_56d P.f0R P.g0R σ (h n) a ω) := fun ω => by
      simp only [S]; ring
    simp only [e]
    rw [integral_const_mul, eq_div_iff hcD0.ne', ← h1]; ring
  have hentry : ∀ n, P3norm (Δ n) (J n) (Fin.last q) (Fin.castSucc j) =
      cD * ∫ ω, (Δ n (Fin.last q) * S n (Fin.last q) ω) * (Δ n (Fin.castSucc j) * S n (Fin.castSucc j) ω) ∂μ n := fun n => by
    rw [P3norm_apply]
    simp only [J, whitN_56d, of_apply]
    have e : ∀ ω, (Δ n (Fin.last q) * S n (Fin.last q) ω) * (Δ n (Fin.castSucc j) * S n (Fin.castSucc j) ω) =
        Δ n (Fin.last q) * Δ n (Fin.castSucc j) * (symN_56d P.f0R P.g0R σ (h n) (Fin.last q) ω * symN_56d P.f0R P.g0R σ (h n) (Fin.castSucc j) ω) :=
      fun ω => by simp only [S]; ring
    simp only [e]; rw [integral_const_mul]; ring
  -- the two pieces
  have hin : ∀ R : ℝ, 0 < R → ∀ n, ∫ ω in closedBall (0 : V) (R * N n), (Δ n (Fin.last q) * S n (Fin.last q) ω) ^ 2 ∂μ n ≤
      Cε * (σ⁻¹) ^ 2 * (2 * R) ^ d * (N n * h n) ^ d := fun R hR n => by
    have hNp := hN.pos n
    have hfin : volume (closedBall (0 : V) (R * N n)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hv : volume.real (closedBall (0 : V) (R * N n)) = (2 * (R * N n)) ^ d := by
      rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)]
    have hpt : ∀ ω, (Δ n (Fin.last q) * S n (Fin.last q) ω) ^ 2 ≤ Δ n (Fin.last q) ^ 2 * (σ⁻¹) ^ 2 := fun ω => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hSe0 n ω).le (hSe n ω) 2) (sq_nonneg _)
    have hr : (μ n).restrict (closedBall (0 : V) (R * N n)) ≤ volume.restrict (closedBall (0 : V) (R * N n)) :=
      Measure.restrict_mono_measure Measure.restrict_le_self _
    have i1 : IntegrableOn (fun _ : V => Δ n (Fin.last q) ^ 2 * (σ⁻¹) ^ 2) (closedBall (0 : V) (R * N n)) := integrableOn_const hfin
    calc _ ≤ ∫ ω in closedBall (0 : V) (R * N n), Δ n (Fin.last q) ^ 2 * (σ⁻¹) ^ 2 ∂μ n :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) (Integrable.mono_measure (show Integrable _ (volume.restrict _) from i1) hr) (Eventually.of_forall hpt)
      _ ≤ ∫ ω in closedBall (0 : V) (R * N n), Δ n (Fin.last q) ^ 2 * (σ⁻¹) ^ 2 :=
          integral_mono_measure hr (Eventually.of_forall fun ω => by positivity) i1
      _ = Δ n (Fin.last q) ^ 2 * ((σ⁻¹) ^ 2 * (2 * (R * N n)) ^ d) := by rw [setIntegral_const, hv, smul_eq_mul]; ring
      _ ≤ Cε * h n ^ d * ((σ⁻¹) ^ 2 * (2 * (R * N n)) ^ d) := mul_le_mul_of_nonneg_right (hε n) (by positivity)
      _ = _ := by rw [← mul_assoc 2 R, mul_pow (2 * R), mul_pow (N n)]; ring
  have hout : ∀ R : ℝ, 0 < R → ∀ n, ∫ ω in (closedBall (0 : V) (R * N n))ᶜ, (Δ n (Fin.castSucc j) * S n (Fin.castSucc j) ω) ^ 2 ∂μ n ≤
      Kb ^ 2 * CT * (C1 / cL) * R ^ ((d : ℝ) - 2 * P.γ j - 2 * P.s) := fun R hR n => by
    have hset : (closedBall (0 : V) (R * N n))ᶜ = {ω | R * N n < ‖ω‖} := by ext ω; simp
    have hmc : MeasurableSet (closedBall (0 : V) (R * N n))ᶜ := isClosed_closedBall.measurableSet.compl
    have e1 : (μ n).restrict (closedBall (0 : V) (R * N n))ᶜ = volume.restrict (gridCube (d := d) (h n) 0 ∩ {ω | R * N n < ‖ω‖}) := by
      simp only [μ]; rw [Measure.restrict_restrict hmc, hset, inter_comm]
    rw [e1]
    have hcM : IntegrableOn (fun ω : V => Δ n (Fin.castSucc j) ^ 2 * Kb ^ 2 * (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2)
        (gridCube (h n) 0 ∩ {ω | R * N n < ‖ω‖}) :=
      IntegrableOn.mono_set (t := gridCube (h n) 0)
        ((integrableOn_gridCube (((continuous_mEnv _ _).mul (phi_continuous_56d _ _ _)).pow 2) (h n) 0).const_mul _) inter_subset_left
    have h1 := integral_mono_of_nonneg (μ := volume.restrict (gridCube (d := d) (h n) 0 ∩ {ω | R * N n < ‖ω‖}))
      (f := fun ω => (Δ n (Fin.castSucc j) * S n (Fin.castSucc j) ω) ^ 2) (Eventually.of_forall fun ω => sq_nonneg _) hcM
      (Eventually.of_forall fun ω => by
        have h2 := hS n (Fin.castSucc j) ω
        rw [envN_jet_56d] at h2
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs, mul_pow] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (Δ n (Fin.castSucc j)))
        exact (le_of_eq (mul_pow _ _ _)).trans (h4.trans (le_of_eq (mul_assoc _ _ _).symm)))
    refine h1.trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hT R hR n) (by positivity)).trans ?_
    calc _ = Kb ^ 2 * CT * R ^ ((d : ℝ) - 2 * P.γ j - 2 * P.s) * (Δ n (Fin.castSucc j) ^ 2 * N n ^ ((d : ℝ) - 2 * P.γ j)) := by ring
      _ ≤ Kb ^ 2 * CT * R ^ ((d : ℝ) - 2 * P.γ j - 2 * P.s) * (C1 / cL) := mul_le_mul_of_nonneg_left (hΔN n) (by positivity)
      _ = _ := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε0
  -- choose `η`, `R`, then `n`
  set η := ε / 4 with hη
  have hη0 : 0 < η := by positivity
  set Q := Kb ^ 2 * CT * (C1 / cL)
  have hQ : 0 ≤ Q := by positivity
  have hexp : 0 < 2 * P.γ j + 2 * P.s - d := by have := P.γ_nonneg j; have := P.s_gt; have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hRt : Tendsto (fun R : ℝ => cD / (2 * η) * (Q * R ^ (-(2 * P.γ j + 2 * P.s - d)))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp).const_mul Q).const_mul (cD / (2 * η))
  obtain ⟨R, hR1, hR2⟩ := ((hRt.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and (eventually_gt_atTop 0)).exists
  have hnt : Tendsto (fun n => cD / (2 * η) * (Cε * (σ⁻¹) ^ 2 * (2 * R) ^ d * (N n * h n) ^ d)) atTop (𝓝 0) := by
    have h0 := hNh.pow d
    rw [zero_pow (by omega : d ≠ 0)] at h0
    have h5 := (h0.const_mul (Cε * (σ⁻¹) ^ 2 * (2 * R) ^ d)).const_mul (cD / (2 * η))
    rw [mul_zero, mul_zero] at h5; exact h5
  filter_upwards [hnt.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with n hn
  rw [Real.dist_eq, sub_zero]
  show |P3norm (Δ n) (J n) (Fin.last q) (Fin.castSucc j)| < ε
  rw [hentry, abs_mul, abs_of_pos hcD0]
  have h1 := cross_split_56d (μ := μ n) ((hmem n (Fin.last q)).const_mul (Δ n (Fin.last q)))
    ((hmem n (Fin.castSucc j)).const_mul (Δ n (Fin.castSucc j))) (B := closedBall (0 : V) (R * N n)) isClosed_closedBall.measurableSet hη0
  rw [hself, hself] at h1
  have h2 := add_le_add (hin R hR2 n) (hout R hR2 n)
  have h3 : |∫ ω, (Δ n (Fin.last q) * S n (Fin.last q) ω) * (Δ n (Fin.castSucc j) * S n (Fin.castSucc j) ω) ∂μ n| ≤
      η / 2 * (1 / cD + 1 / cD) + 1 / (2 * η) * (Cε * (σ⁻¹) ^ 2 * (2 * R) ^ d * (N n * h n) ^ d + Q * R ^ (-(2 * P.γ j + 2 * P.s - d))) := by
    refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2.trans (le_of_eq ?_)) (by positivity)))
    congr 3; ring
  have h4 := mul_le_mul_of_nonneg_left h3 hcD0.le
  refine lt_of_le_of_lt h4 ?_
  have e : cD * (η / 2 * (1 / cD + 1 / cD) + 1 / (2 * η) * (Cε * (σ⁻¹) ^ 2 * (2 * R) ^ d * (N n * h n) ^ d + Q * R ^ (-(2 * P.γ j + 2 * P.s - d)))) =
      η + cD / (2 * η) * (Cε * (σ⁻¹) ^ 2 * (2 * R) ^ d * (N n * h n) ^ d) + cD / (2 * η) * (Q * R ^ (-(2 * P.γ j + 2 * P.s - d))) := by
    field_simp; ring
  rw [e]; linarith

end Setting

end P1ScoreFamily

end MLEJets.Bridge
end
