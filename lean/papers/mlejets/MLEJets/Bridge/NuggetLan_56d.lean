import MLEJets.Bridge.NuggetOrders_56d
import MLEJets.Bridge.SemiparReview_55l
import MLEJets.Bridge.LinExper_55i

/-!
# `thm:nugget`: size of `Ĩ^ε_{h,εε}`, the conditions (V3) and local asymptotic normality

Paper: `supp/part2.tex` l.12–26.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Metric
open GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Christoffel

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "V" => (Fin d → ℝ)

section Scale

variable {s c₁ c₂ : ℝ} {h N : ℕ → ℝ} (hN : NoiseFreq_56d d s h N c₁ c₂) (hs : (d : ℝ) < s) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
include hN hs hh hh1

/-- `∫_{|ω|≤κN_h}(1+|ω|)^{-2γ} ≤ C∫_{C_h}(m_γφ_h)²` for large `n`. -/
theorem ball_le_env_56d (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {γ : ℝ} (hγ : 0 ≤ γ) (hγd : 2 * γ ≤ d) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∫ ω in closedBall (0 : V) (κ * N n), (1 + ‖ω‖) ^ (-(2 * γ)) ≤
      C * ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) γ ω * phi_56d s (N n) (h n) ω) ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have hNt := hN.tendsto hs hh hh1 hd htend
  rcases hγd.lt_or_eq with hlt | heq
  · obtain ⟨C1, hC1, H1⟩ := ball_int_56d hd hγ hlt
    obtain ⟨cL, hcL, hL⟩ := int_env_pow_56d hN hs hh hh1 hγ
    refine ⟨C1 * κ ^ ((d : ℝ) - 2 * γ) / cL, by positivity, Eventually.of_forall fun n => ?_⟩
    have hNp := hN.pos n
    refine (H1 _ (by positivity)).trans ?_
    rw [mul_rpow hκ0.le hNp.le, div_mul_eq_mul_div, le_div_iff₀ hcL]
    have := mul_le_mul_of_nonneg_left (hL n) (by positivity : 0 ≤ C1 * κ ^ ((d : ℝ) - 2 * γ))
    linarith
  · obtain ⟨C1, hC1, H1⟩ := crit_int_56d hd
    obtain ⟨cL, hcL, hL⟩ := env_lower_crit_56d hN hs hh hh1 hd htend heq
    set b := 1 + Real.log (2 * κ)
    have hb : 0 ≤ b := by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * κ); positivity
    refine ⟨C1 * 2 / cL, by positivity, ?_⟩
    filter_upwards [hL, hNt.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp hNt).eventually_ge_atTop b] with n h1 h2 h3
    have hNp := hN.pos n
    have h2' : 1 ≤ 2 * κ * N n := by nlinarith
    have hsub : closedBall (0 : V) (κ * N n) ⊆ ball 0 (2 * κ * N n) := closedBall_subset_ball (by nlinarith)
    rw [heq]
    have h4 : ∫ ω in closedBall (0 : V) (κ * N n), (1 + ‖ω‖) ^ (-(d : ℝ)) ≤ ∫ ω in ball (0 : V) (2 * κ * N n), (1 + ‖ω‖) ^ (-(d : ℝ)) :=
      setIntegral_mono_set (((wpow_cont_56d _).continuousOn.integrableOn_compact (isCompact_closedBall _ (2 * κ * N n))).mono_set
        ball_subset_closedBall) (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall hsub)
    refine h4.trans ((H1 _ h2').trans ?_)
    rw [Real.log_mul (by positivity) hNp.ne', div_mul_eq_mul_div, le_div_iff₀ hcL]
    simp only [Function.comp_apply] at h3
    have h5 : 1 + (Real.log (2 * κ) + Real.log (N n)) ≤ 2 * Real.log (N n) := by simp only [b] at h3; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hC1
    have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C1 * 2)
    nlinarith

end Scale

lemma eball_le_56d (e : ℝ) (he : 0 ≤ e) (R : ℝ) :
    (∫⁻ ω in closedBall (0 : E) R, ENNReal.ofReal ((1 + ‖ω‖) ^ (-e))).toReal ≤ ∫ ω in closedBall (0 : V) R, (1 + ‖ω‖) ^ (-e) := by
  have hle : ∀ η : V, ‖η‖ ≤ ‖(WithLp.toLp 2 η : E)‖ := fun η => by
    simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 η : E)
  have hi : IntegrableOn (fun ω : V => (1 + ‖ω‖) ^ (-e)) (closedBall 0 R) :=
    (wpow_cont_56d e).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  let e2 := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e2 volume volume := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have h1 : ∫⁻ ω in closedBall (0 : E) R, ENNReal.ofReal ((1 + ‖ω‖) ^ (-e)) =
      ∫⁻ y in e2 ⁻¹' closedBall (0 : E) R, ENNReal.ofReal ((1 + ‖(WithLp.toLp 2 y : E)‖) ^ (-e)) :=
    (hmp.setLIntegral_comp_preimage_emb e2.measurableEmbedding _ _).symm
  have hsub : e2 ⁻¹' closedBall (0 : E) R ⊆ closedBall (0 : V) R := fun y hy =>
    mem_closedBall_zero_iff.2 ((hle y).trans (mem_closedBall_zero_iff.1 hy))
  have h2 : ∫⁻ y in e2 ⁻¹' closedBall (0 : E) R, ENNReal.ofReal ((1 + ‖(WithLp.toLp 2 y : E)‖) ^ (-e)) ≤
      ∫⁻ y in closedBall (0 : V) R, ENNReal.ofReal ((1 + ‖y‖) ^ (-e)) :=
    (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos (by positivity) (by linarith [hle y]) (by linarith))).trans
      (lintegral_mono_set hsub)
  rw [h1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) (wpow_cont_56d e).aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ h2
  exact (hi.lintegral_lt_top).ne

namespace P1ScoreFamily

variable (P : P1ScoreFamily q (P2Vec r) d)

section Setting

variable (hB : GradB2_56d (P.ℓ P.θ0 P.η0) P.sc P.γ) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {σ : ℝ} (hσ : 0 < σ)
    {h N : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0)) {c₁ c₂ : ℝ}
    (hN : NoiseFreq_56d d P.s h N c₁ c₂) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (m : ∀ n, Fin (K n) → Fin d → ℤ)
    (hm : ∀ n, Function.Injective (m n)) (hx : ∀ n, x n = fun j => h n • zE (m n j))
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hC1 : ∃ C : ℝ, ∀ n (j : Fin q), ∫ ω in gridCube (d := d) (h n) 0, (mEnv (h n) (P.γ j) ω * phi_56d P.s (N n) (h n) ω) ^ 2 ≤
      C * whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) (Fin.castSucc j))

include hB hd hγd hσ hh hh1 htend hN hm hx hDm hDd hDd0 hDf hgrid hC1

/-- **(a), noise variance**: `Ĩ^ε_{h,εε} ∼ n/(2σ_ε⁴)`, and the conditions (V3) of `sec:nuggetlan` for `Δ_h`. -/
theorem nugget_noise_56d :
    Tendsto (fun n => whitN_56d Dd P.f0R P.g0R σ (h n) (Fin.last q) (Fin.last q) / ((K n : ℝ) / (2 * σ ^ 2))) atTop (𝓝 1) ∧
    (∃ Cn : ℝ, ∀ᶠ n in atTop, delN_56d Dd P.f0R P.g0R σ (h n) (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) ∧
    ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, delN_56d Dd P.f0R P.g0R σ (h n) (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hs0 : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  obtain ⟨hpos, hΔ0, ⟨Cε, hε⟩, hinfo⟩ := P.nugget_info_56d hB hd hγd hσ hh hh1 htend hN K x m hm hx hDm hDd hDd0 hDf hgrid hC1
  obtain ⟨Kb, hKb, hS, hSm, hSe0, hSe⟩ := P.symN_env_56d hB hσ hh hh1 hN
  have hK := card_grid_56d hd hh htend hDd hDd0 hDf hgrid
  have hxD : ∀ n j, x n j ∈ Dd := fun n j => by rw [hx n]; exact (hgrid n _).2 ⟨j, rfl⟩
  set J := fun n => whitN_56d Dd P.f0R P.g0R σ (h n)
  set Δ := fun n => delN_56d Dd P.f0R P.g0R σ (h n)
  have hΔpos : ∀ n a, 0 < Δ n a := fun n a => rpow_pos_of_pos (hpos n a) _
  have hΔsq : ∀ n a, Δ n a ^ 2 = (J n a a)⁻¹ := fun n a => by
    simp only [Δ, delN_56d]
    rw [← rpow_natCast, ← rpow_mul (hpos n a).le, show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
  -- `I_{εε}/Ĩ_{εε} → 1`
  have h1 : Tendsto (fun n => P.rawInfo K x σ n (Fin.last q) (Fin.last q) / J n (Fin.last q) (Fin.last q)) atTop (𝓝 1) := by
    have h2 := ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 hinfo) (Fin.last q))) (Fin.last q)).add_const 1
    simp only [Matrix.zero_apply, zero_add] at h2
    refine h2.congr fun n => ?_
    rw [P3norm_apply, Matrix.sub_apply]
    have h3 := hΔsq n (Fin.last q)
    have h4 := (hpos n (Fin.last q)).ne'
    calc _ = Δ n (Fin.last q) ^ 2 * (P.rawInfo K x σ n (Fin.last q) (Fin.last q) - J n (Fin.last q) (Fin.last q)) + 1 := by
          simp only [Δ, J]; ring
      _ = _ := by
          rw [h3]; have h5 : J n (Fin.last q) (Fin.last q) ≠ 0 := h4
          field_simp; ring
  have h2 : Tendsto (fun n => P.rawInfo K x σ n (Fin.last q) (Fin.last q) / ((K n : ℝ) / (2 * σ ^ 2))) atTop (𝓝 1) := by
    obtain ⟨-, -, h3, -⟩ := P.noisy_nlnoise K x (fun _ _ => 1) (fun _ _ => one_pos) σ hσ (P2Atoms.triv (q + 1) r K) hDd hxD hK
    refine h3.congr fun n => ?_
    rw [P.noisy_info_eq K x σ hσ (fun _ _ => 1) (fun _ _ => one_pos) (P2Atoms.triv (q + 1) r K) n]
    rfl
  have h3 : Tendsto (fun n => J n (Fin.last q) (Fin.last q) / ((K n : ℝ) / (2 * σ ^ 2))) atTop (𝓝 1) := by
    have h4 := h2.div h1 one_ne_zero
    rw [div_one] at h4
    refine h4.congr' ?_
    filter_upwards [h1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n h5
    have h6 := (hpos n (Fin.last q)).ne'
    have h7 : P.rawInfo K x σ n (Fin.last q) (Fin.last q) ≠ 0 := fun h0 => by rw [h0, zero_div] at h5; exact lt_irrefl _ h5
    simp only [Pi.div_apply, J] at h5 ⊢
    field_simp
  have h4 : ∀ᶠ n in atTop, (K n : ℝ) ≤ 4 * σ ^ 2 * J n (Fin.last q) (Fin.last q) := by
    filter_upwards [h3.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)), hK.eventually_gt_atTop 0] with n h5 h6
    rw [lt_div_iff₀ (by positivity)] at h5
    have e : (1 : ℝ) / 2 * ((K n : ℝ) / (2 * σ ^ 2)) = K n / (4 * σ ^ 2) := by field_simp; ring
    rw [e, div_lt_iff₀ (by positivity)] at h5; linarith
  refine ⟨h3, ⟨4 * σ ^ 2, h4.mono fun n hn => ?_⟩, ?_⟩
  · show Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ _
    rw [hΔsq, inv_mul_le_iff₀ (hpos n _)]; linarith
  -- `Kₙ ≤ C N_h^s`
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d / 2
  have hcD0 : 0 < cD := by positivity
  have h5 : ∀ n, J n (Fin.last q) (Fin.last q) ≤ cD * ((σ⁻¹) ^ 2 * (2 * π) ^ d) * (h n ^ d)⁻¹ := fun n => by
    have hn := hh n
    have hv : volume.real (gridCube (d := d) (h n) 0) = (2 * π / h n) ^ d := by
      rw [measureReal_def, volume_gridCube (by simp; positivity)]; congr 1; ring
    simp only [J, whitN_56d, of_apply]
    have h6 : ∫ ω in gridCube (d := d) (h n) 0, symN_56d P.f0R P.g0R σ (h n) (Fin.last q) ω * symN_56d P.f0R P.g0R σ (h n) (Fin.last q) ω ≤
        ∫ ω in gridCube (d := d) (h n) 0, (σ⁻¹) ^ 2 :=
      integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_self_nonneg _) (integrableOn_const (volume_gridCube_ne_top _ _))
        (Eventually.of_forall fun ω => by
          show _ ≤ (σ⁻¹) ^ 2
          rw [sq]; exact mul_le_mul (hSe n ω) (hSe n ω) (hSe0 n ω).le (inv_pos.2 hσ).le)
    refine (mul_le_mul_of_nonneg_left h6 hcD0.le).trans (le_of_eq ?_)
    rw [setIntegral_const, hv, smul_eq_mul, div_pow]; ring
  set CK := 4 * σ ^ 2 * (cD * ((σ⁻¹) ^ 2 * (2 * π) ^ d)) / c₁
  have hc₁ := hN.c₁_pos
  have hCK : 0 < CK := by positivity
  have h6 : ∀ᶠ n in atTop, (K n : ℝ) ≤ CK * N n ^ P.s := h4.mono fun n hn => by
    have hhd := pow_pos (hh n) d
    have h7 : (h n ^ d)⁻¹ ≤ N n ^ P.s / c₁ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hhd hc₁, one_mul]; exact hN.lo n
    refine hn.trans ((mul_le_mul_of_nonneg_left (h5 n) (by positivity)).trans ?_)
    calc _ = 4 * σ ^ 2 * (cD * ((σ⁻¹) ^ 2 * (2 * π) ^ d)) * (h n ^ d)⁻¹ := by ring
      _ ≤ 4 * σ ^ 2 * (cD * ((σ⁻¹) ^ 2 * (2 * π) ^ d)) * (N n ^ P.s / c₁) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by simp only [CK]; ring
  set κ := max 1 (CK ^ P.s⁻¹)
  have h7 : ∀ᶠ n in atTop, (K n : ℝ) ^ P.s⁻¹ ≤ κ * N n := h6.mono fun n hn => by
    have hNp := hN.pos n
    calc (K n : ℝ) ^ P.s⁻¹ ≤ (CK * N n ^ P.s) ^ P.s⁻¹ := rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)
      _ = CK ^ P.s⁻¹ * N n := by rw [mul_rpow hCK.le (by positivity), ← rpow_mul hNp.le, mul_inv_cancel₀ hs0.ne', rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hNp.le
  choose Cb hCb0 hCb using fun j => ball_le_env_56d hN P.s_gt hh hh1 hd htend (P.γ_nonneg j) (hγd j) (κ := κ) (le_max_left _ _)
  obtain ⟨C1, hC1⟩ := hC1
  refine ⟨∑ j, Cb j * |C1|, ?_⟩
  filter_upwards [h7, eventually_all.2 hCb] with n h8 h9 j
  have h10 : P.Jε K n j ≤ Cb j * (|C1| * J n (Fin.castSucc j) (Fin.castSucc j)) := by
    refine (eball_le_56d (2 * P.γ j) (by have := P.γ_nonneg j; positivity) _).trans ?_
    have hsub : closedBall (0 : V) ((K n : ℝ) ^ P.s⁻¹) ⊆ closedBall 0 (κ * N n) := closedBall_subset_closedBall h8
    refine (setIntegral_mono_set ((wpow_cont_56d _).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall hsub)).trans ((h9 j).trans ?_)
    exact mul_le_mul_of_nonneg_left ((hC1 n j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hpos n _).le)) (hCb0 j)
  show Δ n (Fin.castSucc j) ^ 2 * _ ≤ _
  have h11 : Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cb j * |C1| := by
    rw [hΔsq, inv_mul_le_iff₀ (hpos n _)]
    calc _ ≤ _ := h10
      _ = _ := by simp only [J]; ring
  exact h11.trans (Finset.single_le_sum (f := fun j => Cb j * |C1|) (fun j _ => mul_nonneg (hCb0 j) (abs_nonneg _)) (Finset.mem_univ j))

end Setting

variable (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`noisy_lan` in the form `LANAt`** (expansion along every bounded sequence, on the experiment of the Gaussian laws). -/
theorem noisy_lanAt_56d [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) :
    LANAt (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.η₀ := by
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set Bs := P.noisyBase K x Δ hΔ σ0sq hσ
  have hdm : ∀ n a, Measurable (C.dF n C.η0 a) := fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hKb : ∀ n a ω, |C.dF n C.η0 a ω| ≤ (P.Cb * Δ n a) * Bs.f0 ω := fun n a ω => by
    show |P.noisyDF Δ n P.η0 a ω| ≤ (P.Cb * Δ n a) * Real.exp (P.ℓ P.θ0 P.η0 ω)
    unfold noisyDF
    by_cases h : a = Fin.last q
    · simp only [h, dite_true, Pi.zero_apply, abs_zero]
      have := P.Cb_nonneg; have := hΔ n (Fin.last q); positivity
    · simp only [h, dite_false]
      have hu : (0 : Fin (q + 1) → ℝ) ∈ P.noisyU Δ σ0sq n := by
        refine ⟨by rw [map_zero, p3Loc_zero]; exact P.θ0_mem, by simp [hσ.le]⟩
      have hb := (P.symb_at Δ σ0sq hΔ n hu).1 (a.castPred h) ω
      rw [map_zero] at hb
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (hb.trans ?_) (Real.exp_pos _).le
      have hm := P.m_bd (a.castPred h) ω
      have h0 : 0 ≤ jetΔ Δ n (a.castPred h) := (hΔ n _).le
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h0 hm.2) P.Cb_nonneg
  have hdi : ∀ n a, Integrable (C.dF n C.η0 a) := fun n a =>
    (Bs.f0_int.const_mul (P.Cb * Δ n a)).mono' (hdm n a).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hKb n a ω)
  have hFm : ∀ n u, Measurable (C.F n u C.η0) := fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hMm : ∀ n a, Measurable (fun z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) := fun n a =>
    ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _
  have hreg := P2CovData.l2Rep_Reg Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
    (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm hMm
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  exact MLEJets.NlBeta.lanAt_of_rep_55l C (P2Atoms.triv (q + 1) r K) Bs _ rfl
    (C.l2Rep_whitens Bs (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)))
    (fun n a => by
      simp only [L2Rep.D, L2Rep.dr]
      congr 1
      funext z
      exact P.noisy_Dr0 K x Δ hΔ σ0sq hσ n a z) hdm hdi
    (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
    ⟨hreg.1, hreg.2.1, fun n a => (hMm n a).aestronglyMeasurable, hreg.2.2.mono fun n hn a => (hn a).2⟩

end P1ScoreFamily

end MLEJets.Bridge
end
