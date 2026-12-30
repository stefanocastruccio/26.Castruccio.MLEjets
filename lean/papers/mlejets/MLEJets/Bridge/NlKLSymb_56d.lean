import MLEJets.Bridge.NlKLEmbed_56d
import MLEJets.Bridge.P1QuidentBFinal
import MLEJets.Bridge.P2NoisyEig
import MLEJets.Bridge.NoisyScaleKL_52v

/-!
# `prop:nlkl`, the symbol `r_ϑ = f_ϑ/f₀ − 1` with noise

Paper: `supp/part2.tex`, proof of `prop:nlkl`, *Envelopes and (ID2)* and the use of `ass:nlglobal` in *(ID1) by (c)*.

* `nlkl_quSymEnv_56d`: `r_ϑ`, `ϑ ∈ Θ`, has the envelope data `QuSymEnv` of (ID1) at any `K'ₙ → ∞`, excision radius
  `max(2, log K'ₙ)`, with `∫_{ρ≤|ω|≤K'}r_ϑ² ≥ c∑(ϑ_a−ϑ₀_a)²b_a(K')² − C` from `ass:nlglobal`;
* `nlkl_ID2_56d`: `tr((Σ₀⁻¹Σ[r_ϑf₀])²) ≤ C∑(ϑ_a−ϑ₀_a)²J^ε_{n,a}` ((ID2), `lem:gdhs`(d));
* `Jε_le_bSqP_56d`: `J^ε_{n,a} ≤ 2b_a(N_n)²`;
* `nlkl_bracket_56d`: `c₀Σ₀ ≤ Σ_ϑ ≤ C₀Σ₀` (the spectrum of `I + E_p`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower MLEJets.NlBeta

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

local notation "wR" => GaussianLean.R1.wP

set_option maxHeartbeats 2000000 in
/-- **The symbol-level data of (ID1) for `r_ϑ`**, uniformly on `Θ` (`ass:nlglobal`). -/
theorem nlkl_quSymEnv_56d (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d)
    {Θ : Set (Fin q → ℝ)} (hΘU : Θ ⊆ P.U) (hθ0 : P.θ0 ∈ Θ)
    (Lω : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)) {A : ℝ}
    (hLd : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 → HasFDerivAt (P.ℓ θ P.η0) (Lω θ ω) ω)
    (hLdiff : ∀ θ ∈ Θ, ∀ ω : E, ω ≠ 0 →
      ‖Lω θ ω - Lω P.θ0 ω‖ ≤ A * ∑ a, |θ a - P.θ0 a| * (wR (P.γ a) ω * wR 1 ω))
    (hglob : ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ K' : ℝ in atTop, ∀ θ ∈ Θ,
      c * ∑ a, (θ a - P.θ0 a) ^ 2 * (∫ ω in closedBall (0 : E) K', wR (P.γ a) ω ^ 2) - C ≤
        ∫ ω in closedBall (0 : E) K', P.rTh θ ω ^ 2)
    {Kp : ℕ → ℝ} (hKpT : Tendsto Kp atTop atTop) :
    ∃ C₀ Cs cB CB cI CI : ℝ, 0 < C₀ ∧ 1 ≤ Cs ∧ 0 < cB ∧ 0 < cI ∧ ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      QuSymEnv (fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω)) P.γ C₀ 0 C₀ Cs cB CB (max 2 (Real.log (Kp n))) (Kp n)
        (P.rTh θ) (cI * ∑ a, (θ a - P.θ0 a) ^ 2 * bSqP d (P.γ a) (Kp n) - CI) := by
  classical
  have hd0 : 0 < d := hd
  have hγ' : ∀ a, 0 ≤ P.γ a ∧ P.γ a ≤ (d : ℝ) / 2 := fun a => ⟨P.γ_nonneg a, by linarith [hγd a]⟩
  have hγ2 : ∀ a, 0 ≤ P.γ a ∧ 2 * P.γ a ≤ d := fun a => ⟨P.γ_nonneg a, hγd a⟩
  obtain ⟨Ce0, Cg, hrb⟩ := P.rTh_bounds hΘU hθ0 Lω hLd hLdiff
  set Ce : ℝ := max Ce0 1 with hCedef
  have hCe : 0 < Ce := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C₀, Cs0, hC₀, henv⟩ := envSys_of_grad_fun (d := d) hγ' 1 (Cg / Ce)
  have hRU : 0 ≤ P.RU := by simpa using P.U_bd P.θ0 P.θ0_mem
  set Mr : ℝ := Ce * (q * P.RU) with hMrdef
  obtain ⟨cg, hcg, Cgl, hglob'⟩ := hglob
  set ρ : ℕ → ℝ := fun n => max 2 (Real.log (Kp n))
  have hρ1 : ∀ n, 1 ≤ ρ n := fun n => le_trans (by norm_num) (le_max_left _ _)
  have hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n := by
    filter_upwards [hKpT.eventually_ge_atTop 2] with n hn
    exact max_le hn ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hbT : ∀ a, Tendsto (fun n => bSqP d (P.γ a) (Kp n)) atTop atTop :=
    fun a => (bSqP_tendsto_atTop hd0 (P.γ_nonneg a) (hγd a)).comp hKpT
  obtain ⟨oB, hoB, hband⟩ := nl_band_le hd0 P.γ hγ2 (C := 1) (fun a => wR (P.γ a))
    (fun a ω _ => by rw [one_mul, abs_of_nonneg (wP_nonneg _ _)]) hKpT (ρ := ρ)
    (fun a => bSqP_logRho_ratio hd0 (P.γ_nonneg a) (hγd a) hKpT)
  have hsmall : ∀ᶠ n in atTop, |oB n| * Ce ^ 2 ≤ cg / 2 := by
    have hlim : Tendsto (fun n => |oB n| * Ce ^ 2) atTop (𝓝 0) := by
      simpa using hoB.abs.mul_const (Ce ^ 2)
    exact hlim.eventually (ge_mem_nhds (by positivity))
  set Z : ℝ := ∫ _ω in (closedAnnulus 0 1 : Set E), Mr ^ 2 with hZdef
  refine ⟨C₀, max Cs0 1, cg / (2 * Ce ^ 2), Cgl + Z, cg / 2, Cgl + Z, hC₀, le_max_right _ _, by positivity,
    by positivity, ?_⟩
  filter_upwards [hKpT.eventually hglob', hband, hsmall, hρK, eventually_all.2 fun a => (hbT a).eventually_gt_atTop 0,
    hKpT.eventually_ge_atTop 1] with n hGn hBn hSn hρKn hbn hK1 θ hθ
  obtain ⟨hb1, hb2, hb3⟩ := hrb θ hθ
  set g : E → ℝ := P.rTh θ
  set Bw : Fin q → ℝ := fun a => Ce * |θ a - P.θ0 a|
  have hBw : ∀ a, 0 ≤ Bw a := fun a => mul_nonneg hCe.le (abs_nonneg _)
  have hgm : Measurable g := P.rTh_meas θ
  have hge : ∀ ω, g (-ω) = g ω := fun ω => by simp only [g, rTh, P.even]
  have hgi : Integrable fun ω => g ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
    refine ((P.integrable_exp θ P.η0).sub (P.integrable_exp P.θ0 P.η0)).congr
      (Eventually.of_forall fun ω => ?_)
    have : Real.exp (P.ℓ P.θ0 P.η0 ω) ≠ 0 := (Real.exp_pos _).ne'
    show _ = (Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1) * Real.exp (P.ℓ P.θ0 P.η0 ω)
    rw [sub_mul, div_mul_cancel₀ _ this, one_mul]
    rfl
  have hS : ∀ ω : E, 0 ≤ ∑ a, |θ a - P.θ0 a| * wR (P.γ a) ω := fun ω => Finset.sum_nonneg fun a _ =>
      mul_nonneg (abs_nonneg _) (wP_nonneg _ _)
  have hgB : ∀ ω, |g ω| ≤ ∑ b, Bw b * wR (P.γ b) ω := fun ω => by
    refine (hb1 ω).trans ?_
    calc Ce0 * ∑ a, |θ a - P.θ0 a| * wR (P.γ a) ω ≤ Ce * ∑ a, |θ a - P.θ0 a| * wR (P.γ a) ω :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hS ω)
      _ = ∑ b, Bw b * wR (P.γ b) ω := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by simp only [Bw]; ring
  have hgD : ∀ ω : E, ω ≠ 0 → ‖Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) • (Lω θ ω - Lω P.θ0 ω)‖ ≤
      Cg / Ce * ∑ b, Bw b * wR (P.γ b + 1) ω := fun ω hω => by
    refine (hb3 ω hω).trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Bw]; field_simp
  have hE0 := henv {k : E | ρ n ≤ ‖k‖ ∧ ‖k‖ ≤ Kp n} g
    (fun ω => Real.exp (P.ℓ θ P.η0 ω - P.ℓ P.θ0 P.η0 ω) • (Lω θ ω - Lω P.θ0 ω)) Bw hBw
    (fun ω => by rw [one_mul]; exact hgB ω) hb2 hgD
  have hE : EnvSys {k : E | ρ n ≤ ‖k‖ ∧ ‖k‖ ≤ Kp n} g (powM C₀ Bw P.γ) (powO C₀ Bw P.γ) (max Cs0 1) :=
    NlBeta.EnvSys.mono' hE0 (le_max_right _ _) (le_max_left _ _)
  -- the band bound
  have hδ : ∀ a, |θ a - P.θ0 a| ≤ P.RU := fun a => by
    have := (norm_le_pi_norm (θ - P.θ0) a).trans (P.U_bd θ (hΘU hθ))
    simpa using this
  have hrM : ∀ ω, |g ω| ≤ Mr := fun ω => by
    refine (hgB ω).trans ?_
    calc ∑ a, Bw a * wR (P.γ a) ω ≤ ∑ _a : Fin q, Ce * P.RU :=
          Finset.sum_le_sum fun a _ => by
            have := wP_le_one (P.γ_nonneg a) ω; have := wP_nonneg (P.γ a) ω
            have := mul_le_mul_of_nonneg_left (hδ a) hCe.le
            have := hBw a
            simp only [Bw] at *
            nlinarith
      _ = Mr := by simp [hMrdef]; ring
  have hint := intOn_closedAnnulus_sq hgm hrM
  have hsplit1 := setIntegral_closedAnnulus_split_le volume (fun ω => sq_nonneg (g ω))
    (hint 0 (Kp n)) zero_le_one (le_trans (hρ1 n) hρKn)
  have hsplit2 := setIntegral_closedAnnulus_split_le volume (fun ω => sq_nonneg (g ω))
    (hint 1 (Kp n)) (hρ1 n) hρKn
  have hZ : ∫ ω in (closedAnnulus 0 1 : Set E), g ω ^ 2 ≤ Z := by
    refine setIntegral_mono_on (hint 0 1)
      (intOn_closedAnnulus_sq (g := fun _ => Mr) measurable_const (fun _ => le_refl |Mr|) 0 1)
      (closedAnnulus_measurableSet _ _) fun ω _ => ?_
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hrM ω) 2
  set B : ℝ := ∑ a, (θ a - P.θ0 a) ^ 2 * bSqP d (P.γ a) (Kp n) with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (hbn a).le
  have hvB : ∑ a, Bw a ^ 2 * bSqP d (P.γ a) (Kp n) = Ce ^ 2 * B := by
    rw [hBdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp only [Bw]; rw [mul_pow, sq_abs]; ring
  have hband' : ∫ ω in (closedAnnulus 1 (ρ n) : Set E), g ω ^ 2 ≤ oB n * (Ce ^ 2 * B) := by
    have hv := hBn Bw
    rw [hvB] at hv
    have hgm' : Measurable fun ω : E => ∑ a, Bw a * wR (P.γ a) ω :=
      Finset.measurable_sum _ fun a _ => (wP_meas _).const_mul _
    have hgM : ∀ ω : E, |∑ a, Bw a * wR (P.γ a) ω| ≤ ∑ a, Bw a := fun ω => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (hBw a) (wP_nonneg _ _))]
      exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_right (hBw a) (wP_le_one (P.γ_nonneg a) ω)
    refine (setIntegral_mono_on (hint 1 (ρ n)) (intOn_closedAnnulus_sq hgm' hgM 1 (ρ n))
      (closedAnnulus_measurableSet _ _) fun ω _ => ?_).trans hv
    rw [← sq_abs (g ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgB ω) 2
  have hG := hGn θ hθ
  rw [closedBall_eq_closedAnnulus] at hG
  have hGB : cg * B - Cgl ≤ ∫ ω in (closedAnnulus 0 (Kp n) : Set E), g ω ^ 2 := by
    refine le_trans ?_ hG
    have hcmp : B ≤ ∑ a, (θ a - P.θ0 a) ^ 2 * ∫ ω in (closedAnnulus 0 (Kp n) : Set E), wR (P.γ a) ω ^ 2 := by
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [bSqP]
      refine setIntegral_mono_set (intOn_closedAnnulus_sq (wP_meas _)
          (fun ω => by rw [abs_of_nonneg (wP_nonneg _ _)]; exact wP_le_one (P.γ_nonneg a) ω) 0 (Kp n))
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun ω hω => ⟨norm_nonneg ω, hω.2⟩)
    have := mul_le_mul_of_nonneg_left hcmp hcg.le
    linarith
  have hoB' : oB n * (Ce ^ 2 * B) ≤ cg / 2 * B := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (oB n)) (by positivity : (0 : ℝ) ≤ Ce ^ 2 * B)
    have h2 := mul_le_mul_of_nonneg_right hSn hB0
    linarith
  have hmain : cg / 2 * B ≤ (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), g ω ^ 2) + (Cgl + Z) := by linarith
  have hwP : ∀ b (ω : E), wR (P.γ b) ω = (1 + ‖ω‖) ^ (-P.γ b) := fun b ω => rfl
  have habs : ∀ ω : E, ∑ b, |Bw b| * wR (P.γ b) ω = ∑ b, Bw b * wR (P.γ b) ω := fun ω =>
    Finset.sum_congr rfl fun b _ => by rw [abs_of_nonneg (hBw b)]
  refine ⟨g, fun _ => 0, Bw, 0, 0, 0, Bw, powM C₀ Bw P.γ, powO C₀ Bw P.γ, fun ω => by simp, hgm, measurable_const, hge,
    fun _ => rfl, hBw, hgB, le_rfl, fun k ω => by simp, hgi, (continuous_powM _ _ _).measurable, (continuous_powO _ _ _).measurable,
    by simp only [sub_zero]; exact hE,
    fun k _ _ => ?_, fun ω _ => ?_, fun ω _ => ?_, ?_, ?_⟩
  · rw [add_zero]; exact le_rfl
  · rw [habs]; simp [powM]
  · rw [habs]
    refine le_of_eq ?_
    have h1 : wR 1 ω = (1 + ‖ω‖)⁻¹ := Real.rpow_neg_one _
    simp only [powO, h1, abs_zero, mul_zero, zero_mul, add_zero, ← Finset.sum_mul]
    ring
  · rw [hvB]
    have : cg / (2 * Ce ^ 2) * ((0 ^ 2 + 0 ^ 2) * Kp n ^ d + Ce ^ 2 * B) = cg / 2 * B := by field_simp; ring
    rw [this]; exact hmain
  · linarith

variable (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

include hσ in
/-- `∫ w_{γ_a}² dμ^ε_T ≤ CJ^ε_{n,a}` on every design in a bounded set (`lem:gdhs`(d)). -/
theorem int_wP_gram_56d [Nontrivial (EuclideanSpace ℝ (Fin d))] {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ K n → ∀ j : Fin q,
      ∫ ω, wR (P.γ j) ω ^ 2 * gramDensEps volume (x n) (fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)) σ0sq ω ≤ C * P.Jε K n j := by
  have hdim : (Module.finrank ℝ E : ℝ) < 2 * (P.s / 2) := by
    rw [finrank_euclideanSpace_fin]; linarith [P.s_gt]
  obtain ⟨C0, hC0, hL⟩ := lem_nlmass_paper hD (P.C0 / P.c0) P.s
    (div_nonneg P.C0_pos.le P.c0_pos.le) (Cf := P.C0) hσ hdim
  set d' := Module.finrank ℝ E
  set vB := volume.real (ball (0 : E) 1)
  have hterm : ∀ j : Fin q, 0 ≤ nlmassK d' vB (P.s / 2) (2 * P.γ j) := fun j => by
    have := P.γ_nonneg j
    unfold nlmassK
    have : 0 < 2 * (P.s / 2) + 2 * P.γ j - d' := by linarith
    have : 0 ≤ (2 : ℝ) ^ (2 * P.γ j) / vB := div_nonneg (by positivity) measureReal_nonneg
    positivity
  set SK := ∑ j, nlmassK d' vB (P.s / 2) (2 * P.γ j)
  refine ⟨C0 * SK, mul_nonneg hC0 (Finset.sum_nonneg fun j _ => hterm j), fun n hn j => ?_⟩
  set f0 : E → ℝ := fun ω => Real.exp (P.ℓ P.θ0 P.η0 ω)
  have hf0 : ∀ ω, 0 < f0 ω := fun ω => Real.exp_pos _
  have hf0m : Measurable f0 := Real.measurable_exp.comp (P.meas _ _)
  have hf0i : Integrable f0 := P.integrable_exp _ _
  have hf0even : ∀ ω, f0 (-ω) = f0 ω := fun ω => by simp only [f0]; rw [P.even]
  set g : E → ℝ := fun ω => wR (P.γ j) ω ^ 2
  have hgm : Measurable g := (wP_meas _).pow_const 2
  have hgB : ∀ ω, |g ω| ≤ 1 * (1 + ‖ω‖) ^ (-(2 * P.γ j)) := fun ω => by
    rw [abs_of_nonneg (sq_nonneg _), one_mul]
    refine le_of_eq ?_
    show ((1 + ‖ω‖) ^ (-P.γ j)) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  have hdecay : ∀ ω, f0 ω ≤ P.C0 * (1 + ‖ω‖) ^ (-(2 * (P.s / 2))) := fun ω => by
    rw [show -(2 * (P.s / 2)) = -P.s by ring]; exact P.hi ω
  obtain ⟨-, -, h3⟩ := hL f0 hf0 hf0even hf0m hf0i P.ratio0 hdecay (x n) (hxD n) hn
  have hb := h3 g hgm (by linarith [P.γ_nonneg j]) zero_le_one hgB
  rw [show 2 * (P.s / 2) = P.s by ring] at hb
  have hk0 := gramDensEps_nonneg (μ := volume) (x n) (fun ω => (hf0 ω).le) hf0i hσ
  have hkm := measurable_gramDensEps (μ := volume) (x n) hf0m σ0sq
  have hint : (∫ ω, g ω * gramDensEps volume (x n) f0 σ0sq ω) =
      (∫⁻ ω, ENNReal.ofReal |g ω|
        ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDensEps volume (x n) f0 σ0sq ω))).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (hk0 ω))
      ((hgm.mul hkm).aestronglyMeasurable), lintegral_withDensity_eq_lintegral_mul₀
      (f := fun ω => ENNReal.ofReal (gramDensEps volume (x n) f0 σ0sq ω))
      (ENNReal.measurable_ofReal.comp hkm).aemeasurable
      (g := fun ω => ENNReal.ofReal |g ω|) (ENNReal.measurable_ofReal.comp hgm.abs).aemeasurable]
    congr 1
    refine lintegral_congr fun ω => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hk0 ω), mul_comm, abs_of_nonneg (sq_nonneg _)]
  have hfin : (∫⁻ ω in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹),
      ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * P.γ j)))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := volume) (x := (0 : E))
      (r := ((K n : ℕ) : ℝ) ^ P.s⁻¹)).ne ?_
    calc _ ≤ ∫⁻ _ in closedBall (0 : E) (((K n : ℕ) : ℝ) ^ P.s⁻¹), (1 : ENNReal) :=
          lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by
              have := norm_nonneg ω; linarith) (by linarith [P.γ_nonneg j]))
      _ = _ := by rw [lintegral_one, Measure.restrict_apply_univ]
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC0 zero_le_one) (hterm j))] at hle
  change ∫ ω, g ω * gramDensEps volume (x n) f0 σ0sq ω ≤ _
  rw [hint]
  change _ ≤ C0 * 1 * nlmassK d' vB (P.s / 2) (2 * P.γ j) * P.Jε K n j at hle
  refine hle.trans ?_
  have hJ0 : 0 ≤ P.Jε K n j := ENNReal.toReal_nonneg
  have hsingle : nlmassK d' vB (P.s / 2) (2 * P.γ j) ≤ SK :=
    Finset.single_le_sum (fun b _ => hterm b) (Finset.mem_univ j)
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsingle hC0) hJ0

/-- `J^ε_{n,a} ≤ 2b_a(N_n)²`, eventually. -/
theorem Jε_le_bSqP_56d (hd : 1 ≤ d) (hγd : ∀ a, 2 * P.γ a ≤ d) (hK : Tendsto K atTop atTop) :
    ∀ᶠ n in atTop, ∀ j : Fin q, P.Jε K n j ≤ 2 * bSqP d (P.γ j) (noiseFreq (P.s / 2) (K n)) := by
  have hd0 : 0 < d := hd
  have hs0 : 0 < P.s := lt_of_le_of_lt (Nat.cast_nonneg d) P.s_gt
  have hN : Tendsto (fun n => noiseFreq (P.s / 2) (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  refine eventually_all.2 fun j => ?_
  filter_upwards [hN.eventually_ge_atTop 1, ((bSqP_tendsto_atTop hd0 (P.γ_nonneg j) (hγd j)).comp hN).eventually_ge_atTop
    (∫ ω in (closedAnnulus 0 1 : Set E), wR (P.γ j) ω ^ 2)] with n h1 h2
  have e : ((K n : ℕ) : ℝ) ^ P.s⁻¹ = noiseFreq (P.s / 2) (K n) := by
    unfold noiseFreq; congr 1; field_simp
  have e2 : ∀ ω : E, (1 + ‖ω‖) ^ (-(2 * P.γ j)) = wR (P.γ j) ω ^ 2 := fun ω => by
    show _ = ((1 + ‖ω‖) ^ (-P.γ j)) ^ 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  rw [P.Jε_eq_integral, e]
  simp only [e2]
  rw [closedBall_eq_closedAnnulus]
  have hint := intOn_closedAnnulus_sq (d := d) (wP_meas (P.γ j)) (M := 1)
    (fun ω => by rw [abs_of_nonneg (wP_nonneg _ _)]; exact wP_le_one (P.γ_nonneg j) ω)
  have := setIntegral_closedAnnulus_split_le volume (fun ω : E => sq_nonneg (wR (P.γ j) ω))
    (hint 0 (noiseFreq (P.s / 2) (K n))) zero_le_one h1
  simp only [Function.comp] at h2
  unfold bSqP at *
  linarith

end MLEJets.Bridge.P1ScoreFamily
end
