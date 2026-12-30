import MLEJets.NlBetaMaternPhi
import MLEJets.Bridge.MaternNlBetaBundle_52t
import MLEJets.Bridge.NlBetaNoisyInfoEps_52u
import MLEJets.Bridge.NlBetaMixedSpecial_53d

/-!
# `prop:nlbeta`(a) for the Matérn `(τ, a, β)` family in `d ≥ 4` (range a jet coordinate)

Paper: `supp/part2.tex`, `prop:nlbeta`(a) and its proof (l.584–590), with `B(v) = (v'^2_τ + v_β²)K'^d +
Σ_av_a²b_a(K')²`; for Matérn in `d ≥ 4` the range `a = α²` is a jet coordinate with score
`s_a = −β₀/(a₀ + |ω|²)`, a power envelope `w_2 = (1+|ω|)^{-2}` and weight `b_2(K)² = ∫_{|ω|≤K}w_2²`
(`≍ log K` for `d = 4`, `≍ K^{d−4}` for `d ≥ 5`).

General part (namespace `MLEJets.NlBeta.NlBetaFamily`):
* `phiK_low_tauBeta_53d`: `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d` for `b ∈ {τ, β}` when `s_β = −log(a₀+|ω|²)` (the
  per-coordinate form of `phiK_low_matern`, without the restriction to the jet `(τ, β)`).
* **`nlbeta_infoEps_of_concl_53d`**: `NlBetaInfoEps_52u` (the paper's `ass:infoeps`, the conclusion of
  `prop:nlbeta`(a), in the form used by 52u's (c) chain) from the output of `nlbeta_infoConcl_paper_53d`
  (`NlBetaInfoConcl` and the weighted diagonal lower bounds) and `∫_{|ω|≤N}w_a² ≤ C wt_a(N)`.

Matérn part (namespace `MLEJets.Bridge.MaternNlBetaR53d`), for any `P : NlBetaFamily 3 r d` with
`MaternOn_52t P Θ'` (e.g. `maternJetNlBeta_52t` with affine-near links, `maternJetNlBeta_maternOn_52t`):
* `matern_sRange_53d`, `matern_sBeta_53d`, **`matern_hpow_53d`** (`|s_a| ≤ C_pw_2`),
  **`matern_hφlow_53d`** (`∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φ wt_b(K)`, `wt_a = b_2(K)²`).
* **`matern_nlbeta_a_53d`**: `prop:nlbeta`(a) for the Matérn `(τ, a, β)` family, `d ≥ 4`: `NlBetaInfoConcl` and
  `I_{n,aa} ≥ c b_2(N_n)²`, with `ass:nlbeta`(ii) (`assNlBetaNondeg_52t`, 52t), the norms of `phiK`, the power bound
  of the range score, the band ratios of `b_2` and the noise information discharged.
* **`matern_nlbeta_infoEps_53d`**: the same in the form `NlBetaInfoEps_52u` (envelopes `m_a = w_2`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 Matrix
open MLEJets.Bridge GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The norms of `phiK` on `τ` and `β`**: `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d` for `b ∈ {τ, β}`, eventually, when
`s_β = −log(a₀ + |ω|²)` (other coordinates allowed). -/
theorem phiK_low_tauBeta_53d (hd : 1 ≤ d) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    ∃ cφ : ℝ, 0 < cφ ∧ ∀ᶠ K in atTop, ∀ b, (b = P.iτ ∨ b = P.iβ) → cφ * K ^ d ≤ ∫ ω in (closedAnnulus 1 K : Set E), P.phiK K b ω ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set c1 : ℝ := (1 / 4 : ℝ) ^ d - (1 / 8) ^ d
  set c2 : ℝ := 1 - (1 / 2 : ℝ) ^ d
  have hc1 : 0 < c1 := by
    have : (1 / 8 : ℝ) ^ d < (1 / 4) ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    simp only [c1]; linarith
  have hc2 : 0 < c2 := by
    have : (1 / 2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    simp only [c2]; linarith
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨min c2 (Real.log 8 ^ 2 * c1) * V, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 8 (4 * Real.sqrt a₀))] with K hK b h2b
  have hK8 : 8 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hSm : MeasurableSet (closedAnnulus 1 K : Set E) := closedAnnulus_measurableSet _ _
  have hSsub : (closedAnnulus 1 K : Set E) ⊆ closedBall (0 : E) K := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hSf : volume (closedAnnulus 1 K : Set E) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hSsub)
  set S₁ : Set E := {ω : E | 1 / 8 * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ 1 / 4 * K}
  set S₂ : Set E := {ω : E | 1 / 2 * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ 1 * K}
  have hS1m : MeasurableSet S₁ :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hS2m : MeasurableSet S₂ :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hS1S : S₁ ⊆ closedAnnulus 1 K := annulus_sub hK0 (by linarith) (by norm_num)
  have hS2S : S₂ ⊆ closedAnnulus 1 K := annulus_sub hK0 (by linarith) le_rfl
  have hS1f : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hS1S)
  have hS2f : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hS2S)
  have hv1 := vol_annulus (d := d) hd (α := 1 / 8) (α' := 1 / 4) (by norm_num) (by norm_num) hK0
  have hv2 := vol_annulus (d := d) hd (α := 1 / 2) (α' := 1) (by norm_num) (by norm_num) hK0
  rw [one_pow] at hv2
  have hKd : 0 < K ^ d := by positivity
  rcases h2b with rfl | rfl
  · -- `φ_τ = 1`
    simp only [P.phiK_tau_eq, one_pow]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    calc min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d ≤ c2 * K ^ d * V := by
          have := mul_le_mul_of_nonneg_right (min_le_left c2 (Real.log 8 ^ 2 * c1)) (mul_nonneg hV.le hKd.le)
          linarith [show min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d = min c2 (Real.log 8 ^ 2 * c1) * (V * K ^ d) by ring,
            show c2 * K ^ d * V = c2 * (V * K ^ d) by ring]
      _ = volume.real S₂ := hv2.symm
      _ ≤ _ := measureReal_mono hS2S hSf
  · -- `φ_β = L_{a₀} ≥ log 8` on `S₁`
    have hK16 : 16 * a₀ ≤ K ^ 2 := by
      have h4 : 4 * Real.sqrt a₀ ≤ K := (le_max_right _ _).trans hK
      have := Real.sq_sqrt ha₀.le
      nlinarith [Real.sqrt_nonneg a₀]
    have hlow : ∀ ω ∈ S₁, Real.log 8 ^ 2 ≤ P.phiK K P.iβ ω ^ 2 := fun ω hω => by
      rw [P.phiK_beta_eq ha₀ hsβ hK0]
      have hx := hω.2
      have hy0 : 0 < (a₀ + ‖ω‖ ^ 2) / K ^ 2 := by positivity
      have hy : (a₀ + ‖ω‖ ^ 2) / K ^ 2 ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : ‖ω‖ ^ 2 ≤ (1 / 4 * K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        nlinarith
      have := Real.log_le_log hy0 hy
      rw [one_div, Real.log_inv] at this
      have hL : Real.log 8 ≤ maternLa a₀ K ω := by simp only [maternLa]; linarith
      exact pow_le_pow_left₀ hl8.le hL 2
    -- integrability of `φ_β²` on the annulus
    have hgb : ∀ ω ∈ (closedAnnulus 1 K : Set E), |P.phiK K P.iβ ω| ≤ maternCa a₀ * (1 + Real.log 3 + Real.log K) :=
      fun ω hω => P.phiK_beta_bound ha₀ hsβ (by linarith) ω (by linarith [hω.2])
    have hmeas : Measurable fun ω : E => P.phiK K P.iβ ω ^ 2 := by
      have : (fun ω : E => P.phiK K P.iβ ω ^ 2) = fun ω => maternLa a₀ K ω ^ 2 :=
        funext fun ω => by rw [P.phiK_beta_eq ha₀ hsβ hK0]
      rw [this]; exact (measurable_maternLa a₀ K).pow_const 2
    have hint : IntegrableOn (fun ω : E => P.phiK K P.iβ ω ^ 2) (closedAnnulus 1 K) := by
      refine Measure.integrableOn_of_bounded (M := (maternCa a₀ * (1 + Real.log 3 + Real.log K)) ^ 2) hSf
        hmeas.aestronglyMeasurable ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun ω hω => ?_))
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω hω) 2
    have h1 := setIntegral_ge_of_const_le_real hS1m hS1f hlow (hint.mono_set hS1S)
    have h2' : ∫ ω in S₁, P.phiK K P.iβ ω ^ 2 ≤ ∫ ω in (closedAnnulus 1 K : Set E), P.phiK K P.iβ ω ^ 2 :=
      setIntegral_mono_set hint (ae_of_all _ fun ω => sq_nonneg _) (Eventually.of_forall hS1S)
    rw [hv1] at h1
    calc min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d ≤ Real.log 8 ^ 2 * (c1 * K ^ d * V) := by
          have := mul_le_mul_of_nonneg_right (min_le_right c2 (Real.log 8 ^ 2 * c1)) (mul_nonneg hV.le hKd.le)
          linarith [show min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d = min c2 (Real.log 8 ^ 2 * c1) * (V * K ^ d) by ring,
            show Real.log 8 ^ 2 * (c1 * K ^ d * V) = Real.log 8 ^ 2 * c1 * (V * K ^ d) by ring]
      _ ≤ _ := h1.trans h2'

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- **`ass:infoeps` (`NlBetaInfoEps_52u`) from `prop:nlbeta`(a) with per-coordinate weights** (the output of
`nlbeta_infoConcl_paper_53d`), for envelopes `w_a` with `∫_{|ω|≤N}w_a² ≤ C_w wt_a(N)` (`a ≠ τ, β`). -/
theorem nlbeta_infoEps_of_concl_53d (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (hσ : 0 < σ0sq)
    (S : Finset (Fin q)) (hSτ : P.iτ ∉ S) (hSβ : P.iβ ∉ S) (γ : Fin q → ℝ) (hγ : ∀ b ∈ S, 0 ≤ γ b)
    (w : Fin q → E → ℝ) {Cw : ℝ}
    (hw : ∀ a, a ≠ P.iτ → a ≠ P.iβ → ∀ Nf : ℝ, 1 ≤ Nf →
      ∫ ω in closedBall (0 : E) Nf, w a ω ^ 2 ≤ Cw * wtK_53d d S γ Nf a)
    (hconcl : NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d)
    (hdiag : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin q,
      c * wtK_53d d S γ (noiseFreq P.β0 (K n)) b ≤
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.castSucc b)) :
    P.NlBetaInfoEps_52u L K xd σ0sq w := by
  have hI : ∀ n, ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 = P.rawInfo L K xd σ0sq n := fun n =>
    P.noisy_info_eq_raw L K xd Δ hΔ σ0sq hσ A n
  have hN := P.noiseFreq_tendsto_52u K hd hK
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set V := (volume : Measure E).real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  set CS : ℝ := intSConst (volume : Measure E) 2
  set Cm : ℝ := max (max V CS) (max Cw 1)
  have hCm : 0 < Cm := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c, hc, hdg⟩ := hdiag
  refine ⟨⟨c / Cm, by positivity, ?_⟩, ?_⟩
  · filter_upwards [hdg, hN.eventually_ge_atTop 1] with n hn hN1 a
    set Nn := noiseFreq P.β0 (K n)
    have hN0 : 0 < Nn := by linarith
    have hwt0 : 0 ≤ wtK_53d d S γ Nn a := by
      simp only [wtK_53d]; split_ifs
      · exact powW_nonneg_53d _ _
      · positivity
    -- `∫_{|ω|≤N}m_a² ≤ C_m wt_a(N)`
    have hm : ∫ ω in closedBall (0 : E) Nn, P.menvC w L n a ω ^ 2 ≤ Cm * wtK_53d d S γ Nn a := by
      by_cases haτ : a = P.iτ
      · subst haτ
        have e : ∫ ω in closedBall (0 : E) Nn, P.menvC w L n P.iτ ω ^ 2 = V * Nn ^ d := by
          simp only [menvC, ite_true, one_pow]
          rw [setIntegral_const, smul_eq_mul, mul_one, vol_closedBall_53d hN0.le]; ring
        rw [e]
        simp only [wtK_53d, if_neg hSτ]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
      by_cases haβ : a = P.iβ
      · subst haβ
        have hlam : ∀ ω : E, P.menvC w L n P.iβ ω = lamE Nn⁻¹ ω := fun ω => by
          simp only [menvC, if_neg P.τβ.symm, ite_true, lamE, hL n, Lsc]
          rw [Real.log_mul (inv_pos.2 hN0).ne' (by positivity), Real.log_inv]
          congr 2; ring
        simp_rw [hlam]
        have h1 : ∫ ω in closedBall (0 : E) Nn, lamE Nn⁻¹ ω ^ 2 ≤ ∫ ω in closedBall (0 : E) (2 * Nn), lamE Nn⁻¹ ω ^ 2 :=
          setIntegral_mono_set (integrableOn_lamE_sq (volume : Measure E) (inv_pos.2 hN0) (2 * Nn))
            (Eventually.of_forall fun ω => sq_nonneg _)
            (Eventually.of_forall (closedBall_subset_closedBall (by linarith)))
        have h2 := intLam_ball_le (d := d) hd hN1
        simp only [wtK_53d, if_neg hSβ]
        calc _ ≤ CS * Nn ^ d := h1.trans h2
          _ ≤ Cm * Nn ^ d := mul_le_mul_of_nonneg_right
              ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
      · have e : ∀ ω, P.menvC w L n a ω = w a ω := fun ω => by simp only [menvC, if_neg haτ, if_neg haβ]
        simp_rw [e]
        exact (hw a haτ haβ Nn hN1).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) hwt0)
    have := hn a
    rw [hI n] at this
    calc c / Cm * ∫ ω in closedBall (0 : E) Nn, P.menvC w L n a ω ^ 2 ≤ c / Cm * (Cm * wtK_53d d S γ Nn a) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = c * wtK_53d d S γ Nn a := by field_simp
      _ ≤ _ := this
  · obtain ⟨c', C', hc', hev⟩ := hconcl
    have hee := P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD A hK
    refine ⟨c' * 1, by positivity, ?_⟩
    filter_upwards [hev, hdg, hee, hN.eventually_ge_atTop 1, hK.eventually_ge_atTop 1] with n hn hdn hen hN1 hK1 u
    obtain ⟨-, -, -, -, hq⟩ := hn
    set I := P.rawInfo L K xd σ0sq n
    have hq' : ∀ v : Fin (q + 1) → ℝ, c' * ∑ a, v a ^ 2 * I a a ≤ v ⬝ᵥ (I *ᵥ v) := fun v => by
      have := hq v; rw [hI n] at this; exact this
    have hpsd : I.PosSemidef := by
      have := P2CovData.info_psd (P.noisyCov L K xd Δ hΔ σ0sq hσ) A n
      rw [hI n] at this; exact this
    set Nn := noiseFreq P.β0 (K n)
    have hN0 : 0 < Nn := by linarith
    have hpos : ∀ a, 0 < I a a := fun a => by
      refine Fin.lastCases ?_ (fun b => ?_) a
      · have h1 := hen
        rw [hI n] at h1
        have hKn : (1 : ℝ) ≤ (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) := by
          show (1 : ℝ) ≤ (K n : ℝ); exact_mod_cast hK1
        have : 0 < 1 / (4 * σ0sq ^ 2) * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) := by positivity
        linarith
      · have h1 := hdn b
        rw [hI n] at h1
        have hwt : 0 < wtK_53d d S γ Nn b := by
          simp only [wtK_53d]; split_ifs with hb
          · exact powW_pos_53d (hγ b hb) hN0 hd
          · positivity
        have : 0 < c * wtK_53d d S γ Nn b := by positivity
        linarith
    have hδ : ∀ a, 1 ≤ P.natΔ L K xd σ0sq n a ^ 2 * I a a ∧ P.natΔ L K xd σ0sq n a ^ 2 * I a a ≤ 1 := fun a => by
      rw [P.natΔ_sq_mul L K xd σ0sq (hpos a)]; exact ⟨le_rfl, le_rfl⟩
    exact (eigIn_of_diagLower hpsd hc' hq' (P.natΔ L K xd σ0sq n) hδ u).1

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge.MaternNlBetaR53d

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 Matrix
open MLEJets.NlBeta MLEJets.NlBeta.NlBetaFamily MLEJets.Bridge.MaternNlBetaR52t GaussianLean.Skeleton
open MLEJets.Bridge GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} {P : NlBetaFamily 3 r d} {Θ' : Set (Fin 3 → ℝ)}

/-- The range score at the truth: `s_a = −β₀/(a₀ + |ω|²)`. -/
lemma matern_sRange_53d (hM : MaternOn_52t P Θ') (ω : E) :
    P.Dℓ P.ϑ0 P.η0 ω (Pi.single 1 1) = -(P.ϑ0 2 / (P.ϑ0 1 + ‖ω‖ ^ 2)) := by
  rw [hM.Dℓ_eq_52t hM.mem0, mDℓ_apply]; simp [Pi.single_apply]

/-- The smoothness score at the truth: `s_β = −log(a₀ + |ω|²)`. -/
lemma matern_sBeta_53d (hM : MaternOn_52t P Θ') (ω : E) :
    P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (P.ϑ0 1 + ‖ω‖ ^ 2) := by
  rw [hM.iβ, hM.Dℓ_eq_52t hM.mem0, mDℓ_apply]; simp [Pi.single_apply]

lemma matern_a0_pos_53d (hM : MaternOn_52t P Θ') : 0 < P.ϑ0 1 := hM.a_pos _ hM.mem0

lemma matern_beta0_pos_53d (hM : MaternOn_52t P Θ') : 0 < P.ϑ0 2 := by
  rw [← hM.β0_eq_52t]
  have := P.dim_lt
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

lemma one_add_sq_le_53d {a₀ : ℝ} (ha : 0 < a₀) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ 2 ≤ 2 * max 1 a₀⁻¹ * (a₀ + t ^ 2) := by
  set M := max 1 a₀⁻¹
  have h1 : 1 ≤ M := le_max_left _ _
  have h2 : 1 ≤ M * a₀ := by
    have : a₀⁻¹ * a₀ ≤ M * a₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
    rwa [inv_mul_cancel₀ ha.ne'] at this
  have h3 : t ^ 2 ≤ M * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) h1
  nlinarith [sq_nonneg (1 - t)]

/-- **The power bound of the range score**: `|s_a| ≤ C_p(1+|ω|)^{-2}`. -/
theorem matern_hpow_53d (hM : MaternOn_52t P Θ') :
    ∀ b ∈ ({1} : Finset (Fin 3)), ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1)| ≤
        (P.ϑ0 2 * (2 * max 1 (P.ϑ0 1)⁻¹)) * (1 + ‖ω‖) ^ (-(fun _ : Fin 3 => (2 : ℝ)) b) := by
  intro b hb ω
  rw [Finset.mem_singleton] at hb
  subst hb
  have ha := matern_a0_pos_53d hM
  have hβ := matern_beta0_pos_53d hM
  set a₀ := P.ϑ0 1
  set β₀ := P.ϑ0 2
  have hden : 0 < a₀ + ‖ω‖ ^ 2 := by positivity
  have h1 : (0 : ℝ) < 1 + ‖ω‖ := by positivity
  rw [matern_sRange_53d hM, abs_neg, abs_div, abs_of_pos hβ, abs_of_pos hden]
  show β₀ / (a₀ + ‖ω‖ ^ 2) ≤ β₀ * (2 * max 1 a₀⁻¹) * (1 + ‖ω‖) ^ (-(2 : ℝ))
  rw [Real.rpow_neg h1.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc β₀ / (a₀ + ‖ω‖ ^ 2) * (1 + ‖ω‖) ^ 2 = β₀ * ((1 + ‖ω‖) ^ 2 / (a₀ + ‖ω‖ ^ 2)) := by ring
    _ ≤ β₀ * (2 * max 1 a₀⁻¹) :=
        mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ hden.le (by positivity)
          (one_add_sq_le_53d ha (norm_nonneg ω))) hβ.le

/-- **The norms of `phiK` with per-coordinate weights** (`hφlow` of `hnd_of_nondeg_53d`): `∫_{1≤|ω|≤K}φ_{K,b}² ≥
c_φ wt_b(K)`, with `wt = K^d` on `τ, β` and `wt_a = b_2(K)²` on the range, for `d ≥ 4`. -/
theorem matern_hφlow_53d (hM : MaternOn_52t P Θ') (hd : 4 ≤ d) :
    ∃ cφ : ℝ, 0 < cφ ∧ ∀ᶠ Kf in atTop, ∀ b, cφ * wtK_53d d ({1} : Finset (Fin 3)) (fun _ => (2 : ℝ)) Kf b ≤
      ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have ha := matern_a0_pos_53d hM
  have hβ := matern_beta0_pos_53d hM
  obtain ⟨c1, hc1, hev1⟩ := P.phiK_low_tauBeta_53d hd1 ha (matern_sBeta_53d hM)
  set a₀ := P.ϑ0 1
  set β₀ := P.ϑ0 2
  set M := max a₀ 1
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set cR := β₀ ^ 2 / M ^ 2
  have hcR : 0 < cR := by positivity
  have hbT := Part1Lower.bSqP_tendsto_atTop (d := d) (γ := 2) (by omega) (by norm_num)
    (by have : (4 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
  refine ⟨min c1 (cR / 2), lt_min hc1 (by positivity), ?_⟩
  filter_upwards [hev1, hbT.eventually_ge_atTop (powW_53d d 2 1), eventually_ge_atTop 1] with Kf h1 hb hK1 b
  have hτ0 : P.iτ = 0 := hM.iτ
  have hβ2 : P.iβ = 2 := hM.iβ
  fin_cases b
  · have := h1 0 (Or.inl hτ0.symm)
    have hw : wtK_53d d ({1} : Finset (Fin 3)) (fun _ => (2 : ℝ)) Kf 0 = Kf ^ d := by simp [wtK_53d]
    simp only [Fin.zero_eta, hw]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans this
  · -- the range: `φ_a = s_a`, `s_a² ≥ c_R(1+|ω|)^{-4}`
    have hw : wtK_53d d ({1} : Finset (Fin 3)) (fun _ => (2 : ℝ)) Kf 1 = powW_53d d 2 Kf := by simp [wtK_53d]
    simp only [Fin.mk_one, hw]
    have hφ : ∀ ω : E, P.phiK Kf 1 ω ^ 2 = (β₀ / (a₀ + ‖ω‖ ^ 2)) ^ 2 := fun ω => by
      have h10 : (1 : Fin 3) ≠ P.iτ := by rw [hτ0]; decide
      have h12 : (1 : Fin 3) ≠ P.iβ := by rw [hβ2]; decide
      simp only [phiK, if_neg h10, if_neg h12, matern_sRange_53d hM, neg_sq]
      rfl
    simp_rw [hφ]
    have hcts : Continuous fun ω : E => (β₀ / (a₀ + ‖ω‖ ^ 2)) ^ 2 :=
      (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun ω => (add_pos_of_pos_of_nonneg ha (sq_nonneg _)).ne').pow 2
    have hsub : (closedAnnulus 1 Kf : Set E) ⊆ closedBall 0 Kf := fun ω hω => mem_closedBall_zero_iff.2 hω.2
    have hint : IntegrableOn (fun ω : E => (β₀ / (a₀ + ‖ω‖ ^ 2)) ^ 2) (closedAnnulus 1 Kf) :=
      (hcts.continuousOn.integrableOn_compact (isCompact_closedBall 0 Kf)).mono_set hsub
    have hint2 : IntegrableOn (fun ω : E => cR * (1 + ‖ω‖) ^ (-(2 * (2 : ℝ)))) (closedAnnulus 1 Kf) :=
      ((integrableOn_wpow_53d _ (isCompact_closedBall 0 Kf)).mono_set hsub).const_mul _
    have hpt : ∀ ω ∈ (closedAnnulus 1 Kf : Set E), cR * (1 + ‖ω‖) ^ (-(2 * (2 : ℝ))) ≤ (β₀ / (a₀ + ‖ω‖ ^ 2)) ^ 2 := by
      intro ω _
      have h1 : (0 : ℝ) < 1 + ‖ω‖ := by positivity
      have hden : 0 < a₀ + ‖ω‖ ^ 2 := by positivity
      have hle := one_add_sq_le_53d ha (norm_nonneg ω)
      have e : (1 + ‖ω‖) ^ (-(2 * (2 : ℝ))) = (((1 + ‖ω‖) ^ 2) ^ 2)⁻¹ := by
        rw [Real.rpow_neg h1.le, show (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [e, div_pow]
      have hsq : (a₀ + ‖ω‖ ^ 2) ^ 2 ≤ M ^ 2 * ((1 + ‖ω‖) ^ 2) ^ 2 := by
        have : a₀ + ‖ω‖ ^ 2 ≤ M * (1 + ‖ω‖) ^ 2 := by
          have h2 : a₀ ≤ M := le_max_left _ _
          have h3 : 1 ≤ M := le_max_right _ _
          have h4 : 1 + ‖ω‖ ^ 2 ≤ (1 + ‖ω‖) ^ 2 := by nlinarith [norm_nonneg ω]
          have h5 : ‖ω‖ ^ 2 ≤ M * ‖ω‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h3
          have h6 : M * (1 + ‖ω‖ ^ 2) ≤ M * (1 + ‖ω‖) ^ 2 := mul_le_mul_of_nonneg_left h4 hM0.le
          nlinarith
        have := pow_le_pow_left₀ hden.le this 2
        rw [mul_pow] at this; exact this
      have hpos : 0 < ((1 + ‖ω‖) ^ 2) ^ 2 := by positivity
      calc cR * (((1 + ‖ω‖) ^ 2) ^ 2)⁻¹ = β₀ ^ 2 / (M ^ 2 * ((1 + ‖ω‖) ^ 2) ^ 2) := by
            simp only [cR]; field_simp
        _ ≤ β₀ ^ 2 / (a₀ + ‖ω‖ ^ 2) ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq
    have hI := setIntegral_mono_on hint2 hint (closedAnnulus_measurableSet _ _) hpt
    rw [integral_const_mul, ← bSqP_eq_53d] at hI
    have hW := powW_le_bSqP_53d (d := d) (2 : ℝ) hK1
    have hbW : powW_53d d 2 Kf ≤ 2 * bSqP d 2 Kf := by linarith
    calc min c1 (cR / 2) * powW_53d d 2 Kf ≤ cR / 2 * powW_53d d 2 Kf :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (powW_nonneg_53d _ _)
      _ ≤ cR / 2 * (2 * bSqP d 2 Kf) := mul_le_mul_of_nonneg_left hbW (by positivity)
      _ = cR * bSqP d 2 Kf := by ring
      _ ≤ _ := hI
  · have := h1 2 (Or.inr hβ2.symm)
    have hw : wtK_53d d ({1} : Finset (Fin 3)) (fun _ => (2 : ℝ)) Kf 2 = Kf ^ d := by simp [wtK_53d]
    simp only [Fin.reduceFinMk, hw]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans this

/-- **`prop:nlbeta`(a) for the Matérn `(τ, a, β)` family in `d ≥ 4`** (range `a` a jet coordinate with the power
weight `b_2(N_n)² = ∫_{|ω|≤N_n}(1+|ω|)^{-4}`): `NlBetaInfoConcl` (`I_{n,ττ}, I_{n,ββ} ≍ N_n^d`,
`cΣ_av_a²I_{n,aa} ≤ vᵀIₙv`) and `I_{n,aa} ≥ c b_2(N_n)²`. Discharged here: `ass:nlbeta`(ii) (`assNlBetaNondeg_52t`),
the norms of `phiK` (`matern_hφlow_53d`), the power bound of the range score (`matern_hpow_53d`), the band ratios of
`b_2` (`powLat_ratio_53d`, and `powW_ratio_of_bSqP_53d` from `hρB`, which holds for `ρ_n = max(2, log K'_n)` by
`bSqP_logRho_ratio`) and the noise information (`nlbeta_noise_lower`). Remaining named inputs, as in
`nlbeta_infoConcl_matern2` (`d ≤ 3`): the mixed envelope systems of `s_v − c_v` (`henv`, `hmlow`, `hmA`, `hoA`), the
weighted decoupling `hcross`, the range upper bound `hupJ`, and the design scales. -/
theorem matern_nlbeta_a_53d (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (3 + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (hρB : Tendsto (fun n => bSqP d 2 (ρ n) / bSqP d 2 (Kp n)) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (3 + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d {1} (fun b => v (Fin.castSucc b)) +
        powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    {Cj : ℝ}
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin 3,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last 3) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last 3) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin 3, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin 3,
      c * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b ≤
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.castSucc b) := by
  have hd1 : 1 ≤ d := by omega
  have hSτ : P.iτ ∉ ({1} : Finset (Fin 3)) := by rw [hM.iτ]; decide
  have hSβ : P.iβ ∉ ({1} : Finset (Fin 3)) := by rw [hM.iβ]; decide
  have hγd : 2 * (2 : ℝ) ≤ d := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hγ : ∀ b ∈ ({1} : Finset (Fin 3)), 0 ≤ (fun _ : Fin 3 => (2 : ℝ)) b ∧ 2 * (fun _ : Fin 3 => (2 : ℝ)) b ≤ d :=
    fun b _ => ⟨by norm_num, hγd⟩
  have hCp : 0 ≤ P.ϑ0 2 * (2 * max 1 (P.ϑ0 1)⁻¹) := by
    have := matern_beta0_pos_53d hM
    have : 0 < max 1 (P.ϑ0 1)⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
    positivity
  obtain ⟨cφ, hcφ, hφlow⟩ := matern_hφlow_53d hM hd
  have hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ n := hρT.eventually_ge_atTop 1
  have hee := P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd1 hD hxD A hK
  exact P.nlbeta_infoConcl_paper_53d L K xd Δ hΔ σ0sq hσ hd1 hL hD hDi hxD A hK hii m hmd hβm h hh hh0 hfill Kp hKp
    hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr {1} hSτ hSβ (fun _ => (2 : ℝ)) hγ hCp (matern_hpow_53d hM)
    (fun b _ => powW_ratio_of_bSqP_53d hd1 (by norm_num) hγd hKpT hρ1 hρB)
    (fun b _ r0 hr0 => powLat_ratio_53d hd1 (by norm_num) hγd hKpT hρT hρK r0 hr0)
    Cs g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA (hM.assNlBetaNondeg_52t hd (by
      rw [hM.β0_eq_52t]; exact matern_beta0_pos_53d hM)) hcφ hφlow (Cj := Cj) (by positivity) hee hcross hupJ

/-- **`prop:nlbeta`(a) for the Matérn `(τ, a, β)` family in `d ≥ 4`, in the form `NlBetaInfoEps_52u`**
(`ass:infoeps` with the envelopes `m_τ = 1`, `m_β = 1 + |log(1+|ω|) − Lₙ|`, `m_a = w_2`, the input of 52u's
prop:nlbeta(c) chain `nlbeta_c_eta0_paper_A_52u`, with `γ ≡ 2`). Same inputs as `matern_nlbeta_a_53d`. -/
theorem matern_nlbeta_infoEps_53d (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (3 + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (hρB : Tendsto (fun n => bSqP d 2 (ρ n) / bSqP d 2 (Kp n)) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (3 + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d {1} (fun b => v (Fin.castSucc b)) +
        powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    {Cj : ℝ}
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin 3,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last 3) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last 3) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin 3, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun _ => GaussianLean.R1.wP (2 : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hSτ : P.iτ ∉ ({1} : Finset (Fin 3)) := by rw [hM.iτ]; decide
  have hSβ : P.iβ ∉ ({1} : Finset (Fin 3)) := by rw [hM.iβ]; decide
  obtain ⟨hconcl, hdiag⟩ := matern_nlbeta_a_53d hM hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD A hK hii m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN hcK hKpN' hLK ρ
    hρT hρK hρr hρB Cs g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA hcross hupJ
  refine P.nlbeta_infoEps_of_concl_53d L K xd σ0sq hd1 hL hD hxD A hK Δ hΔ hσ {1} hSτ hSβ (fun _ => (2 : ℝ))
    (fun _ _ => by norm_num) _ (Cw := 1) ?_ hconcl hdiag
  intro a haτ haβ Nf hN
  have ha1 : a = 1 := by
    rw [hM.iτ] at haτ; rw [hM.iβ] at haβ
    fin_cases a <;> simp_all
  subst ha1
  have hw : wtK_53d d ({1} : Finset (Fin 3)) (fun _ => (2 : ℝ)) Nf 1 = powW_53d d 2 Nf := by simp [wtK_53d]
  rw [hw, one_mul]
  simp_rw [wP_sq_53d]
  exact le_rfl

/-- **`prop:nlbeta`(a) for the instance `maternJetNlBeta_52t`** (Matérn `(τ, a, β)` with affine-near links, truth
`(τ₀, a₀, β₀)` in `thetaStar_52t`, `d ≥ 4`), in the form `NlBetaInfoEps_52u`: `matern_nlbeta_infoEps_53d` with
`MaternOn_52t` supplied by `maternJetNlBeta_maternOn_52t`. -/
theorem maternJet_nlbeta_infoEps_53d (hd : 4 ≤ d) {am ac βm βc : ℝ} (ham : 0 < am) (hamc : am < ac) (hβc : βm < βc)
    (hdm : (d : ℝ) < 2 * βm) (τ0 a0' β0' : ℝ) (ha0 : ac - (ac - am) / 2 < a0') (hb0 : βc - (βc - βm) / 2 < β0')
    (η0 : P2Vec r) :
    let P : NlBetaFamily 3 r d := (maternJetNlBeta_52t (d := d) (affLinkData hamc) (affLinkData hβc) ham hdm τ0 a0' β0' (affLink_of_le ha0.le) (affLink_of_le hb0.le) (affLinkD_of_le hb0.le) (by linarith) η0 : NlBetaFamily 3 r d)
    ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (3 + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (hρB : Tendsto (fun n => bSqP d 2 (ρ n) / bSqP d 2 (Kp n)) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (3 + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d {1} (fun b => v (Fin.castSucc b)) +
        powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    {Cj : ℝ}
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin 3,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last 3) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last 3) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin 3, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b),
    P.NlBetaInfoEps_52u L K xd σ0sq (fun _ => GaussianLean.R1.wP (2 : ℝ)) := by
  intro P L K xd Δ hΔ σ0sq hσ hL D D₂ hD hDi hxD A hK hii m hmd hβm h hh hh0 hfill Kp hKp hKpT CK hKpN cK Λ hcK hKpN' hLK ρ hρT hρK hρr hρB Cs g' mm o hgm hmm hom henv hcg cm CA hcm hCA hmlow hmA hoA Cj hcross hupJ
  exact matern_nlbeta_infoEps_53d (P := P) (maternJetNlBeta_maternOn_52t ham hamc hβc hdm τ0 a0' β0' ha0 hb0 η0) hd
    L K xd Δ hΔ σ0sq hσ hL hD hDi hxD A hK hii m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr hρB Cs g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA hcross hupJ

/-- **The band scale `ρ_n = max(2, log K'_n)`** satisfies the band hypotheses of `matern_nlbeta_a_53d`
(`ρ_n → ∞`, `ρ_n ≤ K'_n`, `ρ_n^d(1 + log K'_n + log(1+ρ_n))²/K'^d_n → 0`, `b_2(ρ_n)²/b_2(K'_n)² → 0` for `d ≥ 4`). -/
theorem rhoLog_53d (hd : 4 ≤ d) {Kp : ℕ → ℝ} (hKpT : Tendsto Kp atTop atTop) :
    Tendsto (fun n => max 2 (Real.log (Kp n))) atTop atTop ∧
    (∀ᶠ n in atTop, max 2 (Real.log (Kp n)) ≤ Kp n) ∧
    Tendsto (fun n => max 2 (Real.log (Kp n)) ^ d *
      (1 + Real.log (Kp n) + Real.log (1 + max 2 (Real.log (Kp n)))) ^ 2 / Kp n ^ d) atTop (𝓝 0) ∧
    Tendsto (fun n => bSqP d 2 (max 2 (Real.log (Kp n))) / bSqP d 2 (Kp n)) atTop (𝓝 0) := by
  have hd0 : 0 < d := by omega
  have hlogT : Tendsto (fun n => Real.log (Kp n)) atTop atTop := Real.tendsto_log_atTop.comp hKpT
  refine ⟨tendsto_atTop_mono (fun n => le_max_right _ _) hlogT, ?_, ?_,
    Part1Lower.bSqP_logRho_ratio hd0 (by norm_num) (by
      have : (4 : ℝ) ≤ d := by exact_mod_cast hd
      linarith) hKpT⟩
  · filter_upwards [hKpT.eventually_ge_atTop 2] with n hn
    refine max_le hn ?_
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < Kp n)
    linarith
  · -- `≤ 9(log K)^{d+2}/K → 0`
    have hT := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (d + 2) one_ne_zero).comp hKpT
    have h9 := hT.const_mul 9
    rw [mul_zero] at h9
    refine squeeze_zero' ?_ ?_ h9
    · filter_upwards [hKpT.eventually_gt_atTop 0] with n hn
      have : 0 ≤ max 2 (Real.log (Kp n)) := le_trans (by norm_num) (le_max_left _ _)
      positivity
    · filter_upwards [hKpT.eventually_ge_atTop (Real.exp 2)] with n hn
      have hK0 : 0 < Kp n := lt_of_lt_of_le (Real.exp_pos 2) hn
      have hK1 : 1 ≤ Kp n := le_trans (by have := Real.add_one_le_exp 2; linarith) hn
      have hl2 : 2 ≤ Real.log (Kp n) := by
        have := Real.log_le_log (Real.exp_pos 2) hn
        rwa [Real.log_exp] at this
      set l := Real.log (Kp n)
      have hmax : max 2 l = l := max_eq_right hl2
      rw [hmax]
      have hll : Real.log (1 + l) ≤ l := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + l)
        linarith
      have hlog1 : 0 ≤ Real.log (1 + l) := Real.log_nonneg (by linarith)
      have hnum : (1 + l + Real.log (1 + l)) ^ 2 ≤ 9 * l ^ 2 := by
        have h1 : 1 + l + Real.log (1 + l) ≤ 3 * l := by linarith
        have h0 : 0 ≤ 1 + l + Real.log (1 + l) := by linarith
        nlinarith
      have hKd : Kp n ≤ Kp n ^ d := by
        calc Kp n = Kp n ^ 1 := (pow_one _).symm
          _ ≤ Kp n ^ d := pow_le_pow_right₀ hK1 (by omega)
      have hl0 : 0 ≤ l := by linarith
      show l ^ d * (1 + l + Real.log (1 + l)) ^ 2 / Kp n ^ d ≤ 9 * (Real.log (Kp n) ^ (d + 2) / (1 * Kp n + 0))
      rw [one_mul, add_zero]
      calc l ^ d * (1 + l + Real.log (1 + l)) ^ 2 / Kp n ^ d ≤ l ^ d * (9 * l ^ 2) / Kp n ^ d :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
        _ ≤ l ^ d * (9 * l ^ 2) / Kp n := div_le_div_of_nonneg_left (by positivity) hK0 hKd
        _ = 9 * (l ^ (d + 2) / Kp n) := by ring

/-- **`prop:nlbeta`(a) for the Matérn `(τ, a, β)` family in `d ≥ 4` with the band scale `ρ_n = max(2, log K'_n)`**
(`NlBetaInfoEps_52u` form; the band hypotheses of `matern_nlbeta_infoEps_53d` discharged by `rhoLog_53d`). -/
theorem matern_nlbeta_infoEps_logRho_53d (hM : MaternOn_52t P Θ') (hd : 4 ≤ d)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (3 + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (3 + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (Cs : ℝ) (g' mm o : ℕ → (Fin (3 + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S' : Set E), EnvSys S' (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm) (hCA : 0 ≤ CA)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n →
      cm * (P.svL_53d {1} (fun b => v (Fin.castSucc b)) +
        powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ (CA * P.svL_53d {1} (fun b => v (Fin.castSucc b)) * lamE (Kp n)⁻¹ ω +
        CA * powEnv_53d {1} (fun _ => (2 : ℝ)) (fun b => v (Fin.castSucc b)) ω) * (1 + ‖ω‖)⁻¹)
    {Cj : ℝ}
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin 3,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last 3) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last 3) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin 3, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * wtK_53d d {1} (fun _ => (2 : ℝ)) (noiseFreq P.β0 (K n)) b) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun _ => GaussianLean.R1.wP (2 : ℝ)) := by
  obtain ⟨hρT, hρK, hρr, hρB⟩ := rhoLog_53d hd hKpT
  exact matern_nlbeta_infoEps_53d hM hd L K xd Δ hΔ σ0sq hσ hL hD hDi hxD A hK hii m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN hcK hKpN' hLK (fun n => max 2 (Real.log (Kp n))) hρT hρK hρr hρB Cs g' mm o hgm hmm hom henv hcg hcm hCA hmlow hmA hoA hcross hupJ

end MLEJets.Bridge.MaternNlBetaR53d
