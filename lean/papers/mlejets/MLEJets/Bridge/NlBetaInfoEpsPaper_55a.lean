import MLEJets.Bridge.NlBetaEnvGen_55a
import MLEJets.Bridge.NlBetaMixedLR_55a
import MLEJets.Bridge.MaternNlBetaPaper_53g

/-!
# `prop:nlbeta`(a) — `ass:infoeps` — for a GENERAL jet

Paper: `supp/part2.tex`, `prop:nlbeta`(a) (l.566–570) and its proof (l.577–593): under `ass:nlbeta`, on a design
satisfying the hypothesis of `prop:nlorders` (l.114–116: fill distance `≤ C₀n^{-1/d}` on some compact
`K₂ ⊂ D°` with nonempty interior, locations may repeat) or `ass:nlregular` (l.204–213), `ass:infoeps` holds, with
`Δ^{-2}_{τᶜτᶜ}`, `Δ^{-2}_{ββ}` of order `N_n^d`.

For every `NlBetaFamily` with `NlBetaAss_52m` (`ass:nlbeta`) and `QuNearF3w` (`ass:F`(iii) at every point, part of
`ass:nlbeta`(i), l.545–546), `K_n → ∞`, `Lₙ = log N_n`, locations in a bounded set, any norming `Δ`, any atoms:

* **`nlbeta_a_paper_55a`** (prop:nlorders designs, `QuasiUnifK2`): `NlBetaInfoConcl` (`I_{ττ}, I_{ββ} ≍ N_n^d`,
  `cΣv_a²I_{aa} ≤ vᵀIₙv`) and `I_{n,bb} ≥ c wt_b(N_n)` for every jet coordinate;
* **`nlbeta_infoEps_paper_55a`**: `ass:infoeps` in the form `NlBetaInfoEps_52u`, envelopes `w_{γ_j}`;
* **`nlbeta_a_LR_55a`**, **`nlbeta_infoEps_LR_55a`**: the same on `ass:nlregular` designs (`NlRegData`, distinct
  locations, degree condition `2β₀ < 2m + 2`; see `NlBetaMixedLR_55a`).

No envelope, decoupling, upper-bound or scale input remains.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The band `ρ_n = max(2, log K'_n)` (`rhoLog_53d` for any `d ≥ 1` and any power weight). -/
theorem rhoLog_55a (hd : 1 ≤ d) {Kp : ℕ → ℝ} (hKpT : Tendsto Kp atTop atTop) :
    Tendsto (fun n => max 2 (Real.log (Kp n))) atTop atTop ∧
    (∀ᶠ n in atTop, max 2 (Real.log (Kp n)) ≤ Kp n) ∧
    Tendsto (fun n => max 2 (Real.log (Kp n)) ^ d *
      (1 + Real.log (Kp n) + Real.log (1 + max 2 (Real.log (Kp n)))) ^ 2 / Kp n ^ d) atTop (𝓝 0) := by
  refine ⟨tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hKpT), ?_,
    (polylog_ratio_tendsto (d := d) hd).comp hKpT⟩
  filter_upwards [hKpT.eventually_ge_atTop 2] with n hn
  refine max_le hn ?_
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < Kp n); linarith

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- A coordinate other than `β` is not centred. -/
lemma uncentre_pow_55a {b : Fin q} (hb : b ≠ P.iβ) (Ln : ℝ) :
    uncentreCLM (iτ := P.iτ) (iβ := P.iβ) Ln (Pi.single b (1 : ℝ)) = Pi.single b 1 := by
  rw [uncentreCLM_apply, Pi.single_eq_of_ne hb.symm, mul_zero, zero_smul, add_zero]

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 2000000 in
/-- **Upper bounds and weighted decoupling for a general jet, every design in a bounded set** (`prop:nlnoise`, last
sentence; "the other coordinates are as in `thm:part2`(a)(i)"): `|I_{be} + I_{eb}| = o((wt_b(N)K)^{1/2})` and
`I_{bb} ≤ Cwt_b(N)` for `b ≠ τ, β`. -/
theorem NlBetaAss_52m.cross_up_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b : Fin q,
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ))) ∧
    ∃ Cj : ℝ, ∀ᶠ n in atTop, ∀ b : Fin q, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b := by
  classical
  have hC := h.C_nonneg_52m
  have hsym : ∀ b ∈ P.powS_55a, ∀ n, 1 ≤ K n → ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single b 1))| ≤
        C * (1 + ‖ω‖) ^ (-γ b) := fun b hb n _ ω => by
    rw [P.uncentre_pow_55a (P.mem_powS_55a.1 hb).2]; exact NlBetaAss_52m.pow_score_55a P h b hb ω
  have hBall : ∀ a : Fin q, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 1 ≤ K n → ∀ ω : E,
      |P.Dℓ P.ϑ0 P.η0 ω (uncentreCLM (iτ := P.iτ) (iβ := P.iβ) (L n) (Pi.single a 1))| ≤
        B * lamE (noiseFreq P.β0 (K n))⁻¹ ω := by
    intro a
    by_cases ha : a ∈ P.powS_55a
    · refine ⟨C, hC, fun n hn ω => (hsym a ha n hn ω).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
      have h1 := one_le_lamE (noiseFreq P.β0 (K n))⁻¹ ω
      have h2 : (1 + ‖ω‖) ^ (-γ a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [h.γ_nonneg a])
      linarith
    · refine P.hB_tau_beta L K hL a ?_
      by_contra hne
      push Not at hne
      exact ha (P.mem_powS_55a.2 hne)
  have hcrossLog := P.nlbeta_hcross L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hK hBall
  constructor
  · intro δ hδ
    have hpowE : ∀ᶠ n in atTop, ∀ b : Fin q, b ∈ P.powS_55a →
        |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) (Fin.castSucc b)| ≤
        2 * δ * Real.sqrt (powW_53d d (γ b) (noiseFreq P.β0 (K n)) *
          (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)) := by
      refine Filter.eventually_all.2 fun b => ?_
      by_cases hb : b ∈ P.powS_55a
      · filter_upwards [P.hcross_pow_53g L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hK (h.γ_nonneg b) b hC (hsym b hb) δ hδ]
          with n hn _
        exact hn
      · exact Eventually.of_forall fun n hb' => absurd hb' hb
    filter_upwards [hcrossLog δ hδ, hpowE] with n h1 h2 b
    by_cases hb : b ∈ P.powS_55a
    · simp only [wtK_53d, if_pos hb]; exact h2 b hb
    · simp only [wtK_53d, if_neg hb]; exact h1 (Fin.castSucc b) (Fin.castSucc_ne_last b)
  · have hu : ∀ b : Fin q, ∃ Cu : ℝ, 0 ≤ Cu ∧ (b ∈ P.powS_55a → ∀ n, 1 ≤ K n →
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.castSucc b) (Fin.castSucc b) ≤ Cu * powW_53d d (γ b) (noiseFreq P.β0 (K n))) := fun b => by
      obtain ⟨Cu, hCu0, hCu⟩ := P.info_cross_pow_53g L K xd Δ hΔ σ0sq hσ hd hL hD hxD A (h.γ_nonneg b)
      exact ⟨C ^ 2 * Cu, by positivity, fun hb n hn => (hCu b C hC n hn (hsym b hb n hn)).1⟩
    choose Cu hCu0 hCu using hu
    refine ⟨∑ b, Cu b, ?_⟩
    filter_upwards [hK.eventually_ge_atTop 1] with n hn b hbτ hbβ
    have hb : b ∈ P.powS_55a := P.mem_powS_55a.2 ⟨hbτ, hbβ⟩
    simp only [wtK_53d, if_pos hb]
    exact (hCu b hb n hn).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun b _ => hCu0 b) (Finset.mem_univ b)) (powW_nonneg_53d _ _))

/-- `prop:nlbeta`(a) as one statement: `I_{ττ}, I_{ββ} ≍ N_n^d`, `cΣv_a²I_{aa} ≤ vᵀIₙv` (`NlBetaInfoConcl`), and
`I_{n,bb} ≥ c wt_b(N_n)` for every jet coordinate (`wt_b = N_n^d` for `τᶜ, β`, `∫_{|ω|≤N_n}w_{γ_b}²` otherwise). -/
def NlBetaA_55a (γ : Fin q → ℝ) (A : P2Atoms (q + 1) r K) : Prop :=
  NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
    (fun n => noiseFreq P.β0 (K n)) d ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ b : Fin q,
    c * wtK_53d d P.powS_55a γ (noiseFreq P.β0 (K n)) b ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b)

/-- `K'_n = max(K_n,1)^{1/(2β₀)}` and its elementary properties. -/
lemma Kp_facts_55a (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    let Kp : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1 ^ (1 / (2 * P.β0))
    (∀ n, 1 ≤ Kp n) ∧ Tendsto Kp atTop atTop ∧ (∀ᶠ n in atTop, 1 * noiseFreq P.β0 (K n) ≤ Kp n) ∧
    (∀ n, |2 * (L n - Real.log (Kp n))| ≤ 0) ∧
    (∀ n, (1 + Kp n) ^ (2 * P.β0) ≤ 2 ^ (2 * P.β0) * max ((K n : ℕ) : ℝ) 1) := by
  intro Kp
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm1 : ∀ n, 1 ≤ Km n := fun n => le_max_right _ _
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (hKm1 n)
  have hKmT : Tendsto Km atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) (tendsto_natCast_atTop_atTop.comp hK)
  have hKp1 : ∀ n, 1 ≤ Kp n := fun n => Real.one_le_rpow (hKm1 n) (by positivity)
  refine ⟨hKp1, (tendsto_rpow_atTop (by positivity)).comp hKmT, Eventually.of_forall fun n => ?_, fun n => ?_,
    fun n => ?_⟩
  · rw [one_mul]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) (by positivity)
  · rw [hL n]
    have : Lsc P.β0 (K n) = Real.log (Kp n) := by
      unfold Lsc noiseFreq
      rcases Nat.eq_zero_or_pos (K n) with h0 | h0
      · simp only [Kp, h0, Nat.cast_zero, max_eq_right (zero_le_one' ℝ), Real.one_rpow, Real.log_one]
        rw [Real.zero_rpow (by positivity), Real.log_zero]
      · have : (1 : ℝ) ≤ K n := by exact_mod_cast h0
        simp only [Kp, max_eq_left this]
    rw [this, sub_self, mul_zero, abs_zero]
  · have hKpp : Kp n ^ (2 * P.β0) = Km n := by
      simp only [Kp]; rw [← Real.rpow_mul (hKm0 n).le]
      rw [show 1 / (2 * P.β0) * (2 * P.β0) = 1 by field_simp, Real.rpow_one]
    have h1 : (1 + Kp n) ^ (2 * P.β0) ≤ (2 * Kp n) ^ (2 * P.β0) :=
      Real.rpow_le_rpow (by linarith [hKp1 n]) (by linarith [hKp1 n]) (by positivity)
    rwa [Real.mul_rpow (by norm_num) (by linarith [hKp1 n]), hKpp] at h1

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(a), general jet, `prop:nlorders` designs** (repeats allowed): from `ass:nlbeta`
(`NlBetaAss_52m`, `QuNearF3w`), `K_n → ∞`, `Lₙ = log N_n` and the design hypothesis only. -/
theorem nlbeta_a_paper_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    P.NlBetaA_55a L K xd Δ hΔ σ0sq hσ γ A := by
  obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
  have hd0 : 0 < d := hd
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd0
                            linarith
  -- the LPR degree
  obtain ⟨m0, hmd0, -, ham0⟩ := MLEJets.Bridge.P1ScoreFamily.exists_lpr_degree (d := d) hβ
  set m := m0 + Nat.ceil P.β0
  have hmd : d ≤ m := le_trans hmd0 (Nat.le_add_right _ _)
  have hβm : 2 * P.β0 < 2 * (m : ℝ) + 2 := by
    have := Nat.le_ceil P.β0
    have : (Nat.ceil P.β0 : ℝ) ≤ m := by simp only [m]; push_cast; linarith [(Nat.cast_nonneg m0 : (0 : ℝ) ≤ m0)]
    linarith
  have ham : closeExp d m < 1 - d / (2 * P.β0) := by
    refine lt_of_le_of_lt ?_ ham0
    unfold closeExp
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (m0 : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right m0 _
    linarith
  -- the design scale and `K'`
  set Ch' : ℝ := max Ch 1
  have hCh' : 0 < Ch' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Km : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1
  have hKm1 : ∀ n, 1 ≤ Km n := fun n => le_max_right _ _
  have hKm0 : ∀ n, 0 < Km n := fun n => lt_of_lt_of_le one_pos (hKm1 n)
  have hKmT : Tendsto Km atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) (tendsto_natCast_atTop_atTop.comp hK)
  set hf : ℕ → ℝ := fun n => Ch' * Km n ^ (-(1 / (d : ℝ)))
  have hh : ∀ n, 0 < hf n := fun n => mul_pos hCh' (Real.rpow_pos_of_pos (hKm0 n) _)
  have hh0 : Tendsto hf atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hKmT).const_mul Ch'
    simpa [hf] using this
  obtain ⟨hKp1, hKpT, hKpN', hLK, hKpp⟩ := P.Kp_facts_55a L K hd hL hK
  set Kp : ℕ → ℝ := fun n => Km n ^ (1 / (2 * P.β0))
  have hKp0 : ∀ n, 0 < Kp n := fun n => lt_of_lt_of_le one_pos (hKp1 n)
  have hKp : ∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m)) :=
    hKmT.eventually (MLEJets.Bridge.P1ScoreFamily.kp_scale_le (d := d) hd0 hβ0 hCh' ham)
  have hKpN : ∀ᶠ n in atTop, hf n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ Ch' ^ d * 2 ^ (2 * P.β0) := by
    refine Eventually.of_forall fun n => ?_
    have hhd : hf n ^ d = Ch' ^ d * (Km n)⁻¹ := by
      simp only [hf]
      rw [mul_pow, ← Real.rpow_natCast (Km n ^ (-(1 / (d : ℝ)))), ← Real.rpow_mul (hKm0 n).le]
      rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one]
    rw [hhd]
    calc Ch' ^ d * (Km n)⁻¹ * (1 + Kp n) ^ (2 * P.β0) ≤ Ch' ^ d * (Km n)⁻¹ * (2 ^ (2 * P.β0) * Km n) :=
          mul_le_mul_of_nonneg_left (hKpp n) (by have := hKm0 n; positivity)
      _ = Ch' ^ d * 2 ^ (2 * P.β0) := by
          have := (hKm0 n).ne'
          field_simp
  -- the fill distance in terms of `h`
  have hfill' : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ hf n := by
    filter_upwards [hfill, hK.eventually_ge_atTop 1] with n hn hn1 y hy
    obtain ⟨i, hi⟩ := hn y hy
    refine ⟨i, hi.trans ?_⟩
    have : (1 : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hn1
    simp only [hf, Km, max_eq_left this]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨hρT, hρK, hρr⟩ := rhoLog_55a (d := d) hd hKpT
  obtain ⟨M, g', mm, o, hM, hgm, hmm, hom, henv, hcg, hmlow, hmA, hoA⟩ :=
    NlBetaAss_52m.envGen_55a P hd h hF L Kp hKp0
  obtain ⟨cφ, hcφ, hφlow⟩ := NlBetaAss_52m.phiK_low_gen_55a P hd h
  obtain ⟨hcross, Cj, hupJ⟩ := NlBetaAss_52m.cross_up_55a P L K xd Δ hΔ σ0sq hσ h hd hL hD hxD A hK
  have hγ : ∀ b ∈ P.powS_55a, 0 ≤ γ b ∧ 2 * γ b ≤ d := fun b _ => NlBetaAss_52m.gam_55a P h b
  exact P.nlbeta_infoConcl_paper_53d L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD A hK (NlBetaAss_52m.slowVar_f0_53c P h)
    m hmd hβm hf hh hh0 hfill' Kp hKp hKpT hKpN one_pos hKpN' hLK _ hρT hρK hρr P.powS_55a P.tau_powS_55a
    P.beta_powS_55a γ hγ h.C_nonneg_52m (NlBetaAss_52m.pow_score_55a P h)
    (fun b hb => powW_logRho_ratio_53d hd (hγ b hb).1 (hγ b hb).2 hKpT)
    (fun b hb r0 hr0 => powLat_ratio_53d hd (hγ b hb).1 (hγ b hb).2 hKpT hρT hρK r0 hr0)
    ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) g' mm o hgm hmm hom henv hcg hM hM.le hmlow hmA hoA
    (NlBetaAss_52m.assNlBetaNondeg_53c P h) hcφ hφlow (ce := 1 / (4 * σ0sq ^ 2)) (by positivity)
    (P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD A hK) hcross hupJ

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(a), general jet, `ass:nlregular` designs** (Construction 4; distinct locations). -/
theorem nlbeta_a_LR_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (hLR : MLEJets.Part1Lower.NlRegData (2 * P.β0) K xd)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    P.NlBetaA_55a L K xd Δ hΔ σ0sq hσ γ A := by
  have hd0 : 0 < d := hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hβ : (d : ℝ) < 2 * P.β0 := P.dim_lt
  have hβ0 : 0 < P.β0 := by linarith
  obtain ⟨m, hmd, hβm, ham, K₁, hK₁c, hK₁i, hf, hh, hh0, hrate, c₁, C₁, hc₁, hreg⟩ := hLR
  obtain ⟨hKp1, hKpT, hKpN', hLK, hKpp⟩ := P.Kp_facts_55a L K hd hL hK
  set Kp : ℕ → ℝ := fun n => max ((K n : ℕ) : ℝ) 1 ^ (1 / (2 * P.β0))
  have hKp0 : ∀ n, 0 < Kp n := fun n => lt_of_lt_of_le one_pos (hKp1 n)
  have hKR : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have ha1 : 0 < 1 - closeExp d m := by
    have : 0 < d / (2 * P.β0) := by positivity
    linarith
  set δ : ℝ := ((1 - closeExp d m) / d - 1 / (2 * P.β0)) / (1 - closeExp d m)
  have hδ : 0 < δ := by
    refine div_pos ?_ ha1
    have h3 : (d : ℝ) / (2 * P.β0) < 1 - closeExp d m := by linarith
    have h4 : (d : ℝ) < (1 - closeExp d m) * (2 * P.β0) := by rwa [div_lt_iff₀ (by positivity)] at h3
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hdR]
    linarith
  have hKp : ∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m)) := by
    filter_upwards [hrate δ hδ, hKR.eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have h2' := Real.rpow_le_rpow_of_nonpos (hh n) hn (neg_nonpos.2 ha1.le)
    rw [← Real.rpow_mul h0.le] at h2'
    have hexp : (-(1 / (d : ℝ)) + δ) * -(1 - closeExp d m) = 1 / (2 * P.β0) := by
      simp only [δ]; field_simp; ring
    rw [hexp] at h2'
    simpa only [Kp, max_eq_left hn1'] using h2'
  have hKpN : ∀ᶠ n in atTop, (1 + Kp n) ^ (2 * P.β0) / ((K n : ℕ) : ℝ) ≤ 2 ^ (2 * P.β0) := by
    filter_upwards [hKR.eventually_ge_atTop 1] with n hn1
    have hn1' : (1 : ℝ) ≤ ((K n : ℕ) : ℝ) := hn1
    have h0 : (0 : ℝ) < ((K n : ℕ) : ℝ) := by linarith
    have h1 := hKpp n
    rw [max_eq_left hn1'] at h1
    rw [div_le_iff₀ h0]
    exact h1
  obtain ⟨hρT, hρK, hρr⟩ := rhoLog_55a (d := d) hd hKpT
  obtain ⟨M, g', mm, o, hM, hgm, hmm, hom, henv, hcg, hmlow, hmA, hoA⟩ :=
    NlBetaAss_52m.envGen_55a P hd h hF L Kp hKp0
  obtain ⟨cφ, hcφ, hφlow⟩ := NlBetaAss_52m.phiK_low_gen_55a P hd h
  obtain ⟨hcross, Cj, hupJ⟩ := NlBetaAss_52m.cross_up_55a P L K xd Δ hΔ σ0sq hσ h hd hL hD hxD A hK
  have hγ : ∀ b ∈ P.powS_55a, 0 ≤ γ b ∧ 2 * γ b ≤ d := fun b _ => NlBetaAss_52m.gam_55a P h b
  exact P.nlbeta_infoConcl_paper_LR_55a L K xd Δ hΔ σ0sq hσ hd hL hD hxD hK₁c hK₁i hx A hK
    (NlBetaAss_52m.slowVar_f0_53c P h) m hmd hβm hf hh hh0 hc₁ hreg Kp hKp hKpT hKpN one_pos hKpN' hLK _ hρT hρK
    hρr P.powS_55a P.tau_powS_55a P.beta_powS_55a γ hγ h.C_nonneg_52m (NlBetaAss_52m.pow_score_55a P h)
    (fun b hb => powW_logRho_ratio_53d hd (hγ b hb).1 (hγ b hb).2 hKpT)
    (fun b hb r0 hr0 => powLat_ratio_53d hd (hγ b hb).1 (hγ b hb).2 hKpT hρT hρK r0 hr0)
    ((2 : ℝ) ^ ((d : ℝ) / 2 + 1)) g' mm o hgm hmm hom henv hcg hM hM.le hmlow hmA hoA
    (NlBetaAss_52m.assNlBetaNondeg_53c P h) hcφ hφlow (ce := 1 / (4 * σ0sq ^ 2)) (by positivity)
    (P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD A hK) hcross hupJ

/-- `NlBetaA_55a` gives `ass:infoeps` in the form `NlBetaInfoEps_52u` with the envelopes `w_{γ_j}`. -/
theorem infoEps_of_a_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (hd : 1 ≤ d)
    (hL : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (ha : P.NlBetaA_55a L K xd Δ hΔ σ0sq hσ γ A) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) := by
  refine P.nlbeta_infoEps_of_concl_53d L K xd σ0sq hd hL hD hxD A hK Δ hΔ hσ P.powS_55a P.tau_powS_55a
    P.beta_powS_55a γ (fun b _ => h.γ_nonneg b) _ (Cw := 1) ?_ ha.1 ha.2
  intro a haτ haβ Nf hN
  simp only [wtK_53d, if_pos (P.mem_powS_55a.2 ⟨haτ, haβ⟩), one_mul]
  simp_rw [wP_sq_53d]
  exact le_rfl

/-- **`ass:infoeps` for a general jet** (`prop:nlbeta`(a)), `prop:nlorders` designs. -/
theorem nlbeta_infoEps_paper_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hQ : MLEJets.Bridge.P1ScoreFamily.QuasiUnifK2 D K xd)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) :=
  P.infoEps_of_a_55a L K xd (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ h hd hL hD hQ.1 A hK
    (P.nlbeta_a_paper_55a L K xd (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ h hF hd hL hD hQ A hK)

/-- **`ass:infoeps` for a general jet** (`prop:nlbeta`(a)), `ass:nlregular` designs (distinct locations). -/
theorem nlbeta_infoEps_LR_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {CG : ℝ}
    (hF : P.QuNearF3w Θ' γ CG) (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) (hx : ∀ n, Function.Injective (xd n))
    (hLR : MLEJets.Part1Lower.NlRegData (2 * P.β0) K xd)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) :=
  P.infoEps_of_a_55a L K xd (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ h hd hL hD hxD A hK
    (P.nlbeta_a_LR_55a L K xd (fun _ _ => 1) (fun _ _ => one_pos) σ0sq hσ h hF hd hL hD hxD hx hLR A hK)

end NlBetaFamily

end MLEJets.NlBeta
