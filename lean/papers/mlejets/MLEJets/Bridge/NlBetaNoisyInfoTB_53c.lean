import MLEJets.Bridge.NlBetaNoisyID1Matern_53c
import MLEJets.NlBetaInfoPaper
import MLEJets.NlEffDesignRate

/-!
# Toward R1 (`ass:infoeps`, general family): two bridges for a `(τ, β)` jet

Paper: `supp/part2.tex`, `prop:nlbeta`(a) ("Assumption `ass:infoeps` holds, with `Δ_{n,τ^cτ^c}^{-2}` and
`Δ_{n,ββ}^{-2}` both of order `N_n^d`"), `ass:nlbeta`(ii).

* **`NlBetaAss_52m.assNlBetaNondeg_53c`**: the `gram` field of the package (`ass:nlbeta`(ii)) is the input
  `AssNlBetaNondeg (closedAnnulus 1 ·) phiK` of `hnd_of_nondeg` / `nlbeta_infoConcl_paper_K2r` (`phiK = gramSys_52m`,
  `bandK_52m = closedAnnulus 1`).
* **`infoEps_of_concl_53c`**: for a `(τ, β)` jet, the conclusion `NlBetaInfoConcl` of `prop:nlbeta`(a) (e.g.
  `nlbeta_infoConcl_paper_K2r`, `nlbeta_infoConcl_matern2_full_K2r`) gives `NlBetaInfoEps_52u`, the `ass:infoeps`
  input of `nlbeta_c_eta0_paper_A_52u` … `_J_53c` (`∫_{|ω|≤N}m_β² ≤ CN^d` by `intS_one`, `Δₐ²Iₐₐ = 1`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open scoped Matrix

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`ass:nlbeta`(ii) of the package in the form `AssNlBetaNondeg`** (see the module docstring). -/
theorem NlBetaAss_52m.assNlBetaNondeg_53c {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ}
    {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) :
    AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 h.gram
  refine ⟨c, K₀, h.c_pos, fun Kf hKf y => ?_⟩
  have hφ : ∀ b (ω : E), P.phiK Kf b ω = P.gramSys_52m Kf b ω := fun b ω => by
    simp only [phiK, gramSys_52m, sβK_52m]
  have hset : (closedAnnulus 1 Kf : Set E) = bandK_52m (d := d) Kf := rfl
  simp_rw [hφ, hset]
  exact hK₀ Kf hKf y

/-- `Σ_{b ≠ τ} f b = f β` for a `(τ, β)` jet. -/
lemma sum_erase_tau_53c (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) (f : Fin q → ℝ) :
    ∑ b ∈ Finset.univ.erase P.iτ, f b = f P.iβ := by
  refine Finset.sum_eq_single P.iβ (fun b hb hbβ => ?_) (fun h => ?_)
  · exfalso
    rcases h2 b with h | h
    · exact (Finset.mem_erase.1 hb).1 h
    · exact hbβ h
  · exact absurd (Finset.mem_erase.2 ⟨P.τβ.symm, Finset.mem_univ _⟩) h

set_option maxHeartbeats 4000000 in
/-- **The logarithmic envelope system of the score symbol for a `(τ, β)` jet** (inputs `henv`, `hcg`, `hmlow`,
`hmA`, `hoA` of `nlbeta_infoConcl_paper_K2r`): `g' = v_β(s_β + 2log K')`, `m = M|v_β|Λ_{K'}`,
`o = M|v_β|(1+|ω|)⁻¹`, `M = 4max(C_β,2) + 2C_G`, from `score_β` and the `ω`-gradient of `s_β` at `ϑ₀`
(`QuNearF3w.gradβ`). -/
theorem envTB_53c (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {Θ' : Set (Fin q → ℝ)}
    (h0 : P.ϑ0 ∈ Θ') {γ : Fin q → ℝ} {CG : ℝ} (hF : P.QuNearF3w Θ' γ CG) (L : ℕ → ℝ) (Kp : ℕ → ℝ)
    (hKp : ∀ n, 0 < Kp n) :
    let M : ℝ := 4 * max P.Cβ 2 + 2 * CG
    (∀ n (v : Fin (q + 1) → ℝ) (S : Set E), EnvSys S
      (fun ω => v (Fin.castSucc P.iβ) * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (Kp n)))
      (fun ω => M * (|v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω))
      (fun ω => M * (|v (Fin.castSucc P.iβ)| * (1 + ‖ω‖)⁻¹)) ((2 : ℝ) ^ ((d : ℝ) / 2 + 1))) ∧
    (∀ n (v : Fin (q + 1) → ℝ) ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ +
      v (Fin.castSucc P.iβ) * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (Kp n)) =
      P.symb L n (fun b => v (Fin.castSucc b)) ω) ∧
    0 < M ∧
    (∀ n (v : Fin (q + 1) → ℝ) (ω : E), ‖ω‖ ≤ Kp n →
      M * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ M * (|v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω)) ∧
    (∀ n (v : Fin (q + 1) → ℝ) (ω : E), ‖ω‖ ≤ 2 * Kp n →
      M * (|v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω) ≤
        M * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω) ∧
    (∀ n (v : Fin (q + 1) → ℝ) (ω : E), ‖ω‖ ≤ 2 * Kp n →
      M * (|v (Fin.castSucc P.iβ)| * (1 + ‖ω‖)⁻¹) ≤
        M * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹) := by
  intro M
  have hCG := hF.nonneg
  have hCm : 0 ≤ max P.Cβ 2 := le_trans (by norm_num) (le_max_right _ _)
  have hM : 0 < M := by
    have : (2 : ℝ) ≤ max P.Cβ 2 := le_max_right _ _
    simp only [M]; linarith
  have hsum : ∀ v : Fin (q + 1) → ℝ, ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| = |v (Fin.castSucc P.iβ)| :=
    fun v => P.sum_erase_tau_53c h2 (fun b => |v (Fin.castSucc b)|)
  refine ⟨fun n v S => ?_, fun n v ω => ?_, hM, fun n v ω _ => ?_, fun n v ω _ => ?_, fun n v ω _ => ?_⟩
  · set s : E → ℝ := fun ω => P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1)
    set vb := v (Fin.castSucc P.iβ)
    have hmb : ∀ ω, |vb * (s ω + 2 * Real.log (Kp n))| ≤
        max P.Cβ 2 * (∑ b : Fin 0, (fun _ => (0 : ℝ)) b * wP ((fun _ => (0 : ℝ)) b) ω + |vb| * lamE (Kp n)⁻¹ ω) :=
      fun ω => by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, abs_mul]
        have := centredScore_env (hKp n) P.score_β ω
        have h0 := abs_nonneg vb
        calc |vb| * |s ω + 2 * Real.log (Kp n)| ≤ |vb| * (max P.Cβ 2 * lamE (Kp n)⁻¹ ω) :=
              mul_le_mul_of_nonneg_left this h0
          _ = _ := by ring
    have hlb : ∀ k ∈ S, ∀ ω : E, ‖ω - k‖ ≤ ‖k‖ / 2 →
        |vb * (s ω + 2 * Real.log (Kp n)) - vb * (s k + 2 * Real.log (Kp n))| ≤
          ‖ω - k‖ * (2 * CG * (∑ b : Fin 0, (fun _ => (0 : ℝ)) b * wP ((fun _ => (0 : ℝ)) b + 1) k +
            |vb| * (1 + ‖k‖)⁻¹)) := fun k _ ω hω => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      have e : vb * (s ω + 2 * Real.log (Kp n)) - vb * (s k + 2 * Real.log (Kp n)) = vb * (s ω - s k) := by ring
      rw [e, abs_mul]
      by_cases hk : k = 0
      · subst hk
        have : ω = 0 := by
          have : ‖ω - 0‖ ≤ 0 := by simpa using hω
          simpa using this
        subst this; simp
      · have hmv : |s ω - s k| ≤ 2 * CG * (1 + ‖k‖)⁻¹ * ‖ω - k‖ := by
          refine mvt_seg (g' := fun ξ => fderiv ℝ s ξ) (fun ξ hξ => ?_) (fun ξ hξ => ?_)
          · obtain ⟨hξ0, -, -⟩ := seg_facts hk hω hξ
            exact (hF.diffs P.ϑ0 h0 P.iβ ξ hξ0).hasFDerivAt
          · obtain ⟨hξ0, hξh, -⟩ := seg_facts hk hω hξ
            have hg := hF.gradβ P.ϑ0 h0 ξ hξ0
            have hi := inv_le_of_half hξh
            calc ‖fderiv ℝ s ξ‖ ≤ CG * (1 + ‖ξ‖)⁻¹ := hg
              _ ≤ CG * (2 * (1 + ‖k‖)⁻¹) := mul_le_mul_of_nonneg_left hi hCG
              _ = 2 * CG * (1 + ‖k‖)⁻¹ := by ring
        have h0 := abs_nonneg vb
        calc |vb| * |s ω - s k| ≤ |vb| * (2 * CG * (1 + ‖k‖)⁻¹ * ‖ω - k‖) := mul_le_mul_of_nonneg_left hmv h0
          _ = _ := by ring
    have H := envSys_mixed (d := d) hd (hKp n) (p := 0) (fun _ => 0) (fun b => b.elim0) (fun _ => 0)
      (fun _ => le_rfl) (abs_nonneg vb) hCm (by positivity : 0 ≤ 2 * CG) S
      (fun ω => vb * (s ω + 2 * Real.log (Kp n))) hmb hlb
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at H
    exact H
  · rw [P.symb_eq_split L n, P.sum_erase_tau_53c h2]
    simp only [yK, ite_true]
    ring
  · rw [hsum]
    have := one_le_lamE (Kp n)⁻¹ ω
    have h0 := abs_nonneg (v (Fin.castSucc P.iβ))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h0 this) hM.le
  · rw [hsum]; apply le_of_eq; ring
  · rw [hsum]
    have := one_le_lamE (Kp n)⁻¹ ω
    have h0 := abs_nonneg (v (Fin.castSucc P.iβ))
    have hi : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    have : |v (Fin.castSucc P.iβ)| * (1 + ‖ω‖)⁻¹ ≤ |v (Fin.castSucc P.iβ)| * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hi this) h0
    nlinarith

set_option maxHeartbeats 4000000 in
/-- **The norms of `phiK` for a `(τ, β)` jet** (input `hφlow` of `nlbeta_infoConcl_paper_K2r`):
`∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d` for `b = τ, β`, from `score_β` (`φ_{K,β} = s_β + 2log K ≥ 1` on
`1 ≤ |ω| ≤ λK`, `λ = e^{-(C_β+1)/2}/2`). -/
theorem phiK_low_TB_53c (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) :
    ∃ cφ : ℝ, 0 < cφ ∧ ∀ᶠ Kf in atTop, ∀ b,
      cφ * Kf ^ d ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2 := by
  have hd0 : 0 < d := hd
  obtain ⟨c0, hc0, H0⟩ := MLEJets.Bridge.P1ScoreFamily.bSqP_ge_pow_all (d := d) hd0 (γ := 0) le_rfl (by simp)
  set Cb : ℝ := max P.Cβ 0
  set lam : ℝ := Real.exp (-(Cb + 1) / 2) / 2
  have hlam : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    have : Real.exp (-(Cb + 1) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ Cb := le_max_right _ _
      linarith)
    simp only [lam]; linarith
  have hb1 : ∀ x : ℝ, 0 ≤ x → bSqP d 0 x = ∫ ω in (closedAnnulus 1 x : Set E), (1 : ℝ) := fun x _ => by
    unfold bSqP
    refine setIntegral_congr_fun (closedAnnulus_measurableSet _ _) fun ω _ => ?_
    simp only [wP_zero_53c, one_pow]
  refine ⟨c0 * lam ^ d, by positivity, ?_⟩
  have Hl : ∀ᶠ Kf : ℝ in atTop, c0 * (lam * Kf) ^ ((d : ℝ) - 2 * 0) ≤ bSqP d 0 (lam * Kf) :=
    (tendsto_id.const_mul_atTop hlam).eventually H0
  filter_upwards [H0, Hl, eventually_ge_atTop (2 / lam), eventually_ge_atTop 1] with Kf h0 hl hK2 hK1 b
  have hKf0 : 0 < Kf := by linarith
  have hlK : 1 ≤ lam * Kf := by
    have := mul_le_mul_of_nonneg_left hK2 hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at this; linarith
  simp only [sub_zero, mul_zero, Real.rpow_natCast] at h0 hl
  rcases h2 b with rfl | rfl
  · have hφ : ∀ ω : E, P.phiK Kf P.iτ ω ^ 2 = 1 := fun ω => by simp [phiK]
    simp_rw [hφ]
    rw [← hb1 Kf hKf0.le]
    have : c0 * lam ^ d * Kf ^ d ≤ c0 * Kf ^ d := by
      have : lam ^ d ≤ 1 := pow_le_one₀ hlam.le hlam1
      have : 0 ≤ c0 * Kf ^ d := by positivity
      nlinarith
    linarith
  · -- the `β` part
    set φ := fun ω : E => P.phiK Kf P.iβ ω
    have hφeq : ∀ ω : E, φ ω = P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log Kf := fun ω => by
      simp only [φ, phiK, if_neg P.τβ.symm, ite_true]
    have hφm : Measurable fun ω => φ ω ^ 2 := by
      have : Measurable φ := by
        simp_rw [show φ = fun ω => P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log Kf from funext hφeq]
        exact (P.measD _ _ _).add_const _
      exact this.pow_const 2
    -- `φ ≥ 1` on `1 ≤ |ω| ≤ λK`
    have hge : ∀ ω ∈ (closedAnnulus 1 (lam * Kf) : Set E), 1 ≤ φ ω ^ 2 := fun ω hω => by
      have h1 : 1 ≤ ‖ω‖ := hω.1
      have h2' : ‖ω‖ ≤ lam * Kf := hω.2
      have hs := P.score_β ω
      have hpos : 0 < 1 + ‖ω‖ := by linarith
      have hle : 1 + ‖ω‖ ≤ Real.exp (-(Cb + 1) / 2) * Kf := by simp only [lam] at h2'; linarith
      have hlog : (Cb + 1) / 2 ≤ Real.log Kf - Real.log (1 + ‖ω‖) := by
        have := Real.log_le_log hpos hle
        rw [Real.log_mul (Real.exp_pos _).ne' hKf0.ne', Real.log_exp] at this
        linarith
      have hCb : P.Cβ ≤ Cb := le_max_left _ _
      have hφ1 : 1 ≤ φ ω := by
        rw [hφeq]
        have := (abs_le.1 hs).1
        linarith
      nlinarith
    -- integrability on the big annulus
    have hbd : ∀ ω ∈ (closedAnnulus 1 Kf : Set E), φ ω ^ 2 ≤
        (max P.Cβ 2 * (1 + Real.log 2 + Real.log Kf)) ^ 2 := fun ω hω => by
      have h1 := centredScore_env hKf0 P.score_β ω
      rw [← hφeq] at h1
      have hlK0 : 0 ≤ Real.log Kf := Real.log_nonneg hK1
      have hl : lamE Kf⁻¹ ω ≤ 1 + Real.log 2 + Real.log Kf := by
        rw [lamE_inv_eq]
        have hω1 : 1 ≤ ‖ω‖ := hω.1
        have hω2 : ‖ω‖ ≤ Kf := hω.2
        have hpos : 0 < (1 + ‖ω‖) / Kf := by positivity
        have hhi : Real.log ((1 + ‖ω‖) / Kf) ≤ Real.log 2 := Real.log_le_log hpos (by
          rw [div_le_iff₀ hKf0]; nlinarith)
        have hlo : -Real.log Kf ≤ Real.log ((1 + ‖ω‖) / Kf) := by
          rw [Real.log_div (by positivity) hKf0.ne']
          have : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith)
          linarith
        have := abs_le.2 ⟨show -(Real.log 2 + Real.log Kf) ≤ Real.log ((1 + ‖ω‖) / Kf) by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          linarith, show Real.log ((1 + ‖ω‖) / Kf) ≤ Real.log 2 + Real.log Kf by linarith⟩
        linarith
      have hC : 0 ≤ max P.Cβ 2 := le_trans (by norm_num) (le_max_right _ _)
      have h3 : |φ ω| ≤ max P.Cβ 2 * (1 + Real.log 2 + Real.log Kf) := h1.trans (mul_le_mul_of_nonneg_left hl hC)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hint : IntegrableOn (fun ω => φ ω ^ 2) (closedAnnulus 1 Kf : Set E) := by
      refine Measure.integrableOn_of_bounded (M := (max P.Cβ 2 * (1 + Real.log 2 + Real.log Kf)) ^ 2) ?_
        hφm.aestronglyMeasurable ?_
      · exact (measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 Kf : Set E)) => by
          rw [mem_closedBall, dist_zero_right]; exact hω.2)).trans_lt measure_closedBall_lt_top |>.ne
      · rw [ae_restrict_iff' (closedAnnulus_measurableSet _ _)]
        exact Eventually.of_forall fun ω hω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd ω hω
    have hsub : (closedAnnulus 1 (lam * Kf) : Set E) ⊆ closedAnnulus 1 Kf := fun ω hω =>
      ⟨hω.1, hω.2.trans (by nlinarith)⟩
    have hA : ∫ ω in (closedAnnulus 1 (lam * Kf) : Set E), (1 : ℝ) ≤
        ∫ ω in (closedAnnulus 1 (lam * Kf) : Set E), φ ω ^ 2 :=
      setIntegral_mono_on (integrableOn_const ((measure_mono (fun ω (hω : ω ∈ (closedAnnulus 1 (lam * Kf) : Set E)) => by
          rw [mem_closedBall, dist_zero_right]; exact hω.2)).trans_lt measure_closedBall_lt_top |>.ne))
        (hint.mono_set hsub) (closedAnnulus_measurableSet _ _) hge
    have hB : ∫ ω in (closedAnnulus 1 (lam * Kf) : Set E), φ ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 Kf : Set E), φ ω ^ 2 :=
      setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _) (Eventually.of_forall hsub)
    rw [← hb1 _ (by linarith)] at hA
    have e : c0 * lam ^ d * Kf ^ d = c0 * (lam * Kf) ^ d := by ring
    show c0 * lam ^ d * Kf ^ d ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), φ ω ^ 2
    linarith

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`ass:infoeps` (`NlBetaInfoEps_52u`) from `NlBetaInfoConcl` for a `(τ, β)` jet** (see the module docstring). -/
theorem infoEps_of_concl_53c (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hconcl : NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d)
    (w : Fin q → E → ℝ) :
    P.NlBetaInfoEps_52u L K xd σ0sq w := by
  have hpos := P.natΔ_norm L K xd Δ hΔ σ0sq hσ hd h2 hD hxD A hK hconcl
  obtain ⟨c₁, C₁, hc₁, hev⟩ := hconcl
  have hfr : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd' : 1 ≤ Module.finrank ℝ E := by rw [hfr]; exact hd
  set V := (volume : Measure E).real (ball (0 : E) 1)
  set Ci := intSConst (volume : Measure E) 1
  set Ce := max (max V Ci) 1
  have hCe : 0 < Ce := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hβ0 : 0 < P.β0 := by have : (0 : ℝ) < d := by exact_mod_cast hd
                            linarith [P.dim_lt]
  refine ⟨⟨c₁ / Ce, by positivity, ?_⟩, ⟨c₁, hc₁, ?_⟩⟩
  · filter_upwards [hev, hK.eventually_ge_atTop 1] with n hn hk1 a
    obtain ⟨hτl, -, hβl, -, -⟩ := hn
    rw [P.noisy_info_eq_raw L K xd Δ hΔ σ0sq hσ A n] at hτl hβl
    set N := noiseFreq P.β0 (K n)
    have hN1 : 1 ≤ N := Real.one_le_rpow (by exact_mod_cast hk1) (by positivity)
    have hN0 : 0 < N := by linarith
    -- `∫_{|ω|≤N}m_a² ≤ C_eN^d`
    have hint : ∫ ω in closedBall (0 : E) N, P.menvC w L n a ω ^ 2 ≤ Ce * N ^ d := by
      rcases h2 a with rfl | rfl
      · have : ∫ ω in closedBall (0 : E) N, P.menvC w L n P.iτ ω ^ 2 = V * N ^ d := by
          simp only [menvC, ite_true, one_pow, setIntegral_const, smul_eq_mul, mul_one]
          rw [Measure.real, Measure.addHaar_closedBall _ _ hN0.le, hfr, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)]
          simp only [V, Measure.real]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
      · have hL : L n = Real.log N := by rw [hLn n]; rfl
        have hm : ∀ ω : E, P.menvC w L n P.iβ ω = lamE N⁻¹ ω := fun ω => by
          rw [lamE_inv_eq, Real.log_div (by positivity) hN0.ne', ← hL]
          simp only [menvC, if_neg P.τβ.symm, ite_true]
        simp_rw [hm]
        have hs := (intS_one (μ := (volume : Measure E)) hd' (r₀ := 1) (R₀ := 1) one_pos (inv_pos.2 hN0)
          (inv_le_one_of_one_le₀ hN1) measurableSet_closedBall (by rw [one_div, inv_inv])
          (by rw [one_div, inv_inv])).2
        rw [hfr, inv_pow, inv_inv] at hs
        exact hs.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
    have hIa : c₁ * N ^ d ≤ P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a) := by
      rcases h2 a with rfl | rfl
      · exact hτl
      · exact hβl
    calc c₁ / Ce * ∫ ω in closedBall (0 : E) N, P.menvC w L n a ω ^ 2 ≤ c₁ / Ce * (Ce * N ^ d) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = c₁ * N ^ d := by field_simp
      _ ≤ _ := hIa
  · filter_upwards [hev, hpos] with n hn hp u
    obtain ⟨-, -, -, -, hqf⟩ := hn
    have hq := hqf (fun a => P.natΔ L K xd σ0sq n a * u a)
    rw [P.noisy_info_eq_raw L K xd Δ hΔ σ0sq hσ A n] at hq
    have hlhs : ∑ a, (P.natΔ L K xd σ0sq n a * u a) ^ 2 * P.rawInfo L K xd σ0sq n a a = ∑ a, u a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have := P.natΔ_sq_mul L K xd σ0sq (hp a)
      rw [mul_pow]; nlinarith [this]
    have hrhs : (fun a => P.natΔ L K xd σ0sq n a * u a) ⬝ᵥ
        (P.rawInfo L K xd σ0sq n *ᵥ fun a => P.natΔ L K xd σ0sq n a * u a) =
        P2qf (P2norm (P.natΔ L K xd σ0sq n) (P.rawInfo L K xd σ0sq n)) u := by
      simp only [P2qf, dotProduct, Matrix.mulVec, P2norm_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have hnorm : ‖u‖ ^ 2 = ∑ a, u a ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
      simp
    rw [hnorm, ← hlhs, ← hrhs]
    exact hq
end NlBetaFamily

end MLEJets.NlBeta
