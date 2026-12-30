import MLEJets.Bridge.NlBetaChHEta0_53o
import MLEJets.Bridge.ChaosEquiC151o
import MLEJets.Bridge.P2CNuisD3H_52c
import MLEJets.Bridge.ContrNuisRem51y

/-!
# equicontinuity of the chaos field over `{‖u‖ ≤ T} × H`, general family (an input of (d3H))

Paper: `supp/tool_lik.tex` Step 3 of `thm:lk-main`(d) (l.317–320: the δ-net argument over `{‖u‖ ≤ T} × H`; 52j's
paper point P2: asymptotic equicontinuity suffices, first derivatives only).

* `NlBetaAssH2_53o.sigPtData_53o`: the bracket and the derivative bounds of `sigTailData_of_eta0_53o` at every point of
  `𝒲ₙ × H` (`𝒲ₙ = P2near(4, noisyRawU κ Θ')`), for any linear parametrisation `L_H`.
* **`NlBetaAssH2_53o.chaosEqui_53o`**: the chaos field `𝒱ₙ(u,η)` is asymptotically equicontinuous in probability
  on `{‖u‖ ≤ T} × H` (`chaosEqui_of_C1`, 51o), from `NlBetaAssH2_53o`, the orders of the norming and (A1)–(A3) at
  `η₀`. This is the `hV` input of `covNuisRemEqui_of_chaos_kl` (51y), the general-family form of
  `affModelK_chaosEqui_52j`.
* **`nlbeta_chaosEqui_paper_53o`**: the same with (A1)–(A3) discharged (`eta0_A12_53o`, `eta0_A3_53o`), natural
  norming, `ass:infoeps`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (dirMat MatDerivWithin MatC1On UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open MLEJets.Bridge.R52j
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

set_option maxHeartbeats 4000000 in
/-- **Pointwise Step 2 data on `𝒲ₙ × H`** (the bracket and the derivative bounds of `sigTailData_of_eta0_53o`,
at every `(u,p)` with `u ∈ 𝒲ₙ`, `L_H p + η₀ ∈ H`, for any linear `L_H`). -/
theorem NlBetaAssH2_53o.sigPtData_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : P2Atoms (q + 1) r K)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {κ0 κ : ℝ} (hκ0 : 0 ≤ κ0) (hκ : κ0 < κ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    {rH : ℕ} (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r)
    (hA1 : ∃ c0 C0 : ℝ, 0 < c0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      ∀ x : Fin ((P.noisyCov L K xd Δ hΔ σ0sq hσ).K n) → ℝ,
      c0 * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x)) ≤
        x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ∧
      x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ≤
        C0 * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x)))
    (hA2 : ∃ Cg0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)).trace ≤ Cg0 * (1 + ‖u‖) ^ 2)
    (hA3 : ∃ Cd0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, ∀ i : Fin (q + 1),
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u (Pi.single i 1)) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u (Pi.single i 1))).trace ≤ Cd0) :
    ∃ cb C₁ Cd : ℝ, 0 < cb ∧ ∀ᶠ n in atTop, ∀ z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H →
      (∀ x : Fin ((P.noisyCov L K xd Δ hΔ σ0sq hσ).K n) → ℝ,
        cb * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x)) ≤
          x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) *ᵥ x) ∧
        x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) *ᵥ x) ≤
          C₁ * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x))) ∧
      ∀ i, (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        dirMat (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z)
          (stdBasis (q + 1) rH i) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        dirMat (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z)
          (stdBasis (q + 1) rH i)).trace ≤ Cd := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ with hCv
  -- the package
  obtain ⟨θlo, θhi, hbox⟩ := h.base.box
  have hΘc : IsCompact Θ := hbox ▸ isCompact_Icc
  have hΘ'o := h.base.isOpen'
  have hsub := h.base.sub
  have h0' : P.ϑ0 ∈ Θ' := h.base.ϑ0_mem_52m
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 hΘ'o P.ϑ0 h0'
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  have hγ : (d : ℝ) < 2 * γ' := hN.gt
  have hC0 : 0 ≤ C := h.base.C_nonneg_52m
  have hη0' : P.η0 ∈ H' := hN.sub h.base.η0mem
  -- the near sets and the cylinders
  have hball := P.balls_nearFQ_52m L Δ hΔ σ0sq hσ κ (hκ0.trans_lt hκ) hρ hΘρ hΔ0 hβL hLt 1
  have hmemS : ∀ n (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H' →
      (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H' := fun n z hz1 hz2 => by
    refine ⟨?_, ?_⟩
    · rw [affUP_fst_53o, P.cpt_toLp_52m]; exact hz1.1.1
    · rw [affUP_snd_53o]; exact hz2
  -- `|β − β₀|` small on the near sets
  have he16 : 0 < (2 * γ' - d) / 16 := by linarith
  have hLev : ∀ᶠ n in atTop, 4 / L n ≤ (2 * γ' - d) / 16 := by
    filter_upwards [hLt.eventually_ge_atTop (4 / ((2 * γ' - d) / 16)), hLt.eventually_gt_atTop 0] with n hn hn0
    rw [div_le_iff₀ hn0]; rw [div_le_iff₀ he16] at hn; linarith
  have hβW : ∀ n, 4 / L n ≤ (2 * γ' - d) / 16 → ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      |P.cpt L Δ n (WithLp.toLp 2 u) P.iβ - P.β0| ≤ (2 * γ' - d) / 16 := fun n hn u hu => by
    rw [cpt_beta_53h]
    exact (le_of_lt hu.2).trans (by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hn)
  -- the constants
  obtain ⟨B, hB0, hbr⟩ := h.toH_53o.sig_bracket_eta_53o L K xd Δ hΔ σ0sq hσ
  obtain ⟨c0, C0, hc0, hA1ev⟩ := hA1
  obtain ⟨Cg0, hA2ev⟩ := hA2
  obtain ⟨Cd0, hA3ev⟩ := hA3
  obtain ⟨Ce, hCe, hTe⟩ := h.growthEta_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cet, hCet, hEta⟩ := h.hderEta_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cm, RHm, hCm, hRHm, hMix⟩ := h.hderMixedDir_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cx, hCx, hCross⟩ := h.hderCross_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨RH, hdec⟩ := h.toH_53o.etaDecay_53m
  set B1 := max (C * RH) 0 with hB1
  have hB10 : 0 ≤ B1 := le_max_right _ _
  have hcd := cdir_bound_53o (P := P) L Δ hΔ hΔ0 hβL
  set Kc : ℝ := 3 * q with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set s : ℝ := ((q + 1 + rH : ℕ) : ℝ) + 2 with hs
  have hsq : ((q + 1 : ℕ) : ℝ) < s := by
    have : ((q + 1 : ℕ) : ℝ) ≤ ((q + 1 + rH : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith
  set Cg : ℝ := 2 * Ce + 2 * Cg0 with hCg
  set Cd : ℝ := max ((C * ‖Lp‖) ^ 2 * Cet) (4 * Cd0 + 4 * ((C * RHm * Kc) ^ 2 * Cm) + 2 * (Kc ^ 2 * Cx)) with hCd
  refine ⟨c0 * Real.exp (-B), C0 * Real.exp B, Cd, by positivity, ?_⟩
  filter_upwards [hA1ev, hA3ev, hLev, hcd] with n hA1n hA3n hLn hcdn z hz1 hz2
  have hS := hmemS n z hz1 (hN.sub hz2)
  have hS0 : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp (z.1, 0) ∈ Θ' ×ˢ H' :=
    hmemS n (z.1, 0) hz1 (by simpa using hη0')
  have hS1 : P.cpt L Δ n (WithLp.toLp 2 z.1) ∈ Θ' := by
    have := hS.1; rwa [affUP_fst_53o] at this
  have hβ16 := hβW n hLn z.1 hz1
  have hβ8 : |P.cpt L Δ n (WithLp.toLp 2 z.1) P.iβ - P.β0| ≤ (2 * γ' - d) / 8 := hβ16.trans (by linarith)
  have hwh := ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.wh_whiten n
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.η₀
  refine ⟨fun x => bracket_combine_53o hB0 (hA1n z.1 hz1 x)
    (hbr n (WithLp.toLp 2 z.1) hS1 (Lp z.2 + P.η0) (hN.sub hz2) x), fun i => ?_⟩
  rcases i with i | k
  · rw [stdBasis_inl]
    set cy := P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) with hcy
    have hsum := hcdn i
    have hnorm : ‖cy‖ ≤ Kc := by
      refine ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_).trans hsum
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun a => |cy a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have hCRH : 0 ≤ C * RHm := mul_nonneg hC0 hRHm
    have hbx := (hMix n _ hS1 hβ8 _ (hN.sub hz2) cy).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hsum hCRH) 2) hCm)
    have hby := (hCross n _ hS1 hβ16 _ (hN.sub hz2) cy).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hCx)
    exact (dd_split_53o hwh (h.dirU_eq_53o L K xd Δ hΔ σ0sq hσ n Lp hS hS0 (Pi.single i 1))
      (fderivMat_symm_53o (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0)
        (fun v => sig_symm_P2_53o Cv n _ _) z.1 (Pi.single i 1))
      (specCov_symm _ _) (specCov_symm _ _) (hA3n z.1 hz1 i) hbx hby).trans (le_max_right _ _)
  · rw [stdBasis_inr]
    have hb := hEta n _ hS1 hβ8 _ (hN.sub hz2) (Lp (EuclideanSpace.single k 1))
    have hLe : ‖Lp (EuclideanSpace.single k (1 : ℝ))‖ ≤ ‖Lp‖ := by
      refine (Lp.le_opNorm _).trans ?_
      simp
    refine (trace_congr_53o (h.dirP_eq_53o L K xd Δ hΔ σ0sq hσ n Lp hS (EuclideanSpace.single k 1))
      (hb.trans ?_)).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hLe hC0) 2) hCet


set_option maxHeartbeats 4000000 in
/-- **Equicontinuity of the chaos field over `{‖u‖ ≤ T} × H`** (general-family form of `affModelK_chaosEqui_52j`). -/
theorem NlBetaAssH2_53o.chaosEqui_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : P2Atoms (q + 1) r K)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {κ0 κ : ℝ} (hκ0 : 0 ≤ κ0) (hκ : κ0 < κ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    (hA1 : ∃ c0 C0 : ℝ, 0 < c0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      ∀ x : Fin ((P.noisyCov L K xd Δ hΔ σ0sq hσ).K n) → ℝ,
      c0 * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x)) ≤
        x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ∧
      x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 *ᵥ x) ≤
        C0 * (x ⬝ᵥ ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0 *ᵥ x)))
    (hA2 : ∃ Cg0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)).trace ≤ Cg0 * (1 + ‖u‖) ^ 2)
    (hA3 : ∃ Cd0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, ∀ i : Fin (q + 1),
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u (Pi.single i 1)) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u (Pi.single i 1))).trace ≤ Cd0)
    (T t : ℝ) (ε : ℝ≥0∞) (ht : 0 < t) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      multivariateGaussian 0 (((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.Sig n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.η₀)
      {y | ∃ w ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H, ∃ w' ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H,
        dist w w' < δ ∧ t ≤ |chaosV ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov n w.1 w.2 y -
          chaosV ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov n w'.1 w'.2 y|} ≤ ε := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ with hCv
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.base.isOpen' P.ϑ0 h.base.ϑ0_mem_52m
  obtain ⟨rH, Lp, hAP⟩ := exists_affParam h.base.Hconv h.base.Hcpt h.base.η0mem
  obtain ⟨cb, C₁, Cd, hcb, hpt⟩ := h.sigPtData_53o L K xd Δ hΔ σ0sq hσ A hD hxD hκ0 hκ hΔ0 hβL hLt Lp hA1 hA2 hA3
  have hψ : (fun p : EuclideanSpace ℝ (Fin rH) => Lp p + ((Cv.isCovModel A).cov).η₀) 0 =
      ((Cv.isCovModel A).cov).η₀ := by simp
  have hmemS : ∀ n (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H →
      (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H' := fun n z hz1 hz2 => by
    refine ⟨?_, ?_⟩
    · rw [affUP_fst_53o, P.cpt_toLp_52m]; exact hz1.1.1
    · rw [affUP_snd_53o]; exact hN.sub hz2
  refine chaosEqui_of_C1 (C := (Cv.isCovModel A).cov) (𝒰 := P.nearFQ_52m L Δ σ0sq κ Θ')
    (fun T' => P.balls_nearFQ_52m L Δ hΔ σ0sq hσ κ (hκ0.trans_lt hκ) hρ hΘρ hΔ0 hβL hLt T')
    ⟨rH, Lp, fun n => chaosDer_52j (Cv.isCovModel A).cov (fun p => Lp p + ((Cv.isCovModel A).cov).η₀) 0 n
      (fun z a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z), cb⁻¹ ^ 4 * Cd, hAP, ?_⟩ T t ε ht hε
  filter_upwards [hpt] with n hn Kc hKc hKsub
  refine ⟨chaosMat_matC1On_of_Sig_52j (Cv.isCovModel A).cov (fun p => Lp p + ((Cv.isCovModel A).cov).η₀) hψ n _
    (fun z hz a b => ?_) (fun a b => ?_) (fun z _ a b => ?_), fun z hz i => ?_⟩
  · obtain ⟨hz1, hz2⟩ := hKsub hz
    exact (h.sigEntry_differentiableAt_53o L K xd Δ hΔ σ0sq hσ n Lp a b
      (hmemS n z hz1 hz2)).hasFDerivAt.hasFDerivWithinAt
  · refine (h.continuousOn_fderiv_sigEntry_53o L K xd Δ hΔ σ0sq hσ n Lp a b).mono fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hKsub hz
    exact hmemS n z hz1 hz2
  · have e : (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) =
        fun z => Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) b a := by
      funext z
      exact congrFun (congrFun (sig_symm_P2_53o Cv n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0)) b) a
    exact congrArg (fun f => fderiv ℝ f z) e
  · obtain ⟨hz1, hz2⟩ := hKsub hz
    obtain ⟨hbr, hdd⟩ := hn z hz1 hz2
    have hsym : (dirMat (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z) (stdBasis (q + 1) rH i))ᵀ =
        dirMat (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
          Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z) (stdBasis (q + 1) rH i) :=
      fderivMat_symm_53o (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0)) (fun v => sig_symm_P2_53o Cv n _ _) z _
    have h1 := trace_dirMat_chaosDer_le_52j (Cv.isCovModel A).cov (fun p => Lp p + ((Cv.isCovModel A).cov).η₀) hψ n
      (fun z a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z) z (stdBasis (q + 1) rH i) hcb hbr hsym
    exact h1.trans (mul_le_mul_of_nonneg_left (hdd i) (by positivity))


variable (P)
variable (D2ℓ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
  (hσ : 0 < σ0sq)

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family, (ChH) discharged and (d3H) reduced**
(as 52j's `affFamilyK_nlbeta_c_jointH_FarK_52j`): `nlbeta_c_jointH_paper_chH_53o` with (d3H) derived
(`LK.unifQuadApproxOn_of_base_nuisRem`) from
* (d3) at `η₀` (`nlbeta_d3_52m`, from the representation of 52m),
* the chaos equicontinuity over `{‖u‖ ≤ T} × H` (`chaosEqui_53o`, with (A1)–(A3) discharged),
* and the two remaining named inputs: the **pointwise** nuisance remainder `Rₙ(u,η) → 0` in probability at every
  `(u,η)` (Rpt), and the deterministic equicontinuity of the Kullback–Leibler part `𝒦ₙ` on `{‖u‖ ≤ T} × H`
  (KEquiH) (`contrNuisRem_of_pt_equi`, `covNuisRemEqui_of_chaos_kl`).
Named inputs: (FarH), (Rpt), (KEquiH). -/
theorem nlbeta_c_jointH_paper_pK_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    let hc := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel
      ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    let U := P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S
    -- (FarH)
    P2FarBound M (P2far M (Fin.castSucc P.iβ) L 2 U H) →
    -- (Rpt): the pointwise nuisance remainder
    (∀ (u : Fin (q + 1) → ℝ), ∀ η ∈ H, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀ n
        {y | ε ≤ |GaussianLean.Skeleton.LK.nuisRem hc.cov.toExper n u η y|}) atTop (𝓝 0)) →
    -- (KEquiH): equicontinuity of the Kullback–Leibler part (deterministic)
    (∀ (T t : ℝ), 0 < t → ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ w ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H,
      ∀ w' ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H, dist w w' < δ →
        |hc.cov.klM n w.1 w.2 - hc.cov.klM n w'.1 w'.2| < t) →
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_jointH_paper_chH_53o D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := h.base.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs2, hA3⟩ := h.eta0_A3_53o L K xd σ0sq hσ hLn hK
  have hb := h.base
  obtain ⟨R, BH, hN⟩ := hb.quNearF_52m
  have hN2 := hb.quNearF2log_52m
  refine ⟨max (max Cs0 (max Cs1 Cs2)) (max (CsN R (C + Real.log 2) BH) 1), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill hc M U hfar hpt hKe
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  have hCa : max Cs0 (max Cs1 Cs2) ≤ Cs := (le_max_left _ _).trans hCs
  have hCsN : max (CsN R (C + Real.log 2) BH) 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hC0 : Cs0 ≤ Cs := (le_max_left _ _).trans hCa
  have hC1 : Cs1 ≤ Cs := ((le_max_left _ _).trans (le_max_right _ _)).trans hCa
  have hC2 : Cs2 ≤ Cs := ((le_max_right _ _).trans (le_max_right _ _)).trans hCa
  -- the setup of the `η₀` representation (as in `eta0_A12_53o`)
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp := P.natΔ_pos L K xd σ0sq
  obtain ⟨hLt, hA1', hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨hb.γ_nonneg j, by linarith [hb.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp
    σ0sq hσ κ Cs hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hb.isOpen' P.ϑ0 hb.ϑ0_mem_52m
  have hLM := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) hκp hCsN hρ' hΘρ' hΔ0 hβL hbΔ hbt
    hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm hint2 hint4
  obtain ⟨Cη, RH', hNS⟩ := hb.nuis
  have hη0' : P.η0 ∈ H' := hNS.sub hb.η0mem
  -- (d3) at `η₀`
  have hbase := P.nlbeta_d3_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ κ Cs A0 wN Cn
    hb.isOpen' hb.ϑ0_mem_52m (fun θ hθ ω a => hb.D2 θ hθ P.η0 hη0' ω a) (fun ω a => hb.D2cont P.η0 hη0' ω a)
    hΔ0 hβL hLM hR
  -- (A1)–(A3) and the chaos equicontinuity over `H`
  obtain ⟨h1, h2⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC2 hκp A0 hd hD hxD hIE
  have hV := fun T t ε ht hε => h.chaosEqui_53o L K xd Δ hΔp σ0sq hσ
    ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h2 h3 T t ε ht hε
  have hX := CovData.isCovExper_toExper hc.cov
  have hd3 := GaussianLean.Skeleton.LK.unifQuadApproxOn_of_base_nuisRem hc.cov.toExper hbase
    (contrNuisRem_of_pt_equi hb.Hcpt hpt fun T t ε ht hε =>
      covNuisRemEqui_of_chaos_kl hX (H := H) hb.η0mem subset_rfl hV hKe T t ε ht hε)
  exact hmain Cs κ hC0 hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh hfill hfar hd3

end NlBetaFamily

end MLEJets.NlBeta
