import MLEJets.Bridge.NlBetaChaosEquiH_53o
import MLEJets.Bridge.P2CNuisKEqui_52j

/-!
# (KEquiH) for a general family — the Kullback–Leibler part is equicontinuous on `{‖u‖ ≤ T} × H`

Paper: `supp/tool_lik.tex` Step 3 of `thm:lk-main`(d) (l.317–320: `|∇𝒦| ≤ C(1+T)`); 52j's paper point P2.

* `NlBetaAssH2_53o.eta0_A3dir_53o`: (A3) in every direction, `tr(Σ₀⁻¹∂_yΣΣ₀⁻¹∂_yΣ) ≤ C‖y‖²` at `η₀` on `𝒲ₙ`.
* `NlBetaAssH2_53o.sigDirBound_53o`: the derivative of `Σₙ(u, η₀ + L_H p)` in every direction `v = (y,e)` has
  `tr(Σ₀⁻¹∂_vΣΣ₀⁻¹∂_vΣ) ≤ C‖v‖²` on `𝒲ₙ × H` (`dirU_eq_53o`, `dirP_eq_53o`, the comparison bounds).
* `NlBetaAssH2_53o.efLip_53o`: `‖Eₙ(z) − Eₙ(z')‖²_HS ≤ C dist(z,z')²` on `{‖u‖ ≤ T} × H` (HS mean value inequality
  along segments, `hs2_sub_le_of_deriv_52j`; `H` convex).
* **`NlBetaAssH2_53o.KEqui_53o`**: (KEquiH) for the general family (as `affModelK_KEqui_52j`).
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

lemma two_split_53o {k : ℕ} {G W M M1 M2 : Matrix (Fin k) (Fin k) ℝ} (hW : W * G * Wᵀ = 1)
    (hM : M = M1 + M2) (h1s : M1ᵀ = M1) (h2s : M2ᵀ = M2) {b1 b2 : ℝ}
    (h1 : (G⁻¹ * M1 * G⁻¹ * M1).trace ≤ b1) (h2 : (G⁻¹ * M2 * G⁻¹ * M2).trace ≤ b2) :
    (G⁻¹ * M * G⁻¹ * M).trace ≤ 2 * b1 + 2 * b2 := by
  subst hM
  have s := R52j.trace_inv_add_sq_le_52j hW h1s h2s
  linarith

set_option maxHeartbeats 8000000 in
theorem NlBetaAssH2_53o.eta0_A3dir_53o {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs1 : ℝ, ∀ Cs κ : ℝ, Cs1 ≤ Cs → 0 < κ → ∀ (A0 : P2Atoms (q + 1) r K), 1 ≤ d →
    ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∃ Cd0 : ℝ, 0 ≤ Cd0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L (P.natΔ L K xd σ0sq) σ0sq κ Θ' n,
      ∀ y : Fin (q + 1) → ℝ,
      (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b)
            u y) *
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b)
            u y)).trace ≤ Cd0 * ‖y‖ ^ 2 := by
  have hb := h.base
  obtain ⟨R, BH, hN⟩ := hb.quNearF_52m
  have hN2 := hb.quNearF2log_52m
  refine ⟨max (CsN R (C + Real.log 2) BH) 1, ?_⟩
  intro Cs κ hCs hκ A0 hd D hD hxD hIE
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp := P.natΔ_pos L K xd σ0sq
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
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
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) hκ hCs hρ' hΘρ' hΔ0 hβL hbΔ hbt
    hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm hint2 hint4
  set Rg := P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ κ Cs with hRg
  set Cv := P.noisyCov L K xd Δ hΔp σ0sq hσ with hCv
  have hW : Rg.WhitensCov (fun n u η => Cv.Sig n (WithLp.toLp 2 u) η) (P.noisyBase L K xd Δ hΔp σ0sq hσ).W :=
    P.noisyRepM_whitens L K xd Δ hΔp σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  have hE0 := P.noisyRepB_HE_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 (fun n => le_max_right _ _) hκ.le hCs
  obtain ⟨Qm, hQm0, hQm⟩ := Rg.int_sumM_sq_le_of hLM.2.1 hR.2.2.1 (hR.2.2.2.mono fun n hn a => (hn a).1)
  have hball := P.balls_nearFQ_52m L Δ hΔp σ0sq hσ κ hκ hρ' hΘρ' hΔ0 hβL hLt 1
  have hEI := Rg.envInt_of_regL4 hR
  obtain ⟨Cη, RH', hNS⟩ := hb.nuis
  have hη0' : P.η0 ∈ H' := hNS.sub hb.η0mem
  refine ⟨Qm, hQm0, ?_⟩
  filter_upwards [hE0, hQm, hball, hEI] with n hEn hQmn hbn hIn u hu y
  obtain ⟨iS, hQmn'⟩ := hQmn
  set s := P.nearFQ_52m L Δ σ0sq κ Θ' n with hs
  have hcv : Convex ℝ s := P.convex_nearFQ_52m L Δ σ0sq κ hb.convex' n
  have hint : (interior s).Nonempty :=
    ⟨0, mem_interior.2 ⟨ball 0 1, ball_subset_closedBall.trans hbn, isOpen_ball, mem_ball_self one_pos⟩⟩
  have hEpt : ∀ v ∈ s, Rg.Ept n v Rg.η₀ := fun v hv =>
    hEn v ⟨⟨hv.1.1, hv.2.le.trans (le_max_left _ _)⟩, hv.1.2⟩ P.η0 hN.η0mem
  have h0 : (0 : Fin (q + 1) → ℝ) ∈ s := hbn (Metric.mem_closedBall_self zero_le_one)
  have hSm : AEStronglyMeasurable (fun x => ∑ a, Rg.M n a x) (Rg.ν n) :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ => hR.2.2.1 n a
  have hS1 := Rg.int_sumM n hIn
  have hr0 : Integrable (fun x => |Rg.r n u Rg.η₀ x| * chrW (Rg.φ n) x) (Rg.ν n) := by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, Rg.Ept n (t • u) Rg.η₀ := fun t ht =>
      hEpt _ (hcv.smul_mem_of_zero_mem h0 hu ht)
    refine (hS1.const_mul ‖u‖).mono' ((continuous_abs.comp_aestronglyMeasurable (hR.1 n u)).mul
      (integrable_chrW (Rg.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hc := chrW_nonneg (Rg.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((Rg.abs_r_le n u hseg x).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _))) hc
  have hDm : AEStronglyMeasurable (Rg.Dr n u Rg.η₀) (Rg.ν n) := Rg.aesm_Dr (hR.1 n) (hEpt u hu)
  set Wn : Matrix (Fin (K n)) (Fin (K n)) ℝ := (P.noisyBase L K xd Δ hΔp σ0sq hσ).W n with hWn
  set G : _ → ℝ := fun x => Rg.Dr n u Rg.η₀ x y with hG
  -- the entries
  have hentry : ∀ a b, fderiv ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) u y =
      ∑ i', ∑ l, (Wn a i' * Wn b l) * l2Mat (Rg.ν n) (Rg.φ n) G i' l := by
    intro a b
    -- the representation form and its derivative within `s`
    have hfun : (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) =
        fun v => (Wn * Wnᵀ) a b + ∑ i', ∑ l, (Wn a i' * Wn b l) * l2Mat (Rg.ν n) (Rg.φ n) (Rg.r n v Rg.η₀) i' l := by
      funext v
      have hc := L2Rep.sig_eq_conj Rg hW n v
      exact (congrFun (congrFun hc a) b).trans (MLEJets.Bridge.conj_one_add_apply _ _ a b)
    have hwith : HasFDerivWithinAt (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b)
        (∑ i', ∑ l, (Wn a i' * Wn b l) • l2MatDer (Rg.ν n) (Rg.φ n) (Rg.Dr n u Rg.η₀) i' l) s u := by
      rw [hfun]
      refine (HasFDerivWithinAt.fun_sum fun i' _ => HasFDerivWithinAt.fun_sum fun l _ =>
        (hasFDerivWithinAt_l2Mat_apply_convex_int (Rg.ortho n) (F := fun v x => Rg.r n v Rg.η₀ x)
          (F' := fun v x => Rg.Dr n v Rg.η₀ x) hcv hu (fun p _ => hR.1 n p) hr0 hDm hSm hS1
          (fun x p hp => Rg.norm_Dr_le (hEpt p hp) x)
          (fun x p hp => ((hEpt p hp) x).1.hasFDerivWithinAt) i' l).const_mul _).const_add _
    -- the Fréchet derivative (the family is `C¹` on `Θ' × H'`)
    have hdiff : DifferentiableAt ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) u := by
      have hz : (P.ϑ0, P.η0) + P.affUP_53o L Δ n (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) (u, 0) ∈ Θ' ×ˢ H' := by
        refine ⟨?_, ?_⟩
        · rw [affUP_fst_53o, P.cpt_toLp_52m]; exact hu.1.1
        · rw [affUP_snd_53o]; simpa using hη0'
      have h1 := h.sigEntry_differentiableAt_53o L K xd Δ hΔp σ0sq hσ n
        (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] P2Vec r) a b hz
      have h2 : DifferentiableAt ℝ (fun v : Fin (q + 1) → ℝ => ((v, 0) : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin 0))) u :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      have h3 := h1.comp u h2
      convert h3 using 1
      funext v
      simp; rfl
    have huniq : UniqueDiffWithinAt ℝ s u := uniqueDiffOn_convex hcv hint u hu
    have heq := huniq.eq hdiff.hasFDerivAt.hasFDerivWithinAt hwith
    rw [heq]
    have hin : ∀ i' l, ((Wn a i' * Wn b l) • l2MatDer (Rg.ν n) (Rg.φ n) (Rg.Dr n u Rg.η₀) i' l) y =
        Wn a i' * Wn b l * l2Mat (Rg.ν n) (Rg.φ n) G i' l := fun i' l => by
      rw [hG, ← l2MatDer_apply_int (Rg.ortho n) hDm hS1 (ae_of_all _ fun x => Rg.norm_Dr_le (hEpt u hu) x)]
      rfl
    exact (clm_sum_apply_53o _ _ _).trans (Finset.sum_congr rfl fun i' _ =>
      (clm_sum_apply_53o _ _ _).trans (Finset.sum_congr rfl fun l _ => hin i' l))
  have hA : Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) u
      y) = Wn * l2Mat (Rg.ν n) (Rg.φ n) G * Wnᵀ := by
    ext a b
    exact (hentry a b).trans (conj_apply_53o _ _ a b).symm
  have hS0 : Cv.Sig n 0 P.η0 = Wn * Wnᵀ := ((hW n).2.1).symm
  refine final_conj_53o hS0 hA (hW n).1 ?_
  -- Bessel and the envelope
  have hGb : ∀ x, |G x| ≤ ‖y‖ * ∑ a, Rg.M n a x := fun x => by
    rw [← Real.norm_eq_abs]
    refine ((Rg.Dr n u Rg.η₀ x).le_opNorm _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Rg.norm_Dr_le (hEpt u hu) x) (norm_nonneg _)
  have hGm : AEStronglyMeasurable G (Rg.ν n) := hDm.apply_continuousLinearMap _
  obtain ⟨ig, hig⟩ := Rg.int_sq_le_of_abs_le_mul hGm iS hGb
  refine (trace_sq_l2Mat_le_of_sq (Rg.ortho n) hGm ig).trans (hig.trans ?_)
  rw [mul_comm Qm]
  exact mul_le_mul_of_nonneg_left hQmn' (sq_nonneg _)

variable {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

set_option maxHeartbeats 4000000 in
/-- **The derivative of `Σₙ` in every direction on `𝒲ₙ × H`.** -/
theorem NlBetaAssH2_53o.sigDirBound_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : P2Atoms (q + 1) r K)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {κ0 κ : ℝ} (hκ0 : 0 ≤ κ0) (hκ : κ0 < κ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    {rH : ℕ} (Lp : EuclideanSpace ℝ (Fin rH) →L[ℝ] P2Vec r)
    (hA3 : ∃ Cd0 : ℝ, 0 ≤ Cd0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, ∀ y : Fin (q + 1) → ℝ,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u y) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u y)).trace ≤ Cd0 * ‖y‖ ^ 2) :
    ∃ Cv' : ℝ, 0 ≤ Cv' ∧ ∀ᶠ n in atTop, ∀ z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H →
      ∀ v : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH),
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z v) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z v)).trace ≤
        Cv' * ‖v‖ ^ 2 := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ with hCv
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  have hγ : (d : ℝ) < 2 * γ' := hN.gt
  have hC0 : 0 ≤ C := h.base.C_nonneg_52m
  have hη0' : P.η0 ∈ H' := hN.sub h.base.η0mem
  have hmemS : ∀ n (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H' →
      (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H' := fun n z hz1 hz2 => by
    refine ⟨?_, ?_⟩
    · rw [affUP_fst_53o, P.cpt_toLp_52m]; exact hz1.1.1
    · rw [affUP_snd_53o]; exact hz2
  have he16 : 0 < (2 * γ' - d) / 16 := by linarith
  have hLev : ∀ᶠ n in atTop, 4 / L n ≤ (2 * γ' - d) / 16 := by
    filter_upwards [hLt.eventually_ge_atTop (4 / ((2 * γ' - d) / 16)), hLt.eventually_gt_atTop 0] with n hn hn0
    rw [div_le_iff₀ hn0]; rw [div_le_iff₀ he16] at hn; linarith
  have hβW : ∀ n, 4 / L n ≤ (2 * γ' - d) / 16 → ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n,
      |P.cpt L Δ n (WithLp.toLp 2 u) P.iβ - P.β0| ≤ (2 * γ' - d) / 16 := fun n hn u hu => by
    rw [cpt_beta_53h]
    exact (le_of_lt hu.2).trans (by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hn)
  obtain ⟨Cd0, hCd0, hA3ev⟩ := hA3
  obtain ⟨Cet, hCet, hEta⟩ := h.hderEta_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cm, RHm, hCm, hRHm, hMix⟩ := h.hderMixedDir_53o L K xd Δ hΔ σ0sq hσ hD hxD
  obtain ⟨Cx, hCx, hCross⟩ := h.hderCross_53o L K xd Δ hΔ σ0sq hσ hD hxD
  have hcd := cdir_bound_53o (P := P) L Δ hΔ hΔ0 hβL
  set Kc : ℝ := 3 * q * (q + 1) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Cu : ℝ := 4 * Cd0 + 4 * ((C * RHm * Kc) ^ 2 * Cm) + 2 * (Kc ^ 2 * Cx) with hCu
  have hCu0 : 0 ≤ Cu := by positivity
  refine ⟨2 * Cu + 2 * ((C * ‖Lp‖) ^ 2 * Cet), by positivity, ?_⟩
  filter_upwards [hA3ev, hLev, hcd] with n hA3n hLn hcdn z hz1 hz2 v
  have hS := hmemS n z hz1 (hN.sub hz2)
  have hS0 : (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp (z.1, 0) ∈ Θ' ×ˢ H' :=
    hmemS n (z.1, 0) hz1 (by simpa using hη0')
  have hS1 : P.cpt L Δ n (WithLp.toLp 2 z.1) ∈ Θ' := by
    have := hS.1; rwa [affUP_fst_53o] at this
  have hβ16 := hβW n hLn z.1 hz1
  have hβ8 : |P.cpt L Δ n (WithLp.toLp 2 z.1) P.iβ - P.β0| ≤ (2 * γ' - d) / 8 := hβ16.trans (by linarith)
  have hwh := ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.wh_whiten n
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.η₀
  -- the direction `cy` of the jet coordinates
  set y := v.1 with hy
  set e := v.2 with he
  set cy := P.cclm (L n) (jetΔ Δ n) (jetRest q y) with hcy
  have hyv : ‖y‖ ≤ ‖v‖ := norm_fst_le v
  have hev : ‖e‖ ≤ ‖v‖ := norm_snd_le v
  have hsum : ∑ a, |cy a| ≤ Kc * ‖y‖ := by
    have hy' : y = ∑ i, y i • (Pi.single i 1 : Fin (q + 1) → ℝ) := by
      ext j; simp [Pi.single_apply, Finset.sum_apply]
    have hcy' : cy = ∑ i, y i • P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) := by
      rw [hcy]; conv_lhs => rw [hy']
      simp [map_sum, map_smul]
    have hb : ∀ a, |cy a| ≤ ∑ i, |y i| * |P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) a| := fun a => by
      rw [hcy']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    calc ∑ a, |cy a| ≤ ∑ a, ∑ i, |y i| * |P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) a| :=
          Finset.sum_le_sum fun a _ => hb a
      _ = ∑ i, |y i| * ∑ a, |P.cclm (L n) (jetΔ Δ n) (jetRest q (Pi.single i 1)) a| := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ ≤ ∑ _i : Fin (q + 1), ‖y‖ * (3 * q) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (hcdn i) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (norm_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      _ = Kc * ‖y‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hKc]; push_cast; ring
  have hnorm : ‖cy‖ ≤ Kc * ‖y‖ := by
    refine ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_).trans hsum
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun a => |cy a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hCRH : 0 ≤ C * RHm := mul_nonneg hC0 hRHm
  have hbx := (hMix n _ hS1 hβ8 _ (hN.sub hz2) cy).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hsum hCRH) 2) hCm)
  have hby := (hCross n _ hS1 hβ16 _ (hN.sub hz2) cy).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hCx)
  have hbp := hEta n _ hS1 hβ8 _ (hN.sub hz2) (Lp e)
  have hLe : ‖Lp e‖ ≤ ‖Lp‖ * ‖v‖ := (Lp.le_opNorm e).trans (mul_le_mul_of_nonneg_left hev (norm_nonneg _))
  -- the split of the direction
  have hsplit : Matrix.of (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
      Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z v) =
      Matrix.of (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z (y, 0)) +
      Matrix.of (fun a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z (0, e)) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [← map_add]
    congr 1
    ext <;> simp [hy, he]
  have hU := h.dirU_eq_53o L K xd Δ hΔ σ0sq hσ n Lp hS hS0 y
  have hP := h.dirP_eq_53o L K xd Δ hΔ σ0sq hσ n Lp hS e
  have hsym1 := fderivMat_symm_53o (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
      Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0)) (fun v => sig_symm_P2_53o Cv n _ _) z (y, 0)
  have hsym2 := fderivMat_symm_53o (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
      Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0)) (fun v => sig_symm_P2_53o Cv n _ _) z (0, e)
  have hu := dd_split_53o hwh hU
    (fderivMat_symm_53o (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0)
      (fun v => sig_symm_P2_53o Cv n _ _) z.1 y)
    (specCov_symm _ _) (specCov_symm _ _) (hA3n z.1 hz1 y) hbx hby
  have hp := trace_congr_53o hP hbp
  refine (two_split_53o hwh hsplit hsym1 hsym2 hu hp).trans ?_
  have hy2 : ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyv 2
  have hLe2 : (C * ‖Lp e‖) ^ 2 ≤ (C * ‖Lp‖) ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg (Lp e)]) 2
  have e1 : 4 * (Cd0 * ‖y‖ ^ 2) + 4 * ((C * RHm * (Kc * ‖y‖)) ^ 2 * Cm) + 2 * ((Kc * ‖y‖) ^ 2 * Cx) =
      Cu * ‖y‖ ^ 2 := by rw [hCu]; ring
  rw [e1]
  have e2 : (C * ‖Lp e‖) ^ 2 * Cet ≤ (C * ‖Lp‖) ^ 2 * Cet * ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hLe2 hCet]
  nlinarith [mul_le_mul_of_nonneg_left hy2 hCu0]

set_option maxHeartbeats 8000000 in
/-- **`Eₙ` is Hilbert–Schmidt Lipschitz on `{‖u‖ ≤ T} × H`**: `‖Eₙ(z) − Eₙ(z')‖²_HS ≤ C_L dist(z,z')²` (the HS mean
value inequality along the segment, `H` convex, with `sigDirBound_53o` for `L_H = id`). -/
theorem NlBetaAssH2_53o.efLip_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : P2Atoms (q + 1) r K)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {κ0 κ : ℝ} (hκ0 : 0 ≤ κ0) (hκ : κ0 < κ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (hLt : Tendsto L atTop atTop)
    (hA3 : ∃ Cd0 : ℝ, 0 ≤ Cd0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, ∀ y : Fin (q + 1) → ℝ,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u y) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u y)).trace ≤ Cd0 * ‖y‖ ^ 2)
    (T : ℝ) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H,
        hs2 (((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.Ef n z.1 z.2 -
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.Ef n z'.1 z'.2) ≤ CL * dist z z' ^ 2 := by
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ with hCv
  set Cc := (Cv.isCovModel A).cov with hCc
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.base.isOpen' P.ϑ0 h.base.ϑ0_mem_52m
  set Lp : EuclideanSpace ℝ (Fin r) →L[ℝ] P2Vec r := ContinuousLinearMap.id ℝ (P2Vec r) with hLp
  obtain ⟨Cv', hCv'0, hdir⟩ := h.sigDirBound_53o L K xd Δ hΔ σ0sq hσ A hD hxD hκ0 hκ hΔ0 hβL hLt Lp hA3
  have hball := P.balls_nearFQ_52m L Δ hΔ σ0sq hσ κ (hκ0.trans_lt hκ) hρ hΘρ hΔ0 hβL hLt T
  have hmemS : ∀ n (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r)),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H →
      (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H' := fun n z hz1 hz2 => by
    refine ⟨?_, ?_⟩
    · rw [affUP_fst_53o, P.cpt_toLp_52m]; exact hz1.1.1
    · rw [affUP_snd_53o]; exact hN.sub hz2
  refine ⟨Cv', hCv'0, ?_⟩
  filter_upwards [hdir, hball] with n hdn hbn z hz z' hz'
  set v := z.1 - z'.1 with hv
  set hη := z.2 - z'.2 with hhη
  set zs : ℝ → (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r) := fun t => (z'.1 + t • v, (z'.2 - P.η0) + t • hη)
    with hzs
  have hzsd : ∀ t, HasDerivAt zs (v, hη) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => z'.1 + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add z'.1
    have h2 : HasDerivAt (fun t : ℝ => (z'.2 - P.η0) + t • hη) hη t := by
      simpa using ((hasDerivAt_id t).smul_const hη).const_add (z'.2 - P.η0)
    exact h1.prodMk h2
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (zs t).1 ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ∧
      Lp (zs t).2 + P.η0 ∈ H := fun t ht => by
    refine ⟨(convex_closedBall _ _).add_smul_sub_mem hz'.1 hz.1 ht, ?_⟩
    have e : Lp (zs t).2 + P.η0 = z'.2 + t • (z.2 - z'.2) := by simp [hzs, hLp]; abel
    rw [e]
    exact h.base.Hconv.add_smul_sub_mem hz'.2 hz.2 ht
  set F := fun t : ℝ => whLin_52j Cc n (Cc.Sig n (zs t).1 (Lp (zs t).2 + Cc.η₀)) with hF
  set D' : ℝ → Fin ((Cv.toModel A).N n) → Fin ((Cv.toModel A).N n) →
      ((Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ :=
    fun t a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r) =>
      Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) (zs t) with hD'
  set F' := fun t : ℝ => whLin_52j Cc n (dirMat (D' t) (v, hη)) with hF'
  have hWs : ∀ X, Xᵀ = X → (whLin_52j Cc n X)ᵀ = whLin_52j Cc n X := fun X hX => by
    simp only [whLin_52j, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  have hDs : ∀ t, (dirMat (D' t) (v, hη))ᵀ = dirMat (D' t) (v, hη) := fun t =>
    fderivMat_symm_53o (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r) =>
      Cv.Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0)) (fun v => sig_symm_P2_53o Cv n _ _) (zs t) (v, hη)
  have hFs : ∀ t, (F t)ᵀ = F t := fun t => hWs _ (Cc.Sig_symm n _ _)
  have hF's : ∀ t, (F' t)ᵀ = F' t := fun t => hWs _ (hDs t)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, HasDerivAt (fun t => F t i j) (F' t i j) t := fun t ht i j => by
    have hMD : MatDerivWithin (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r) =>
        Cc.Sig n z.1 (Lp z.2 + Cc.η₀)) (D' t) univ (zs t) := fun a b =>
      (h.sigEntry_differentiableAt_53o L K xd Δ hΔ σ0sq hσ n Lp a b
        (hmemS n (zs t) (hbn (hseg t ht).1) (hseg t ht).2)).hasFDerivAt.hasFDerivWithinAt
    have h1 := (hMD.matLin (whLin_52j Cc n)) i j
    rw [hasFDerivWithinAt_univ] at h1
    have h2 := h1.comp_hasDerivAt t (hzsd t)
    have e : (AsymptoticStats.matLin (whLin_52j Cc n) (D' t) i j) (v, hη) = F' t i j := by
      have := congrArg (fun M : Matrix (Fin ((Cv.toModel A).N n)) (Fin ((Cv.toModel A).N n)) ℝ => M i j)
        (AsymptoticStats.dirMat_matLin (whLin_52j Cc n) (D' t) (v, hη))
      simpa [AsymptoticStats.dirMat_apply] using this
    rw [e] at h2
    exact h2
  have hwh := Cc.wh_whiten n Cc.η₀
  have hdist : ‖((v, hη) : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin r))‖ = dist z z' := by
    rw [Prod.norm_def, Prod.dist_eq, hv, hhη, dist_eq_norm, dist_eq_norm]
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, hs2 (F' t) ≤ Cv' * dist z z' ^ 2 := fun t ht => by
    have hF'e : hs2 (F' t) = ((Cc.Sig n 0 Cc.η₀)⁻¹ * dirMat (D' t) (v, hη) * (Cc.Sig n 0 Cc.η₀)⁻¹ *
        dirMat (D' t) (v, hη)).trace := by
      calc hs2 (F' t) = (F' t * F' t).trace := hs2_of_symm (hF's t)
        _ = (Cc.wh n Cc.η₀ * dirMat (D' t) (v, hη) * (Cc.wh n Cc.η₀)ᵀ *
            (Cc.wh n Cc.η₀ * dirMat (D' t) (v, hη) * (Cc.wh n Cc.η₀)ᵀ)).trace := rfl
        _ = _ := (GaussianLean.trace_whiten₂ hwh).symm
    rw [hF'e, ← hdist]
    exact hdn (zs t) (hbn (hseg t ht).1) (hseg t ht).2 (v, hη)
  have hmv := hs2_sub_le_of_deriv_52j F F' hFs hF's hder hbd
  have hz1 : (zs 1).1 = z.1 := by simp [hzs, hv]
  have hz2 : Lp (zs 1).2 + Cc.η₀ = z.2 := by
    show (z'.2 - P.η0) + (1 : ℝ) • (z.2 - z'.2) + P.η0 = z.2
    rw [one_smul]; abel
  have hz1' : (zs 0).1 = z'.1 := by simp [hzs]
  have hz2' : Lp (zs 0).2 + Cc.η₀ = z'.2 := by
    show (z'.2 - P.η0) + (0 : ℝ) • (z.2 - z'.2) + P.η0 = z'.2
    rw [zero_smul, add_zero]; abel
  have hF1 : F 1 = whLin_52j Cc n (Cc.Sig n z.1 z.2) := by
    show whLin_52j Cc n (Cc.Sig n (zs 1).1 (Lp (zs 1).2 + Cc.η₀)) = _
    rw [hz1, hz2]
  have hF0 : F 0 = whLin_52j Cc n (Cc.Sig n z'.1 z'.2) := by
    show whLin_52j Cc n (Cc.Sig n (zs 0).1 (Lp (zs 0).2 + Cc.η₀)) = _
    rw [hz1', hz2']
  have hEf : ∀ u η, Cc.Ef n u η = whLin_52j Cc n (Cc.Sig n u η) - 1 := fun u η => rfl
  have hE : Cc.Ef n z.1 z.2 - Cc.Ef n z'.1 z'.2 = F 1 - F 0 := by
    rw [hF1, hF0, hEf, hEf]
    abel
  rw [hE]
  exact hmv

set_option maxHeartbeats 8000000 in
/-- **(KEquiH) for a general family**: the Kullback–Leibler part `𝒦ₙ` is uniformly equicontinuous on
`{‖u‖ ≤ T} × H` (`abs_klPart_sub_le` with the Loewner bracket (A1) × `sig_bracket_eta_53o` and `efLip_53o`; the
general-family form of `affModelK_KEqui_52j`). -/
theorem NlBetaAssH2_53o.KEqui_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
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
    (hA3 : ∃ Cd0 : ℝ, 0 ≤ Cd0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, ∀ y : Fin (q + 1) → ℝ,
      (((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u y) *
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b) u y)).trace ≤ Cd0 * ‖y‖ ^ 2) :
    ∀ (T t : ℝ), 0 < t → ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H,
      ∀ z' ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T ×ˢ H, dist z z' < δ →
        |((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.klM n z.1 z.2 -
          ((P.noisyCov L K xd Δ hΔ σ0sq hσ).isCovModel A).cov.klM n z'.1 z'.2| < t := by
  intro T t ht
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ with hCv
  set Cc := (Cv.isCovModel A).cov with hCc
  obtain ⟨Cη, RH', hN⟩ := h.base.nuis
  set T' := |T| with hT'
  have hT'0 : 0 ≤ T' := abs_nonneg T
  have hsubB : Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ Metric.closedBall 0 T' :=
    Metric.closedBall_subset_closedBall (le_abs_self T)
  obtain ⟨CL, hCL0, hCL⟩ := h.efLip_53o L K xd Δ hΔ σ0sq hσ A hD hxD hκ0 hκ hΔ0 hβL hLt hA3 T'
  obtain ⟨B, hB0, hbrη⟩ := h.toH_53o.sig_bracket_eta_53o L K xd Δ hΔ σ0sq hσ
  obtain ⟨c0, C0, hc0, hA1ev⟩ := hA1
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.base.isOpen' P.ϑ0 h.base.ϑ0_mem_52m
  have hball := P.balls_nearFQ_52m L Δ hΔ σ0sq hσ κ (hκ0.trans_lt hκ) hρ hΘρ hΔ0 hβL hLt T'
  set cc := c0 * Real.exp (-B) with hccdef
  have hcc : 0 < cc := by positivity
  obtain ⟨R, hR⟩ := h.base.Hcpt.isBounded.exists_norm_le
  set Rd := max T' (R + ‖P.η0‖) with hRd
  have hRd0 : 0 ≤ Rd := hT'0.trans (le_max_left _ _)
  set S := CL * Rd ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set Kc := 2 * (2 / cc) ^ 2 * Real.sqrt S * Real.sqrt CL with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨t / (Kc + 1), div_pos ht (by linarith), ?_⟩
  filter_upwards [hCL, hA1ev, hball] with n hCLn hA1n hbn z hz z' hz' hd
  have hzB : z ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T' ×ˢ H := ⟨hsubB hz.1, hz.2⟩
  have hz'B : z' ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T' ×ˢ H := ⟨hsubB hz'.1, hz'.2⟩
  have h0B : ((0 : Fin (q + 1) → ℝ), P.η0) ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T' ×ˢ H :=
    ⟨Metric.mem_closedBall_self hT'0, h.base.η0mem⟩
  have hEf0 : Cc.Ef n 0 P.η0 = 0 := by
    show Cc.wh n Cc.η₀ * Cc.Sig n 0 Cc.η₀ * (Cc.wh n Cc.η₀)ᵀ - 1 = 0
    rw [Cc.wh_whiten, sub_self]
  have hdist0 : ∀ y ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T' ×ˢ H,
      dist y ((0 : Fin (q + 1) → ℝ), P.η0) ≤ Rd := fun y hy => by
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_zero_right]; exact (mem_closedBall_zero_iff.1 hy.1).trans (le_max_left _ _)
    · rw [dist_eq_norm]
      have h1 := norm_sub_le y.2 P.η0
      have h2 := hR _ hy.2
      have h3 : R + ‖P.η0‖ ≤ Rd := le_max_right _ _
      show ‖y.2 - P.η0‖ ≤ Rd
      linarith
  have hSz : ∀ y ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T' ×ˢ H, hs2 (Cc.Ef n y.1 y.2) ≤ S := fun y hy => by
    have h := hCLn y hy _ h0B
    rw [show ((0 : Fin (q + 1) → ℝ), P.η0).1 = 0 from rfl, show ((0 : Fin (q + 1) → ℝ), P.η0).2 = P.η0 from rfl,
      hEf0, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hCL0)
    exact pow_le_pow_left₀ dist_nonneg (hdist0 y hy) 2
  have hherm : ∀ y : (Fin (q + 1) → ℝ) × P2Vec r, (Cc.Ef n y.1 y.2).IsHermitian := fun y => by
    have h := Cc.St_symm n y.1 y.2
    rw [Cc.St_eq] at h
    have : (Cc.Ef n y.1 y.2)ᵀ = Cc.Ef n y.1 y.2 := by
      have h2 := congrArg (fun X => X - 1) h
      simpa [Matrix.transpose_add] using h2
    exact this
  have hbrz : ∀ y ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T' ×ˢ H,
      ∀ x : Fin ((Cv.toModel A).N n) → ℝ, cc * (x ⬝ᵥ (Cc.Sig n 0 Cc.η₀ *ᵥ x)) ≤ x ⬝ᵥ (Cc.Sig n y.1 y.2 *ᵥ x) ∧
        x ⬝ᵥ (Cc.Sig n y.1 y.2 *ᵥ x) ≤ C0 * Real.exp B * (x ⬝ᵥ (Cc.Sig n 0 Cc.η₀ *ᵥ x)) := fun y hy x => by
    have hS1 : P.cpt L Δ n (WithLp.toLp 2 y.1) ∈ Θ' := by
      rw [P.cpt_toLp_52m]; exact (hbn hy.1).1.1
    exact bracket_combine_53o hB0 (hA1n y.1 (hbn hy.1) x) (hbrη n (WithLp.toLp 2 y.1) hS1 y.2 (hN.sub hy.2) x)
  have heig : ∀ y ∈ Metric.closedBall (0 : Fin (q + 1) → ℝ) T' ×ˢ H, ∀ i, cc ≤ 1 + (hherm y).eigenvalues i :=
    fun y hy i => (GaussianLean.eigenvalues_one_add_mem_of_quad' (hherm y)
      (St_quad_bracket_52j Cc n y.1 y.2 (hbrz y hy)) i).1
  have hkl := abs_klPart_sub_le (hherm z') (hherm z) hcc (heig z' hz'B) (heig z hzB) (hSz z' hz'B) (hSz z hzB)
  rw [← CovData.klM_eq_klPart, ← CovData.klM_eq_klPart] at hkl
  have hlip := hCLn z hzB z' hz'B
  have hsq : Real.sqrt (hs2 (Cc.Ef n z.1 z.2 - Cc.Ef n z'.1 z'.2)) ≤ Real.sqrt CL * dist z z' := by
    calc Real.sqrt (hs2 (Cc.Ef n z.1 z.2 - Cc.Ef n z'.1 z'.2)) ≤ Real.sqrt (CL * dist z z' ^ 2) :=
          Real.sqrt_le_sqrt hlip
      _ = Real.sqrt CL * dist z z' := by
          rw [Real.sqrt_mul hCL0, Real.sqrt_sq dist_nonneg]
  have hdd : dist z z' * (Kc + 1) < t := by rwa [lt_div_iff₀ (by linarith)] at hd
  calc |Cc.klM n z.1 z.2 - Cc.klM n z'.1 z'.2|
      ≤ 2 * (2 / cc) ^ 2 * Real.sqrt S * Real.sqrt (hs2 (Cc.Ef n z.1 z.2 - Cc.Ef n z'.1 z'.2)) := hkl
    _ ≤ 2 * (2 / cc) ^ 2 * Real.sqrt S * (Real.sqrt CL * dist z z') :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Kc * dist z z' := by rw [hKc]; ring
    _ ≤ dist z z' * (Kc + 1) := by nlinarith [dist_nonneg (x := z) (y := z')]
    _ < t := hdd

variable (P)
variable (D2ℓ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
  (hσ : 0 < σ0sq)

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family: (ChH), (KEquiH) and the chaos
equicontinuity discharged**: `nlbeta_c_jointH_paper_pK_53o` with (KEquiH) derived (`KEqui_53o`, with (A1) from
`eta0_A12_53o` and (A3) in every direction from `eta0_A3dir_53o`). **Named inputs: (FarH) and the pointwise nuisance
remainder (Rpt)** (`Rₙ(u,η) = Lₙ(u,η) − Lₙ(0,η) − (Lₙ(u,η₀) − Lₙ(0,η₀)) → 0` in probability at every fixed
`(u,η)`). -/
theorem nlbeta_c_jointH_paper_Rpt_53o (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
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
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_jointH_paper_pK_53o D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := h.base.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs3, hA3⟩ := h.eta0_A3dir_53o L K xd σ0sq hσ hLn hK
  refine ⟨max Cs0 (max Cs1 Cs3), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill hc M U hfar hpt
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  have hC0 : Cs0 ≤ Cs := (le_max_left _ _).trans hCs
  have hC1 : Cs1 ≤ Cs := ((le_max_left _ _).trans (le_max_right _ _)).trans hCs
  have hC3 : Cs3 ≤ Cs := ((le_max_right _ _).trans (le_max_right _ _)).trans hCs
  obtain ⟨h1, -⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC3 hκp A0 hd hD hxD hIE
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.base.γ_nonneg j, by linarith [h.base.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hKe := h.KEqui_53o L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ
    ((P.atomsG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
        σ0sq hσ κ Cs A0 wN Cn).withL2Local (P.noisyRepB_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
          (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d)
    hD hxD hκ0 hκ hΔ0 hβL hLt h1 h3
  exact hmain Cs κ hC0 hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh hfill hfar hpt hKe

end NlBetaFamily

end MLEJets.NlBeta
