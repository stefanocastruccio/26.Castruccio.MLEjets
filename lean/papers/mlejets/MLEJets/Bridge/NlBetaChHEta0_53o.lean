import MLEJets.Bridge.NlBetaChHReduce_53o
import MLEJets.Bridge.L2TailHSBaseL4
import MLEJets.Bridge.P2HypKTrace

/-!
# two of the three `η₀` statements of the (ChH) reduction, from the `η₀` representation of 52m

Paper: `supp/tool_lik.tex` Step 2 of `thm:lk-main`(d) at `η₀`; `supp/part2.tex` proof of `prop:nlbeta`(c)
(`thm:lk-verify` for the noisy representation, 52m).

**`NlBetaAss_52m.eta0_A12_53o`**: for a general family under `NlBetaAss_52m` and `ass:infoeps`, natural norming,
locations in a bounded set, every envelope constant `C_* ≥ C_{*,1}` and every `κ > 0`, on
`𝒲ₙ = P2near(4, noisyRawU κ Θ')`:

* (A1) `c₀Σ₀ ≤ Σₙ(u,η₀) ≤ C₀Σ₀` (the spectrum part (F1) of the noisy representation `repG_52m`,
  `nlbeta_hypF1_near_52m`, through `L2Rep.sig_bracket_of_eig`);
* (A2) `tr(Σ₀⁻¹(Σₙ(u,η₀) − Σ₀)Σ₀⁻¹(Σₙ(u,η₀) − Σ₀)) ≤ Q(1+‖u‖)²` (`trace_sig_sq_eq`: it is `tr(Eₙ(u)²)`; Bessel,
  `|r_u| ≤ ‖u‖∑ₐMₐ` along the segment `[0,u] ⊆ 𝒲ₙ` from (E), and `∫(∑ₐMₐ)²Π ≤ Q` from (F4) and `RegL4`).

**`nlbeta_c_jointH_paper_A3_53o`**: `nlbeta_c_jointH_paper_eta0_53o` with (A1), (A2) discharged. Named inputs:
(FarH), (d3H) and (A3) (the Hilbert–Schmidt bound of the `u`-derivatives of `Σₙ(·,η₀)` on `𝒲ₙ`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module Matrix
open GaussianLean.L2Compression ProbabilityTheory GaussianLean.Taper
open AsymptoticStats (dirMat MatDerivWithin UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped InnerProductSpace ENNReal

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} {P : NlBetaFamily q r d} {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

set_option maxHeartbeats 8000000 in
/-- **(A1) and (A2) at `η₀`** from the noisy representation of 52m (see the module docstring). -/
theorem NlBetaAss_52m.eta0_A12_53o (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs1 : ℝ, ∀ Cs κ : ℝ, Cs1 ≤ Cs → 0 < κ → ∀ (A0 : P2Atoms (q + 1) r K), 1 ≤ d →
    ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    (∃ c0 C0 : ℝ, 0 < c0 ∧ ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L (P.natΔ L K xd σ0sq) σ0sq κ Θ' n,
      ∀ x : Fin ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).K n) → ℝ,
      c0 * (x ⬝ᵥ ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0 *ᵥ x)) ≤
        x ⬝ᵥ ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n
          (WithLp.toLp 2 u) P.η0 *ᵥ x) ∧
      x ⬝ᵥ ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n
          (WithLp.toLp 2 u) P.η0 *ᵥ x) ≤
        C0 * (x ⬝ᵥ ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0 *ᵥ x))) ∧
    (∃ Cg0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L (P.natΔ L K xd σ0sq) σ0sq κ Θ' n,
      (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0) *
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n (WithLp.toLp 2 u) P.η0 -
          (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)).trace ≤
        Cg0 * (1 + ‖u‖) ^ 2) := by
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  refine ⟨max (CsN R (C + Real.log 2) BH) 1, ?_⟩
  intro Cs κ hCs hκ A0 hd D hD hxD hIE
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp := P.natΔ_pos L K xd σ0sq
  obtain ⟨hLt, hA1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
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
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  have hLM := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm (fun n => le_max_right _ _) hκ hCs hρ' hΘρ' hΔ0 hβL hbΔ hbt
    hint4 hL2 hL4
  have hR := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hwm hint2 hint4
  obtain ⟨c1, C1, hc1, hev⟩ := P.nlbeta_hypF1_near_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    κ Cs ((A0.withL2Spec (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ κ Cs)).withL2Nuis
      (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ κ Cs) (fun _ => 0) 0) hd hN (2 * 2)
    hκ.le _ hA1 hbA hKA hbt (hK.eventually_gt_atTop 0)
  set Rg := P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ κ Cs with hRg
  set Cv := P.noisyCov L K xd Δ hΔp σ0sq hσ with hCv
  have hW : Rg.WhitensCov (fun n u η => Cv.Sig n (WithLp.toLp 2 u) η) _ :=
    P.noisyRepM_whitens L K xd Δ hΔp σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  have hSpec : ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, ∀ i,
      c1 ≤ 1 + (l2Mat_isHermitian (ν := Rg.ν n) (Rg.φ n) (Rg.r n u Rg.η₀)).eigenvalues i ∧
        1 + (l2Mat_isHermitian (ν := Rg.ν n) (Rg.φ n) (Rg.r n u Rg.η₀)).eigenvalues i ≤ C1 := by
    filter_upwards [hev] with n hn u hu i
    obtain ⟨hlo, hhi, -⟩ := hn (WithLp.toLp 2 u) hu P.η0 hN.η0mem
    exact ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
  refine ⟨⟨c1, C1, hc1, ?_⟩, ?_⟩
  · filter_upwards [hSpec] with n hn u hu x
    exact L2Rep.sig_bracket_of_eig Rg hW n u (hn u hu) x
  -- (A2)
  have hE0 := P.noisyRepB_HE_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔp σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 (fun n => le_max_right _ _) hκ.le hCs
  obtain ⟨Qm, hQm0, hQm⟩ := Rg.int_sumM_sq_le_of hLM.2.1 hR.2.2.1 (hR.2.2.2.mono fun n hn a => (hn a).1)
  have hball := P.balls_nearFQ_52m L Δ hΔp σ0sq hσ κ hκ hρ' hΘρ' hΔ0 hβL hLt 1
  refine ⟨Qm, ?_⟩
  filter_upwards [hE0, hQm, hball] with n hEn hQmn hbn u hu
  obtain ⟨iS, hQmn'⟩ := hQmn
  have hcv := P.convex_nearFQ_52m L Δ σ0sq κ h.convex' n
  have h0 : (0 : Fin (q + 1) → ℝ) ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n := hbn (Metric.mem_closedBall_self zero_le_one)
  have hEpt : ∀ v ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n, Rg.Ept n v Rg.η₀ := fun v hv =>
    hEn v ⟨⟨hv.1.1, hv.2.le.trans (le_max_left _ _)⟩, hv.1.2⟩ P.η0 hN.η0mem
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, Rg.Ept n (t • u) Rg.η₀ := fun t ht =>
    hEpt _ (hcv.smul_mem_of_zero_mem h0 hu ht)
  have hpt : ∀ x, |Rg.r n u Rg.η₀ x| ≤ ‖u‖ * ∑ a, Rg.M n a x := fun x => Rg.abs_r_le n u hseg x
  obtain ⟨ir, hir⟩ := Rg.int_sq_le_of_abs_le_mul (hR.1 n u) iS hpt
  have htr := L2Rep.trace_sig_sq_eq Rg hW n u
  have hunit : IsUnit (Cv.Sig n 0 P.η0).det := (Cv.Sig_pd n 0 P.η0).det_pos.ne'.isUnit
  have e1 : ((Cv.Sig n 0 P.η0)⁻¹ * (Cv.Sig n (WithLp.toLp 2 u) P.η0 - Cv.Sig n 0 P.η0) *
      (Cv.Sig n 0 P.η0)⁻¹ * (Cv.Sig n (WithLp.toLp 2 u) P.η0 - Cv.Sig n 0 P.η0)) =
      ((Cv.Sig n 0 P.η0)⁻¹ * Cv.Sig n (WithLp.toLp 2 u) P.η0 - 1) *
        ((Cv.Sig n 0 P.η0)⁻¹ * Cv.Sig n (WithLp.toLp 2 u) P.η0 - 1) := by
    rw [show (Cv.Sig n 0 P.η0)⁻¹ * Cv.Sig n (WithLp.toLp 2 u) P.η0 - 1 =
      (Cv.Sig n 0 P.η0)⁻¹ * (Cv.Sig n (WithLp.toLp 2 u) P.η0 - Cv.Sig n 0 P.η0) by
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hunit]]
    simp only [Matrix.mul_assoc]
  rw [e1]
  refine (le_of_eq htr).trans ?_
  have hB := trace_sq_l2Mat_le_of_sq (Rg.ortho n) (hR.1 n u) ir
  have e3 : ‖u‖ ^ 2 * ∫ x, (∑ a, Rg.M n a x) ^ 2 * chrW (Rg.φ n) x ∂Rg.ν n ≤ Qm * (1 + ‖u‖) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hQmn' (sq_nonneg ‖u‖)
    nlinarith [norm_nonneg u]
  exact hB.trans (hir.trans e3)


lemma trace_conj_sq_53o {k : ℕ} {W Λ : Matrix (Fin k) (Fin k) ℝ} (hu : IsUnit W.det) :
    ((W * Wᵀ)⁻¹ * (W * Λ * Wᵀ) * (W * Wᵀ)⁻¹ * (W * Λ * Wᵀ)).trace = (Λ * Λ).trace := by
  have hut : IsUnit Wᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev]
  have e : (Wᵀ)⁻¹ * W⁻¹ * (W * Λ * Wᵀ) * ((Wᵀ)⁻¹ * W⁻¹) * (W * Λ * Wᵀ) = (Wᵀ)⁻¹ * (Λ * Λ) * Wᵀ := by
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, mul_nonsing_inv_cancel_left _ _ hut]
  rw [e, Matrix.trace_mul_cycle, mul_nonsing_inv _ hut, Matrix.one_mul]

lemma conj_apply_53o {k : ℕ} (W Λ : Matrix (Fin k) (Fin k) ℝ) (a b : Fin k) :
    (W * Λ * Wᵀ) a b = ∑ i, ∑ l, (W a i * W b l) * Λ i l := by
  have h := MLEJets.Bridge.conj_one_add_apply W Λ a b
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.add_apply] at h
  linarith

lemma clm_sum_apply_53o {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} (s : Finset ι)
    (f : ι → V →L[ℝ] ℝ) (x : V) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (ContinuousLinearMap.apply ℝ ℝ x) f s

lemma final_conj_53o {k : ℕ} {G A W Λ : Matrix (Fin k) (Fin k) ℝ} (hG : G = W * Wᵀ) (hA : A = W * Λ * Wᵀ)
    (hu : IsUnit W.det) {b : ℝ} (hb : (Λ * Λ).trace ≤ b) : (G⁻¹ * A * G⁻¹ * A).trace ≤ b := by
  subst hG hA; rw [trace_conj_sq_53o hu]; exact hb

set_option maxHeartbeats 8000000 in
/-- **(A3) at `η₀`** from the noisy representation of 52m: the `u`-derivatives of `Σₙ(·,η₀)` are
`W Π(∂_{u_i}r_u)Π Wᵀ` (the derivative within the convex `𝒲ₙ`, `hasFDerivWithinAt_l2Mat_apply_convex_int`, equals the
Fréchet derivative there because `𝒲ₙ` has nonempty interior), so
`tr(Σ₀⁻¹∂ᵢΣΣ₀⁻¹∂ᵢΣ) = tr((Π∂ᵢrΠ)²) ≤ ∫(∂ᵢr)²Π ≤ ∫(∑ₐMₐ)²Π ≤ Q`. -/
theorem NlBetaAssH2_53o.eta0_A3_53o {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs1 : ℝ, ∀ Cs κ : ℝ, Cs1 ≤ Cs → 0 < κ → ∀ (A0 : P2Atoms (q + 1) r K), 1 ≤ d →
    ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    ∃ Cd0 : ℝ, ∀ᶠ n in atTop, ∀ u ∈ P.nearFQ_52m L (P.natΔ L K xd σ0sq) σ0sq κ Θ' n, ∀ i : Fin (q + 1),
      (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b)
            u (Pi.single i 1)) *
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n 0 P.η0)⁻¹ *
        Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ =>
          (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).Sig n (WithLp.toLp 2 v) P.η0 a b)
            u (Pi.single i 1))).trace ≤ Cd0 := by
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
  refine ⟨Qm, ?_⟩
  filter_upwards [hE0, hQm, hball, hEI] with n hEn hQmn hbn hIn u hu i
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
  set G : _ → ℝ := fun x => Rg.Dr n u Rg.η₀ x (Pi.single i 1) with hG
  -- the entries
  have hentry : ∀ a b, fderiv ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) u (Pi.single i 1) =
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
    have hin : ∀ i' l, ((Wn a i' * Wn b l) • l2MatDer (Rg.ν n) (Rg.φ n) (Rg.Dr n u Rg.η₀) i' l) (Pi.single i 1) =
        Wn a i' * Wn b l * l2Mat (Rg.ν n) (Rg.φ n) G i' l := fun i' l => by
      rw [hG, ← l2MatDer_apply_int (Rg.ortho n) hDm hS1 (ae_of_all _ fun x => Rg.norm_Dr_le (hEpt u hu) x)]
      rfl
    exact (clm_sum_apply_53o _ _ _).trans (Finset.sum_congr rfl fun i' _ =>
      (clm_sum_apply_53o _ _ _).trans (Finset.sum_congr rfl fun l _ => hin i' l))
  have hA : Matrix.of (fun a b => fderiv ℝ (fun v : Fin (q + 1) → ℝ => Cv.Sig n (WithLp.toLp 2 v) P.η0 a b) u
      (Pi.single i 1)) = Wn * l2Mat (Rg.ν n) (Rg.φ n) G * Wnᵀ := by
    ext a b
    exact (hentry a b).trans (conj_apply_53o _ _ a b).symm
  have hS0 : Cv.Sig n 0 P.η0 = Wn * Wnᵀ := ((hW n).2.1).symm
  refine final_conj_53o hS0 hA (hW n).1 ?_
  -- Bessel and the envelope
  have hGb : ∀ x, |G x| ≤ 1 * ∑ a, Rg.M n a x := fun x => by
    rw [← Real.norm_eq_abs, one_mul]
    refine ((Rg.Dr n u Rg.η₀ x).le_opNorm _).trans ?_
    have he : ‖(Pi.single i (1 : ℝ) : Fin (q + 1) → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
        rw [Pi.single_apply]; split_ifs <;> simp
    calc ‖Rg.Dr n u Rg.η₀ x‖ * ‖(Pi.single i (1 : ℝ) : Fin (q + 1) → ℝ)‖ ≤ ‖Rg.Dr n u Rg.η₀ x‖ * 1 :=
          mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = _ := mul_one _
      _ ≤ _ := Rg.norm_Dr_le (hEpt u hu) x
  have hGm : AEStronglyMeasurable G (Rg.ν n) := hDm.apply_continuousLinearMap _
  obtain ⟨ig, hig⟩ := Rg.int_sq_le_of_abs_le_mul hGm iS hGb
  refine (trace_sq_l2Mat_le_of_sq (Rg.ortho n) hGm ig).trans (hig.trans ?_)
  rw [one_pow, one_mul]
  exact hQmn'


variable (P)
variable (D2ℓ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
  (hσ : 0 < σ0sq)

set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), joint maximisation over the compact `H`, general family, (ChH) discharged**: every exact joint
maximiser of the likelihood over the raw `Θ × H × S` expands, `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`, under the
paper-complete package `NlBetaAssH2_53o` (`ass:nlbeta` + `ass:scorebounds` on `Θ' × H'`), `QuNearF3w`,
`ass:infoeps`, locations in a bounded set and a quasi-uniform design. The Hilbert–Schmidt nuisance bound `hdiff`
(53m) and the far-region chaos bound (ChH) over `H` (`sigTailData_of_eta0_53o` with `eta0_A12_53o`, `eta0_A3_53o`)
are derived. **Remaining named inputs: (FarH) and (d3H).** -/
theorem nlbeta_c_jointH_paper_chH_53o {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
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
    -- (d3H)
    UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H →
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_jointH_paper_eta0_53o D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := h.base.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs2, hA3⟩ := h.eta0_A3_53o L K xd σ0sq hσ hLn hK
  refine ⟨max Cs0 (max Cs1 Cs2), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hm Ch hCh hfill hc M U hfar hd3
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  have hC0 : Cs0 ≤ Cs := (le_max_left _ _).trans hCs
  have hC1 : Cs1 ≤ Cs := ((le_max_left _ _).trans (le_max_right _ _)).trans hCs
  have hC2 : Cs2 ≤ Cs := ((le_max_right _ _).trans (le_max_right _ _)).trans hCs
  obtain ⟨h1, h2⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC2 hκp A0 hd hD hxD hIE
  exact hmain Cs κ hC0 hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hm hCh hfill hfar hd3 h1 h2 h3

end NlBetaFamily

end MLEJets.NlBeta
