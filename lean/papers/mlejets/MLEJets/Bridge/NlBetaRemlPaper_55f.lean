import MLEJets.Bridge.NlBetaMLPaper_55f
import MLEJets.Bridge.NlBetaRemlHPaper_55b

/-!
# `cor:reml`, unknown smoothness with measurement error, on both design classes of the paper

Paper: `supp/remlbvm.tex` `cor:reml` (l.16-22); `supp/part1.tex` `prop:qureml`; `supp/part2.tex` `prop:nlbeta`(c).

* `nlbeta_reml_core_55f`: `nlbeta_reml_core_55b` on every design of `LprDesign_55f`, any nonempty closed `H₁ ⊆ H`;
* **`nlbeta_reml_jointH_paper_55f`**, **`nlbeta_prof_jointH_paper_55f`**: REML and profile likelihood, general jets, every
  `ξ`, `H₁ = H` or `{η*}`, expansion and limit law, linear `σ_ε²`, designs `NlBetaDesign_55f` (hypothesis of
  `prop:nlorders` or `ass:nlregular`, repeated locations allowed); no named hypothesis.
Generated from `NlBetaRemlHCore_55b`, `NlBetaRemlHPaper_55b` (`w55f/gen10.py`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.Skeleton.LK MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b
open AsymptoticStats (UnifQuadApproxOn)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 16000000 in
/-- **REML and profile likelihood for the general family, nuisance over any nonempty closed `H₁ ⊆ H`** (see the module
docstring); `nlbeta_reml_core_55b` on every design of `LprDesign_55f`; hypotheses of
`nlbeta_c_H1_abs_55f` plus the regressor and contrast data. -/
theorem nlbeta_reml_core_55f (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    LprDesign_55f P.β0 βhi K xd →
    ∀ {H₁ : Set (P2Vec r)}, IsClosed H₁ → H₁ ⊆ H → H₁.Nonempty →
    ∀ {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
      (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
      (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
      {Dm : MeanData K (q + 1) (P2Vec r) r₀},
      Dm = meanDataOfSpan (P.covG_53r D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk →
      RemlStmt_53r Dm (fun n => {u | WithLp.toLp 2 u ∈ P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S n}) H₁ ∧
      EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by
  have hb := h.base
  obtain ⟨Csf, hFld⟩ := P.nlbeta_field_J_55f L K xd D2ℓ σ0sq hσ hb hF3 hS hSκ hLn hK
  obtain ⟨Cs1, hA12⟩ := hb.eta0_A12_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs2, hA3⟩ := h.eta0_A3_53o L K xd σ0sq hσ hLn hK
  obtain ⟨Cs3, hA3d⟩ := h.eta0_A3dir_53o L K xd σ0sq hσ hLn hK
  obtain ⟨R, BH, hN⟩ := hb.quNearF_52m
  have hN2 := hb.quNearF2log_52m
  refine ⟨max (max Csf (max Cs1 (max Cs2 Cs3))) (max (CsN R (C + Real.log 2) BH) 1), ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE hDes H₁ hH₁c hH₁ hH₁ne
    r₀ k X hX Ac hspan hk Dm hDm
  have hκ0 : 0 ≤ κ0 := by
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hS
    exact (abs_nonneg _).trans (hSκ s hs)
  have hκp : 0 < κ := lt_of_le_of_lt hκ0 hκ
  have hCa := (le_max_left _ _).trans hCs
  have hCsN : max (CsN R (C + Real.log 2) BH) 1 ≤ Cs := (le_max_right _ _).trans hCs
  have hCf : Csf ≤ Cs := (le_max_left _ _).trans hCa
  have hCb := (le_max_right _ _).trans hCa
  have hC1 : Cs1 ≤ Cs := (le_max_left _ _).trans hCb
  have hC2 : Cs2 ≤ Cs := ((le_max_left _ _).trans (le_max_right _ _)).trans hCb
  have hC3 : Cs3 ≤ Cs := ((le_max_right _ _).trans (le_max_right _ _)).trans hCb
  -- the far region of the contrasts over `H`
  have hfarD := h.contrFarH_55f hd (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ hLn hK hS hSκ hDes κ Cs A0 wN Cn X hX Ac hspan hk hDm
  -- the setup of the representation (as in `nlbeta_c_jointH_paper_pK_53o`)
  set w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ := fun j => GaussianLean.R1.wP (γ j) with hwdef
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  obtain ⟨hLt, hAt1, hbA, hKA⟩ := trunc_natural_52m P.dim_lt hLn hK
  have hwm : ∀ j, Measurable (w j) := fun j => by
    simp only [hwdef]; unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨hb.γ_nonneg j, by linarith [hb.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u L K xd σ0sq hσ hd γ hγ hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A0 hK
  have hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hω := P.hω_of_infoEps_52u L K σ0sq hσ xd hd γ hγ hLn hK hIE
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ w L K xd Δ hΔp σ0sq hσ κ Cs hD hxD hwm
    (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  obtain ⟨ρ', hρ', hΘρ'⟩ := Metric.isOpen_iff.1 hb.isOpen' P.ϑ0 hb.ϑ0_mem_52m
  obtain ⟨Cη, RH', hNS⟩ := hb.nuis
  have hη0' : P.η0 ∈ H' := hNS.sub hb.η0mem
  set M := P.modelG_52m D2ℓ w L K xd Δ hΔp σ0sq hσ κ Cs A0 wN Cn with hMdef
  set Rg := P.repG_52m D2ℓ w L K xd Δ hΔp σ0sq hσ κ Cs with hRg
  have hLoc : Rg.LocalM :=
    P.noisyRepB_localM_ev_52u D2ℓ w L K xd Δ hΔp σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2 hwm
      (fun n => le_max_right _ _) hκp hCsN hρ' hΘρ' hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hReg : Rg.RegL4 :=
    P.noisyRepB_regL4_52m D2ℓ w L K xd Δ hΔp σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hwm
      hint2 hint4
  set AA := (P.atomsG_52m D2ℓ w L K xd Δ hΔp σ0sq hσ κ Cs A0 wN Cn).withL2Local
        (P.noisyRepB_52m D2ℓ w L K xd Δ hΔp σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs) d with hAA
  set hcm := (P.noisyCov L K xd Δ hΔp σ0sq hσ).isCovModel AA with hcmdef
  have hW : Rg.WhitensCov hcm.cov.Sig _ := P.noisyRepM_whitens L K xd Δ hΔp σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
    (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z))
  have hdv : hcm.cov.IsDeriv := (P.noisyCov L K xd Δ hΔp σ0sq hσ).covData_isDeriv
  have hint : ∀ n u η, Rg.IntSymb n (Rg.r n u η) := fun n u η =>
    P2CovData.l2Rep_intSymb (C := P.noisyCov L K xd Δ hΔp σ0sq hσ) (P.noisyBase L K xd Δ hΔp σ0sq hσ)
      (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a z)) n u η
  have hdmη : ∀ n a u η, AEStronglyMeasurable (Rg.dr n a u η) (Rg.ν n) := by
    intro n a u η
    refine Measurable.aestronglyMeasurable ?_
    refine measurable_fun_sum ?_ measurable_const
    · show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 =>
        P.noisyDrB_52m L Δ σ0sq n u η (Sum.inl p) (Pi.single a 1)
      simp_rw [P.noisyDrB_inl_52m]
      by_cases h : a = Fin.last q
      · simp only [h, dite_true]; exact measurable_const
      · simp only [h, dite_false]
        exact (P.DrC_meas_at L (jetΔ Δ) n _ _ η).comp measurable_fst
  have hdm : ∀ n a u, AEStronglyMeasurable (Rg.dr n a u Rg.η₀) (Rg.ν n) := fun n a u => hdmη n a u _
  have hrm : ∀ n u η, AEStronglyMeasurable (Rg.r n u η) (Rg.ν n) := by
    intro n u η
    refine Measurable.aestronglyMeasurable ?_
    refine measurable_fun_sum ?_ measurable_const
    exact (((Real.measurable_exp.comp (P.meas _ _)).div
      (P.noisyBase L K xd Δ hΔp σ0sq hσ).f0_meas).sub_const 1).comp measurable_fst
  have hEI : ∀ᶠ n in atTop, Rg.EnvInt n := Rg.envInt_of_regL4 hReg
  have hC2' := fun T => P.repG_hC2_52m D2ℓ w L K xd Δ hΔp σ0sq hσ κ Cs hb.isOpen' hb.ϑ0_mem_52m
    (fun θ hθ ω a => hb.D2 θ hθ P.η0 hη0' ω a) (fun ω a => hb.D2cont P.η0 hη0' ω a) hΔ0 hβL T
  -- (F1), (E), (F2) on `𝒲ₙ × H`
  have hF1 : M.HypF1 (P2near M (Fin.castSucc P.iβ) L (2 * 2) (P.noisyRawU_52m L Δ σ0sq κ Θ')) H :=
    P.nlbeta_hypF1_near_52m D2ℓ w L K xd Δ hΔp σ0sq hσ κ Cs
      ((A0.withL2Spec Rg).withL2Nuis Rg wN Cn) hd hN (2 * 2) hκp.le _ hAt1 hbA hKA hbt (hK.eventually_gt_atTop 0)
  obtain ⟨c1, C1, hc1, hev⟩ := hF1
  have hSpec : Rg.SpecOn (P.nearFQ_52m L Δ σ0sq κ Θ') H c1 C1 := by
    filter_upwards [hev] with n hn u hu η hη i
    obtain ⟨hlo, hhi, -⟩ := hn (WithLp.toLp 2 u) hu η hη
    exact ⟨hlo.trans (ciInf_le (Set.finite_range _).bddBelow i), (le_ciSup (Set.finite_range _).bddAbove i).trans hhi⟩
  have hE0 := P.noisyRepB_HE_52m D2ℓ w L K xd Δ hΔp σ0sq hσ (fun n => max (2 * 2 / L n) 0) κ Cs hN hN2
    (fun n => le_max_right _ _) hκp.le hCsN
  have hE : Rg.HE (P.nearFQ_52m L Δ σ0sq κ Θ') H := by
    filter_upwards [hE0] with n hn u hu η hη
    exact hn u ⟨⟨hu.1.1, hu.2.le.trans (le_max_left _ _)⟩, hu.1.2⟩ η hη
  have hball𝒰 : ∀ T, ∀ᶠ n in atTop, closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.nearFQ_52m L Δ σ0sq κ Θ' n :=
    fun T => P.balls_nearFQ_52m L Δ hΔp σ0sq hσ κ hκp hρ' hΘρ' hΔ0 hβL hLt T
  have hCs1 : 0 ≤ Cs := zero_le_one.trans ((le_max_right _ _).trans hCsN)
  have hmeasEnv : ∀ n a, Measurable (P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ n a) := by
    intro n a
    refine measurable_fun_sum ?_ measurable_const
    show Measurable fun p : EuclideanSpace ℝ (Fin d) × Fin 2 => if h : a = Fin.last q then (0 : ℝ) else
      P.menvC w L n (a.castPred h) p.1 * (1 + ‖p.1‖) ^ (2 * max (2 * 2 / L n) 0)
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact ((P.measurable_menvC w hwm L n _).comp measurable_fst).mul
        (((measurable_const.add measurable_norm).pow_const _).comp measurable_fst)
  have hF2 : Rg.HF2 H := by
    refine Rg.hF2_of_L4_ev_52u (𝒰 := P.nearFQ_52m L Δ σ0sq κ Θ') hball𝒰 (fun n a u η _ => hdmη n a u η)
      (Δ := Δ) (mₑ := P.noisyEnvB_52m w L (fun n => max (2 * 2 / L n) 0) σ0sq κ) (Cb := Cs) hCs1
      (fun n a z => mul_nonneg (hΔp n a).le
        (P.noisyEnvB_nonneg_52m w L σ0sq hσ _ κ hN.w0 (fun n => le_max_right _ _) n a z))
      (fun n a => ((hmeasEnv n a).const_mul _).aestronglyMeasurable) ?_ hint4 hL4
    filter_upwards [hE] with n hn u hu η hη a x
    exact (hn u hu η hη x).2.2.1 a
  -- `r(0,η)` is bounded on `H`
  have hr0 : ∀ᶠ n in atTop, ∀ η ∈ H, Integrable (fun x => |Rg.r n 0 η x| * chrW (Rg.φ n) x) (Rg.ν n) := by
    refine Eventually.of_forall fun n η hη => ?_
    have hbd : ∀ z, |Rg.r n 0 η z| ≤ Real.exp BH + 1 := fun z => by
      cases z with
      | inl p =>
        have e0 : P.cpt L Δ n (WithLp.toLp 2 (0 : Fin (q + 1) → ℝ)) = P.ϑ0 := P.cpt_zero L Δ n
        have e : Rg.r n 0 η (Sum.inl p) = Real.exp (P.ℓ P.ϑ0 η p.1 - P.ℓ P.ϑ0 P.η0 p.1) - 1 := by
          rw [Real.exp_sub, ← e0]
          show Real.exp (P.ℓ (P.cpt L Δ n (WithLp.toLp 2 (0 : Fin (q + 1) → ℝ))) η p.1) / P.f0 p.1 - 1 = _
          rw [e0]; rfl
        have h1 := hN.nuis η hη p.1
        have h2 := Real.exp_le_exp.2 ((le_abs_self _).trans h1)
        have h3 := Real.exp_pos (P.ℓ P.ϑ0 η p.1 - P.ℓ P.ϑ0 P.η0 p.1)
        have h4 := Real.exp_pos BH
        rw [e, abs_le]; constructor <;> linarith
      | inr j =>
        have e : Rg.r n 0 η (Sum.inr j) = 0 := by
          show σ0sq * Real.exp (Δ n (Fin.last q) * (WithLp.toLp 2 (0 : Fin (q + 1) → ℝ)) (Fin.last q) / σ0sq) / σ0sq - 1 = 0
          simp [hσ.ne']
        rw [e, abs_zero]; positivity
    have hchr : AEStronglyMeasurable (chrW (Rg.φ n)) (Rg.ν n) := aestronglyMeasurable_chrW (Rg.ortho n)
    refine ((integrable_chrW (Rg.ortho n)).const_mul (Real.exp BH + 1)).mono' ((hrm n 0 η).norm.mul hchr)
      (ae_of_all _ fun x => ?_)
    have hcx := chrW_nonneg (Rg.φ n) x
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hcx]
    exact mul_le_mul_of_nonneg_right (hbd x) hcx
  -- the near set and its properties
  set U := P.noisyRawSet_52m L Δ σ0sq Θ S with hUdef
  have hUsub : ∀ n, U n ⊆ P.noisyRawU_52m L Δ σ0sq κ0 Θ n := P.noisyRawSet_sub_52m L Δ σ0sq hσ hSκ
  have hUb := P.noisyRawSet_balls_52m L Δ hΔp σ0sq hσ (mem_interior_iff_mem_nhds.1 hb.mem_int) hS hΔ0 hβL
  set Unear : ℕ → Set (Fin (q + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
    P2near M (Fin.castSucc P.iβ) L 2 U n} with hUnear
  have hnear𝒰 : ∀ᶠ n in atTop, Unear n ⊆ P.nearFQ_52m L Δ σ0sq κ Θ' n := by
    filter_upwards [hLt.eventually_gt_atTop 0] with n hLn u hu
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨h1, h2⟩ := hUsub n hu1
    refine ⟨⟨hb.sub h1, h2.trans hκ.le⟩, ?_⟩
    have h24 : 2 / L n ≤ 2 * 2 / L n := div_le_div_of_nonneg_right (by norm_num) hLn.le
    exact lt_of_lt_of_le hu2 h24
  have hUball : ∀ T, ∀ᶠ n in atTop, closedBall (0 : Fin (q + 1) → ℝ) T ⊆ Unear n := by
    intro T
    have hsm : ∀ᶠ n in atTop, |Δ n (Fin.castSucc P.iβ) * L n| * (|T| + 1) < 2 := by
      have h := (hβL.abs.mul_const (|T| + 1))
      rw [abs_zero, zero_mul] at h
      exact h.eventually (gt_mem_nhds two_pos)
    filter_upwards [hUb (((q + 1 : ℕ) : ℝ) * |T|), hsm, hLt.eventually_gt_atTop 0] with n hbn hsn hLn u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    refine ⟨hbn ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_toLp_le_53r u).trans
        (mul_le_mul_of_nonneg_left (hu.trans (le_abs_self T)) (Nat.cast_nonneg _))
    · show |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| < 2 / L n
      have hu1 : |u (Fin.castSucc P.iβ)| ≤ |T| :=
        ((norm_le_pi_norm u _).trans hu).trans (le_abs_self T)
      rw [lt_div_iff₀ hLn]
      have e : |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| * L n =
          |Δ n (Fin.castSucc P.iβ) * L n| * |u (Fin.castSucc P.iβ)| := by
        rw [abs_mul, abs_mul, abs_of_pos hLn]; ring
      rw [e]
      calc |Δ n (Fin.castSucc P.iβ) * L n| * |u (Fin.castSucc P.iβ)|
          ≤ |Δ n (Fin.castSucc P.iβ) * L n| * (|T| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < 2 := hsn
  -- the full-data statements over `H`
  obtain ⟨h1, h2⟩ := hA12 Cs κ hC1 hκp A0 hd hD hxD hIE
  have h3 := hA3 Cs κ hC2 hκp A0 hd hD hxD hIE
  have h3d := hA3d Cs κ hC3 hκp A0 hd hD hxD hIE
  have hRpt := P.nuisRem_pt_53v D2ℓ L K xd σ0sq hσ hb hLn hK hIE AA hd hD hxD
  have hsig := h.sigTailData_of_eta0_53o L K xd Δ hΔp σ0sq hσ AA hD hxD hκ0 hκ hΔ0 hβL hLt hUsub h1 h2 h3
  have hLip := h.efLip_53o L K xd Δ hΔp σ0sq hσ AA hD hxD hκ0 hκ hΔ0 hβL hLt h3d
  obtain ⟨rH, Lp, hAP⟩ := exists_affParam hb.Hconv hb.Hcpt hb.η0mem
  obtain ⟨cb, Cb1, Cd, hcb, hpt⟩ := h.sigPtData_53o L K xd Δ hΔp σ0sq hσ AA hD hxD hκ0 hκ hΔ0 hβL hLt Lp h1 h2 h3
  obtain ⟨Cd', hdiff⟩ := h.toH_53o.hdiff_53m L K xd σ0sq hσ hd hD hxD hLn hK S κ Cs A0 wN Cn
  obtain ⟨cf, Cf, εf, hcf, hεf, hεf0, hfield⟩ := hFld Cs κ hCf hκ A0 wN Cn hwN hCn hd hD hxD hIE
    (P.id1At_of_lprDesign_55f L K xd σ0sq hσ hd (NlBetaAss_52m.slowVar_f0_53c P hb) hK hDes)
  obtain ⟨cK, CK, hcK, htr⟩ := P.nlbeta_htr_rawSet_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ Cs A0 wN Cn hD hxD hK hω
    hcf hεf hεf0 hfield
  obtain ⟨ck, Ck, hck, hkl⟩ := P.nlbeta_KH_52u D2ℓ L K xd σ0sq hσ hb.sub hN hSκ hκ0 hκ Cs A0 wN Cn hd hLn hK hβL hcK
    htr hdiff
  subst hDm
  set Dm := meanDataOfSpan (P.covG_53r D2ℓ w L K xd Δ hΔp σ0sq hσ κ Cs A0 wN Cn) X hX Ac hspan hk with hDmdef
  -- (d3) of the contrasts at `η₀`
  have hbase : UnifQuadApproxOn (Pb (contrCov Dm.C Dm.A Dm.A_inj).toExper (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      (fun n u η y => (contrCov Dm.C Dm.A Dm.A_inj).toExper.L n u η y -
        (contrCov Dm.C Dm.A Dm.A_inj).toExper.L n 0 η y)
      (fun n => (contrCov Dm.C Dm.A Dm.A_inj).toExper.Z n (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      (fun n => (contrCov Dm.C Dm.A Dm.A_inj).toExper.Γ n (contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀)
      {(contrCov Dm.C Dm.A Dm.A_inj).toExper.η₀} :=
    L2Rep.unifQuadApproxOn_contr_base_L4 (C := hcm.cov) Dm.A Dm.A_inj hdv hW rfl hint hdm hLoc hReg hC2'
  -- the nuisance remainder of the contrasts over `H₁`
  have hptA : R53n.CovNuisProbPt_53n (contrCov Dm.C Dm.A Dm.A_inj) H₁ := fun u η hη ε hε =>
    R53n.contrNuisPt_L4_53n Dm hW rfl hc1 hSpec hE hF2 hrm hdmη hEI hr0 hball𝒰 hb.η0mem u (hH₁ hη)
      (fun ε' hε' => hRpt u η (hH₁ hη) ε' hε') ε hε
  have hmemS : ∀ n (z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH)),
      z.1 ∈ P.nearFQ_52m L Δ σ0sq κ Θ' n → Lp z.2 + P.η0 ∈ H →
      (P.ϑ0, P.η0) + P.affUP_53o L Δ n Lp z ∈ Θ' ×ˢ H' := fun n z hz1 hz2 => by
    refine ⟨?_, ?_⟩
    · rw [affUP_fst_53o, P.cpt_toLp_52m]; exact hz1.1.1
    · rw [affUP_snd_53o]; exact hNS.sub hz2
  have hchaosA : CovChaosEqui (contrCov Dm.C Dm.A Dm.A_inj) H := by
    refine covChaosEqui_contr_55b (C := hcm.cov) Dm.A Dm.A_inj hball𝒰 Lp hAP
      (fun n z a b => fderiv ℝ (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        (P.noisyCov L K xd Δ hΔp σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) z)
      (fun n z hz1 hz2 a b => (h.sigEntry_differentiableAt_53o L K xd Δ hΔp σ0sq hσ n Lp a b
        (hmemS n z hz1 hz2)).hasFDerivAt)
      (fun n a b => (h.continuousOn_fderiv_sigEntry_53o L K xd Δ hΔp σ0sq hσ n Lp a b).mono
        fun z hz => hmemS n z hz.1 hz.2)
      (fun n z a b => ?_) hcb hpt
    have e : (fun z : (Fin (q + 1) → ℝ) × EuclideanSpace ℝ (Fin rH) =>
        (P.noisyCov L K xd Δ hΔp σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) a b) =
        fun z => (P.noisyCov L K xd Δ hΔp σ0sq hσ).Sig n (WithLp.toLp 2 z.1) (Lp z.2 + P.η0) b a := by
      funext z
      exact congrFun (congrFun (sig_symm_P2_53o (P.noisyCov L K xd Δ hΔp σ0sq hσ) n (WithLp.toLp 2 z.1)
        (Lp z.2 + P.η0)) b) a
    exact congrArg (fun f => fderiv ℝ f z) e
  have hKA' : CovKEqui (contrCov Dm.C Dm.A Dm.A_inj) H := by
    obtain ⟨B, hB0, hbrη⟩ := h.toH_53o.sig_bracket_eta_53o L K xd Δ hΔp σ0sq hσ
    obtain ⟨c0, C0, hc0, hA1ev⟩ := h1
    refine covKEqui_contr_55b (C := hcm.cov) Dm.A Dm.A_inj hb.Hcpt hb.η0mem (c := c0 * Real.exp (-B))
      (C' := C0 * Real.exp B) (by positivity) (fun T => ?_) hLip
    filter_upwards [hA1ev, hball𝒰 T] with n hA1n hbn z hz x
    have hS1 : P.cpt L Δ n (WithLp.toLp 2 z.1) ∈ Θ' := by
      rw [P.cpt_toLp_52m]; exact (hbn hz.1).1.1
    exact bracket_combine_53o hB0 (hA1n z.1 (hbn hz.1) x) (hbrη n (WithLp.toLp 2 z.1) hS1 z.2 (hNS.sub hz.2) x)
  have hrem : ContrNuisRem (contrCov Dm.C Dm.A Dm.A_inj).toExper H₁ :=
    R53n.contrNuisRem_of_prob_equi_53n _ hb.Hcpt hb.η0mem hH₁ hH₁c hptA hchaosA hKA'
  have hd3A := unifQuadApproxOn_of_base_rem hbase hrem
  have hop : MLEJets.RemlFin.RemlOpCond Dm.C := remlOpCond_of_l2_L4 (C := hcm.cov) hW rfl hdv hLoc hReg
  -- `EigBdd Γₙ(η₀)`
  have hEigB : EigBdd (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) := by
    have hE' := eigBdd_of_euclid hcE (hEig AA)
    have hX' := (CovData.isCovExper_toExper hcm.cov).isGaussianExper
    convert hE' using 2 with n
    have h1 : Dm.C.toExper.Γ n Dm.C.toExper.η₀ = _ := hX'.Γ_eq n
    have h2 : M.Γn n P.η0 = hcm.cov.info n hcm.cov.η₀ := hcm.covLik.Γ_eq n
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [CovData.info_eq]
  -- (K) of the contrasts
  have hkl' : ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c' * ‖u‖ ^ 2 - C' ≤ hcm.cov.klM n u η := by
    refine ⟨ck, Ck, hck, hkl.mono fun n hn u hu η hη => ?_⟩
    have h := hn (WithLp.toLp 2 u) hu η hη
    have hsq : ‖u‖ ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_toLp_53r u) 2
    have : ck * ‖u‖ ^ 2 ≤ ck * ‖WithLp.toLp 2 u‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hck.le
    exact le_trans (by linarith) h
  have hklA : ∃ c' C₀ : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c' * ‖u‖ ^ 2 - C₀ ≤ (contrCov Dm.C Dm.A Dm.A_inj).klM n u η :=
    klM_contr_lower (C := hcm.cov) Dm.A Dm.A_inj hW rfl hint hk hc1 hSpec hnear𝒰 hkl'
  -- `TailHSBody` of the contrasts
  have htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear H₁ :=
    MLEJets.NlBetaW.tailHSBody_monoH_53j (R53f.tailHSBody_contr_of_sigData_53f (C := hcm.cov) Dm.A Dm.A_inj hsig) hH₁
  -- the profile term
  have hdadm : ∃ D' : ℕ → (Fin (q + 1) → ℝ) → P2Vec r → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = Dm.Dpr n :=
    Dm.dAdm_Dpr_ev_L4 hW rfl hc1 hSpec hE hF2 hrm hdmη hEI hr0 hball𝒰 hnear𝒰
  -- contiguity at `η₁ ∈ H₁`
  obtain ⟨η₁, hη₁⟩ := hH₁ne
  have hctg : AsymptoticStats.Contig (Pb Dm.C.toExper η₁) (Pb Dm.C.toExper Dm.C.toExper.η₀) :=
    (P.noisy_mutContig_eta L K xd Δ hΔp σ0sq hσ hD hxD hNS.gt
      (fun ω => hNS.nuisDecay.2 η₁ (hH₁ hη₁) ω)).2
  obtain ⟨Af, κf, an, bn, hAf, hDf, han, hab, heig, heig0, hκf⟩ := hfarD
  -- assembly
  refine ⟨fun ξ G hG Sel hSel => ?_, hEigB⟩
  have hexp := Dm.far_U_c_d3 hUball hH₁ hd3A htail hklA hop hEigB hη₁ hctg hdadm (fun n u hu => hu.1)
    (fun n => (Set.prod_mono subset_rfl hH₁).trans (hAf n)) hDf han hab heig heig0 hκf ξ G hG Sel hSel
  refine ⟨hexp, fun hSm => ?_⟩
  have hη : NuisCondEigen Dm.C Dm.C.η₀ :=
    L2Rep.nuisCondEigen_base_L4 hdv (L2Rep.whitensAt_of_whitensCov hW) rfl hLoc hReg
  refine MeanData.law_of_expand_51t Dm ?_ hEigB ξ hexp hSm
  intro T hT
  exact attainsAt_of_cov (CovData.isCovExper_toExper _) hη.lan hη.hlind
    (fun i j => (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (sub_self _).symm) hT

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK MLEJets.MeanE MLEJets.Bridge.R53r MLEJets.Bridge.R55b
open MLEJets.Bridge.P1ScoreFamily (QuasiUnifK2)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
  {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F (`prop:qureml` with measurement error), general family, general jets** (`supp/remlbvm.tex`
l.16–22, `supp/part1.tex` l.687–694). Hypotheses: those of the ML theorem `nlbeta_c_H1_paper_55f`, i.e. `ass:nlbeta` with
`ass:scorebounds` on `Θ' × H'` (`NlBetaAssH2_53o`), `ass:F`(iii) (`QuNearF3w`), `S`
compact in `(0,∞)` with `σ₀²` interior, `Lₙ = log N_n`, `Kₙ → ∞`, a design in a bounded set
satisfying the hypothesis of `prop:nlorders` or `ass:nlregular` (`NlBetaDesign_55f`); plus regressors `X`
of full rank `r₀` and contrasts `Ac` (range `ker Xᵀ`, rank `Kₙ − r₀`).

For the nuisance maximised over `H` (`H₁ = H`) or held at any `η* ∈ H` (`H₁ = {η*}`), every `ξ`, REML and profile likelihood,
and every maximiser over `Θ × H₁ × S`: `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(η₀)(y − Xξ) + o_P(1)` under `P_ξ` and, for a measurable
`ϑ`-component, `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ`; both in the logarithmic noise coordinate
(`RemlStmt_53r`) and in the paper's linear one (`RemlLinStmt_55b`). -/
theorem nlbeta_reml_jointH_paper_55f (hd : 1 ≤ d) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
      RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq Θ S) H₁ ∧
      RemlLinStmt_55b Dm (P.natΔ L K xd σ0sq) σ0sq (P.remlU_55b L K xd σ0sq Θ S) H₁ := by
  intro Dm H₁ hH₁
  have hH₁' : IsClosed H₁ ∧ H₁ ⊆ H ∧ H₁.Nonempty := by
    rcases hH₁ with rfl | ⟨ηs, hηs, rfl⟩
    · exact ⟨h.base.Hcpt.isClosed, subset_rfl, ⟨P.η0, h.base.η0mem⟩⟩
    · exact ⟨isClosed_singleton, singleton_subset_iff.2 hηs, singleton_nonempty _⟩
  obtain ⟨κ0, hSκ⟩ := exists_logBound_55b hSc hSpos hσ
  have hxD := hQ.mem_55f
  have hDes := hQ.lpr_55f hd P.dim_lt hK
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h.base hF3 hσ hd hLn hD hxD hDes hK
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_reml_core_55f D2ℓ L K xd σ0sq hσ h hF3 hS hSκ hLn hK
  obtain ⟨hst, hEig⟩ := hmain Cs0 (κ0 + 1) le_rfl (by linarith) (P2Atoms.triv (q + 1) r K) (fun _ => 0) 0
    (fun _ => le_rfl) le_rfl hd hD hxD hIE hDes
    hH₁'.1 hH₁'.2.1 hH₁'.2.2 X hX Ac hspan hk rfl
  have hst' : RemlStmt_53r Dm (P.remlU_55b L K xd σ0sq Θ S) H₁ := hst
  exact ⟨hst', remlLin_of_remlStmt_55b Dm _ hσ (fun n => P.natΔ_pos L K xd σ0sq n _)
    (P.natΔ_noise L K xd σ0sq hσ hd hD hxD (P2Atoms.triv (q + 1) r K) hK).2 hEig hst'⟩

/-- **`cor:reml` clause F, profile likelihood, general family, general jets** (`H₁ = H` or `{η*}`, every `ξ`, linear
`σ_ε²`; hypotheses of `nlbeta_reml_jointH_paper_55f`). -/
theorem nlbeta_prof_jointH_paper_55f (hd : 1 ≤ d) (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSpos : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
      ProfLinStmt_55b (meanDataOfSpan (P.remlCov_55b L K xd σ0sq hσ) X hX Ac hspan hk) (P.natΔ L K xd σ0sq) σ0sq
        (P.remlU_55b L K xd σ0sq Θ S) H₁ := fun H₁ hH₁ ξ Sel hSel =>
  (P.nlbeta_reml_jointH_paper_55f L K xd σ0sq hσ hd h hF3 hSc hSpos hS hLn hK hD hQ X hX Ac hspan hk H₁ hH₁).2
    ξ _ (Set.mem_insert_of_mem _ rfl) Sel hSel

end NlBetaFamily

end MLEJets.NlBeta
