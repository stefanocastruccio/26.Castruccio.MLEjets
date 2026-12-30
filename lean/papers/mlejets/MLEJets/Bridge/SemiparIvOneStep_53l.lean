import MLEJets.Bridge.SemiparIvLaw_53l
import MLEJets.Bridge.L2ScoreUnifL4
import MLEJets.Bridge.L2NuisBaseL4
import MLEJets.Bridge.P2InfoUnifL4
import MLEJets.DeriveP23Score
import MLEJets.DeriveScoreWithinCore
import MLEJets.GaussianB

/-!
# `thm:semipar` branch (iv)(c): the one-step estimator of the working family under `f_⋆`

`prop:nlbeta`(b) for a general `NlBetaFamily` has no one-step statement in the library (only `affModelK`). Here:

* **`nlbeta_onestep_gen_53l`**: `prop:nlbeta`(b), one-step part, at `η* = η₀`, for a GENERAL `NlBetaFamily` and any
  norming with the rates, (V3) orders and eigenvalue bounds: `UnifScoreApprox` (`L2Rep.scoreUnifHS_L4` on
  `noisyRepB_52m`, `C²` of the symbol by `repG_hC2_52m`), `InfoUnif` (`infoUnif_of_l2Rep_L4`) and
  `p2_expand_oneStep_of_unif`;
* `P2GaussCovData.op_stage_transfer_53l`, `P2GaussCovData.admissibleI_stage_transfer_53l`: `O_P(1)` and
  admissibility of stage statistics move along contiguous stage laws;
* **`semipar_iv_onestep_J_53l`** / **`semipar_iv_onestep_53l`**: the one-step estimator of the WORKING family
  (nuisance held at `η₀`, working score and norming), pilot `O_P(1)` and `Î` admissible UNDER THE TRUTH `f_⋆`,
  computed from the stage data: `Tₙ = Γₙ⁻¹Zₙ + o_P(1)` and `Tₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)` under `f_⋆`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P2GaussCovData

open MeasureTheory Filter Topology GaussianLean.Skeleton
open scoped ENNReal

variable {q r : ℕ} (D : P2GaussCovData q r) (A : P2Atoms q r D.N)

/-- **`O_P(1)` transfer for stage statistics** between two nuisance values under contiguity of the stage laws
(Le Cam's first lemma for tightness; the P2 version of `P3CovData.op_stage_transfer`). -/
theorem op_stage_transfer_53l {η₁ η₂ : P2Vec r}
    (hc : P2Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {X : ℕ → D.Ω → P2Vec q} (hX : D.IsStageStat X) (h : P2OP ((D.toModel A).QM η₁) X) :
    P2OP ((D.toModel A).QM η₂) X := by
  by_contra hne
  unfold P2OP at hne
  push Not at hne
  obtain ⟨ε, hε, hK⟩ := hne
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently
    (P := fun k n => ENNReal.ofReal ε < (D.toModel A).QM η₂ {ω | (k : ℝ) < ‖X n ω‖}) (fun k => hK k)
  set Ev : ℕ → Set D.Ω := fun n => {ω | ∃ k, φ k = n ∧ (k : ℝ) < ‖X n ω‖} with hEvdef
  have hEv : D.IsStageSet Ev := fun n ω ω' hω => by simp only [Ev, Set.mem_ofPred_eq, hX n ω ω' hω]
  have h1 : Tendsto (fun n => (D.toModel A).QM η₁ (Ev n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨ε', -, hε'0, hε'δ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hε'pos : 0 < ε' := ENNReal.ofReal_pos.1 hε'0
    obtain ⟨K, hKev⟩ := h ε' hε'pos
    filter_upwards [hKev, eventually_ge_atTop (φ ⌈K⌉₊)] with n hn hn2
    refine le_trans (measure_mono ?_) (hn.trans hε'δ.le)
    rintro ω ⟨k, rfl, hk⟩
    have hk' : ⌈K⌉₊ ≤ k := hφ.le_iff_le.1 hn2
    exact lt_of_le_of_lt ((Nat.le_ceil K).trans (by exact_mod_cast hk')) hk
  have h2 := D.tendsto_stage_transfer' A hc hEv h1
  have h3 : ∀ k, ENNReal.ofReal ε < (D.toModel A).QM η₂ (Ev (φ k)) := fun k =>
    (hφP k).trans_le (measure_mono fun ω hω => ⟨k, rfl, hω⟩)
  have h4 := (h2.comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε from ENNReal.ofReal_pos.2 hε))
  obtain ⟨k, hk⟩ := h4.exists
  exact absurd (h3 k) (not_lt.2 hk.le)

/-- **Convergence in measure to `0` of a real stage statistic transfers along contiguous stage laws.** -/
theorem tim_stage_transfer_53l {η₁ η₂ : P2Vec r}
    (hc : P2Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {X : ℕ → D.Ω → ℝ} (hX : D.IsStageStat X)
    (h : TendstoInMeasure ((D.toModel A).QM η₁) X atTop 0) :
    TendstoInMeasure ((D.toModel A).QM η₂) X atTop 0 := fun ε hε =>
  D.tendsto_stage_transfer' A hc (Ev := fun n => {ω | ε ≤ edist (X n ω) ((0 : D.Ω → ℝ) ω)})
    (fun n ω ω' hω => by simp only [Set.mem_ofPred_eq, hX n ω ω' hω, Pi.zero_apply]) (h ε hε)

end MLEJets.Bridge.P2GaussCovData

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 3200000 in
/-- **`prop:nlbeta`(b), one-step part, at `η* = η₀`, for a general `NlBetaFamily`** (any norming `Δ` with the rates,
the noise rate, the (V3) orders and eigenvalue bounds of `Γₙ`): every one-step estimator with an `O_P(1)` pilot and
an admissible `Î` expands efficiently under `P_{ϑ₀,η₀}`. -/
theorem nlbeta_onestep_gen_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {Cnz : ℝ} (hnz : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hω : P.V3Orders_53l L K σ0sq γ Δ)
    (A : P2Atoms (q + 1) r K) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {cE CE : ℝ} (hcE : 0 < cE)
    (hEig : ∀ᶠ n in atTop, P2EigIn (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Γn n P.η0) cE CE)
    (calU : ℕ → Set (P2Vec (q + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (hut : P2OP (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).QM P.η0) ut)
    (hadm : ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).AdmissibleI P.η0 ut Ihat)
    (hT : ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).IsOneStep P.η0 calU ut Ihat T) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Expand T P.η0 := by
  set C' := P.noisyCov L K xd Δ hΔ σ0sq hσ with hC'
  have hc := C'.isCovModel A
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    Δ hΔ σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hN hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  set Rg := P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ 1 Cs with hRg
  have hdv : hc.cov.IsDeriv := C'.covData_isDeriv
  have hW : Rg.WhitensAt hc.cov.Sig _ :=
    L2Rep.whitensAt_of_whitensCov (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
      (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) σ0sq 1 n a z)))
  have hη : NuisCondEigen hc.cov Rg.η₀ := L2Rep.nuisCondEigen_base_L4 hdv hW rfl hloc hreg
  have hc1 : ∀ i j, Tendsto (fun n => hc.cov.info n Rg.η₀ i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self (hc.cov.info n hc.cov.η₀ i j)).symm
  have hη0H' : P.η0 ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.mem
  have hC2 := fun T => P.repG_hC2_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ 1 Cs
    h.isOpen' h.ϑ0_mem_52m (fun θ hθ ω a => h.D2 θ hθ P.η0 hη0H' ω a) (fun ω a => h.D2cont P.η0 hη0H' ω a)
    hΔ0 hβL T
  have hDeq : p2CovD (C'.toModel A) (fun n u => C'.Sig n u C'.η0) (fun n b => C'.dSig n C'.η0 b) =
      fun n b => hc.cov.Dw n hc.cov.η₀ b := by
    funext n b
    simp only [p2CovD, CovData.Dw, CovData.wh]
    show C'.Δ n b • (invSqrt (C'.Sig n 0 C'.η0) * C'.dSig n C'.η0 b * (invSqrt (C'.Sig n 0 C'.η0))ᵀ) =
      invSqrt (C'.Sig n (WithLp.toLp 2 0) C'.η0) * (C'.Δ n b • C'.dSig n C'.η0 b) *
        (invSqrt (C'.Sig n (WithLp.toLp 2 0) C'.η0))ᵀ
    rw [WithLp.toLp_zero, Matrix.mul_smul, Matrix.smul_mul]
  have hscore := P2Model.ScoreCubeWithin.unifScoreApprox hc.toP2IsCovAt.isGaussian
    (p2ScoreCubeWithin_of_exper hc hDeq
      (L2Rep.scoreUnifHS_L4 hc.cov.isCovExper_toExper hdv hW hloc hreg hC2 hη hc1).toWithin)
  have hinfo := hc.infoUnif_of_l2Rep_L4 hdv hW rfl hloc hreg
  exact P2Model.p2_expand_oneStep_of_unif hc.toP2IsCovAt.isGaussian hcE hEig hscore hinfo hballs hut hadm hT

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

set_option maxHeartbeats 1600000 in
/-- **`thm:semipar`(iv)(c), the one-step estimator of the WORKING family under `f_⋆`, general jets**: nuisance held
at `η₀`, working score, information and natural norming; the pilot `ũₙ` is `O_P(1)` and `Î` is admissible (for the
working information) UNDER THE TRUTH `f_⋆`; `ũₙ`, `Î`, `Tₙ` are computed from the stage data. Then, under `f_⋆`,
`Tₙ = Γₙ⁻¹Zₙ + o_P(1)` (working `Γₙ`, `Zₙ`) and `Tₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)`. Inputs: the working package,
`ass:infoeps` of the working family, the gradient bound of `h_⋆`, locations in a bounded set. -/
theorem semipar_iv_onestep_J_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (calU : ℕ → Set (P2Vec (q + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (huts : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat ut)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Ihat)
    (hTs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat T)
    (hut : P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)) ut)
    (hadm : ∀ i j, TendstoInMeasure
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n)
        (Ihat n ω - ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Info n
          (ut n ω) P.η0) i j) atTop 0)
    (hT : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsOneStep
      P.η0 calU ut Ihat T) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => T n ω -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => T n ω -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 := by
  set Ma := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
    A0 with hMa
  set Mw := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw with hMw
  set Dg := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss
    with hDg
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.gt
  have hcon := P.augW_mutContig_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 hγ' hD hxD
  have eQ : Mw.QM P.η0 = Ma.QM (augJ P.η0 0) :=
    (P.augW_QM_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 Aw P.η0).symm
  -- the pilot and `Î` under the working truth
  have hutw : P2OP (Mw.QM P.η0) ut := by
    rw [eQ]; exact Dg.op_stage_transfer_53l A0 hcon.1 huts hut
  have hadmw : Mw.AdmissibleI P.η0 ut Ihat := by
    intro i j
    rw [show Mw.QM Mw.η0 = Ma.QM (augJ P.η0 0) from eQ]
    refine Dg.tim_stage_transfer_53l A0 hcon.1 (fun n ω ω' hω => ?_) (hadm i j)
    show P2norm (P.natΔ L K xd σ0sq n) (Ihat n ω - Mw.Info n (ut n ω) P.η0) i j =
      P2norm (P.natΔ L K xd σ0sq n) (Ihat n ω' - Mw.Info n (ut n ω') P.η0) i j
    rw [hIs n ω ω' hω, huts n ω ω' hω]
  have hExp := P.nlbeta_onestep_gen_53l L K xd σ0sq hσ D2ℓ h hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
    hΔ0 hβL hnz hω Aw hD hxD hcE (hEig Aw) calU hballs ut Ihat T hutw hadmw hT
  -- transfer of the expansion to `f_⋆`
  have h1 : TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => T n ω - P2act (Mw.Γn n P.η0)⁻¹ (Mw.Z n P.η0 ω)) atTop 0 := by
    unfold P2Model.Expand at hExp
    rw [tendstoInMeasure_zero_iff_convP_norm] at hExp
    have hZ0 := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.isStageStat_score
      Aw (fun _ => 0) P.η0
    rw [eQ] at hExp
    refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ?_
    exact Dg.convP_stage_transfer' A0 hcon.2
      (X := fun n ω => ‖T n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.Z n Mw.η0 ω)‖)
      (fun n ω ω' hω => by
        show ‖T n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.score n 0 P.η0 ω)‖ =
          ‖T n ω' - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.score n 0 P.η0 ω')‖
        rw [hTs n ω ω' hω]
        exact congrArg (fun z => ‖T n ω' - P2act (Mw.Γn n Mw.η0)⁻¹ z‖) (hZ0 n ω ω' hω)) hExp
  have hSt := P.augW_stab_53l L K xd hs hγ σ0sq hσ D2ℓ h hCg hg hLn hK hIE A0 hd hD hxD
  exact ⟨h1, P.star_of_working_53l hs hγ L K xd σ0sq hσ A0 Aw T hSt hcE (hEig Aw) h1⟩

/-- **`thm:semipar`(iv)(c), the one-step estimator of the WORKING family under `f_⋆`, `(τ,β)` jets**: as
`semipar_iv_onestep_J_53l`, with `ass:infoeps` of the working family derived (quasi-uniform design). -/
theorem semipar_iv_onestep_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (calU : ℕ → Set (P2Vec (q + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (huts : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat ut)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Ihat)
    (hTs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat T)
    (hut : P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)) ut)
    (hadm : ∀ i j, TendstoInMeasure
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n)
        (Ihat n ω - ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Info n
          (ut n ω) P.η0) i j) atTop 0)
    (hT : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsOneStep
      P.η0 calU ut Ihat T) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => T n ω -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => T n ω -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 :=
  P.semipar_iv_onestep_J_53l L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h hF3 h2 hLn hK Aw hd hD hxD hD₂ m hmd hβm hm hCh hfill)
    A0 Aw hd hD hxD calU hballs ut Ihat T huts hIs hTs hut hadm hT

end NlBetaFamily

end MLEJets.NlBeta
