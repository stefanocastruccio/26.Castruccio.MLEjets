import MLEJets.Bridge.NlBetaCSub_55a
import MLEJets.Bridge.SemiparIvOneStepLin_53p
import MLEJets.Bridge.SemiparIvMinimax_53p
import MLEJets.Bridge.NlBetaRptLan_53v
import MLEJets.Bridge.P2CNuisMLExistH_52c

/-!
# `prop:nlbeta`(b) for a general family, and efficiency in the paper's coordinates at every `η ∈ H`

Paper: `supp/part2.tex` `prop:nlbeta`(b) (l.571): "the conclusions of `thm:efficiency`(a), and of its part (b) on the
one-step estimator, hold, with the local asymptotic normality for `ϑᶜ` and `σ_ε²` with `Γₙ` and the stability in the
nuisance on which they rest (`thm:lk-main`(a), (c1)–(c3))"; `sections/efficiency.tex` (`thm:efficiency`).

All results are for a general `NlBetaFamily` under `NlBetaAss_52m` and `ass:infoeps` (`NlBetaInfoEps_52u`, derived in
`NlBetaInfoEpsPaper_55a` on both design classes), locations in a bounded set, natural norming
`Δₙ = diag(Iₙ)^{-1/2}`, any atoms:

* **`nlbeta_lan_stab_55a`**: at every `η ∈ H`: LAN at `(ϑ₀,η)`; `Γₙ(η) − Γₙ → 0`; `Zₙ(η) − Zₙ → 0` under `P₀` and under
  `P_{ϑ₀,η}`; mutual contiguity; and the eigenvalues of `Γₙ` in `[c,C]`;
* **`nlbeta_lamMin_eta_55a`**: the local asymptotic minimax bound (`LamMinimaxAt`) at every `η ∈ H`;
* **`EffAt_55a`**: efficiency under `P_{ϑ₀,η}` of an estimator `Tₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` written in the paper's local
  coordinate (noise variance LINEAR): `Tₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` and, for measurable `Tₙ`, `Tₙ ⇒ N(0,Γ⁻¹)` along every
  subsequence with `Γₙ → Γ ≻ 0` (`eq:clt`);
* **`eff_of_expand_55a`**: an expansion `Expand û η` of the model coordinate gives `EffAt` of `linU û`, the paper's
  coordinate; `eff_all_of_expand_55a`: for a stage statistic, `Expand û η₀` gives this at EVERY `η ∈ H`;
* **`nlbeta_onestep_lin_55a`**: the paper's one-step estimator (pilot, score and information in the paper's
  coordinate, no guard), nuisance held at ANY `η* ∈ H`, any `O_P(1)` pilot and admissible `Î`: efficient under
  `P_{ϑ₀,η}` for every `η ∈ H`; **`nlbeta_onestep_exact_55a`**: with `Î` the exact information at `(ṽ,η*)`, as in
  `thm:efficiency`(b), no admissibility input;
* **`nlbeta_exists_isMax_55a`**: a maximiser over `Θ × H₁ × S` that is a statistic of the data exists, for compact
  nonempty `H₁ ⊆ H` ("one exists when this set is compact, as the likelihood is continuous").
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy ProbabilityTheory
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped ENNReal Matrix

variable {d : ℕ}

/-- **An efficient estimator sequence under `P_{ϑ₀,η}`** (`eq:clt`): the expansion around `Γₙ⁻¹Zₙ(η)`,
`Γₙ = Γₙ(η₀)`, and the limit law `N(0,Γ⁻¹)` along every subsequence on which `Γₙ → Γ` nonsingular (for measurable
`Tₙ`). -/
def EffOn_55a {q r : ℕ} (M : P2Model q r) (T : ℕ → M.Ω → P2Vec q) (η : P2Vec r) : Prop :=
  TendstoInMeasure (M.QM η) (fun n ω => T n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n η ω)) atTop 0 ∧
  ((∀ n, AEMeasurable (T n) (M.QM η)) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
    Tendsto (fun k => M.Γn (φ k) M.η0) atTop (𝓝 Γ) → Γ.PosDef →
    TendstoInDistribution (fun k => T (φ k)) atTop id (fun _ => M.QM η) (multivariateGaussian 0 Γ⁻¹))

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- The noisy Gaussian model of `prop:nlbeta` in centred coordinates, natural norming `Δₙ = diag(Iₙ)^{-1/2}`. -/
abbrev nlModel_55a (A : P2Atoms (q + 1) r K) : P2Model (q + 1) r :=
  (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A

/-- **LAN and the stability in the nuisance** (`thm:lk-main`(a), (c1)–(c4)) at every `η ∈ H`, with the eigenvalue
bounds of `Γₙ` (see the module docstring). -/
theorem nlbeta_lan_stab_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    (∃ cE : ℝ, 0 < cE ∧ ∀ᶠ n in atTop, P2EigIn (M.Γn n P.η0) cE ((q + 1 : ℕ) : ℝ)) ∧
    ∀ η ∈ H, M.LAN η ∧
      Tendsto (fun n => M.Γn n η - M.Γn n P.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM P.η0) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0 ∧
      P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 P.η0) ∧
      TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0 := by
  intro M
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  exact ⟨⟨cE, hcE, hEig A⟩, fun η hη =>
    ⟨P.lan_eta_53v L K xd σ0sq hσ D2ℓ h hLn hK _ _ hΔ0 hβL hnz hω A hD hxD hη,
      P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ h hLn hK A hd hD hxD one_pos hΔj hβL hω hη⟩⟩

set_option maxHeartbeats 3200000 in
/-- **The local asymptotic minimax bound at `(ϑ₀,η)` for every `η ∈ H`** (`thm:efficiency`(a), smoothness unknown,
"whatever the value of the nuisance"). -/
theorem nlbeta_lamMin_eta_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {η : P2Vec r} (hη : η ∈ H) :
    LamMinimaxAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper η := by
  set A : P2Atoms (q + 1) r K := P2Atoms.triv (q + 1) r K
  set Δ := P.natΔ L K xd σ0sq
  have hΔ : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  -- the family rebased at `η`, same norming
  obtain ⟨Cη, RH, hnb⟩ := h.nuis
  have hηH' : η ∈ H' := hnb.sub hη
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  set Ps := NlBetaAss_52m.rebaseFam_52m P h η hηH' with hPs
  have hNs : Ps.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R (C + Real.log 2) (2 * BH) :=
    P.rebase_quNearF_52m η h.c_pos _ _ _ hN hη
  have hN2P := h.quNearF2log_52m
  have hN2 : Ps.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) (C + Real.log 2) D2ℓ :=
    ⟨hN2P.D2, hN2P.F2⟩
  have hωs : Ps.V3Orders_53l L K σ0sq γ Δ :=
    P.rebase_V3Orders_53v L K σ0sq hσ η h.c_pos _ _ _ (B := BH)
      (fun ω => (abs_le.1 (hN.nuis η hη ω)).2) γ Δ hω
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m Ps.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := Ps.band_props_52m L Δ hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := Ps.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    Δ hΔ σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hωs hnz
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) (2 * BH)) 1 with hCsdef
  have hloc := Ps.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hNs hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := Ps.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  have hmin : LamMinimaxAt (Ps.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper
      (Ps.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper.η₀ := by
    refine lamMin_of_rep_53p _ A (Ps.noisyBase L K xd Δ hΔ σ0sq hσ) _ rfl
      (Ps.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ _ _ _) (fun n a => ?_)
      (fun n a => (Ps.noisyDF_meas_int L Δ n Ps.η0 a).1)
      (fun n a => (Ps.noisyDF_meas_int L Δ n Ps.η0 a).2) hloc hreg
    simp only [L2Rep.D]
    congr 1
    funext z
    exact Ps.noisyDrB_zero_52m L K xd Δ hΔ σ0sq hσ n a z
  exact hmin

/-- **Efficiency under `P_{ϑ₀,η}`** of an estimator given by its local parameter `Tₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` in the paper's
coordinate (`ϑ = (ϑᶜ, σ_ε²)`, noise variance linear): `EffOn_55a` for the noisy model. -/
def EffAt_55a (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (η : P2Vec r) : Prop :=
  EffOn_55a (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)) T η

/-- `Γₙ⁻¹Zₙ(η₀) = O_P(1)` under `P₀`. -/
theorem centre_op_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    P2OP (M.QM P.η0) (fun n ω => P2act (M.Γn n P.η0)⁻¹ (M.Z n P.η0 ω)) := by
  intro M
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨-, -, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hG : M.IsGaussian _ _ _ := (P2GaussCovData.isCovAt_toModel
    (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss A).isGaussian
  have hBinf := hG.bddP_Z (C := ((q + 1 : ℕ) : ℝ))
    ((hEig A).mono fun n hn b => MLEJets.NlBetaW.diag_le_of_P2EigIn' hn b)
  refine P2OP_of_bddP_53p (((AsymptoticStats.BddP.const (P := fun _ => M.QM M.η0)
      (c := fun _ => cE⁻¹ * Real.sqrt ((q + 1 : ℕ) : ℝ)) (cE⁻¹ * Real.sqrt ((q + 1 : ℕ) : ℝ))
      (fun n => le_of_eq (abs_of_nonneg (by positivity)))).mul hBinf).of_abs_le_ae
      ((hEig A).mono fun n hn => ae_of_all _ fun ω => ?_))
  rw [abs_norm, abs_mul, abs_of_nonneg (by positivity), abs_norm]
  calc ‖P2act (M.Γn n P.η0)⁻¹ (M.Z n P.η0 ω)‖ ≤ cE⁻¹ * ‖M.Z n P.η0 ω‖ := P2_inv_bound hcE hn _
    _ ≤ cE⁻¹ * (Real.sqrt ((q + 1 : ℕ) : ℝ) * ‖WithLp.ofLp (M.Z n P.η0 ω)‖) :=
        mul_le_mul_of_nonneg_left (MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp _) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

lemma tim_self_55a {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] (X : ℕ → Ω → E) :
    TendstoInMeasure μ (fun n ω => X n ω - X n ω) atTop 0 := by
  intro ε hε
  have he : ∀ n : ℕ, {ω : Ω | ε ≤ edist (X n ω - X n ω) ((0 : Ω → E) ω)} = ∅ := fun n => by
    ext ω
    simp only [sub_self, Pi.zero_apply, edist_self, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hε
  simp only [he, measure_empty]
  exact tendsto_const_nhds

/-- `x` within `o_P(1)` of `y`, `y` of `z`: `x` within `o_P(1)` of `z`. -/
lemma tim_trans_55a {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {X Y Z : ℕ → Ω → P2Vec m}
    (h1 : TendstoInMeasure μ (fun n ω => X n ω - Y n ω) atTop 0)
    (h2 : TendstoInMeasure μ (fun n ω => Y n ω - Z n ω) atTop 0) :
    TendstoInMeasure μ (fun n ω => X n ω - Z n ω) atTop 0 := by
  have h := ((tendstoInMeasure_zero_iff_convP_norm _ _).1 h1).add ((tendstoInMeasure_zero_iff_convP_norm _ _).1 h2)
  refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 (h.of_abs_le fun n ω => ?_)
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  calc ‖X n ω - Z n ω‖ = ‖(X n ω - Y n ω) + (Y n ω - Z n ω)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

/-- `Γₙ⁻¹Zₙ(η) − Γₙ⁻¹Zₙ(η₀) → 0` when `Zₙ(η) − Zₙ(η₀) → 0`. -/
lemma tim_act_55a {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {G : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {cE CE : ℝ} (hcE : 0 < cE) (hG : ∀ᶠ n in atTop, P2EigIn (G n) cE CE) {X Y : ℕ → Ω → P2Vec m}
    (h : TendstoInMeasure μ (fun n ω => X n ω - Y n ω) atTop 0) :
    TendstoInMeasure μ (fun n ω => P2act (G n)⁻¹ (X n ω) - P2act (G n)⁻¹ (Y n ω)) atTop 0 := by
  have h' := ((tendstoInMeasure_zero_iff_convP_norm _ _).1 h).const_mul cE⁻¹
  refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 (h'.of_abs_le_ae (hG.mono fun n hn => ae_of_all _ fun ω => ?_))
  rw [abs_norm, ← map_sub]
  exact (P2_inv_bound hcE hn _).trans (le_abs_self _)

set_option maxHeartbeats 1600000 in
/-- **From an expansion in the paper's coordinate to `EffAt`** (LAN at `η`, (c1)). -/
theorem effAt_of_tim_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {η : P2Vec r} (hη : η ∈ H)
    {T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)}
    (hT : TendstoInMeasure ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM η)
      (fun n ω => T n ω - P2act ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Γn n P.η0)⁻¹
        ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Z n η ω)) atTop 0) :
    P.EffAt_55a L K xd σ0sq hσ T η := by
  refine ⟨hT, fun hm φ Γ hφ hΓ hpd => ?_⟩
  obtain ⟨-, hst⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE (P2Atoms.triv (q + 1) r K) hd hD hxD
  obtain ⟨hLAN, hΓη, -⟩ := hst η hη
  have hΓ' : Tendsto (fun k => (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Γn (φ k) η) atTop (𝓝 Γ) := by
    have := (hΓη.comp hφ.tendsto_atTop).add hΓ
    rw [zero_add] at this
    exact this.congr fun k => sub_add_cancel _ _
  exact P2_asN_of_expansion ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM η) _ (fun k => T (φ k))
    (fun k => (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Γn (φ k) P.η0) Γ (hLAN.2 φ Γ hφ hΓ') hΓ hpd
    (hT.comp hφ.tendsto_atTop) (fun k => hm (φ k))

set_option maxHeartbeats 1600000 in
/-- **Efficiency in the paper's coordinate from the expansion of the model coordinate**, at one `η ∈ H`. -/
theorem eff_of_expand_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {η : P2Vec r} (hη : η ∈ H)
    {uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)} (hE : (P.nlModel_55a L K xd σ0sq hσ A).Expand uh η) :
    P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) η := by
  set A1 := P2Atoms.triv (q + 1) r K
  have hE1 : (P.nlModel_55a L K xd σ0sq hσ A1).Expand uh η := hE
  obtain ⟨⟨cE, hcE, hEig⟩, hst⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE A1 hd hD hxD
  obtain ⟨-, -, -, hcon, hZ⟩ := hst η hη
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A1 hK
  -- the centre at `η₀` is `O_P(1)` under `P_η`
  have hop0 := P.centre_op_55a L K xd σ0sq hσ h hLn hK hIE A1 hd
  set G := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss
  have hZst := G.isStageStat_score A1 (fun _ => 0) P.η0
  have hop : P2OP ((P.nlModel_55a L K xd σ0sq hσ A1).QM η) (fun n ω => P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n P.η0)⁻¹ ((P.nlModel_55a L K xd σ0sq hσ A1).Z n P.η0 ω)) :=
    G.op_stage_transfer_53l A1 hcon.2 (fun n ω ω' hω => congrArg _ (hZst n ω ω' hω)) hop0
  have hact := tim_act_55a hcE hEig hZ
  have h1 := tim_trans_55a hE1 hact
  have h2 := tim_linU_53p (P.natΔ L K xd σ0sq) hσ (fun n => P.natΔ_pos L K xd σ0sq n (Fin.last q)) hnz.2 h1 hop
  have hact' : TendstoInMeasure ((P.nlModel_55a L K xd σ0sq hσ A1).QM η) (fun n ω => P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n P.η0)⁻¹ ((P.nlModel_55a L K xd σ0sq hσ A1).Z n P.η0 ω) -
      P2act ((P.nlModel_55a L K xd σ0sq hσ A1).Γn n P.η0)⁻¹ ((P.nlModel_55a L K xd σ0sq hσ A1).Z n η ω)) atTop 0 := by
    refine (tendstoInMeasure_zero_iff_convP_norm _ _).2
      (((tendstoInMeasure_zero_iff_convP_norm _ _).1 hact).of_abs_le fun n ω => ?_)
    rw [abs_norm, abs_norm, norm_sub_rev]
  exact P.effAt_of_tim_55a L K xd σ0sq hσ h hLn hK hIE hd hD hxD hη (tim_trans_55a h2 hact')

/-- An efficient expansion at the truth of a statistic of the data holds at every `(ϑ₀,η)`, `η ∈ H` ((c2), (c3)). -/
theorem expand_eta_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)}
    (hs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh)
    (hE : (P.nlModel_55a L K xd σ0sq hσ A).Expand uh P.η0) {η : P2Vec r} (hη : η ∈ H) : (P.nlModel_55a L K xd σ0sq hσ A).Expand uh η := by
  obtain ⟨⟨cE, hcE, hEig⟩, hst⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE A hd hD hxD
  obtain ⟨-, -, -, hcon, hZ⟩ := hst η hη
  exact (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.expand_transfer_stat A
    hcon.2 hZ (K := cE⁻¹) (hEig.mono fun n hn v => P2_inv_bound hcE hn v) hs hE

/-- **Efficiency in the paper's coordinate at EVERY `η ∈ H`** for a statistic of the data that expands at the truth. -/
theorem eff_all_of_expand_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)}
    (hs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh)
    (hE : (P.nlModel_55a L K xd σ0sq hσ A).Expand uh P.η0) {η : P2Vec r} (hη : η ∈ H) :
    P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) η :=
  P.eff_of_expand_55a L K xd σ0sq hσ h hLn hK hIE A hd hD hxD hη
    (P.expand_eta_55a L K xd σ0sq hσ h hLn hK hIE A hd hD hxD hs hE hη)

/-- **The paper's one-step estimator** in local coordinates `Δₙ⁻¹(ϑ − ϑ₀)` (noise variance linear):
`ṽ + (ΔÎΔ)⁻¹Δ∇ℓₙ(ṽ,η*)`, pilot `ṽ`, raw information estimate `Î` (`hasDerivAt_linG_ray_53p`: the score of
`v ↦ Lₙ(noisyLinG v, η*)`). No guard. -/
def oneStep_55a (ηs : P2Vec r) (vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Il : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω =>
  oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
    ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).score n (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω)

/-- The exact information at `(ϑ,η*)` in the paper's coordinate, `ϑ` of local coordinate `v`:
`diag(k)⁻¹Iₙ(noisyLinG v,η*)diag(k)⁻¹`, `k = ∂v/∂u` (chain rule). -/
def infoLin_55a (ηs : P2Vec r) (n : ℕ) (v : P2Vec (q + 1)) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun i j => (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp v) i)⁻¹ *
    (P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).Info n (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n v) ηs i j *
    (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp v) j)⁻¹

set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(b), the paper's one-step estimator, general family**: nuisance held at ANY `η* ∈ H`, pilot
`O_P(1)` under `P₀`, `Î` admissible (`Δₙ{Î − Iₙ(ṽ,η*)}Δₙ → 0` in `P₀`-probability, paper's coordinate), both
statistics of the data. Then it is efficient under `P_{ϑ₀,η}` for EVERY `η ∈ H`. -/
theorem nlbeta_onestep_lin_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (ηs : P2Vec r) (hηs : ηs ∈ H)
    (vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Il : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (hvs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Il)
    (hvt : P2OP ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM P.η0) vt)
    (hadm : ∀ i j, TendstoInMeasure ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM P.η0)
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n) (Il n ω) i j -
        P2norm (P.natΔ L K xd σ0sq n) (P.infoLin_55a L K xd σ0sq hσ ηs n (vt n ω)) i j) atTop 0) :
    ∀ η ∈ H, P.EffAt_55a L K xd σ0sq hσ (P.oneStep_55a L K xd σ0sq hσ ηs vt Il) η := by
  set Aw := P2Atoms.triv (q + 1) r K with hAw
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  set Dw := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toGauss with hDw
  set Mw := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toModel Aw with hMw
  set μ := Mw.QM P.η0 with hμ
  replace hadm : ∀ i j, TendstoInMeasure μ (fun n ω => P2norm (Δ n) (Il n ω) i j -
        (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) i)⁻¹ *
          P2norm (Δ n) (Mw.Info n (linGP_53p Δ σ0sq n (vt n ω)) ηs) i j *
          (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) j)⁻¹) atTop 0 := fun i j => by
    refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) (hadm i j)
    simp only [P2norm_apply, infoLin_55a, Matrix.of_apply]
    ring
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔl : ∀ n, 0 < Δ n (Fin.last q) := fun n => hΔp n _
  -- the log-chart pilot, information estimate and one-step
  set ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω => linGP_53p Δ σ0sq n (vt n ω) with hutdef
  set kk : ℕ → (∀ n, Fin (K n) → ℝ) → Fin (q + 1) → ℝ := fun n ω => kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω))
    with hkk
  set Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
    fun n ω => Matrix.diagonal (kk n ω) * Il n ω * Matrix.diagonal (kk n ω) with hIhat
  classical
  set T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω =>
    if ut n ω ∈ (fun _ : ℕ => (Set.univ : Set (P2Vec (q + 1)))) n ∧ (Ihat n ω).det ≠ 0 then
      ut n ω + P2act (P2norm (Δ n) (Ihat n ω))⁻¹ (Mw.score n (ut n ω) ηs ω) else ut n ω with hTdef
  have hT : Mw.IsOneStep ηs (fun _ => Set.univ) ut Ihat T := fun n ω => by
    simp only [hTdef]
    congr 1
  have huts : Dw.IsStageStat ut := fun n ω ω' hω => by
    simp only [hutdef, linGP_53p]; rw [hvs n ω ω' hω]
  have hIhs : Dw.IsStageStat Ihat := fun n ω ω' hω => by
    simp only [hIhat, hkk]; rw [hvs n ω ω' hω, hIs n ω ω' hω]
  have hsc := P.score_stage_53p L K xd σ0sq hσ Aw Δ hΔp huts ηs
  have hTs : Dw.IsStageStat T := fun n ω ω' hω => by
    have e := hsc n ω ω' hω
    dsimp only at e
    simp only [hTdef]
    rw [e, huts n ω ω' hω, hIhs n ω ω' hω]
  -- the pilot is `O_P(1)`
  have hvB : AsymptoticStats.BddP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (vt n ω)‖) := bddP_ofLp_of_P2OP μ hvt
  have hut : P2OP μ ut := by
    have hb := (AsymptoticStats.BddP.const (P := fun _ => μ) (c := fun _ => Real.sqrt ((q + 1 : ℕ) : ℝ))
      (Real.sqrt ((q + 1 : ℕ) : ℝ)) (fun n => le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _)))).mul
      (bddP_noisyLinG_53p Δ hσ hΔl hnz.2 hvB)
    refine P2OP_of_bddP_53p (hb.of_abs_le fun n ω => ?_)
    rw [abs_norm, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_norm]
    have := MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp (ut n ω)
    simpa [hutdef, linGP_53p] using this
  -- admissibility of `Î`
  have hadmC : ∀ i j, AsymptoticStats.ConvP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => P2norm (Δ n) (Il n ω) i j -
        (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) i)⁻¹ * P2norm (Δ n) (Mw.Info n (ut n ω) ηs) i j *
          (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) j)⁻¹) := fun i j =>
    ((tendstoInMeasure_zero_iff_convP_norm _ _).1 (hadm i j)).of_abs_le fun n ω => by
      rw [Real.norm_eq_abs, abs_abs]
  have hadmL := convP_admissible_lin_53p Δ hσ hΔl hnz.2 hvB hadmC
  have hadm' : ∀ i j, TendstoInMeasure μ
      (fun n ω => P2norm (Δ n) (Ihat n ω - Mw.Info n (ut n ω) ηs) i j) atTop 0 := by
    intro i j
    refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ((hadmL i j).of_abs_le fun n ω => le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_abs]
    congr 1
    rw [P2norm_sub, Matrix.sub_apply, hIhat, P2norm_conj_53p]
  -- the log-chart one-step expands
  have h1 := P.nlbeta_onestep_star_53p L K xd σ0sq hσ D2ℓ h hLn hK hIE Aw hd hD hxD
    ηs hηs (fun _ => Set.univ) (fun _ => Eventually.of_forall fun _ => Set.subset_univ _) ut Ihat T huts hIhs hTs
    hut hadm' hT
  -- the bridge to the paper's one-step
  have hop := P.centre_op_55a L K xd σ0sq hσ h hLn hK hIE Aw hd
  set g : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω => Mw.score n (ut n ω) ηs ω with hgdef
  set Tl : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω =>
    oneStepLinP_53p Δ σ0sq n (vt n ω) (Il n ω) (g n ω) with hTl
  set Vc : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω => P2act (Mw.Γn n P.η0)⁻¹ (Mw.Z n P.η0 ω)
    with hVc
  have hTw : ∀ n ω, Δ n (Fin.last q) / σ0sq * ‖WithLp.ofLp (vt n ω)‖ ≤ 1 / 2 →
      WithLp.ofLp (T n ω) = P1ScoreFamily.noisyLinG Δ σ0sq n (WithLp.ofLp (vt n ω)) +
        fun a => (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) a)⁻¹ *
          ((P2norm (Δ n) (Il n ω))⁻¹ *ᵥ fun b => (kLin_53p Δ σ0sq n (WithLp.ofLp (vt n ω)) b)⁻¹ *
            WithLp.ofLp (g n ω) b) a := by
    intro n ω hv
    have e1 : WithLp.ofLp (T n ω) = P1ScoreFamily.noisyLinG Δ σ0sq n (WithLp.ofLp (vt n ω)) +
        (P2norm (Δ n) (Ihat n ω))⁻¹ *ᵥ WithLp.ofLp (g n ω) := by
      simp only [hTdef]
      split_ifs with hc
      · rw [ofLp_add_P2act_53p]; rfl
      · have hdet : (Ihat n ω).det = 0 := by
          by_contra hne; exact hc ⟨Set.mem_univ _, hne⟩
        have hdet' : (P2norm (Δ n) (Ihat n ω)).det = 0 := by
          simp [P2norm, Matrix.det_mul, hdet]
        have hinv : (P2norm (Δ n) (Ihat n ω))⁻¹ = 0 :=
          Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet']; exact not_isUnit_zero)
        rw [hinv, Matrix.zero_mulVec, add_zero]
        rfl
    rw [e1, hIhat, P2norm_conj_53p]
    exact onestep_conj_eq_53p Δ hσ n (hΔl n) _ hv _ _
  have hTV : AsymptoticStats.ConvP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (T n ω) - WithLp.ofLp (Vc n ω)‖) :=
    ((tendstoInMeasure_zero_iff_convP_norm _ _).1 h1).of_abs_le fun n ω => by
      rw [abs_norm, abs_norm]
      exact norm_ofLp_le_P2Vec (T n ω - Vc n ω)
  have hVV : AsymptoticStats.ConvP (Ω := fun _ => (∀ n, Fin (K n) → ℝ)) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (Vc n ω) - WithLp.ofLp (Vc n ω)‖) :=
    (tendstoInMeasure_zero_iff_convP_norm _ _).1 (tim_self_55a (fun n ω => WithLp.ofLp (Vc n ω)))
  have hbr := convP_onestep_lin_53p Δ hσ hΔl hnz.2 hvB hTw hTV hVV (bddP_ofLp_of_P2OP μ hop)
  have hl1 : TendstoInMeasure μ (fun n ω => Tl n ω - Vc n ω) atTop 0 := by
    refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ?_
    refine AsymptoticStats.ConvP.of_abs_le (hbr.const_mul (Real.sqrt ((q + 1 : ℕ) : ℝ))) fun n ω => ?_
    rw [abs_norm, abs_mul, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _)]
    have := MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp (Tl n ω - Vc n ω)
    simpa [hTl, oneStepLinP_53p, oneStepLin_53p] using this
  -- transfer to every `η ∈ H`
  have hsc' := P.score_stage_53p L K xd σ0sq hσ Aw Δ hΔp huts ηs
  have hTls : Dw.IsStageStat Tl := fun n ω ω' hω => by
    have e := hsc' n ω ω' hω
    dsimp only at e
    simp only [hTl, hgdef]
    rw [e, hvs n ω ω' hω, hIs n ω ω' hω]
  intro η hη
  exact P.effAt_of_tim_55a L K xd σ0sq hσ h hLn hK hIE hd hD hxD hη
    (P.expand_eta_55a L K xd σ0sq hσ h hLn hK hIE Aw hd hD hxD hTls hl1 hη)

/-- **`prop:nlbeta`(b) / `thm:efficiency`(b), the one-step estimator with the exact information**
`ϑ̂ = ϑ̃ + Iₙ(ϑ̃,η*)⁻¹∇ℓₙ(ϑ̃,η*)`, nuisance held at any `η* ∈ H`, any pilot within a few standard errors of the truth
(`O_P(1)` in local coordinates) computed from the data: efficient under `P_{ϑ₀,η}` for every `η ∈ H`. -/
theorem nlbeta_onestep_exact_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (ηs : P2Vec r) (hηs : ηs ∈ H)
    (vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (hvs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt)
    (hvt : P2OP ((P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)).QM P.η0) vt) :
    ∀ η ∈ H, P.EffAt_55a L K xd σ0sq hσ
      (P.oneStep_55a L K xd σ0sq hσ ηs vt (fun n ω => P.infoLin_55a L K xd σ0sq hσ ηs n (vt n ω))) η := by
  refine P.nlbeta_onestep_lin_55a L K xd σ0sq hσ h hLn hK hIE hd hD hxD ηs hηs vt _ hvs
    (fun n ω ω' hω => by simp only [hvs n ω ω' hω]) hvt fun i j => ?_
  exact tim_self_55a _

/-! ### Existence of the maximiser -/

/-- The local image of `Θ × S` is compact. -/
theorem noisyRawSet_compact_55a (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) {S : Set ℝ} (hSc : IsCompact S)
    (hSp : S ⊆ Ioi 0) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (hσ : 0 < σ0sq) (n : ℕ) :
    IsCompact (P.noisyRawSet_52m L Δ σ0sq Θ S n) := by
  obtain ⟨κ0, hSκ⟩ := S_log_55a σ0sq hσ hSc hSp
  obtain ⟨lo, hi, hbox⟩ := h.box
  have hΘc : IsCompact Θ := by rw [hbox]; exact isCompact_Icc
  have hc1 : Continuous fun u : P2Vec (q + 1) => P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) := by
    unfold cptN
    exact continuous_const.add ((P.cclm (L n) (jetΔ Δ n)).continuous.comp
      ((jetRest q).continuous.comp (PiLp.continuous_ofLp 2 _)))
  have hc2 : Continuous fun u : P2Vec (q + 1) => σ0sq * Real.exp (nc Δ σ0sq n * u (Fin.last q)) := by
    fun_prop
  refine Metric.isCompact_of_isClosed_isBounded
    ((hΘc.isClosed.preimage hc1).inter (hSc.isClosed.preimage hc2)) ?_
  obtain ⟨B, hB⟩ := hΘc.isBounded.exists_norm_le
  set B1 := |B| + ‖P.ϑ0‖
  have hB1 : 0 ≤ B1 := by positivity
  set Bd := B1 + 2 * |L n| * B1 with hBd
  -- the coordinates are bounded
  have hcoord : ∀ u ∈ P.noisyRawSet_52m L Δ σ0sq Θ S n, ∀ a, |u a| ≤ (Δ n a)⁻¹ * (Bd + σ0sq * |κ0|) := by
    intro u hu a
    have hsub := P.noisyRawSet_sub_52m L Δ σ0sq hσ hSκ n hu
    have hθ : ∀ b, |P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) b - P.ϑ0 b| ≤ B1 := fun b => by
      have h1 := hB _ hu.1
      have h2 : |P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) b| ≤ B := by
        have := (norm_le_pi_norm (P.cptN L (jetΔ Δ) n (jetRest q u.ofLp)) b).trans h1
        rwa [Real.norm_eq_abs] at this
      have h3 : |P.ϑ0 b| ≤ ‖P.ϑ0‖ := by
        have := norm_le_pi_norm P.ϑ0 b; rwa [Real.norm_eq_abs] at this
      exact (abs_sub _ _).trans (add_le_add (h2.trans (le_abs_self _)) h3)
    have hval : ∀ b : Fin q, P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) b - P.ϑ0 b =
        Δ n (Fin.castSucc b) * u (Fin.castSucc b) +
          if b = P.iτ then 2 * L n * (Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)) else 0 := fun b => by
      simp only [cptN, cclm_apply, cmap, uncentreCLM_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, jetRest_apply]
      have e : ∀ b, jetΔ Δ n b = Δ n (Fin.castSucc b) := fun _ => rfl
      simp only [e]
      split_ifs <;> ring
    have hκ : 0 ≤ σ0sq * |κ0| := by positivity
    have hBd0 : 0 ≤ Bd := by positivity
    have hle : Δ n a * |u a| ≤ Bd + σ0sq * |κ0| := by
      refine Fin.lastCases ?_ (fun b => ?_) a
      · have h1 : |nc Δ σ0sq n * u (Fin.last q)| ≤ κ0 := hsub.2
        have e : Δ n (Fin.last q) * |u (Fin.last q)| = σ0sq * |nc Δ σ0sq n * u (Fin.last q)| := by
          rw [abs_mul, abs_of_pos (show 0 < nc Δ σ0sq n from div_pos (hΔ n _) hσ)]
          unfold P1ScoreFamily.nc; field_simp
        rw [e]
        have := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self κ0)) hσ.le
        linarith
      · have hβv := hval P.iβ
        rw [if_neg P.τβ.symm, add_zero] at hβv
        have hβb : |Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)| ≤ B1 := by rw [← hβv]; exact hθ _
        have hb := hθ b
        rw [hval b] at hb
        have e : Δ n (Fin.castSucc b) * |u (Fin.castSucc b)| = |Δ n (Fin.castSucc b) * u (Fin.castSucc b)| := by
          rw [abs_mul, abs_of_pos (hΔ n _)]
        rw [e]
        have hτ : |if b = P.iτ then 2 * L n * (Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)) else 0| ≤
            2 * |L n| * B1 := by
          split_ifs
          · rw [abs_mul, abs_mul, abs_two]
            exact mul_le_mul_of_nonneg_left hβb (by positivity)
          · simp; positivity
        have := abs_sub_abs_le_abs_sub (Δ n (Fin.castSucc b) * u (Fin.castSucc b))
          (-(if b = P.iτ then 2 * L n * (Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ)) else 0))
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
    rw [inv_mul_eq_div, le_div_iff₀ (hΔ n a), mul_comm]
    exact hle
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt ((q + 1 : ℕ) : ℝ) *
    ∑ a, (Δ n a)⁻¹ * (Bd + σ0sq * |κ0|), fun u hu => ?_⟩
  refine (MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp u).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hnn : ∀ a : Fin (q + 1), 0 ≤ (Δ n a)⁻¹ * (Bd + σ0sq * |κ0|) := fun a =>
    (abs_nonneg _).trans (hcoord u hu a)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ => hnn a)).2 fun a => ?_
  rw [Real.norm_eq_abs]
  exact (hcoord u hu a).trans (Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ a))

set_option maxHeartbeats 2000000 in
/-- **A maximiser of the likelihood over `Θ × H₁ × S` exists and is a statistic of the data**, `H₁ ⊆ H` compact and
nonempty (`prop:nlbeta`(c): "one exists when this set is compact, as the likelihood is continuous"), on every
design. -/
theorem nlbeta_exists_isMax_55a
    {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C) {S : Set ℝ} (hSc : IsCompact S)
    (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq) (A : P2Atoms (q + 1) r K) {H₁ : Set (P2Vec r)} (hH₁ : H₁ ⊆ H)
    (hH₁c : IsCompact H₁) (hne : H₁.Nonempty) :
    ∃ uh eh, (P.nlModel_55a L K xd σ0sq hσ A).IsMax (P.nlModel_55a L K xd σ0sq hσ A).L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh ∧
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh ∧
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat eh := by
  set Δ := P.natΔ L K xd σ0sq
  have hΔ : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  set Cv := P.noisyCov L K xd Δ hΔ σ0sq hσ
  set U := P.noisyRawSet_52m L Δ σ0sq Θ S
  have hU : ∀ n, IsCompact (U n) := fun n => P.noisyRawSet_compact_55a L σ0sq h.base hSc hSp Δ hΔ hσ n
  have hU0 : ∀ n, (0 : P2Vec (q + 1)) ∈ U n := fun n => by
    refine ⟨?_, ?_⟩
    · have e : P.cptN L (jetΔ Δ) n (jetRest q (WithLp.ofLp (0 : P2Vec (q + 1)))) = P.ϑ0 := by
        rw [WithLp.ofLp_zero, map_zero, cptN, map_zero, add_zero]
      rw [e]; exact interior_subset h.base.mem_int
    · show σ0sq * Real.exp (nc Δ σ0sq n * (0 : P2Vec (q + 1)) (Fin.last q)) ∈ S
      simp only [PiLp.zero_apply, mul_zero, Real.exp_zero, mul_one]
      exact mem_of_mem_nhds hS
  obtain ⟨Cη, RH, hNS⟩ := h.base.nuis
  -- continuity of `Σₙ` on `Uₙ × H₁`
  have hctn : ∀ n, ContinuousOn (fun p : P2Vec (q + 1) × P2Vec r => Cv.Sig n p.1 p.2) (U n ×ˢ H₁) := by
    intro n p hp
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ?_
    have hz0 : (P.ϑ0, P.η0) + P.affUP_53o L Δ n (ContinuousLinearMap.id ℝ (P2Vec r))
        (WithLp.ofLp p.1, p.2 - P.η0) ∈ Θ' ×ˢ H' := by
      rw [mem_prod, affUP_fst_53o, affUP_snd_53o, P.cpt_toLp_52m]
      refine ⟨h.base.sub hp.1.1, ?_⟩
      simpa using hNS.sub (hH₁ hp.2)
    have hd1 := (h.sigEntry_differentiableAt_53o L K xd Δ hΔ σ0sq hσ n
      (ContinuousLinearMap.id ℝ (P2Vec r)) j k hz0).continuousAt
    have hg : ContinuousAt (fun p : P2Vec (q + 1) × P2Vec r => ((WithLp.ofLp p.1 : Fin (q + 1) → ℝ), p.2 - P.η0)) p :=
      (((PiLp.continuous_ofLp 2 _).comp continuous_fst).prodMk (continuous_snd.sub continuous_const)).continuousAt
    have := ContinuousAt.comp (f := fun p : P2Vec (q + 1) × P2Vec r =>
      ((WithLp.ofLp p.1 : Fin (q + 1) → ℝ), p.2 - P.η0)) hd1 hg
    refine this.congr (Eventually.of_forall fun p' => ?_)
    simp only [Function.comp_def, ContinuousLinearMap.id_apply, sub_add_cancel]
    rfl
  have key : ∀ n (y : Fin (K n) → ℝ), ∃ p ∈ U n ×ˢ H₁,
      IsMaxOn (fun p : P2Vec (q + 1) × P2Vec r => Cv.toGauss.logLikY n p.1 p.2 (WithLp.toLp 2 y)) (U n ×ˢ H₁) p :=
    fun n y => by
    refine ((hU n).prod hH₁c).exists_isMaxOn (Set.Nonempty.prod ⟨0, hU0 n⟩ hne) ?_
    have hlog := MLEJets.Bridge.continuousOn_log_mvGaussianPDFReal
      (S := fun p : P2Vec (q + 1) × P2Vec r => Cv.Sig n p.1 p.2) (K := U n ×ˢ H₁) (hctn n)
      (fun p _ => Cv.toGauss.Sig_pd n p.1 p.2) (WithLp.toLp 2 y)
    exact hlog.sub continuousOn_const
  choose B hBU hBmax using key
  refine ⟨fun n ω => (B n (ω n)).1, fun n ω => (B n (ω n)).2,
    fun n ω => ⟨(hBU n (ω n)).1, (hBU n (ω n)).2, fun u hu η hη =>
      isMaxOn_iff.1 (hBmax n (ω n)) (u, η) ⟨hu, hη⟩⟩, ?_, ?_⟩
  · intro n ω ω' hω
    show (B n (ω n)).1 = (B n (ω' n)).1
    rw [hω]
  · intro n ω ω' hω
    show (B n (ω n)).2 = (B n (ω' n)).2
    rw [hω]

end NlBetaFamily

end MLEJets.NlBeta
