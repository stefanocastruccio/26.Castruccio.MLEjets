import MLEJets.Bridge.SemiparIvOneStepStar_53p
import MLEJets.Bridge.NoiseLinChart_53p

/-!
# `thm:semipar` branch (iv)(c): the working ML in the paper's coordinates (, review D4 for branch (iv))

The working ML maximises over `noisyRawSet_52m`, whose noise coordinate is logarithmic,
`σ_ε² = σ₀² exp(cₙuₑ)` with `cₙ = Δₙ,ε/σ₀²`. Here the conclusions are restated for the paper's
`Δₙ⁻¹(ϑ̂ − ϑ₀)`, which is linear in `σ_ε²`. That coordinate is `linU_53p ûₙ = noisyLinH ûₙ`: the jets are unchanged
and `σ₀² + Δₙ,ε(linU ûₙ)ₑ = σ̂_ε²` (`linU_noise_53p`).

* `P2OP_of_bddP_53p`: `O_P(1)` in the two library forms.
* `working_centre_op_star_53p`: `Γₙ⁻¹Zₙ = O_P(1)` under `f_⋆`. Under the working truth this follows from the
  eigenvalue bounds; it moves to `f_⋆` by contiguity, `Zₙ` being a stage statistic.
* `tim_linU_53p`: `ûₙ − Vₙ → 0` in measure with `Vₙ = O_P(1)` gives `linU ûₙ − Vₙ → 0` in measure
  (`convP_lin_of_expand_53p` in the `P2Vec` form).
* **`semipar_iv_working_lin_J_53p`** (general jets, `ass:infoeps` of the working family as input) and
  **`semipar_iv_working_lin_53p`** (`(τ,β)` jets): under `f_⋆`, the working ML in the paper's coordinates satisfies
  1. `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)`;
  2. `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Z⋆ₙ + o_P(1)`;
  3. `Δₙ⁻¹(ϑ̂ − ϑ₀) ⇒ N(0,Γ⁻¹)` along every subsequence with `Γₙ → Γ ≻ 0`.

  The statements are given without the abstract-design parameters of 53l (review m1). Inside the proof they are
  instantiated with `trivDesign`, `wN = 0`, `Cn = 0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy ProbabilityTheory
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)
open scoped ENNReal Matrix

variable {d : ℕ}

/-- `O_P(1)` (`BddP` of the norm) gives `P2OP`. -/
theorem P2OP_of_bddP_53p {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]
    {X : ℕ → Ω → E} (h : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖X n ω‖)) :
    P2OP μ X := by
  intro ε hε
  obtain ⟨M, hM⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  refine ⟨M, hM.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
  show M < |‖X n ω‖|
  rw [abs_norm]
  exact hω

/-- **The paper's local parameter** `Δₙ⁻¹(ϑ − ϑ₀)` (noise variance linear) of the model coordinate `u`. -/
def linU_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (u : P2Vec (q + 1)) : P2Vec (q + 1) :=
  WithLp.toLp 2 (P1ScoreFamily.noisyLinH Δ σ0sq n (WithLp.ofLp u))

/-- `linU` leaves the jet coordinates unchanged and its noise coordinate is `Δₙ,ε⁻¹(σ_ε² − σ₀²)` with
`σ_ε² = σ₀² exp(cₙuₑ)` the noise variance of `noisyRawSet_52m`. -/
lemma linU_noise_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (hΔ : Δ n (Fin.last q) ≠ 0)
    (u : P2Vec (q + 1)) :
    (∀ j : Fin q, linU_53p Δ σ0sq n u (Fin.castSucc j) = u (Fin.castSucc j)) ∧
    σ0sq + Δ n (Fin.last q) * linU_53p Δ σ0sq n u (Fin.last q) =
      σ0sq * Real.exp (MLEJets.Bridge.P1ScoreFamily.nc Δ σ0sq n * u (Fin.last q)) := by
  refine ⟨fun j => P1ScoreFamily.noisyLinH_castSucc Δ σ0sq n _ j, ?_⟩
  rw [nc_mul_eq_53p]
  exact noisyLinH_noise_53p Δ σ0sq n hΔ (WithLp.ofLp u)

/-- **An expansion in the logarithmic chart gives one in the paper's coordinate** (`P2Vec` form): if
`ûₙ − Vₙ → 0` in `μ`-measure with `Vₙ = O_P(1)` and `Δₙ,ε → 0`, then `linU ûₙ − Vₙ → 0` in `μ`-measure. -/
theorem tim_linU_53p {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {uh V : ℕ → Ω → P2Vec (q + 1)} (h1 : TendstoInMeasure μ (fun n ω => uh n ω - V n ω) atTop 0)
    (hV : P2OP μ V) :
    TendstoInMeasure μ (fun n ω => linU_53p Δ σ0sq n (uh n ω) - V n ω) atTop 0 := by
  have hc := (tendstoInMeasure_zero_iff_convP_norm _ _).1 h1
  have hSV : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (uh n ω) - WithLp.ofLp (V n ω)‖) :=
    AsymptoticStats.ConvP.of_abs_le hc fun n ω => by
      rw [abs_norm, abs_norm]
      have := norm_ofLp_le_P2Vec (uh n ω - V n ω)
      simpa using this
  have hVV : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ)
      (fun n ω => ‖WithLp.ofLp (V n ω) - WithLp.ofLp (V n ω)‖) := by
    intro ε hε
    have he : ∀ n, {ω : Ω | ε ≤ |‖WithLp.ofLp (V n ω) - WithLp.ofLp (V n ω)‖|} = ∅ := fun n => by
      ext ω
      simp only [sub_self, norm_zero, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    simp only [he, measure_empty]
    exact tendsto_const_nhds
  have hl := convP_lin_of_expand_53p Δ hσ hΔ hΔ0 hSV hVV (bddP_ofLp_of_P2OP μ hV)
  refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ?_
  refine AsymptoticStats.ConvP.of_abs_le (hl.const_mul (Real.sqrt ((q + 1 : ℕ) : ℝ))) fun n ω => ?_
  rw [abs_norm, abs_mul, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp (linU_53p Δ σ0sq n (uh n ω) - V n ω)
  simpa [linU_53p] using h

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

set_option maxHeartbeats 1600000 in
/-- **`Γₙ⁻¹Zₙ = O_P(1)` under `f_⋆`** (working `Γₙ`, `Zₙ` at `(ϑ₀,η₀)`, natural norming), from `ass:infoeps` of the
working family (eigenvalue bounds), contiguity of `f_⋆` and the working truth, and `Zₙ` being a stage statistic. -/
theorem working_centre_op_star_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn n P.η0)⁻¹
        (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω)) := by
  set Ma := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
    A0 with hMa
  set Dw := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss with hDw
  set Mw := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw with hMw
  set Dg := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss
    with hDg
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨-, -, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hG : Mw.IsGaussian _ _ _ := (P2GaussCovData.isCovAt_toModel Dw Aw).isGaussian
  have hBinf := hG.bddP_Z (C := ((q + 1 : ℕ) : ℝ))
    ((hEig Aw).mono fun n hn b => MLEJets.NlBetaW.diag_le_of_P2EigIn' hn b)
  have hB : AsymptoticStats.BddP (Ω := fun _ => Mw.Ω) (fun _ => Mw.QM Mw.η0)
      (fun n ω => ‖P2act (Mw.Γn n P.η0)⁻¹ (Mw.Z n P.η0 ω)‖) := by
    refine ((AsymptoticStats.BddP.const (P := fun _ => Mw.QM Mw.η0)
      (c := fun _ => cE⁻¹ * Real.sqrt ((q + 1 : ℕ) : ℝ)) (cE⁻¹ * Real.sqrt ((q + 1 : ℕ) : ℝ))
      (fun n => le_of_eq (abs_of_nonneg (by positivity)))).mul hBinf).of_abs_le_ae
      ((hEig Aw).mono fun n hn => ae_of_all _ fun ω => ?_)
    rw [abs_norm, abs_mul, abs_of_nonneg (by positivity), abs_norm]
    calc ‖P2act (Mw.Γn n P.η0)⁻¹ (Mw.Z n P.η0 ω)‖ ≤ cE⁻¹ * ‖Mw.Z n P.η0 ω‖ := P2_inv_bound hcE hn _
      _ ≤ cE⁻¹ * (Real.sqrt ((q + 1 : ℕ) : ℝ) * ‖WithLp.ofLp (Mw.Z n P.η0 ω)‖) :=
          mul_le_mul_of_nonneg_left (MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp _) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hop0 : P2OP (Mw.QM P.η0) (fun n ω => P2act (Mw.Γn n P.η0)⁻¹ (Mw.Z n P.η0 ω)) := P2OP_of_bddP_53p hB
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.gt
  have hcon := P.augW_mutContig_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 hγ' hD hxD
  have eQ : Mw.QM P.η0 = Ma.QM (augJ P.η0 0) :=
    (P.augW_QM_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 Aw P.η0).symm
  rw [eQ] at hop0
  have hZst := Dw.isStageStat_score Aw (fun _ => 0) P.η0
  exact Dg.op_stage_transfer_53l A0 hcon.2 (fun n ω ω' hω => congrArg _ (hZst n ω ω' hω)) hop0

set_option maxHeartbeats 1600000 in
/-- **`thm:semipar`(iv)(c), the working ML in the paper's coordinates, general jets**. Under `f_⋆`, every exact
maximiser `ûₙ` of the working likelihood (nuisance fixed at `η₀`, stage statistic) has its paper's local parameter
`linU_53p ûₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` (noise variance linear) satisfy:
1. `linU ûₙ = Γₙ⁻¹Zₙ + o_P(1)`;
2. `linU ûₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)`;
3. if measurable, `linU ûₙ ⇒ N(0,Γ⁻¹)` along every subsequence with the working `Γₙ → Γ ≻ 0`.

Inputs: those of `semipar_iv_working_law_J_53l`, without the abstract design parameters. -/
theorem semipar_iv_working_lin_J_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r)
    (hmax : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh)
    (hst : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω) -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
      atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω) -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 ∧
    ((∀ n, AEMeasurable (fun ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω))
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (uh (φ k) ω)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹)) := by
  obtain ⟨Cs0, hW⟩ := P.semipar_iv_working_J_53l hs hγ L K xd σ0sq hσ D2ℓ h hCg hg hF3 hS hSκ hLn hK hIE
  have h1 := hW (max Cs0 0) (κ0 + 1) (le_max_left _ _) (by linarith) A0 (fun _ => 0) 0 (fun _ => le_rfl) le_rfl
    hd hD hxD (MLEJets.NlBetaW.trivDesign _ (fun _ _ => 0)) hD₂ m hmd hβm hm hCh hfill trivial (Or.inl trivial)
    Aw uh eh hmax hst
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
  have hop := P.working_centre_op_star_53p L K xd σ0sq hσ hs hγ D2ℓ h hLn hK hIE A0 Aw hd hD hxD
  have hl1 := tim_linU_53p (P.natΔ L K xd σ0sq) hσ (fun n => P.natΔ_pos L K xd σ0sq n (Fin.last q)) hnz.2 h1 hop
  have hSt := P.augW_stab_53l L K xd hs hγ σ0sq hσ D2ℓ h hCg hg hLn hK hIE A0 hd hD hxD
  have hl2 := P.star_of_working_53l hs hγ L K xd σ0sq hσ A0 Aw
    (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) hSt hcE (hEig Aw) hl1
  refine ⟨hl1, hl2, fun hmeas φ Γ hφ hΓ hΓpd => ?_⟩
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  have hLAN := (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_gen_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD
  exact P.law_of_star_53l L K xd σ0sq hσ hs hγ A0 Aw _ hSt hLAN hl2 hmeas φ Γ hφ hΓ hΓpd

/-- **`thm:semipar`(iv)(c), the working ML in the paper's coordinates, `(τ,β)` jets**: as
`semipar_iv_working_lin_J_53p`, with `ass:infoeps` of the working family derived (quasi-uniform design). -/
theorem semipar_iv_working_lin_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r)
    (hmax : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh)
    (hst : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω) -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
      atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω) -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 ∧
    ((∀ n, AEMeasurable (fun ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω))
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (uh (φ k) ω)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹)) :=
  P.semipar_iv_working_lin_J_53p L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hF3 hS hSκ hLn hK
    (NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h hF3 h2 hLn hK Aw hd hD hxD hD₂ m hmd hβm hm hCh hfill)
    A0 Aw hd hD hxD hD₂ m hmd hβm hm hCh hfill uh eh hmax hst

end NlBetaFamily

end MLEJets.NlBeta
