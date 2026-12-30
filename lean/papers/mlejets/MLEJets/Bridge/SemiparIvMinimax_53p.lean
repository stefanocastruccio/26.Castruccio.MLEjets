import MLEJets.Bridge.SemiparIvLaw_53l
import MLEJets.Bridge.LamMinimax
import MLEJets.Bridge.P2NoisyMinimax

/-!
# `thm:semipar` branch (iv)(b): the local asymptotic minimax bound

Paper: supp/semipar.tex, (b): "the local asymptotic minimax bound `Γₙ⁻¹` on the scale `Δₙ` holds, in the sense of
Theorem `thm:efficiency`(a)". The round-53l bundle stated only LAN for branch (iv) (review 53l, defect D2).

`LamMinimaxAt X η` (`MLEJets.Bridge.LamMinimax`) is the formal statement of `thm:efficiency`(a). Along every
subsequence on which `Γₙ(η) → Γ ≻ 0`, every estimator sequence that is a.e.-measurable in the data has asymptotic
local minimax risk at least `E ℓ(N(0,Γ⁻¹))`, for every bowl-shaped lower semicontinuous loss `ℓ`, under the local
alternatives `P_{ϑ₀+Δₙh,η}`. `LamMinimaxAt.mse` gives the squared-error form.

* `lamMin_of_rep_53p` (generic): `LamMinimaxAt` at `η₀` for the Gaussian experiment of the noisy data
  (`C.covData.toExper`). It holds for ANY whitening `L²` representation whose score matrices at the truth are the
  noisy symbol derivatives. The proof is that of `lan_of_rep_53l`, finished with `lamMinimaxAt_η₀_of_cov` instead of
  `P2IsCovAt.lan` (pattern `affModelK_lamMinimax_eta0_51p`).
* `nlbeta_lamMin_gen_53p`: the same for a general `NlBetaFamily` and ANY norming with the rates and the (V3) orders
  (the hypotheses of `nlbeta_lan_gen_53l`).
* **`semipar_iv_lamMin_same_J_53p`** (general jets, `ass:infoeps` of the working family as input) and
  **`semipar_iv_lamMin_same_53p`** (`(τ,β)` jets, unconditional): the minimax bound for the model
  `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)`, i.e. the augmented family at `t₀ = 1`, at its truth `f_⋆`, ON THE WORKING SCALE `Δₙ`.
  Together with `Γ⋆ₙ − Γₙ → 0` (`semipar_iv_lan_same_53l`), the bound is `Γₙ⁻¹` with the working `Γₙ`. This is
  `thm:semipar`(b) in the paper's form.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy

variable {d : ℕ}

/-- **The minimax bound at `η₀` from any whitening `L²` representation of the noisy model** whose score matrices at
the truth are the noisy symbol derivatives (as `lan_of_rep_53l`, concluding with `lamMinimaxAt_η₀_of_cov`). -/
theorem lamMin_of_rep_53p {q r : ℕ} (C : P2CovData q r d) (A : P2Atoms q r C.K) (Bs : C.RepBase)
    (R : L2Rep q (P2Vec r) C.K ((EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ)) (hη : R.η₀ = C.η0)
    (hW : R.WhitensCov (fun n u η => C.Sig n (WithLp.toLp 2 u) η) Bs.W)
    (hDr : ∀ n a, R.D n a =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq) (P2CovData.dSymb Bs n a))
    (hdm : ∀ n a, Measurable (C.dF n C.η0 a)) (hdi : ∀ n a, Integrable (C.dF n C.η0 a))
    (hL : R.LocalM) (hR : R.RegL4) : LamMinimaxAt C.covData.toExper C.covData.toExper.η₀ := by
  have hRM : RepMatConcl R.E R.D R.Eeta R.Beta (∅ : Set (P2Vec r)) :=
    R.repMatConcl_L4 (w := fun _ => 0) (C₀ := 0) (d := 0) hL hR (fun η hη => absurd hη (Set.notMem_empty η))
  have hc := (C.isCovModel A).toP2IsCovAt
  have h0 := p2GaussCond0_of_repMat (M := C.toModel A) (Sig := fun n u => C.Sig n u C.η0)
    (dSig := fun n a => C.dSig n C.η0 a) hc hRM Bs.W (fun n => ⟨Bs.unit n, Bs.eq n⟩)
    (fun n u => by
      show _ = 1 + R.Eη n u R.η₀
      rw [hη]
      exact (hW n).2.2 u C.η0)
    (Eventually.of_forall fun n a => by
      rw [hDr n a, ← P2CovData.l2Rep_repD_int Bs n a (hdm n a) (hdi n a)]
      rfl)
  exact lamMinimaxAt_η₀_of_cov (CovData.isCovExper_toExper _) (C.gaussCond0_covData A h0)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 1600000 in
/-- **The local asymptotic minimax bound at `(ϑ₀,η₀)` for a general `NlBetaFamily` and ANY norming `Δ`** with the
hypotheses of `nlbeta_lan_gen_53l` (rates, noise rate, (V3) orders). -/
theorem nlbeta_lamMin_gen_53p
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
    (hxD : ∀ n j, xd n j ∈ D) :
    LamMinimaxAt (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).covData.toExper.η₀ := by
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
  refine lamMin_of_rep_53p _ A (P.noisyBase L K xd Δ hΔ σ0sq hσ) _ rfl
    (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ _ _ _) (fun n a => ?_)
    (fun n a => (P.noisyDF_meas_int L Δ n P.η0 a).1)
    (fun n a => (P.noisyDF_meas_int L Δ n P.η0 a).2) hloc hreg
  simp only [L2Rep.D]
  congr 1
  funext z
  exact P.noisyDrB_zero_52m L K xd Δ hΔ σ0sq hσ n a z

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

set_option maxHeartbeats 1600000 in
/-- **`thm:semipar`(iv)(b), general jets: the local asymptotic minimax bound at the truth `f_⋆`, on the WORKING
scale `Δₙ`**, in the sense of `thm:efficiency`(a) (`LamMinimaxAt`), for the Gaussian experiment of the noisy data
of the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` (augmented family at `t₀ = 1`) with the working natural norming. Inputs: the
working package, `ass:infoeps` of the working family, the gradient bound of `h_⋆`, locations in a bounded set.
The second conjunct, `Γ⋆ₙ − Γₙ → 0` with the working `Γₙ`, makes the bound `Γₙ⁻¹` to first order. -/
theorem semipar_iv_lamMin_same_J_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    LamMinimaxAt ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper
      ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper.η₀ ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) := by
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  exact ⟨(P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lamMin_gen_53p L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD,
    (P.semipar_iv_lan_same_J_53l L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK hIE A0 Aw hd hD hxD).2⟩

/-- **`thm:semipar`(iv)(b), `(τ,β)` jets: the local asymptotic minimax bound at `f_⋆` on the working scale**, as
`semipar_iv_lamMin_same_J_53p`, with `ass:infoeps` of the working family derived (quasi-uniform design). There is no
input beyond those of `nlbeta_c_paper_53h` and the gradient bound of `h_⋆`. -/
theorem semipar_iv_lamMin_same_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) :
    LamMinimaxAt ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper
      ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).covData.toExper.η₀ ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) :=
  P.semipar_iv_lamMin_same_J_53p L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h hF3 h2 hLn hK Aw hd hD hxD hD₂ m hmd hβm hm hCh hfill)
    A0 Aw hd hD hxD

end NlBetaFamily

end MLEJets.NlBeta
