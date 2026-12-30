import MLEJets.Bridge.SemiparIvStar_53l
import MLEJets.Bridge.P2L2LanLog

/-!
# `thm:semipar` branch (iv)(a),(b): local asymptotic normality at the truth

`prop:nlbeta`(b) has no LAN statement for a general `NlBetaFamily` in the library (only for the affine-link Matérn
family, `affFamily_lan_nat`). Here:

* `lan_of_rep_53l` (generic): `lan_of_l2Rep_L4` for ANY `L²` representation `R` of the noisy model that whitens it
  and whose score matrices at the truth are the noisy symbol derivatives (no condition on the radius `ρ`), e.g.
  `noisyRepB_52m`, whose `LocalM`/`RegL4` the `prop:nlbeta` chain already provides;
* **`nlbeta_lan_53l`**: LAN at `(ϑ₀,η₀)` for a GENERAL `NlBetaFamily` (natural norming, `Lₙ = log N_n`), from the
  package `NlBetaAss_52m` and `ass:infoeps`;
* **`semipar_iv_lan_truth_53l`** (`(τ,β)` jets): the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` (augmented family at `t₀ = 1`) is
  LAN at the truth `f_⋆`, with its natural norming and `Γ⋆ₙ`; no input beyond the package, `QuNearF3w`, the
  gradient bound of `h_⋆` and a quasi-uniform design (`ass:infoeps` of the h⋆-model derived by `infoEps_TB_53l`).
  With `semipar_iv_truth_53l` (efficient ML of that model) this is `thm:semipar`(a),(b) at the truth, the minimax
  bound being the Hájek–Le Cam consequence of LAN (`P2Model.LAN`, not formalised in the library);
* `semipar_iv_lan_truth_J_53l` (general jets): the same with `ass:infoeps` of the h⋆-model as input.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)

variable {d : ℕ}

/-- **LAN at `η₀` from any whitening `L²` representation of the noisy model** whose score matrices at the truth are
the noisy symbol derivatives (`lan_of_l2Rep_L4` without fixing the representation). -/
theorem lan_of_rep_53l {q r : ℕ} (C : P2CovData q r d) (A : P2Atoms q r C.K) (Bs : C.RepBase)
    (R : L2Rep q (P2Vec r) C.K ((EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ)) (hη : R.η₀ = C.η0)
    (hW : R.WhitensCov (fun n u η => C.Sig n (WithLp.toLp 2 u) η) Bs.W)
    (hDr : ∀ n a, R.D n a =
      l2Mat (noisyMeasN volume (C.K n)) (noisyBasisN Bs.f0 (C.x n) (Bs.W n)⁻¹ C.σ0sq) (P2CovData.dSymb Bs n a))
    (hdm : ∀ n a, Measurable (C.dF n C.η0 a)) (hdi : ∀ n a, Integrable (C.dF n C.η0 a))
    (hL : R.LocalM) (hR : R.RegL4) : (C.toModel A).LAN (C.toModel A).η0 := by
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
  exact hc.lan h0

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 1600000 in
/-- **`prop:nlbeta`(b), LAN part, for a general `NlBetaFamily`**: LAN at `(ϑ₀,η₀)`, natural norming,
`Lₙ = log N_n`, from `NlBetaAss_52m` and `ass:infoeps` (`LocalM`, `RegL4` of `noisyRepB_52m` as in the
`prop:nlbeta`(c) chain, `Dr0` = `noisyDrB_zero_52m`). -/
theorem nlbeta_lan_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) :
    ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).LAN
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).η0 := by
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq) (hσ := hσ)
    hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L (P.natΔ L K xd σ0sq) hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hN2 := h.quNearF2log_52m
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 h.isOpen' P.ϑ0 h.ϑ0_mem_52m
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) 1 Cs hN hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
    (P.natΔ_pos L K xd σ0sq) σ0sq hσ (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  refine lan_of_rep_53l _ A (P.noisyBase L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ) _ rfl
    (P.noisyRepM_whitens L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ _ _ _) (fun n a => ?_)
    (fun n a => (P.noisyDF_meas_int L (P.natΔ L K xd σ0sq) n P.η0 a).1)
    (fun n a => (P.noisyDF_meas_int L (P.natΔ L K xd σ0sq) n P.η0 a).2) hloc hreg
  simp only [L2Rep.D]
  congr 1
  funext z
  exact P.noisyDrB_zero_52m L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ n a z

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

/-- **`thm:semipar`(iv)(a), general jets: LAN at the truth** of the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` (augmented family
at `t₀ = 1`, natural norming), given `ass:infoeps` of that model. -/
theorem semipar_iv_lan_truth_J_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).NlBetaInfoEps_52u L K xd σ0sq
      (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) (r + 1) K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd
      ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ L K xd σ0sq)
      ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).LAN
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd
        ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ L K xd σ0sq)
        ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).η0 :=
  (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ)
    (NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg) hLn hK hIE A hd hD hxD

/-- **`thm:semipar`(iv)(a),(b), `(τ,β)` jets: LAN at the truth `f_⋆`** of the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)`, natural
norming, `ass:infoeps` of that model derived (`infoEps_TB_53l` for the augmented family at `t₀ = 1`). -/
theorem semipar_iv_lan_truth_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A : P2Atoms (q + 1) (r + 1) K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) :
    (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd
      ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ L K xd σ0sq)
      ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).LAN
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd
        ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ L K xd σ0sq)
        ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).η0 := by
  have hA := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  have hIE := NlBetaAss_52m.infoEps_TB_53l (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩) L K xd (augD2ℓ_52o D2ℓ)
    σ0sq hσ hA (QuNearF3w.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ hF3) h2 hLn hK A hd hD hxD hD₂ m hmd hβm hm
    hCh hfill
  exact P.semipar_iv_lan_truth_J_53l L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK hIE A hd hD hxD

end NlBetaFamily

end MLEJets.NlBeta
