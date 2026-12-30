import MLEJets.Bridge.SemiparIvWorking_53l

/-!
# `thm:semipar` branch (iv) for general jets

For jets with power coordinates (e.g. the range in `d ≥ 4`), `prop:nlbeta`(c) is `nlbeta_c_paper_J_53h`, whose only
input beyond the package, `QuNearF3w` and the design is `ass:infoeps` (`NlBetaInfoEps_52u`). This file:

* **`augW_infoEps_53l`**: `ass:infoeps` of the working family IS `ass:infoeps` of the augmented family at the working
  reference `(η₀,0)` (same information matrix, same norming, same envelopes: `augW_rawInfo_53l`, `augW_natΔ_53l`);
* `semipar_iv_aug_J_53l`: `NlBetaCConcl_53l` for the augmented family at any reference `t₀`, given `ass:infoeps` of
  that family (at `t₀ = 1`: of the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)`, which the paper derives from `thm:lk-main`(c1) and
  which is kept as an input here);
* `semipar_iv_working_of_53l`: the working-ML conclusion from `NlBetaCConcl_53l` of the augmented family at `(η₀,0)`;
* **`semipar_iv_working_J_53l`**: the working maximum likelihood estimator, nuisance fixed at `η₀`, under `f_⋆`, for
  GENERAL jets, with `ass:infoeps` of the WORKING family as the only input beyond those of `nlbeta_c_paper_J_53h`
  (the same input as `prop:nlbeta`(c) itself for such jets).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`ass:infoeps` transfers to the augmented family on the slice** (`t₀ = 0`). -/
theorem augW_infoEps_53l (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : P.NlBetaInfoEps_52u L K xd σ0sq w) : (P.augW_53l hs hγ).NlBetaInfoEps_52u L K xd σ0sq w := by
  unfold NlBetaInfoEps_52u at h ⊢
  rw [P.augW_rawInfo_53l hs hγ L K xd σ0sq, P.augW_natΔ_53l hs hγ L K xd σ0sq]
  exact h

/-- **`thm:semipar`(iv), `prop:nlbeta`(c) for the augmented family, general jets**, given `ass:infoeps` of the
augmented family at the reference `(η₀,t₀)`. -/
theorem semipar_iv_aug_J_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) 1)
    (hIE : (P.aug_52o hs hγ t0 ht0).NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))) :
    (P.aug_52o hs hγ t0 ht0).NlBetaCConcl_53l (augD2ℓ_52o D2ℓ) γ L K xd σ0sq hσ Θ S κ0 := by
  obtain ⟨Cs0, hm⟩ := (P.aug_52o hs hγ t0 ht0).nlbeta_c_paper_J_53h L K xd (augD2ℓ_52o D2ℓ) σ0sq hσ
    (NlBetaAss_52m.aug_53l P hs hγ t0 ht0 h hCg hg) (QuNearF3w.aug_53l P hs hγ t0 ht0 hF3) hS hSκ hLn hK
  exact ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD =>
    hm Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE⟩

/-- **The working-ML conclusion of `thm:semipar`(iv) from `prop:nlbeta`(c) of the augmented family at `(η₀,0)`.** -/
theorem semipar_iv_working_of_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (γ : Fin q → ℝ) (hγ' : (d : ℝ) < 2 * γ') {Θ : Set (Fin q → ℝ)} {S : Set ℝ} {κ0 : ℝ}
    (hconcl : (P.augW_53l hs hγ).NlBetaCConcl_53l (augD2ℓ_52o D2ℓ) γ L K xd σ0sq hσ Θ S κ0) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) (r + 1) K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design ((P.augW_53l hs hγ).modelG_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ (Aw : P2Atoms (q + 1) r K) (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
      (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r),
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => uh n ω -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 := by
  obtain ⟨Cs0, hmain⟩ := hconcl
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes
    Aw uh eh hmax hst => ?_⟩
  have hExp := hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD Ds hD₂ m hmd hβm hm hCh hfill hb hdes
  let Aa : P2Atoms (q + 1) (r + 1) K :=
    ((P.augW_53l hs hγ).atomsG_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).withL2Local
      ((P.augW_53l hs hγ).noisyRepB_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
        ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ
        (fun n => max (2 * 2 / L n) 0) κ Cs) d
  have hcon := P.augW_mutContig_53l hs hγ L K xd σ0sq hσ ((P.augW_53l hs hγ).natΔ L K xd σ0sq)
    ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) Aa hγ' hD hxD
  exact P.working_of_aug_53l hs hγ L K xd σ0sq hσ _ _ _ _ (P.augW_natΔ_53l hs hγ L K xd σ0sq) Aa Θ S hExp
    hcon.2 Aw uh eh hmax hst

/-- **`thm:semipar`(iv)(c) for GENERAL jets: the working maximum likelihood estimator, nuisance fixed at `η₀`,
under `f_⋆`**, from the working family's package, `QuNearF3w`, `ass:infoeps` (`NlBetaInfoEps_52u`) and the
gradient bound of `h_⋆`: `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `f_⋆` (working `Γₙ`, `Zₙ`). -/
theorem semipar_iv_working_J_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) (r + 1) K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design ((P.augW_53l hs hγ).modelG_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * P.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ (Aw : P2Atoms (q + 1) r K) (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
      (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r),
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => uh n ω -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 := by
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.gt
  exact P.semipar_iv_working_of_53l hs hγ L K xd σ0sq hσ D2ℓ γ hγ'
    (P.semipar_iv_aug_J_53l hs hγ L K xd σ0sq hσ D2ℓ h hCg hg hF3 hS hSκ hLn hK 0 ⟨le_rfl, zero_le_one⟩
      (P.augW_infoEps_53l hs hγ L K xd σ0sq _ hIE))

end NlBetaFamily

end MLEJets.NlBeta
