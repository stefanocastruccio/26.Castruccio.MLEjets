import MLEJets.Bridge.NlBetaMLPaper_55f
import MLEJets.Bridge.SemiparIvMLStarH_55c

/-!
# `thm:semipar`(iv)(c), maximum likelihood, on both design classes of `prop:nlbeta`

Paper: `supp/semipar.tex`, `thm:semipar`(c), "Unknown smoothness": `prop:nlbeta`(c) for the augmented family
`f_{ϑ,η}(1+th_⋆)`, nuisance set `H × [0,1]`, `H₁ = {(η*,0)}` or `H × {0}`.

* `semipar_iv_aug_H1_55f`: `prop:nlbeta`(c) for the augmented family on every design of `LprDesign_55f`;
* **`semipar_iv_ml_H1_lin_55f`**: under `f_⋆`, the WORKING family's own maximiser over `Θ × H₁ × S`, any nonempty
  `H₁ ⊆ H`, general jets, the paper's linear `σ_ε²`, designs `NlBetaDesign_55f` (hypothesis of `prop:nlorders` or
  `ass:nlregular`, repeated locations allowed), no named hypothesis.
Generated from `SemiparIvMLStarH_55c` (`w55f/gen11.py`).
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

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

set_option maxHeartbeats 1600000 in
/-- **`prop:nlbeta`(c) for the augmented family** `f_{ϑ,η}(1+th_⋆)` with nuisance set `H × [0,1]`, any reference
`t₀ ∈ [0,1]` (`t₀ = 0` the working truth, `t₀ = 1` the truth `f_⋆`) and any nonempty `H₁ ⊆ H × [0,1]`: the paper's
"`thm:far-U`(b) applies to the augmented family with nuisance set `H × [0,1]` and `H₁ = {(η*,0)}` or `H × {0}`". Input:
ass:infoeps of the augmented family at the reference. -/
theorem semipar_iv_aug_H1_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) 1)
    (hIE : (P.aug_52o hs hγ t0 ht0).NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) (r + 1) K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    LprDesign_55f P.β0 βhi K xd →
    let M := (P.aug_52o hs hγ t0 ht0).modelG_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((P.aug_52o hs hγ t0 ht0).natΔ L K xd σ0sq) ((P.aug_52o hs hγ t0 ht0).natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0
      wN Cn
    let U := (P.aug_52o hs hγ t0 ht0).noisyRawSet_52m L ((P.aug_52o hs hγ t0 ht0).natΔ L K xd σ0sq) σ0sq Θ S
    ∀ H₁ ⊆ augSet H (Icc (0 : ℝ) 1), H₁.Nonempty → ∀ uh eh, M.IsMax M.L U H₁ uh eh →
      M.Expand uh (augJ P.η0 t0) := by
  obtain ⟨Cs0, hm⟩ := (P.aug_52o hs hγ t0 ht0).nlbeta_c_H1_abs_55f (augD2ℓ_52o D2ℓ) L K xd σ0sq hσ
    (NlBetaAssH2_53o.aug_55c P hs hγ t0 ht0 h hCg hg) (QuNearF3w.aug_53l P hs hγ t0 ht0 hF3) hS hSκ hLn hK
  exact ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD =>
    hm Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE⟩

set_option maxHeartbeats 4000000 in
/-- **`thm:semipar`(iv)(c), the working ML with the nuisance ranging over ANY nonempty `H₁ ⊆ H`, general jets**
(`H₁ = {η*}`: fixed at `η*`; `H₁ = H`: maximised over `H`). Under `f_⋆`, every exact maximiser `ûₙ` of the WORKING
likelihood over the raw `Θ × H₁ × S` that is a stage statistic has its paper's local parameter
`linU_53p ûₙ = Δₙ⁻¹(ϑ̂ − ϑ₀)` (noise variance linear) satisfy:
1. `linU ûₙ = Γₙ⁻¹Zₙ + o_P(1)`, the working `Γₙ`, `Zₙ` at `(ϑ₀,η₀)`;
2. `linU ûₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)`, `Z⋆ₙ` the score of the `h_⋆`-model at the truth;
3. if measurable, `linU ûₙ ⇒ N(0,Γ⁻¹)` along every subsequence with the working `Γₙ → Γ ≻ 0`.

Hypotheses: the paper's on the family, `h_⋆`, `S` (compact in `(0,∞)`, `σ₀²` interior) and the design
(`NlBetaDesign_55f`); `ass:infoeps` is derived. -/
theorem semipar_iv_ml_H1_lin_55f
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd)
    {H₁ : Set (P2Vec r)} (hH1 : H₁ ⊆ H) (hne : H₁.Nonempty)
    (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1)) (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r)
    (hmax : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsMax
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).L
      (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh)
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
  have hxD := hQ.mem_55f
  have hDes := hQ.lpr_55f hd P.dim_lt hK
  obtain ⟨κ0, hSκ⟩ := S_log_55a σ0sq hσ hSc hSp
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h.base hF3 hσ hd hLn hD hxD hDes hK
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.base.nuis; exact hn.gt
  obtain ⟨Cs0, hW⟩ := P.semipar_iv_aug_H1_55f L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hF3 hS hSκ hLn hK 0
    ⟨le_rfl, zero_le_one⟩ (P.augW_infoEps_53l hs hγ L K xd σ0sq _ hIE)
  have hExp := hW Cs0 (κ0 + 1) le_rfl (by linarith) A0 (fun _ => 0) 0 (fun _ => le_rfl) le_rfl
    hd hD hxD hDes ((fun η => augJ η 0) '' H₁)
    (by rintro _ ⟨η, hη, rfl⟩; exact augJ_mem_augSet.2 ⟨hH1 hη, ⟨le_rfl, zero_le_one⟩⟩) (hne.image _)
  let Aa : P2Atoms (q + 1) (r + 1) K :=
    ((P.augW_53l hs hγ).atomsG_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
      ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ (κ0 + 1) Cs0 A0
      (fun _ => 0) 0).withL2Local
      ((P.augW_53l hs hγ).noisyRepB_52m (augD2ℓ_52o D2ℓ) (fun j => GaussianLean.R1.wP (γ j)) L K xd
        ((P.augW_53l hs hγ).natΔ L K xd σ0sq) ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) σ0sq hσ
        (fun n => max (2 * 2 / L n) 0) (κ0 + 1) Cs0) d
  have hconA := P.augW_mutContig_53l hs hγ L K xd σ0sq hσ ((P.augW_53l hs hγ).natΔ L K xd σ0sq)
    ((P.augW_53l hs hγ).natΔ_pos L K xd σ0sq) Aa hγ' hD hxD
  have h1 := P.working_of_aug_H1_55c L K xd σ0sq hσ hs hγ _ _ _ _ (P.augW_natΔ_53l hs hγ L K xd σ0sq) Aa Θ S H₁
    hExp hconA.2 Aw uh eh hmax hst
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.base.γ_nonneg j, by linarith [h.base.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hop := P.working_centre_op_star_53p L K xd σ0sq hσ hs hγ D2ℓ h.base hLn hK hIE A0 Aw hd hD hxD
  have hl1 := tim_linU_53p (P.natΔ L K xd σ0sq) hσ (fun n => P.natΔ_pos L K xd σ0sq n (Fin.last q)) hnz.2 h1 hop
  have hSt := P.augW_stab_53l L K xd hs hγ σ0sq hσ D2ℓ h.base hCg hg hLn hK hIE A0 hd hD hxD
  have hl2 := P.star_of_working_53l hs hγ L K xd σ0sq hσ A0 Aw
    (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) hSt hcE (hEig Aw) hl1
  refine ⟨hl1, hl2, fun hmeas φ Γ hφ hΓ hΓpd => ?_⟩
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h.base hCg hg
  have hLAN := (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_gen_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD
  exact P.law_of_star_53l L K xd σ0sq hσ hs hγ A0 Aw _ hSt hLAN hl2 hmeas φ Γ hφ hΓ hΓpd

end NlBetaFamily

end MLEJets.NlBeta
