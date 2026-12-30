import MLEJets.Bridge.SemiparIvMain_53l

/-!
# `thm:semipar` branch (iv): the WORKING maximum likelihood estimator under `f_⋆`

Paper: `supp/semipar.tex`, `thm:semipar`(c) ("the maximum likelihood estimator of the working family, with the
nuisance fixed …, behaves as if the working family were correct") in the branch of `thm:part2`(c), and the proof
paragraph "Unknown smoothness" (comparison point `(ϑ₀,η*,0)`, `L_n = O_P(1)` by contiguity, `thm:lk-main`(c3)).

Route (the (vi) pattern of 52e/52i): `prop:nlbeta`(c) for the augmented family with the working reference `(η₀,0)`
(`semipar_iv_aug_53l`, `t₀ = 0`); on the slice the augmented model is the working model (`augW_*_53l`), so every
working maximiser is an augmented maximiser with nuisance `(η₀,0)` and expands under the working truth; the stage
laws at `(η₀,0)` and at the truth `(η₀,1)` are mutually contiguous (`augW_mutContig_53l`), so the `o_P(1)` remainder
of a stage statistic transfers to `f_⋆`.

* `starLaw_53l`: the law of the data sequence under `f_⋆` (independent `N(0, Σ[f_{ϑ₀,η₀}(1+h_⋆)] + σ₀²I)`);
* `working_of_aug_53l` (generic in the norming): the transfer;
* **`semipar_iv_working_53l`**: every exact maximiser of the WORKING likelihood over the raw `Θ × {η₀} × S`
  (working natural norming), computed from the stage data, satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `f_⋆`, with the
  WORKING `Γₙ`, `Zₙ` at `(ϑ₀,η₀)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)
open AsymptoticStats (ConvP)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **The law of the data sequence under the truth `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)`** (plus noise of variance `σ₀²`):
independent `N(0, Σ[f_⋆] + σ₀²I)` at each stage (the augmented model at the nuisance `(η₀,1)`; the covariance does
not depend on the norming `Δ`, which enters only through the parametrisation). -/
def starLaw_53l (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) : Measure (∀ n, Fin (K n) → ℝ) :=
  Measure.infinitePi fun n => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.law n 0 (augJ P.η0 1)

/-- The stage field spectral density of `starLaw_53l` is `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)`. -/
lemma starLaw_F_53l (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) (ω : EuclideanSpace ℝ (Fin d)) :
    ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).F n 0 (augJ P.η0 1) ω =
      Real.exp (P.ℓ P.ϑ0 P.η0 ω) * (1 + hs.h ω) := by
  have hpos : 0 < 1 + 1 * hs.h ω := by
    have := (hs.one_add_Icc_52o hγ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) ω).1
    linarith [hs.m0_pos]
  rw [P.aug_noisyCov_F_52o hs hγ 0 ⟨le_rfl, zero_le_one⟩ L K xd Δ hΔ σ0sq hσ n 0 P.η0 1 ω hpos, one_mul]
  show Real.exp (P.ℓ (P.cpt L Δ n 0) P.η0 ω) * _ = _
  rw [P.cpt_zero]

/-- **Transfer from the augmented model at `(η₀,0)` to the working ML under `f_⋆`** (generic in the norming, the
two normings being equal). -/
theorem working_of_aug_53l (Δ₁ : ℕ → Fin (q + 1) → ℝ) (hΔ₁ : ∀ n a, 0 < Δ₁ n a)
    (Δ₂ : ℕ → Fin (q + 1) → ℝ) (hΔ₂ : ∀ n a, 0 < Δ₂ n a) (e : Δ₁ = Δ₂)
    (Aa : P2Atoms (q + 1) (r + 1) K) (Θ : Set (Fin q → ℝ)) (S : Set ℝ)
    (hExp : ∀ uh eh, (((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aa).IsMax
      (((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aa).L
      ((P.augW_53l hs hγ).noisyRawSet_52m L Δ₁ σ0sq Θ S) {(P.augW_53l hs hγ).η0} uh eh →
      (((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aa).Expand uh (P.augW_53l hs hγ).η0)
    (hcon : P2Contig
      (fun n => (((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aa).Pn n 0
        (((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aa).η0)
      (fun n => (((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aa).Pn n 0 (augJ P.η0 1)))
    (Aw : P2Atoms (q + 1) r K) (uh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (eh : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec r)
    (hmax : ((P.noisyCov L K xd Δ₂ hΔ₂ σ0sq hσ).toModel Aw).IsMax
      ((P.noisyCov L K xd Δ₂ hΔ₂ σ0sq hσ).toModel Aw).L (P.noisyRawSet_52m L Δ₂ σ0sq Θ S) {P.η0} uh eh)
    (hst : (P.noisyCov L K xd Δ₂ hΔ₂ σ0sq hσ).toGauss.IsStageStat uh) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ Δ₂ hΔ₂)
      (fun n ω => uh n ω - P2act (((P.noisyCov L K xd Δ₂ hΔ₂ σ0sq hσ).toModel Aw).Γn n
        ((P.noisyCov L K xd Δ₂ hΔ₂ σ0sq hσ).toModel Aw).η0)⁻¹
        (((P.noisyCov L K xd Δ₂ hΔ₂ σ0sq hσ).toModel Aw).Z n ((P.noisyCov L K xd Δ₂ hΔ₂ σ0sq hσ).toModel Aw).η0 ω))
      atTop 0 := by
  subst e
  set Ma := ((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aa with hMa
  set Mw := (P.noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toModel Aw with hMw
  -- a working maximiser is an augmented maximiser on the slice
  have hmaxA : Ma.IsMax Ma.L ((P.augW_53l hs hγ).noisyRawSet_52m L Δ₁ σ0sq Θ S) {(P.augW_53l hs hγ).η0} uh
      (fun _ _ => augJ P.η0 0) := by
    intro n ω
    obtain ⟨hu, he, hle⟩ := hmax n ω
    have he' : eh n ω = P.η0 := he
    refine ⟨hu, rfl, fun u hu' η hη => ?_⟩
    have hη' : η = augJ P.η0 0 := hη
    rw [hη']
    have h1 := P.augW_L_53l hs hγ L K xd σ0sq hσ Δ₁ hΔ₁ Aa Aw n u P.η0 ω
    have h2 := P.augW_L_53l hs hγ L K xd σ0sq hσ Δ₁ hΔ₁ Aa Aw n (uh n ω) P.η0 ω
    rw [h1, h2]
    have := hle u hu' P.η0 rfl
    rwa [he'] at this
  have hE := hExp uh (fun _ _ => augJ P.η0 0) hmaxA
  unfold P2Model.Expand at hE
  have hfun : (fun n (ω : Ma.Ω) => uh n ω - P2act (Ma.Γn n Ma.η0)⁻¹ (Ma.Z n (P.augW_53l hs hγ).η0 ω)) =
      (fun n (ω : Ma.Ω) => uh n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.Z n Mw.η0 ω)) := by
    funext n ω
    have h1 := P.augW_Γn_53l hs hγ L K xd σ0sq hσ Δ₁ hΔ₁ Aa Aw n
    have h2 := P.augW_score_53l hs hγ L K xd σ0sq hσ Δ₁ hΔ₁ Aa Aw n 0 P.η0 ω
    show uh n ω - P2act (Ma.Γn n Ma.η0)⁻¹ (Ma.score n 0 (augJ P.η0 0) ω) =
      uh n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.score n 0 P.η0 ω)
    rw [h1, h2]
  rw [hfun] at hE
  rw [tendstoInMeasure_zero_iff_convP_norm] at hE
  have hZ0 := (P.noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toGauss.isStageStat_score Aw (fun _ => 0) P.η0
  refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ?_
  exact ((P.augW_53l hs hγ).noisyCov L K xd Δ₁ hΔ₁ σ0sq hσ).toGauss.convP_stage_transfer' Aa hcon
    (X := fun n ω => ‖uh n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.Z n Mw.η0 ω)‖)
    (fun n ω ω' h => by
      show ‖uh n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.score n 0 P.η0 ω)‖ =
        ‖uh n ω' - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.score n 0 P.η0 ω')‖
      rw [hst n ω ω' h]
      exact congrArg (fun z => ‖uh n ω' - P2act (Mw.Γn n Mw.η0)⁻¹ z‖) (hZ0 n ω ω' h)) hE

/-- **`thm:semipar`(iv)(c), the working maximum likelihood estimator with the nuisance fixed at `η₀`, under the
truth `f_⋆`**, `(τ,β)` jets, unknown smoothness, measurement error. Hypotheses: the working family's package
`NlBetaAss_52m`, `QuNearF3w`, the gradient bound of `h_⋆`, and the design/scale hypotheses of
`nlbeta_c_paper_53h`. Conclusion: every exact maximiser `ûₙ` of the WORKING likelihood (working model, working
natural norming `Δₙ`, any atoms) over the paper's raw `Θ × {η₀} × S`, computed from the stage data, satisfies
`ûₙ − Γₙ⁻¹Zₙ → 0` in probability under `f_⋆`, with the WORKING `Γₙ`, `Zₙ` at `(ϑ₀,η₀)`. -/
theorem semipar_iv_working_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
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
  obtain ⟨Cs0, hmain⟩ := P.semipar_iv_aug_53l hs hγ L K xd D2ℓ σ0sq hσ h hCg hg hF3 h2 hS hSκ hLn hK 0
    ⟨le_rfl, zero_le_one⟩
  refine ⟨Cs0, fun Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hb hdes
    Aw uh eh hmax hst => ?_⟩
  have hExp := hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD Ds hD₂ m hmd hβm hm hCh hfill hb hdes
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.gt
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

end NlBetaFamily

end MLEJets.NlBeta
