import MLEJets.Bridge.SemiparIvAss_53l
import MLEJets.Bridge.P2CNuisMLStarAff_51p
import MLEJets.Bridge.P2CNuisOneStepAff_51p

/-!
# `thm:semipar` branch (iv) (`thm:part2`(c): unknown smoothness, measurement error)

Paper: `supp/semipar.tex`, `thm:semipar` with the hypotheses "of Theorem `thm:part2`(c)", proof paragraph
"Unknown smoothness". The working family `P` (an `NlBetaFamily`) satisfies `ass:nlbeta`/`ass:F` (`NlBetaAss_52m`)
and `ass:F`(iii) on `Θ'` (`QuNearF3w`); the data have spectral density `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)` (plus noise),
`h_⋆ : HStar d γ'` with the Setting's gradient bound `|∇_ω h_⋆| ≤ C_g w_{γ'} w₁`.

* `NlBetaCConcl_53l Q D2ℓ γ L K xd σ0sq hσ Θ S`: the conclusion of `prop:nlbeta`(c) (`nlbeta_c_paper_53h`) for a
  family `Q` (every maximiser of the likelihood over the raw `Θ × {η₀} × S` expands efficiently under `P_{ϑ₀,η₀}`);
* **`semipar_iv_aug_53l`**: `NlBetaCConcl_53l` for the augmented family `P.aug_52o hs hγ t₀ ht₀` at EVERY reference
  `t₀ ∈ [0,1]`, for `(τ,β)` jets, from the working family's package only;
* **`semipar_iv_truth_53l`** (`t₀ = 1`): the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` (`h_⋆` and `η₀` known) at the truth `f_⋆`:
  its maximum likelihood estimator expands efficiently, `Δ⋆ₙ⁻¹(ϑ̂−ϑ₀) = Γ⋆ₙ⁻¹Z⋆ₙ + o_P(1)` under `f_⋆`
  (the efficient estimator of `thm:semipar`(b), "the model with `h_⋆` known");
* `augW_53l` (`t₀ = 0`) and the slice identifications `augW_rawInfo_53l`, `augW_natΔ_53l`, `augW_L_53l`,
  `augW_score_53l`, `augW_Info_53l`, `augW_Γn_53l`, `augW_QM_53l`, `augW_rawSet_53l`: on the slice `t = 0` the
  augmented model IS the working model (likelihood, score, information, norming, laws, maximisation set);
* `augW_mutContig_53l`: the laws of the stage data under the working truth `f_{ϑ₀,η₀}` and under `f_⋆` are mutually
  contiguous (`thm:lk-main`(c3), `noisy_mutContig_eta`, `|log(1+h_⋆)| ≤ (C_⋆/m₀)w_{γ'}`, `2γ' > d`);
* **`semipar_iv_working_53l`**: **the WORKING maximum likelihood estimator, nuisance fixed at `η₀`, under `f_⋆`**:
  every exact maximiser `ûₙ` of the working likelihood over the paper's raw `Θ × {η₀} × S` (working natural norming
  `Δₙ`) that is a statistic of the stage data satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` under `f_⋆`, with `Γₙ`, `Zₙ` the
  working normalised information and score at `(ϑ₀,η₀)`: it behaves as if the working family were correct.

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

/-- **The conclusion of `prop:nlbeta`(c), nuisance fixed at the reference `η₀`** (`nlbeta_c_paper_53h`), for a
family `Q`: every exact maximiser of the likelihood of `modelG_52m` (natural norming) over the raw
`Θ × {η₀} × S` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ + o_P(1)` under `P_{ϑ₀,η₀}`. -/
def NlBetaCConcl_53l {q r : ℕ} (Q : NlBetaFamily q r d)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (γ : Fin q → ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (Θ : Set (Fin q → ℝ)) (S : Set ℝ) (κ0 : ℝ) : Prop :=
  ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design (Q.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (Q.natΔ L K xd σ0sq)
      (Q.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    ∀ {D₂ : Set (EuclideanSpace ℝ (Fin d))}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m →
    2 * Q.β0 < 2 * (m : ℝ) + 2 → closeExp d m < 1 - d / (2 * Q.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    ∀ uh eh, (Q.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (Q.natΔ L K xd σ0sq)
      (Q.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).IsMax
      (Q.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (Q.natΔ L K xd σ0sq)
        (Q.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).L
      (Q.noisyRawSet_52m L (Q.natΔ L K xd σ0sq) σ0sq Θ S) {Q.η0} uh eh →
      (Q.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (Q.natΔ L K xd σ0sq)
        (Q.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn).Expand uh Q.η0

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- `nlbeta_c_paper_53h` in the form `NlBetaCConcl_53l`. -/
theorem nlbetaCConcl_of_53l (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    P.NlBetaCConcl_53l D2ℓ γ L K xd σ0sq hσ Θ S κ0 :=
  P.nlbeta_c_paper_53h L K xd D2ℓ σ0sq hσ h hF3 h2 hS hSκ hLn hK

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

/-- **`thm:semipar`(iv), `prop:nlbeta`(c) for the augmented family at every reference `t₀ ∈ [0,1]`, `(τ,β)` jets**:
from the working family's `NlBetaAss_52m`, `QuNearF3w` and the gradient bound of `h_⋆` alone. -/
theorem semipar_iv_aug_53l (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (t0 : ℝ) (ht0 : t0 ∈ Icc (0 : ℝ) 1) :
    (P.aug_52o hs hγ t0 ht0).NlBetaCConcl_53l (augD2ℓ_52o D2ℓ) γ L K xd σ0sq hσ Θ S κ0 :=
  (P.aug_52o hs hγ t0 ht0).nlbetaCConcl_of_53l L K xd (augD2ℓ_52o D2ℓ) σ0sq hσ
    (NlBetaAss_52m.aug_53l P hs hγ t0 ht0 h hCg hg) (QuNearF3w.aug_53l P hs hγ t0 ht0 hF3) h2 hS hSκ hLn hK

/-- **`thm:semipar`(iv) at the truth** (`t₀ = 1`): the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` with `h_⋆`, `η₀` known, whose
truth is `f_⋆`: its maximum likelihood estimator over the raw `Θ × S` (unknown smoothness, noise) satisfies
`Δ⋆ₙ⁻¹(ϑ̂−ϑ₀) = Γ⋆ₙ⁻¹Z⋆ₙ + o_P(1)` under `f_⋆` (natural norming `Δ⋆ₙ` of that model). -/
theorem semipar_iv_truth_53l (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).NlBetaCConcl_53l (augD2ℓ_52o D2ℓ) γ L K xd σ0sq hσ Θ S κ0 :=
  P.semipar_iv_aug_53l hs hγ L K xd D2ℓ σ0sq hσ h hCg hg hF3 h2 hS hSκ hLn hK 1 ⟨zero_le_one, le_rfl⟩

/-! ### The slice `t = 0`: the augmented model is the working model -/

/-- The augmented family with the working reference `(η₀, 0)`. -/
abbrev augW_53l : NlBetaFamily q (r + 1) d := P.aug_52o hs hγ 0 ⟨le_rfl, zero_le_one⟩

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

lemma augW_rawDF_53l : (P.augW_53l hs hγ).rawDF L = P.rawDF L := by
  funext n a
  unfold rawDF
  split_ifs with ha
  · rfl
  · funext ω
    show P.Dℓ P.ϑ0 (augP (augJ P.η0 0)) ω _ * Real.exp ((P.augW_53l hs hγ).ℓ P.ϑ0 (augJ P.η0 0) ω) = _
    rw [augP_J, aug_ℓ_slice_52o]
    rfl

lemma augW_rawInfo_53l : (P.augW_53l hs hγ).rawInfo L K xd σ0sq = P.rawInfo L K xd σ0sq := by
  funext n
  have h1 : (P.augW_53l hs hγ).rawS0 K xd σ0sq n = P.rawS0 K xd σ0sq n := by
    unfold rawS0
    congr 2
    funext ω
    show Real.exp ((P.augW_53l hs hγ).ℓ P.ϑ0 (augJ P.η0 0) ω) = _
    rw [aug_ℓ_slice_52o]
  have h2 : (P.augW_53l hs hγ).rawDS L K xd n = P.rawDS L K xd n := by
    funext a
    unfold rawDS
    rw [augW_rawDF_53l]
  unfold rawInfo
  rw [h1, h2]

/-- **The natural norming of the augmented family on the slice is the working one.** -/
lemma augW_natΔ_53l : (P.augW_53l hs hγ).natΔ L K xd σ0sq = P.natΔ L K xd σ0sq := by
  funext n a
  unfold natΔ
  rw [augW_rawInfo_53l]

variable (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)

/-- The raw maximisation sets of the augmented and the working family coincide. -/
lemma augW_rawSet_53l (Θ : Set (Fin q → ℝ)) (S : Set ℝ) :
    (P.augW_53l hs hγ).noisyRawSet_52m L Δ σ0sq Θ S = P.noisyRawSet_52m L Δ σ0sq Θ S := rfl

lemma augW_Sig_53l (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) :
    ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n u (augJ η 0) =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n u η :=
  P.aug_noisyCov_Sig_slice_52o hs hγ 0 ⟨le_rfl, zero_le_one⟩ L K xd Δ hΔ σ0sq hσ n u η

lemma augW_logLikY_53l (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r)
    (y : EuclideanSpace ℝ (Fin (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.N n))) :
    ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY n u (augJ η 0) y =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY n u η y := by
  unfold P2GaussCovData.logLikY
  rw [augW_Sig_53l]
  have e : ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n 0
      ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.η0 =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.Sig n 0 (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.η0 :=
    P.augW_Sig_53l hs hγ L K xd σ0sq hσ Δ hΔ n 0 P.η0
  rw [e]
  rfl

variable (Aa : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K)

/-- **On the slice, the augmented log-likelihood is the working one.** -/
lemma augW_L_53l (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) (ω : ∀ n, Fin (K n) → ℝ) :
    (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).L n u (augJ η 0) ω =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aw).L n u η ω := by
  have h := P.augW_logLikY_53l hs hγ L K xd σ0sq hσ Δ hΔ n u η (WithLp.toLp 2 (ω n))
  exact h

/-- **On the slice, the augmented score is the working one.** -/
lemma augW_score_53l (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) (ω : ∀ n, Fin (K n) → ℝ) :
    (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).score n u (augJ η 0) ω =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aw).score n u η ω := by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (u + t • EuclideanSpace.single a 1) (augJ η 0) (WithLp.toLp 2 (ω n))) 0) =
    WithLp.toLp 2 (fun a => deriv (fun t : ℝ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (u + t • EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω n))) 0)
  simp only [augW_logLikY_53l]
  rfl

/-- **On the slice, the augmented information is the working one.** -/
lemma augW_Info_53l (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) :
    (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).Info n u (augJ η 0) =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aw).Info n u η := by
  show Matrix.of (fun a b => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.infoU n u (augJ η 0) a b /
      (Δ n a * Δ n b)) =
    Matrix.of (fun a b => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.infoU n u η a b / (Δ n a * Δ n b))
  simp only [P2GaussCovData.infoU, augW_logLikY_53l, augW_Sig_53l]
  rfl

lemma augW_Γn_53l (n : ℕ) :
    (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).Γn n
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).η0 =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aw).Γn n ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aw).η0 := by
  unfold P2Model.Γn
  exact congrArg _ (P.augW_Info_53l hs hγ L K xd σ0sq hσ Δ hΔ Aa Aw n 0 P.η0)

/-- On the slice, the law of the data is the working law. -/
lemma augW_QM_53l (η : P2Vec r) :
    (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).QM (augJ η 0) =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aw).QM η := by
  show (Measure.infinitePi fun n => ((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.law n 0 (augJ η 0)) =
    Measure.infinitePi fun n => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.law n 0 η
  simp only [P2GaussCovData.law, augW_Sig_53l]
  rfl

/-- **`thm:lk-main`(c3) between the working truth and `f_⋆`**: the stage laws of the augmented model at `(η₀,0)`
(the working truth `f_{ϑ₀,η₀}`) and at `(η₀,1)` (the truth `f_⋆`) are mutually contiguous. -/
theorem augW_mutContig_53l (hγ' : (d : ℝ) < 2 * γ') {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    P2MutContig (fun n => (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).Pn n 0 (augJ P.η0 1))
      (fun n => (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).Pn n 0
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel Aa).η0) := by
  refine (P.augW_53l hs hγ).noisy_p2MutContig_eta L K xd Δ hΔ σ0sq hσ Aa hD hxD (Cη := hs.C / hs.m0) hγ'
    (fun ω => ?_)
  show |(P.augW_53l hs hγ).ℓ P.ϑ0 (augJ P.η0 1) ω - (P.augW_53l hs hγ).ℓ P.ϑ0 (augJ P.η0 0) ω| ≤ _
  simp only [aug_ℓ_52o, augP_J, augL_J, wP_eq_wN]
  have e : P.ℓ P.ϑ0 P.η0 ω + Real.log (1 + 1 * hs.h ω) - (P.ℓ P.ϑ0 P.η0 ω + Real.log (1 + 0 * hs.h ω)) =
      Real.log (1 + 1 * hs.h ω) - Real.log (1 + 0 * hs.h ω) := by ring
  rw [e]
  exact hs.abs_log_ratio_le_52o hγ ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ ω

end NlBetaFamily

end MLEJets.NlBeta
