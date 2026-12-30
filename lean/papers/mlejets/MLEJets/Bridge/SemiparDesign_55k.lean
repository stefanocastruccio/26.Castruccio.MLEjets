import MLEJets.Bridge.SemiparRowBundle_55c
import MLEJets.Bridge.SemiparIvML_55f
import MLEJets.Bridge.ThmPart2_55i

/-!
# `thm:semipar`, the whole row

What this round adds to `semipar_paper_55c`:

* **Branch (iv) on both design classes of `prop:nlbeta`** (`NlBetaDesign_55f`: the hypothesis of `prop:nlorders`, or
  `ass:nlregular` as written), `ass:infoeps` derived: LAN `semipar_iv_lan_same_55k`, stability `augW_stab_55k`, one-step
  `semipar_iv_onestep_star_lin_55k`, minimax bound `semipar_iv_lamMin_lin_55k`, ML with `h_⋆` known `semipar_iv_truth_55k`;
  the working ML is `semipar_iv_ml_H1_lin_55f`.
* **The minimax bound and its attainment in the paper's coordinate** (`σ_ε²` itself): the bound is
  `semipar_{ii,iii}_lamMin_lin_55i` and `semipar_iv_lamMin_lin_55k`; attainment in branches (ii), (iii) by the working ML over
  any nonempty `H₁ ⊆ H` is `semipar_ml_attains_lin_55k`.
* **Branch (iii) on `ass:nlregular` designs**: `P1ScoreFamily.infoEpsJet_locreg_55i` derives `InfoEpsJet` there, which is the
  design input of every branch (ii) theorem.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.Skeleton.LK ProbabilityTheory

variable {q r r' d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq) (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

/-- **`thm:semipar`(b)–(c), branches (ii), (iii), ML in the paper's coordinate**: under `f_⋆`, every maximiser of the working
likelihood over `Θ × H₁ × S`, any nonempty `H₁ ⊆ H` (written in the augmented experiment, where it is
`ι(H₁ × {0})`), has the expansion, attains the bound of `semipar_{ii,iii}_lamMin_lin_55i` under the local alternatives
`ϑ₀^ε + Δₙh` (noise variance linear), and has the limit law. `ass:identeps` is for `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)`. The estimator does not
use `h_⋆`. -/
theorem semipar_ml_attains_lin_55k (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H H₁ : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H') (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (P.augN A hs).noisyLinSet ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
          ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n
            (noisyLinG ((P.augN A hs).natΔ K x σ0sq) σ0sq n v) (P.augN A hs).η0))
        (multivariateGaussian 0 (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
          ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n 0 (P.augN A hs).η0))).toReal)
    {S : ∀ n, EuclideanSpace ℝ (Fin (((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq)
          ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq hσ).K n)) → (Fin (q + 1) → ℝ) × P2Vec r'}
    (hS : MaxSel ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
        hσ).covData.toExper.L
      (Pb ((P.augN A hs).noisyCov K x ((P.augN A hs).natΔ K x σ0sq) ((P.augN A hs).natΔ_pos K x σ0sq) σ0sq
        hσ).covData.toExper (P.augN A hs).η0)
      ((P.augN A hs).noisyLocSetS ((P.augN A hs).natΔ K x σ0sq) σ0sq Θ Sσ) (A.ι '' (H₁ ×ˢ {0})) S) :
    (P.augN A hs).EffK_55i K x σ0sq hσ
      (fun n ω => noisyLinH ((P.augN A hs).natΔ K x σ0sq) σ0sq n (S n ω).1) (P.augN A hs).η0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK
    (P.jetInfoLower_of_infoEpsJet hK hγd hjet)
  obtain ⟨p1, p2, p3, p4⟩ := P.semiparHA_props A hs hHc hHv hη₀ hH
  exact (P.augN A hs).part2_b_ml_lin_55i K x σ0sq hσ hU hd hγd hK hD hxD
    ((P.augN A hs).infoEpsJet_of_jetInfoLower_55i hσ hU hd hγd hD hxD hK hjA) (P.augN_jointC2 A hs hJ)
    p1 p2 p4 (H₁ := A.ι '' (H₁ ×ˢ {0}))
    (Set.image_mono (Set.prod_mono hH₁ (by simp))) ((hne.prod (Set.singleton_nonempty _)).image _)
    p3 hΘ hΘU hSc hSpos hS0 hkl hS

end MLEJets.Bridge.P1ScoreFamily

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
/-- **(a) LAN at `f_⋆` with the working `Δₙ`, `Γ⋆ₙ − Γₙ → 0`, general jets, both design classes of `prop:nlbeta`.** -/
theorem semipar_iv_lan_same_55k
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).LAN
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) :=
  P.semipar_iv_lan_same_J_53l L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) hK)
    A0 Aw hd hD hQ.mem_55f

/-- **(a) (c1)–(c3) between the working truth and `f_⋆`, general jets, both design classes of `prop:nlbeta`.** -/
theorem augW_stab_55k
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Aw : P2Atoms (q + 1) r K)
    (A : P2Atoms (q + 1) (r + 1) K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    P.AugStabConcl_53l L K xd hs hγ σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A :=
  P.augW_stab_53l L K xd hs hγ σ0sq hσ D2ℓ h hCg hg hLn hK
    (P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) hK) A hd hD hQ.mem_55f

set_option maxHeartbeats 1600000 in
/-- **(b) The local asymptotic minimax bound on the working scale, noise variance linear, general jets, both design classes of `prop:nlbeta`.** -/
theorem semipar_iv_lamMin_lin_55k
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    LamMinimaxAt ((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).η0 ∧
    Tendsto (fun n => (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Γn n
      (((P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).noisyCov L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0 -
      ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n P.η0)
      atTop (𝓝 0) :=
  P.semipar_iv_lamMin_lin_J_55i L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) hK)
    A0 Aw hd hD hQ.mem_55f

set_option maxHeartbeats 1600000 in
/-- **(b) ML with `h_⋆` known, or with the nuisance over any nonempty `H₁ ⊆ H × [0,1]`, at the truth `(η₀,1)`**: `prop:nlbeta`(c)
for the augmented family, both design classes. -/
theorem semipar_iv_truth_55k
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd)
    (A : P2Atoms (q + 1) (r + 1) K) {H₁ : Set (P2Vec (r + 1))} (hH₁ : H₁ ⊆ augSet H (Icc (0 : ℝ) 1)) (hne : H₁.Nonempty) :
    let Q := P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩
    let M := (Q.noisyCov L K xd (Q.natΔ L K xd σ0sq) (Q.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∀ uh eh, M.IsMax M.L (Q.noisyRawSet_52m L (Q.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh → M.Expand uh Q.η0 :=
  (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_c_H1_paper_55f L K xd σ0sq hσ
    (NlBetaAssH2_53o.aug_55c P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg)
    (QuNearF3w.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ hF3) hSc hSp hS hLn hK hd hD hQ A hH₁ hne

set_option maxHeartbeats 1600000 in
/-- **(c) the paper's one-step, nuisance at any `η* ∈ H`, paper's coordinate, general jets, both design classes of `prop:nlbeta`.** -/
theorem semipar_iv_onestep_star_lin_55k
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd)
    (ηs : P2Vec r) (hηs : ηs ∈ H)
    (vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Il : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (hvs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Il)
    (hvt : P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)) vt)
    (hadm : ∀ i j, TendstoInMeasure
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n) (Il n ω) i j -
        (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp (vt n ω)) i)⁻¹ *
          P2norm (P.natΔ L K xd σ0sq n)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Info n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs) i j *
          (kLin_53p (P.natΔ L K xd σ0sq) σ0sq n (WithLp.ofLp (vt n ω)) j)⁻¹) atTop 0) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω) -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω) -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 ∧
    ((∀ n, AEMeasurable (fun ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω) (Il n ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score n
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq n (vt n ω)) ηs ω))
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => oneStepLinP_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (vt (φ k) ω)
            (Il (φ k) ω)
            (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).score (φ k)
              (linGP_53p (P.natΔ L K xd σ0sq) σ0sq (φ k) (vt (φ k) ω)) ηs ω)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹)) :=
  P.semipar_iv_onestep_star_lin_J_53p L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) hK)
    A0 Aw hd hD hQ.mem_55f ηs hηs vt Il hvs hIs hvt hadm

end NlBetaFamily

end MLEJets.NlBeta
end
