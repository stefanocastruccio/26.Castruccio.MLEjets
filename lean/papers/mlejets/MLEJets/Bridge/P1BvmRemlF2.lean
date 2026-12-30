import MLEJets.Bridge.P1RemlF2
import MLEJets.Bridge.MeanBvmReml

/-!
# Part 1, `thm:bvm` for the restricted likelihood (flat prior on `ξ`), fixed design, from the paper's assumptions

* `P1ScoreFamily.contrKLZero_model`: `|𝒦ᴬₙ(0,η)| ≤ K` on `H` for the contrast data under `AllHyp`
  (`klM_zero_abs_le_of_l2` on the compressed representation `repA`);
* `P1ScoreFamily.likThmMeanBvM_model`: `LikThmMeanBvM` for the model of a jointly `C²` family
  (`MeanData.likThmMeanBvM_of_contrInputs` with `remlOpCond_model` and the contrast inputs of `P1RemlContrL2`);
* `P1ScoreFamily.bvm_reml_model`, **`thm_bvm_reml_paper_F2`**: the restricted-likelihood clause of `thm:bvm`
  (`prop_bvm_reml`): for every `ξ`, with nuisance prior a point mass at `η* ∈ H` or any probability on `H`, the REML
  posterior of `Δₙ⁻¹(ϑ-ϑ₀)` is asymptotically `N(Γₙ⁻¹Zₙ(η₀)(y - Mξ), Γₙ⁻¹)` in total variation in `Pξ`-probability,
  with posterior mean `Γₙ⁻¹Zₙ + o_P(1)` (`BvMLik`). No named inputs.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK GaussianLean.L2Compression Matrix
open ProbabilityTheory MLEJets.MeanE

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] [FiniteDimensional ℝ N] (P : P1ScoreFamily q N d) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
  {O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N} {trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ}
  {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)

local notation "𝓜" => P1ScoreFamily.model P K x hx Θ Dset O trE2 kl₁ kl₂

/-- **The KL part of the contrast data at `u = 0` is bounded on `H`** (`klM_zero_abs_le_of_l2` on `repA`). -/
theorem contrKLZero_model (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp (𝓜).E (𝓜).R U 𝒰 H H₁ →
      ∃ K' : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |(contrCov (P.covF hx) A hA).klM n 0 η| ≤ K' := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨hP, hF1, -, -, -, -, -, hN, -, -, hB⟩ := hAll
  obtain ⟨-, hball, -, -, -, hHc, hη₀, -, -, -, -⟩ := hP
  obtain ⟨c₁, C₁, hc₁, hF1ev⟩ := hF1
  obtain ⟨Cn, hNev⟩ := hN
  have hHH' : H ⊆ P.H' := fun η hη => hB η hη
  have h𝒰' : ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, u ∈ P.locSet (P.Δn K x hx) P.U n :=
    hNev.mono fun n hn u hu => (hn u hu _ hη₀).1
  have hspec0 : (P.repF hx).SpecOn 𝒰 H c₁ C₁ := hF1ev
  have hspec : (P.repA hx A hA).SpecOn 𝒰 H c₁ C₁ :=
    (P.repF hx).specOn_contr (fun n u η => P1CovData.l2Rep_intSymb n u η) hspec0
  have h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n := by
    filter_upwards [hball 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  obtain ⟨C₀, h5⟩ := P.repA_HF5 hx A hA hD hxD
  have hw : (P.repA hx A hA).HW (wN P.γ') := (l2Rep_HW (C := P.cov K x (P.Δn K x hx)) (Wh := P.whF hx)
    (DrE := P.DrE (P.Δn K x hx)) (D2rE := P.D2rE (P.Δn K x hx)) P.γ'_gt (envP1 (P.Δn K x hx) P.m P.Cs) :
      (P.repF hx).HW (wN P.γ'))
  exact klM_zero_abs_le_of_l2 (P.repA_whitens hx A hA) rfl h𝒰0 hHc hη₀ (fun η hη => P.H'_bd η (hHH' hη))
    hc₁ hspec h5 hw (P.rep_RegEnv K x _ (P.whF hx)) (P.rep_BddOn K x _ (P.whF hx) h𝒰' hHH')
    (P.rep_HN1on K x _ (P.whF hx) h𝒰' hHH')

local notation "𝓜g" => P1ScoreFamily.model P K x hx Θ Dset O (P1ScoreFamily.trG P K x hx)
  (P1ScoreFamily.klG P K x hx) (P1ScoreFamily.klM' P K x hx)

/-- **`thm:bvm`, restricted likelihood, for the model of a jointly `C²` family** (`prop_bvm_reml` with
`LikThmMeanBvM` derived). -/
theorem bvm_reml_model [MeasurableSpace N] [BorelSpace N] (hJ : P.JointC2) {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = P.covF hx) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset) (hK : ∀ n, 1 ≤ K n)
    (hΘ : Θ ∈ 𝓝 P.θ0) (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) (hinfo : InfoAss (𝓜g))
    {H : Set N} (hid : IdentAss (𝓜g) H) (hH : H ⊆ P.H') {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) D.meanExt.LA
        (fun n ω => (𝓜g).E.Z n (𝓜g).E.η₀ (D.meanExt.noise n ξ ω)) (fun n => (𝓜g).E.Γ n (𝓜g).E.η₀)
        (𝓜g).Uθ H₁ := by
  have hJm : ∀ a, Tendsto (fun n => (𝓜g).Jm n a) atTop atTop := P.Jm_tendsto hKt hγd
  have hΓ : GammaLink (𝓜g) := fun n => P.info_scale K x hx (P.Δn K x hx) n P.η0
  have hΔ : ∀ n a, (𝓜g).Δ n a = 1 / √((𝓜g).I n a a) := fun _ _ => rfl
  have hpsd : ∀ n, ((𝓜g).I n).PosSemidef := fun n => CovData.info_posSemidef _ n _
  have hnorm := info_norming (𝓜g) hΓ hΔ hpsd hJm hinfo
  have hUn : P.U ∈ 𝓝 P.θ0 := hJ.1.mem_nhds P.θ0_mem
  have hV := P.verifyLemma_model hx (O := O) (trE2 := P.trG K x hx) (kl₁ := P.klG K x hx)
    (kl₂ := P.klM' K x hx) hD hxD hK hΘ hΘU
  have hKL := P.klComparable_model K x hx Θ Dset O
  have hX : IsCovExper (𝓜g).E D.C := by rw [hDC]; exact CovData.isCovExper_toExper _
  have hop : MLEJets.RemlFin.RemlOpCond D.C := by
    rw [hDC]; exact P.remlOpCond_model hx hD hxD hK hΘ hΘU hnorm
  have hsig : MeanData.ContrSigC1 (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj) := by
    rw [hDC]; exact P.contrSigC1_model hx D.A D.A_inj hJ hD hxD hK hUn hKt hγd hinfo
  have hkl : MeanData.ContrKL (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj) := by
    rw [hDC]; exact P.contrKL_model hx D.A D.A_inj hD hxD D.card
  have htail : MeanData.ContrTailHS (𝓜g).E (𝓜g).R (contrCov D.C D.A D.A_inj) := by
    rw [hDC]; exact P.contrTailHS_model hx D.A D.A_inj hJ hD hxD hK hUn hKt hγd hinfo
  have hklZ : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp (𝓜g).E (𝓜g).R U 𝒰 H H₁ →
      ∃ K' : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |(contrCov D.C D.A D.A_inj).klM n 0 η| ≤ K' := by
    rw [hDC]; exact P.contrKLZero_model hx D.A D.A_inj hD hxD
  exact prop_bvm_reml (𝓜g) D.meanExt (D.likThmMeanBvM_of_contrInputs hX hop hsig hkl htail hklZ) hV hKL hΓ hΔ
    hpsd hJm P.ellipP P.scoreP hinfo hid hH hηs

end P1ScoreFamily

/-! ### For `P1ScoreLocal'` with the paper's `Θ` -/

section BvmRemlF2

variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:bvm`, restricted-likelihood clause (flat prior on `ξ`), fixed design, from the paper's assumptions
only** (hypotheses those of `cor_reml_paper_F2`): for every `ξ` and nuisance prior a point mass at `η* ∈ H` or any
probability on `H`, the REML posterior of `Δₙ⁻¹(ϑ-ϑ₀)` is asymptotically `N(Γₙ⁻¹Zₙ(η₀)(y - Mξ), Γₙ⁻¹)` in total
variation in `Pξ`-probability, with posterior mean `Γₙ⁻¹Zₙ + o_P(1)` (`BvMLik`, every prior density bounded,
continuous and positive at `ϑ₀`). -/
theorem thm_bvm_reml_paper_F2 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) D.meanExt.LA
        (fun n ω => (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)) (fun n => (𝓜).E.Γ n (𝓜).E.η₀) (𝓜).Uθ H₁ := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ))
    hR
  exact P1ScoreFamily.bvm_reml_model (Pe) hx hJ D hDC hD hxD hK hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hKt hγd hinfo hid
    (fun η hη => ⟨hH hη, hHR hη⟩) hηs

end BvmRemlF2

end MLEJets.Bridge
