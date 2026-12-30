import MLEJets.Bridge.SemiparNoisyPost_52l

/-!
# `thm:semipar`(c), posterior, measurement error, unknown mean (restricted likelihood, flat prior)

The companion of `SemiparNoisyPost_52l` for the unknown-mean clause of `thm:bvm` (`prop:bvm`): data `Xξ + Y`, `Y`
with spectral density `f⋆ = f_{ϑ₀,η₀}(1+h*)` plus measurement error; for every `ξ`, the restricted posterior and the
flat-prior marginal posterior of the local parameter are `BvMLik'` under `P_ξ`, centred at `Γₙ⋆⁻¹Zₙ⋆(y − Xξ)`, for
every nuisance prior carried by any `H₁ ⊆ ι(H × [0,1])`, in particular by the working slice `ι(H × {0})`.
Route: `noisy_reml_bvm_lin_paper_52g` (joint-nuisance part) for `P.augN A hs`, `H_A = ι(H × [0,1])`, properness by
`noisy_lin_contOn`, `MeanData.continuousOn_LA_comp`, `bvmLik'_of_bvmLik_ev` (as in `noisy_reml_bvm_lin_paper_52h`).

* `semipar_noisy_post_reml_52l` (generic, from `ass:infoeps` of the `h*`-model);
* **`semipar_noisy_post_reml_ii_52l`**, **`semipar_noisy_post_reml_iii_52l`** (branches (ii), (iii)).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior, measurement error, unknown mean, from `ass:infoeps` of the `h*`-model at the
truth**: the hypotheses of `semipar_noisy_post_52l` plus regressors `Xr` (injective) and contrasts `Ac` spanning
`ker Xrᵀ`. For every nuisance prior carried by any `H₁ ⊆ ι(H × [0,1])` and every `ξ`, the restricted posterior and
the flat-prior marginal posterior are `BvMLik'` under `P_ξ`. -/
theorem semipar_noisy_post_reml_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjetA : (PA).JetInfoLower K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (CA).covData Xr hXr Ac hspan hk
    (∀ H₁ ⊆ semiparHA A H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁ ∧
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.LFlat n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) := by
  intro Dm H₁ hH₁ ξ
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, -⟩ := (PA).natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r' K) hD hxD hK hγd
    ((PA).hinfo_of_jetInfoLower K x σ0sq hjetA)
  have hklM := (PA).klM_lower_of_klFwd_lin K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ hΔ0 hΘU hSpos
    (exists_Icc_of_isCompact hSc hSpos) hkl
  have h52 := (PA).noisy_reml_bvm_lin_paper_52g K x σ0sq hσ hU hd hγd hK hjetA hD hxD hΘ hΘU hSc hSpos hS0 hklM
    Xr hXr Ac hspan hk
  obtain ⟨hHAc, hHAv, hHA0, hHA⟩ := P.semiparHA_props A hs hHc hHv hη₀ hH
  have hΘe : Θ ⊆ (PA).U := by
    obtain ⟨ε, hε, hm⟩ := hΘU
    exact fun θ hθ => hm θ hθ θ (by simpa using hε)
  have hLcomp : ∀ᶠ n in atTop, ∃ Kc : Set (Fin (q + 1) → ℝ), IsCompact Kc ∧
      (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n ⊆ Kc ∧ ∀ y, ContinuousOn (fun z : (Fin (q + 1) → ℝ) × P2Vec r' =>
        Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n z.1) z.2 y) (Kc ×ˢ semiparHA A H) := by
    refine Eventually.of_forall fun n => ?_
    obtain ⟨Kc, hKc, hsub, hc⟩ := (PA).noisy_lin_contOn K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ
      hΘc hΘe hSc hSpos hHA n
    exact ⟨Kc, hKc, hsub, fun y => Dm.continuousOn_LA_comp hc y⟩
  have hflat : Dm.LFlat = Dm.meanExt.LA := Dm.LFlat_eq_LA
  have h2 := h52.2 (P.augN_jointC2 A hs hJ) _ hHAc hHAv hHA0 hHA H₁ hH₁ ξ
  refine ⟨bvmLik'_of_bvmLik_ev h2.1 hHAc hH₁ hLcomp, ?_⟩
  rw [hflat]
  have h3 := h2.2
  rw [hflat] at h3
  exact bvmLik'_of_bvmLik_ev h3 hHAc hH₁ hLcomp

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior, branch (ii), unknown mean**: `semipar_noisy_post_reml_52l` from `ass:infoeps` of
the working family (`InfoEpsJet`); nuisance priors carried by the working slice `ι(H × {0})`, or by any
`H₁ ⊆ ι(H × [0,1])`. -/
theorem semipar_noisy_post_reml_ii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (CA).covData Xr hXr Ac hspan hk
    (∀ H₁ ⊆ A.ι '' (H ×ˢ {(0 : ℝ)}), ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁ ∧
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.LFlat n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) ∧
    (∀ H₁ ⊆ semiparHA A H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁ ∧
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.LFlat n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) := by
  intro Dm
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK
    (P.jetInfoLower_of_infoEpsJet hK hγd hjet)
  have h := P.semipar_noisy_post_reml_52l K x σ0sq hσ A hs hU hd hγd hK hD hxD hjetA hJ hHc hHv hη₀ hH hΘc hΘ hΘU
    hSc hSpos hS0 hkl Xr hXr Ac hspan hk
  exact ⟨fun H₁ hH₁ => h H₁ (hH₁.trans (slice_sub_semiparHA_52l A H)), h⟩

set_option maxHeartbeats 800000 in
include hσ in
/-- **`thm:semipar`(c), posterior, branch (iii), unknown mean** (designs without large gaps, `ass:nlnondeg` at the
truth): the conclusion of `semipar_noisy_post_reml_ii_52l`. -/
theorem semipar_noisy_post_reml_iii_52l (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hJ : P.JointC2) {H : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H)
    (hH : H ⊆ P.H')
    {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ0sq)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (PA).noisyLinSet (ΔA) σ0sq Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((CA).covData.Sig n (noisyLinG (ΔA) σ0sq n v) (PA).η0))
        (multivariateGaussian 0 ((CA).covData.Sig n 0 (PA).η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (Xr : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hXr : ∀ n, Function.Injective (Xr n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (Xr n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (CA).covData Xr hXr Ac hspan hk
    (∀ H₁ ⊆ A.ι '' (H ×ˢ {(0 : ℝ)}), ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁ ∧
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.LFlat n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) ∧
    (∀ H₁ ⊆ semiparHA A H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.meanExt.LA n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁ ∧
        BvMLik' (fun n => Dm.meanExt.Pξ n ξ) (fun n v e y => Dm.LFlat n (noisyLinG (ΔA) σ0sq n v) e y)
          (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
          (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) ((PA).noisyLinSet (ΔA) σ0sq Θ Sσ) H₁) := by
  intro Dm
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  have h := P.semipar_noisy_post_reml_52l K x σ0sq hσ A hs hU hd hγd hK hD hQ.1 hjetA hJ hHc hHv hη₀ hH hΘc hΘ
    hΘU hSc hSpos hS0 hkl Xr hXr Ac hspan hk
  exact ⟨fun H₁ hH₁ => h H₁ (hH₁.trans (slice_sub_semiparHA_52l A H)), h⟩

end P1ScoreFamily

end

end MLEJets.Bridge
