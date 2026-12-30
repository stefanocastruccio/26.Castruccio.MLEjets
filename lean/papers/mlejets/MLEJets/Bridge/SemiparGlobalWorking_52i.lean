import MLEJets.Bridge.SemiparGlobalJoint_52e
import MLEJets.Bridge.SemiparGlobalOneStep_52e

/-!
# `thm:semipar`, branch (vi) (grids, unknown smoothness): the working model's own estimators

`supp/semipar.tex`, proof of `thm:semipar`(c): "The maximum likelihood estimator in the working family with the nuisance
fixed at `η*`, or maximised over `H`, is the maximiser of the augmented likelihood over `Θ × H₁` with
`H₁ = {(η*,0)}` or `H₁ = H × {0}`." This file proves that identification for the unknown-smoothness grid models
(`centModelU`, `centNuisCovU`) and restates the (vi) ML results for the working model's own maximisers.

* `centModelU_F_congr`: the folded densities of `centModelU` depend on the log-density and the norming only (not on the
  nuisance type or the base nuisance);
* `aug_centNuisCovU_F_slice`, `aug_centNuisCovU_Sig_slice`, `aug_centNuisCovU_logLikY_slice`,
  `aug_centNuisLikU_slice`: on the slice `t = 0` the augmented grid model has the working folded densities, covariances
  and (true, unclipped) likelihood;
* `HStar.aug_isMaxU_slice`: a maximiser `(ûₙ, η̂ₙ)` of the working likelihood over `Uₙ × H₁` gives the maximiser
  `(ûₙ, (η̂ₙ,0))` of the augmented likelihood over `Uₙ × (H₁ × {0})`;
* **`HStar.semipar_globalmle_working_joint_52i`**: every maximiser of the **working** likelihood over `Uₙ × H₁`
  (`H₁ ⊆ H` closed nonempty, e.g. `H` or `{η*}`), computed from the grid data, satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and
  `ûₙ ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`, in particular the truth `(η₀,1)`;
* `cgMU_logLik_congr`, **`HStar.semipar_globalmle_working_52i`**: the same for the working model at `η*` alone
  (`centNuis_globalmle_transfer`, weaker hypotheses: Assumption H, and K(i), G, K(ii)–(iii) only at `η*`).

No `sorry`, no `axiom`.
-/

noncomputable section

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The folded densities of the unclipped centred model depend only on the log-density and the norming.** -/
theorem centModelU_F_congr {r₁ r₂ : ℕ} {L₁ L₂ : Jet p → (Fin d → ℝ) → ℝ} (eL : L₁ = L₂) {x₀ : Jet p}
    {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE₁ : AssE L₁ x₀ U) (hF₁ : AssF L₁ x₀ U γ) (hLS₁ : ∀ x ω, L₁ x ω = x.1 + L₁ (0, x.2) ω) (hK₁ : centAssKi L₁ U γ)
    (hE₂ : AssE L₂ x₀ U) (hF₂ : AssF L₂ x₀ U γ) (hLS₂ : ∀ x ω, L₂ x ω = x.1 + L₂ (0, x.2) ω) (hK₂ : centAssKi L₂ U γ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (η₁ : P3Vec r₁) (η₂ : P3Vec r₂) {Δ₁ Δ₂ : ℕ → Fin (p + 2) → ℝ}
    (eΔ : Δ₁ = Δ₂) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hΔ₁ : ∀ n a, 0 < Δ₁ n a) (hΔ₂ : ∀ n a, 0 < Δ₂ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (n : ℕ) (u : P3Vec (p + 2)) (e₁ : P3Vec r₁) (e₂ : P3Vec r₂) :
    (centModelU hE₁ hF₁ hU hx₀ hLS₁ hK₁ N η₁ Δ₁ noise h m hΔ₁ hh hh1 hm).toFoldCov.F n u e₁ =
      (centModelU hE₂ hF₂ hU hx₀ hLS₂ hK₂ N η₂ Δ₂ noise h m hΔ₂ hh hh1 hm).toFoldCov.F n u e₂ := by
  subst eL; subst eΔ; rfl

section slice

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {hs : (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {Ha Ha' : Set (P3Vec (r + 1))} {η0 : P3Vec r} {γ' CN CNa : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηLa : P3Vec (r + 1) → Jet p → (Fin d → ℝ) → P3Vec (r + 1) →L[ℝ] ℝ}
  {dηpda : P3Vec (r + 1) → Jet p → Jet p → (Fin d → ℝ) → P3Vec (r + 1) →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
  (hAa : AssHS (augLS L hs) x₀ U γ Ha Ha' (augJ η0 0) γ' CNa dηLa dηpda)
  (hKa : ∀ e ∈ Ha, centAssKi (augLS L hs e) U γ)
  (hU : IsOpen U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
  (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

/-- **On the slice `t = 0` the augmented unclipped grid model has the working folded densities.** -/
theorem aug_centNuisCovU_F_slice {Δ Δa : ℕ → Fin (p + 2) → ℝ} (eΔ : Δa = Δ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔa : ∀ n a, 0 < Δa n a) {η : P3Vec r} (hη : η ∈ H) (hηa : augJ η 0 ∈ Ha) (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).F n u (augJ η 0) =
      (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).F n u η := by
  show (centSliceU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm (augJ η 0)).toFoldCov.F n u (augJ η 0) =
    (centSliceU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm η).toFoldCov.F n u η
  unfold centSliceU
  refine centModelU_F_congr ?_ _ _ _ _ _ _ _ _ hU hx₀ N _ _ eΔ noise h m _ _ hh hh1 hm n u _ _
  rw [cnH_of_mem hηa, cnH_of_mem hη, augLS_slice]

theorem aug_centNuisCovU_Sig_slice {Δ Δa : ℕ → Fin (p + 2) → ℝ} (eΔ : Δa = Δ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔa : ∀ n a, 0 < Δa n a) {η : P3Vec r} (hη : η ∈ H) (hηa : augJ η 0 ∈ Ha) (n : ℕ) (u : P3Vec (p + 2)) :
    (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.Sig n u (augJ η 0) =
      (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n u η := by
  show (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).Sig n u (augJ η 0) =
    (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).Sig n u η
  unfold P3FoldCov.Sig
  rw [aug_centNuisCovU_F_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hη hηa n u]
  rfl

/-- **On the slice `t = 0` the augmented Gaussian log-likelihood ratio is the working one** (any data vector). -/
theorem aug_centNuisCovU_logLikY_slice {Δ Δa : ℕ → Fin (p + 2) → ℝ} (eΔ : Δa = Δ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔa : ∀ n a, 0 < Δa n a) {η : P3Vec r} (hη : η ∈ H) (hηa : augJ η 0 ∈ Ha) (n : ℕ) (u : P3Vec (p + 2))
    (y : EuclideanSpace ℝ (Fin (N n))) :
    (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.logLikY n u (augJ η 0) y =
      (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.logLikY n u η y := by
  unfold P3CovData.logLikY
  have e0 : (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.η0 = augJ η0 0 := rfl
  have e0' : (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.η0 = η0 := rfl
  rw [e0, e0', aug_centNuisCovU_Sig_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hη hηa n u,
    aug_centNuisCovU_Sig_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hA.η0_mem hAa.η0_mem n 0]
  rfl

/-- **On the slice `t = 0` the augmented likelihood is the working likelihood** (true, unclipped grid likelihood
`centNuisLikU`; the reference `(η₀,0)` of the augmented model is the reference `η₀` of the working model). -/
theorem aug_centNuisLikU_slice {Δ Δa : ℕ → Fin (p + 2) → ℝ} (eΔ : Δa = Δ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔa : ∀ n a, 0 < Δa n a) {η : P3Vec r} (hη : η ∈ H) (hηa : augJ η 0 ∈ Ha) (n : ℕ) (u : P3Vec (p + 2))
    (ω : ∀ k, Fin (N k) → ℝ) :
    centNuisLikU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm n u (augJ η 0) ω =
      centNuisLikU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η ω := by
  unfold centNuisLikU P3CovData.logLikY
  have e0 : (centNuisCovU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm).toCovData.η0 = augJ η0 0 := rfl
  have e0' : (centNuisCovU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.η0 = η0 := rfl
  rw [e0, e0', aug_centNuisCovU_Sig_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hη hηa n u,
    aug_centNuisCovU_Sig_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa hA.η0_mem hAa.η0_mem n 0]
  rfl

end slice

/-- **The likelihoods of two unclipped centred models with the same log-density and norming agree** (whatever the
nuisance type, base nuisance and atoms). -/
theorem cgMU_logLik_congr {r₁ r₂ : ℕ} {L₁ L₂ : Jet p → (Fin d → ℝ) → ℝ} (eL : L₁ = L₂) {x₀ : Jet p}
    {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE₁ : AssE L₁ x₀ U) (hF₁ : AssF L₁ x₀ U γ) (hLS₁ : ∀ x ω, L₁ x ω = x.1 + L₁ (0, x.2) ω) (hK₁ : centAssKi L₁ U γ)
    (hE₂ : AssE L₂ x₀ U) (hF₂ : AssF L₂ x₀ U γ) (hLS₂ : ∀ x ω, L₂ x ω = x.1 + L₂ (0, x.2) ω) (hK₂ : centAssKi L₂ U γ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (η₁ : P3Vec r₁) (η₂ : P3Vec r₂) {Δ₁ Δ₂ : ℕ → Fin (p + 2) → ℝ}
    (eΔ : Δ₁ = Δ₂) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
    (hΔ₁ : ∀ n a, 0 < Δ₁ n a) (hΔ₂ : ∀ n a, 0 < Δ₂ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))
    (A₁ : P3Atoms (p + 2) r₁ N) (A₂ : P3Atoms (p + 2) r₂ N) (n : ℕ) (u : P3Vec (p + 2)) (e₁ : P3Vec r₁)
    (e₂ : P3Vec r₂) (ω : ∀ k, Fin (N k) → ℝ) :
    ((centModelU hE₁ hF₁ hU hx₀ hLS₁ hK₁ N η₁ Δ₁ noise h m hΔ₁ hh hh1 hm).toFoldCov.toCovData.toModel A₁).L n u e₁ ω =
      ((centModelU hE₂ hF₂ hU hx₀ hLS₂ hK₂ N η₂ Δ₂ noise h m hΔ₂ hh hh1 hm).toFoldCov.toCovData.toModel A₂).L
        n u e₂ ω := by
  subst eL; subst eΔ; rfl

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Ch : ℝ}
  (hH : HStar hs hs' γ' ch Ch) (hs1 : ContDiff ℝ 1 hs)
  {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
  {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {CN : ℝ}
  {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  (hA : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 1600000 in
/-- **`thm:semipar`(c), branch (vi) (`thm:globalmle` on grids, unknown smoothness): the working family's maximum
likelihood estimator with the nuisance fixed at `η* ∈ H`, under `f_⋆`.** Hypotheses of `semipar_globalmle_52e` (the
working family's Assumption H, and `ass:K`(i), G, K(ii)–(iii) at `η*`; `h_⋆` `C¹`). Let `Pw` be the working
unclipped grid model at `η*` (norming `Δ_h(η*)`, any atoms) and `P` the augmented nuisance model. Every maximiser
`ûₙ` of the **working** likelihood `ϑ ↦ L(η*,ϑ)` over `Θ` (in the centred coordinates `Uₙ`), computed from the grid
data, satisfies `ûₙ = Γₙ⁻¹Zₙ(η,t) + o_P(1)` and, when measurable, `ûₙ ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`,
in particular under the truth `(η₀,1)` (spectral density `f_{ϑ₀,η₀}(1+h_⋆)`). -/
theorem semipar_globalmle_working_52i (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H) (hK : centAssKi (L ηs) U γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U)
    (hband : centBandK (L ηs) x₀ Θ h) (hKiii : centKiii (L ηs) x₀ Θ h (centDelta Dd (L ηs) x₀ h))
    (nobs : ℕ → ℝ) (A : P3Atoms (p + 2) (r + 1) N) (Aw : P3Atoms (p + 2) r N) :
    let hAa := hH.aug_AssHS hs1 hA
    let hGa := slice_transfer (hs := hs) (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0,
        centEnv γ (h n) a ω ^ 2 ≤ C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG
    let D := (centNuisCov hAa hU hUc hx₀ N (centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h) none h m
      (centDelta_pos (hAa.F _ (slice_mem hηs)) hd hh hh1 hDd0 hGa) hh hh1 hm).toCovData
    let P := D.toModel A
    let Pw := (cgMU (hA.E ηs hηs) (hA.F ηs hηs) hU hx₀ (hA.logScale ηs hηs) hK N ηs none h m hh hh1 hm
      (centDelta_pos (hA.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel Aw
    ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) ehw,
      Pw.IsMax Pw.L (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {ηs} uh ehw → D.IsStageStat uh →
      ∀ e ∈ augSet H (Icc 0 1), P.Expand uh e ∧ ((∀ n, AEMeasurable (fun ω : P.Ω => uh n ω) (P.QM e)) →
        TendstoInDistribution (fun n (ω : P.Ω) => uh n ω) atTop id (fun _ => P.QM e)
          (multivariateGaussian 0 Γ⁻¹)) := by
  intro hAa hGa D P Pw uh ehw hmax hst e he
  obtain ⟨Cs, hC⟩ := hH.semipar_globalmle_52e hs1 hA hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hK hG hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs A
  have eL := augLS_slice L hs ηs
  have eΔ : centDelta Dd (augLS L hs (augJ ηs 0)) x₀ h = centDelta Dd (L ηs) x₀ h := by rw [eL]
  refine hC (P3Atoms.triv _ _ _) uh (fun _ _ => augJ ηs 0) ?_ hst e he
  intro n ω
  obtain ⟨hu, -, hle⟩ := hmax n ω
  refine ⟨by rw [eΔ]; exact hu, rfl, fun u hu' η hη => ?_⟩
  rw [Set.mem_singleton_iff] at hη
  subst hη
  rw [eΔ] at hu'
  refine le_of_eq_of_le (cgMU_logLik_congr eL _ _ _ _ _ _ _ _ hU hx₀ N _ _ eΔ none h m _ _ hh hh1 hm _ Aw n u _ ηs ω)
    (le_of_le_of_eq (hle u hu' ηs rfl) (cgMU_logLik_congr eL _ _ _ _ _ _ _ _ hU hx₀ N _ _ eΔ none h m _ _ hh hh1 hm
      _ Aw n (uh n ω) _ ηs ω).symm)

/-- **A working maximiser is an augmented maximiser on the slice `t = 0`** (unclipped grid likelihoods). -/
theorem aug_isMaxU_slice {Ha' : Set (P3Vec (r + 1))} {CNa : ℝ}
    {dηLa : P3Vec (r + 1) → Jet p → (Fin d → ℝ) → P3Vec (r + 1) →L[ℝ] ℝ}
    {dηpda : P3Vec (r + 1) → Jet p → Jet p → (Fin d → ℝ) → P3Vec (r + 1) →L[ℝ] ℝ}
    (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hAa : AssHS (augLS L hs) x₀ U γ (augSet H (Icc 0 1)) Ha' (augJ η0 0) γ' CNa dηLa dηpda)
    (hKa : ∀ e ∈ augSet H (Icc 0 1), centAssKi (augLS L hs e) U γ)
    (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) {Δ Δa : ℕ → Fin (p + 2) → ℝ} (eΔ : Δa = Δ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔa : ∀ n a, 0 < Δa n a)
    {Us : ℕ → Set (P3Vec (p + 2))} {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H)
    {uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)} {eh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec r}
    (hmax : ∀ n ω, uh n ω ∈ Us n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ Us n, ∀ η ∈ H1,
      centNuisLikU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n u η ω ≤
        centNuisLikU hA hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm n (uh n ω) (eh n ω) ω) :
    ∀ n ω, uh n ω ∈ Us n ∧ augJ (eh n ω) 0 ∈ augSet H1 {0} ∧ ∀ u ∈ Us n, ∀ e ∈ augSet H1 {0},
      centNuisLikU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm n u e ω ≤
        centNuisLikU hAa hKa hU hx₀ N Δa noise h m hΔa hh hh1 hm n (uh n ω) (augJ (eh n ω) 0) ω := by
  intro n ω
  obtain ⟨hu, he, hle⟩ := hmax n ω
  have hmem : ∀ η ∈ H1, augJ η 0 ∈ augSet H (Icc 0 1) := fun η hη =>
    augJ_mem_augSet.2 ⟨hH1 hη, le_rfl, zero_le_one⟩
  refine ⟨hu, augJ_mem_augSet.2 ⟨he, rfl⟩, fun u hu' e he' => ?_⟩
  have he0 : augL e = 0 := he'.2
  have hej : e = augJ (augP e) 0 := by rw [← he0, augJ_PL]
  rw [hej, aug_centNuisLikU_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa (hH1 he'.1)
      (hmem _ he'.1),
    aug_centNuisLikU_slice hA hKη hAa hKa hU hx₀ N noise h m hh hh1 hm eΔ hΔ hΔa (hH1 he) (hmem _ he)]
  exact hle u hu' _ he'.1

lemma augSet_zero_closed {H1 : Set (P3Vec r)} (hH1c : IsClosed H1) : IsClosed (augSet H1 ({0} : Set ℝ)) :=
  (hH1c.preimage augP.continuous).inter (isClosed_singleton.preimage augL.continuous)

lemma augSet_zero_sub {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) : augSet H1 ({0} : Set ℝ) ⊆ augSet H (Icc 0 1) :=
  augSet_mono hH1 (by simp)

lemma augSet_zero_nonempty {H1 : Set (P3Vec r)} (hH1n : H1.Nonempty) : (augSet H1 ({0} : Set ℝ)).Nonempty := by
  obtain ⟨η, hη⟩ := hH1n; exact ⟨augJ η 0, augJ_mem_augSet.2 ⟨hη, rfl⟩⟩

variable {C2 : ℝ} {d2ηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 6400000 in
/-- **`thm:semipar`(c), branch (vi) (`thm:globalmle` on grids, unknown smoothness): the working family's maximum
likelihood estimator with the nuisance maximised over `H` (or over any closed nonempty `H₁ ⊆ H`, e.g. `{η*}`), under
`f_⋆`.** Hypotheses of `semipar_globalmle_joint_52e`. Every maximiser `(ûₙ, η̂ₙ)` of the **working** (true, unclipped)
grid likelihood over `Uₙ × H₁` (`Uₙ` the box `Θ_b` in centred coordinates, norming `Δ_h(η₀)` of the working family),
computed from the grid data, satisfies, in the augmented model `M`, `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable,
`ûₙ ⇒ N(0,Γ⁻¹)` under every `(η,t) ∈ H × [0,1]`, in particular under the truth `(η₀,1)`. -/
theorem semipar_globalmle_working_joint_52i (hAU : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd)
    (h2 : AssH2S L U H' γ' C2 dηL d2ηL) (hHc : Convex ℝ H) (hHi : (interior H).Nonempty) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) (hKη : ∀ e ∈ H, centAssKi (L e) U γ)
    (hGB : AssGlobalBetaGradLog L U H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θb : Set (Jet p)} (hΘbc : IsCompact Θb) (hΘbv : Convex ℝ Θb) (hΘbU : Θb ⊆ U) (hΘbn : Θb ∈ 𝓝 x₀)
    (hbandb : centBandK (L η0) x₀ Θb h) (hKiiib : centKiii (L η0) x₀ Θb h (centDelta Dd (L η0) x₀ h))
    {δ : ℝ} (hδ : 0 < δ) (hδε : δ < cmEps d x₀ / 2) :
    let hHa := hH.aug_AssHSU hs1 hAU
    let hKa := hH.augLS_centAssKi_all hs1 hKη
    let hG0a := slice_transfer (hs := hs) (P := fun F => ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0,
        centEnv γ (h n) a ω ^ 2 ≤ C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
          ∫ ω in gridCube (d := d) (h n) 0, centSym F x₀ (h n) a ω * centSym F x₀ (h n) a ω)) hG0
    ∃ C₀ Cn : ℝ, ∀ Cr, C₀ ≤ Cr → ∀ (A0 : P3Atoms (p + 2) (r + 1) N) (nobs : ℕ → ℝ) (H1 : Set (P3Vec r)),
    H1 ⊆ H → IsClosed H1 → H1.Nonempty →
    let D := centNuisDU hHa.toAssHS hKa hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHa.toAssHS.η0_mem hG0a
    let M := D.toModel
      (cnJAtoms_KU 2 hHa.toAssHS hKa hU hx₀ hd N h m hh hh1 hm Dd hDd0 hHa.toAssHS.η0_mem hG0a Cr Cn A0)
    let Likw := centNuisLikU hAU.toAssHS hKη hU hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hAU.toAssHS.F η0 hAU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm
    ∀ (uh : ℕ → M.Ω → P3Vec (p + 2)) (eh : ℕ → M.Ω → P3Vec r),
      (∀ n ω, uh n ω ∈ centU x₀ Θb h (centDelta Dd (L η0) x₀ h) n ∧ eh n ω ∈ H1 ∧
        ∀ u ∈ centU x₀ Θb h (centDelta Dd (L η0) x₀ h) n, ∀ η ∈ H1, Likw n u η ω ≤ Likw n (uh n ω) (eh n ω) ω) →
      D.IsStageStat uh →
      ∀ e ∈ augSet H (Icc 0 1), M.Expand uh e ∧ ((∀ n, AEMeasurable (uh n) (M.QM e)) →
        TendstoInDistribution uh atTop id (fun _ => M.QM e) (multivariateGaussian 0 Γ⁻¹)) := by
  intro hHa hKa hG0a
  obtain ⟨C₀, Cn, hb⟩ := hH.semipar_globalmle_joint_52e hs1 hAU h2 hHc hHi hU hUc hx₀ hd N hN h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hG2 hΓ hKη hGB hG0 hΘbc hΘbv hΘbU hΘbn hbandb hKiiib hδ hδε
  refine ⟨C₀, Cn, fun Cr hCr A0 nobs H1 hH1 hH1c hH1n => ?_⟩
  intro D M Likw uh eh hmax hst
  have eΔ : centDelta Dd (augLS L hs (augJ η0 0)) x₀ h = centDelta Dd (L η0) x₀ h := by rw [augLS_slice]
  have hmaxa := aug_isMaxU_slice (hs := hs) hAU.toAssHS hU hx₀ hKη hHa.toAssHS hKa N none h m hh hh1 hm eΔ
    (centDelta_pos (hAU.toAssHS.F η0 hAU.toAssHS.η0_mem) hd hh hh1 hDd0 hG0)
    (centDelta_pos (hHa.toAssHS.F (augJ η0 0) hHa.toAssHS.η0_mem) hd hh hh1 hDd0 hG0a) hH1 hmax
  refine hb Cr hCr A0 nobs (augSet H1 {0}) (augSet_zero_sub hH1) (augSet_zero_closed hH1c)
    (augSet_zero_nonempty hH1n) uh (fun n ω => augJ (eh n ω) 0) ?_ hst
  intro n ω
  obtain ⟨hu, he, hle⟩ := hmaxa n ω
  refine ⟨by rw [eΔ]; exact hu, he, fun u hu' e he' => hle u (by rw [eΔ] at hu'; exact hu') e he'⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
