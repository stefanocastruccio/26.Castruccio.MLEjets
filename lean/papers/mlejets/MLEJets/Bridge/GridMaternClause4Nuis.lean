import MLEJets.Bridge.GridMaternBoxPaper
import MLEJets.Bridge.GridMaternNuisBox
import MLEJets.Bridge.P3CentNuisPaper
import MLEJets.Bridge.P3GridBPaperH
import MLEJets.PcNorm

/-!
# `thm:grid` clause 4 (unknown smoothness, global ML) with the range as a nuisance

Paper: `source/part3.tex`, proof of `thm:globalmle` (l. 780–782): apply the theorem to the model at `η*`, then
`lem:pc-norm` and `cor:adaptive`(b) to pass to `P_{ϑ₀,η}`. Here:

* `centNuisCov_F_zero_eq`, `centNuisCov_dF_eq`: at `u = 0` and nuisance `η* ∈ H`, the folded densities and their
  derivatives of the nuisance model `centNuisCov` (clipped slices) are those of the unclipped model `cgMU` of
  `ϑ ↦ L η*` (both are `f_{ϑ₀,η*}` folded); hence the laws `P_{ϑ₀,η*}`, the scores `Zₙ(η*)` and the informations
  `Γₙ(η*)` of the two models agree (`centNuis_cgMU_QM`, `_Z`, `_Γn`), on the same sample space `∏ₙ ℝ^{Nₙ}`.
* `centNuis_globalmle_transfer` (general): every maximiser `ûₙ` of the likelihood `ϑ ↦ ℓₙ(ϑ,η*)` over `Θ` (nuisance
  held at `η* ∈ H`), a statistic of the stage-`n` data, satisfies `ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` for
  every `η ∈ H`, and `ûₙ ⇒ N(0,Γ⁻¹)` there. Norming `Δ_h(η*)` and `Γ = Γ(η*)` (as in `P3_thm_onestepS_nuis_paper`).
  Steps: clause 4 at `η*` (`grid_paper_globalmle_unknown_box`), the change `Γₙ(η*)⁻¹ → Γₙ(η₀)⁻¹` (`O_P(1)` score,
  `tendstoInMeasure_clm_of_OP` of `lem:pc-norm`), `cor:adaptive`(b) (`expand_transfer_stat_from`) with the
  contiguity and score inputs of `centNuisS_ingredients`.
* `centNuisCov_Sig_norm`, `_QM_norm`, `_Z_norm`, `_Γn_norm`, `centNuisCov_expand_norm` (`lem:pc-norm` on the nuisance
  model: laws do not depend on the norming, `Zₙ`, `Γₙ` scale by `Δ₂/Δ₁`), and
  `centNuis_globalmle_transfer_norm0`: the same result in the paper's norming `Δ_h = Δ_h(η₀)` (`Δ_h(η*)/Δ_h(η₀) → 1`
  from `Γₙ(η₀) → Γ` in both normings; Assumption G at the truth with the same `Γ`), as `thm:globalmle` states it.
* `matern_clause4_nuis`, `matern_clause4_nuis_norm0`: the Matérn instances, `1 ≤ d ≤ 3`, range `a` in
  `H = B̄(c,ρ)` (`ρ < ρ' < c`), truth `(ϑ₀, η₀)`, `η* ∈ H`, `Θ' = nBox τl τu βl βu`;
  `matern_thm_grid_all_KKnuis`: `matern_thm_grid_all_KKbox` ∧ both.

Remaining (not the paper's thm:globalmle, which holds the nuisance fixed): the joint maximiser over `Θ × H`
(`thm:jointbeta`). The maximiser is assumed to be a statistic of the stage-`n` grid data (`IsStageStat`), as in
`P3_cor_adaptive_paper_H`; the likelihood maximised is that of the unclipped model at `η*` (`cgMU`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section transfer

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

section models

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) {ηs : P3Vec r} (hηs : ηs ∈ H) (hK : centAssKi (L ηs) U γ)
    {r' : ℕ} (η' : P3Vec r')

/-- At `u = 0`, nuisance `η* ∈ H`: the folded density of the nuisance model is that of the unclipped model at `η*`. -/
lemma centNuisCov_F_zero_eq (n : ℕ) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 ηs =
      (centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.F n 0 η' := by
  show foldE (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm ηs).fθ n
      ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm ηs).ptS n 0)) =
    foldE (h n) ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise
      h m hΔ hh hh1 hm).fθ n ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise
      h m hΔ hh hh1 hm).ptS n 0))
  rw [P3FoldModelN.ptS_zero, P3FoldModelN.ptS_zero]
  show foldE (h n) (fun ω => Real.exp (L (cnH H η0 ηs) (cent x₀.2.2 (h n) (ofJet x₀)) ω)) =
    foldE (h n) (fun ω => Real.exp (L ηs (cent x₀.2.2 (h n) (ofJet x₀)) ω))
  rw [cnH_of_mem hηs]

/-- The folded `ϑ_a`-derivatives at `ϑ₀` agree (nuisance `η* ∈ H`). -/
lemma centNuisCov_dF_eq (n : ℕ) (a : Fin (p + 2)) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n ηs a =
      (centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.dF n η' a := by
  show foldE (h n) (fun ω => Real.exp (L (cnH H η0 ηs) (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd (L (cnH H η0 ηs)) (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω) =
    foldE (h n) (fun ω => Real.exp (L ηs (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd (L ηs) (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω)
  rw [cnH_of_mem hηs]

/-- At `(0, η*)` the covariances of the two models agree. -/
lemma centNuisCov_Sig_zero_eq (n : ℕ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n 0 ηs :
      Matrix (Fin (N n)) (Fin (N n)) ℝ) =
      (centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.Sig n 0 η' := by
  show specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 ηs)) =
    specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.F n 0 η'))
  rw [centNuisCov_F_zero_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η' n]

/-- The derivative matrices `Σ'ₐ(η*)` of the two models agree. -/
lemma centNuisCov_dSig_eq (n : ℕ) (a : Fin (p + 2)) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n ηs a :
      Matrix (Fin (N n)) (Fin (N n)) ℝ) =
      (centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.dSig n η' a := by
  show specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n ηs a)) =
    specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.dF n η' a))
  rw [centNuisCov_dF_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η' n a]

variable (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    (A' : P3Atoms (p + 2) r' (centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise
      h m hΔ hh hh1 hm).toFoldCov.toCovData.N)

/-- The scores `Zₙ(η*)` of the two models agree, pathwise on `∏ₙ ℝ^{Nₙ}`. -/
lemma centNuisCov_Z_eq (n : ℕ) (ω : ∀ k, Fin (N k) → ℝ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Z n ηs ω =
      ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.toModel A').Z n η' ω := by
  unfold P3Model.Z
  rw [P3CovData.score_zero _ A n ηs ω, P3CovData.score_zero _ A' n η' ω,
    centNuisCov_Sig_zero_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η' n]
  simp only [centNuisCov_dSig_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η' n]
  rfl

/-- The normalized informations `Γₙ(η*)` of the two models agree. -/
lemma centNuisCov_Γn_eq (n : ℕ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Γn n ηs =
      ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.toModel A').Γn n η' := by
  rw [P3CovData.Γn_toModel, P3CovData.Γn_toModel,
    centNuisCov_Sig_zero_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η' n]
  simp only [centNuisCov_dSig_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η' n]
  rfl

/-- The `n`-th marginal laws `P_{ϑ₀,η*}` of the two models agree. -/
lemma centNuisCov_law_eq :
    (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 ηs :
      Measure (Fin (N n) → ℝ))) =
      fun n => ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.law n 0 η' : Measure (Fin (N n) → ℝ)) := by
  funext n
  unfold P3CovData.law
  rw [centNuisCov_Sig_zero_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η' n]
  rfl

set_option maxHeartbeats 1000000 in
/-- The laws `P_{ϑ₀,η*}` of the data sequence of the two models agree. -/
lemma centNuisCov_QM_eq :
    (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM ηs :
      Measure (∀ k, Fin (N k) → ℝ)) =
      ((centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.toModel A').QM η' := by
  show Measure.infinitePi (X := fun n => Fin (N n) → ℝ)
      (fun n => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 ηs) =
    Measure.infinitePi (X := fun n => Fin (N n) → ℝ)
      (fun n => (centModelU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.law n 0 η')
  rw [centNuisCov_law_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hK η']

end models

/-- `OP(1)` from convergence in distribution (finite-dimensional, `P3OP` form). -/
lemma p3OP_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {q : ℕ} {X : ℕ → Ω → P3Vec q} {μ : Measure (P3Vec q)} [IsProbabilityMeasure μ]
    (hX : TendstoInDistribution X atTop id (fun _ => Pr) μ) : P3OP Pr X := by
  have hB := bddP_norm_of_tendstoInDistribution hX
  intro ε hε
  obtain ⟨K, hK⟩ := hB (ENNReal.ofReal ε) (by simpa using hε)
  refine ⟨K, hK.mono fun n hn => le_trans (le_of_eq ?_) hn⟩
  congr 1
  ext ω
  simp [abs_norm]

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 3200000 in
/-- **`thm:grid` clause 4 (unknown smoothness, global ML) with a nuisance, general model** (`thm:globalmle` with
`H₁ = {η*}`, proof of the paper: the theorem at `η*`, the change of `Γₙ`, `cor:adaptive`(b)). Hypotheses:
Assumption H (`hH`: `ass:H`(i) on `U × H'`, E–F at every `η ∈ H`), `ass:K`(i) at `η*` (`hK`), Assumption G at `η*`
(`hG`, `hG2`, `hΓ`), `ass:K`(ii)–(iii) at `η*` on `Θ` (`hband`, `hKiii`), `Θ ⊆ U` compact convex neighbourhood of
`ϑ₀`, the grid setting. For every maximiser `ûₙ` over `Θ` of the likelihood of the model at `η*` that is a statistic
of the stage-`n` data, and every `η ∈ H`: `ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable,
`ûₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (`P` the nuisance model `centNuisCov`, norming `Δ_h(η*)`). -/
theorem centNuis_globalmle_transfer (hd : 1 ≤ d)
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
    (nobs : ℕ → ℝ)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) Cs A0)
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh, Ps.IsMax Ps.L (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh →
        D.IsStageStat uh →
        ∀ η ∈ H, P.Expand uh η ∧ ((∀ n, AEMeasurable (fun ω : P.Ω => uh n ω) (P.QM η)) →
          TendstoInDistribution (fun n (ω : P.Ω) => uh n ω) atTop id (fun _ => P.QM η)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro D P
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  obtain ⟨Cs, hC⟩ := grid_paper_globalmle_unknown_box (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀
    (hH.logScale ηs hηs) hK hd N hN ηs h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ hΘc hΘv hΘn hΘU
    hband hKiii nobs
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps uh eh hmax hs η hη
  have hexpS := (hC A0 uh eh hmax).1
  -- the expansion of clause 4, read in the nuisance model at `η*`
  have e1 := centNuisCov_QM_eq hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hK ηs A
    (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm hΔ Cs A0)
  have e2 : (fun n (ω : ∀ k, Fin (N k) → ℝ) => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) =
      fun n ω => uh n ω - P3act (Ps.Γn n Ps.η0)⁻¹ (Ps.Z n Ps.η0 ω) := by
    funext n ω
    rw [show P.Γn n ηs = Ps.Γn n Ps.η0 from centNuisCov_Γn_eq hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hK ηs A
      (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm hΔ Cs A0) n,
      show P.Z n ηs ω = Ps.Z n Ps.η0 ω from centNuisCov_Z_eq hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hK ηs A
      (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm hΔ Cs A0) n ω]
  have hT1 : TendstoInMeasure (α := ∀ k, Fin (N k) → ℝ) (P.QM ηs)
      (fun n ω => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) atTop 0 := by
    rw [show (P.QM ηs : Measure (∀ k, Fin (N k) → ℝ)) = Ps.QM Ps.η0 from e1, e2]
    exact hexpS
  -- change of `Γₙ(η*)⁻¹` to `Γₙ(η₀)⁻¹` (`O_P(1)` score under `P_{ϑ₀,η*}`)
  obtain ⟨hMCs, hZs, hΓs, hclts⟩ := hcondH ηs hηs
  have hOP : P3OP (P.QM ηs) (fun n => P.Z n ηs) := p3OP_of_tendstoInDistribution hclts
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hA : Tendsto (fun n => ‖P3act (P.Γn n ηs)⁻¹ - P3act (P.Γn n P.η0)⁻¹‖) atTop (𝓝 0) := by
    have h1 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓs hdet)
    have h2 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓ0 hdet)
    have := (h1.sub h2).norm
    simpa using this
  have hT2 : P.Expand uh ηs := by
    have hsum := tendstoInMeasure_add_zero hT1 (tendstoInMeasure_clm_of_OP hA hOP)
    unfold P3Model.Expand
    refine hsum.congr_left (fun n => ae_of_all _ fun ω => ?_)
    exact sub_add_sub_cancel _ _ _
  -- `cor:adaptive`(b): transfer to `P_{ϑ₀,η}`
  obtain ⟨c0, C0, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hK' : ∀ᶠ n in atTop, ∀ v, ‖P3act ((D.toModel A).Γn n D.η0)⁻¹ v‖ ≤ c0⁻¹ * ‖v‖ :=
    hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v
  obtain ⟨hMC, hZη, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand uh η := D.expand_transfer_stat_from A hMCs.1 hZs hMC.2 hZη hK' hs hT2
  exact ⟨hexp, fun hm' => P.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩


/-- `D(u - G₁z) + (DG₁ - G₂E)z = Du - G₂(Ez)`. -/
lemma clm_sub_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D G1 G2 Ei : V →L[ℝ] V) (u z : V) :
    D (u - G1 z) + (D * G1 - G2 * Ei) z = D u - G2 (Ei z) := by
  rw [map_sub]
  exact sub_add_sub_cancel _ _ _

/-- Rescaling the score direction. -/
lemma score_scale_aux {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ) (Si : Matrix (Fin k) (Fin k) ℝ) (c c' : ℝ)
    (y : EuclideanSpace ℝ (Fin k)) (hc' : c' ≠ 0) :
    (quadForm (Si * (c • D) * Si) y - (Si * (c • D)).trace) / 2 =
      c / c' * ((quadForm (Si * (c' • D) * Si) y - (Si * (c' • D)).trace) / 2) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, AsymptoticStats.quadForm_smul, Matrix.trace_smul, smul_eq_mul]
  field_simp

/-- Rescaling the information directions. -/
lemma info_scale_aux {k : ℕ} (Da Db Si : Matrix (Fin k) (Fin k) ℝ) (ca cb ca' cb' : ℝ)
    (ha : ca' ≠ 0) (hb : cb' ≠ 0) :
    (Si * (ca • Da) * Si * (cb • Db)).trace / 2 =
      ca / ca' * (cb / cb') * ((Si * (ca' • Da) * Si * (cb' • Db)).trace / 2) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  field_simp

section normChange

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ1 Δ2 : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ1 : ∀ n a, 0 < Δ1 n a) (hΔ2 : ∀ n a, 0 < Δ2 n a) (hh : ∀ n, 0 < h n)
    (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

/-- `Σₙ(0,η)` of the nuisance model does not depend on the norming. -/
lemma centNuisCov_Sig_norm (n : ℕ) (η : P3Vec r) :
    ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.Sig n 0 η :
      Matrix (Fin (N n)) (Fin (N n)) ℝ) =
      (centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.Sig n 0 η := by
  have hF : (centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).F n 0 η =
      (centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).F n 0 η := by
    show foldE (h n) ((centSlice hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm η).fθ n
        ((centSlice hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm η).ptS n 0)) =
      foldE (h n) ((centSlice hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm η).fθ n
        ((centSlice hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm η).ptS n 0))
    rw [P3FoldModelN.ptS_zero, P3FoldModelN.ptS_zero]
    rfl
  show specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).F n 0 η)) =
    specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).F n 0 η))
  rw [hF]

/-- `Σ'ₐ(η)` of the nuisance model does not depend on the norming. -/
lemma centNuisCov_dSig_norm (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.dSig n η a :
      Matrix (Fin (N n)) (Fin (N n)) ℝ) =
      (centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.dSig n η a := rfl

variable (A1 : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.N)
    (A2 : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.N)

/-- The laws `P_{ϑ₀,η}` do not depend on the norming. -/
lemma centNuisCov_QM_norm (η : P3Vec r) :
    (((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).QM η :
      Measure (∀ k, Fin (N k) → ℝ)) =
      ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).QM η := by
  have hl : (fun n => ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.law n 0 η :
      Measure (Fin (N n) → ℝ))) =
      fun n => ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.law n 0 η :
        Measure (Fin (N n) → ℝ)) := by
    funext n
    unfold P3CovData.law
    rw [centNuisCov_Sig_norm hH hU hUc hx₀ N Δ1 Δ2 noise h m hΔ1 hΔ2 hh hh1 hm n η]
    rfl
  show Measure.infinitePi (X := fun n => Fin (N n) → ℝ)
      (fun n => (centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.law n 0 η) =
    Measure.infinitePi (X := fun n => Fin (N n) → ℝ)
      (fun n => (centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.law n 0 η)
  rw [hl]

/-- The normalized score scales with the norming: `Zₙ⁽²⁾(η) = diag(Δ₂/Δ₁)Zₙ⁽¹⁾(η)`. -/
lemma centNuisCov_Z_norm (n : ℕ) (η : P3Vec r) (ω : ∀ k, Fin (N k) → ℝ) :
    ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).Z n η ω =
      P3act (Matrix.diagonal fun a => Δ2 n a / Δ1 n a)
        (((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).Z n η ω) := by
  unfold P3Model.Z
  rw [P3CovData.score_zero _ A2 n η ω, P3CovData.score_zero _ A1 n η ω,
    centNuisCov_Sig_norm hH hU hUc hx₀ N Δ1 Δ2 noise h m hΔ1 hΔ2 hh hh1 hm n η, P3act_apply]
  simp only [centNuisCov_dSig_norm hH hU hUc hx₀ N Δ1 Δ2 noise h m hΔ1 hΔ2 hh hh1 hm n η]
  have e1 : (centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.Δ = Δ1 := rfl
  have e2 : (centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.Δ = Δ2 := rfl
  simp only [e1, e2]
  ext a
  have h1 := (hΔ1 n a).ne'
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    WithLp.ofLp_toLp]
  exact score_scale_aux _ _ _ _ _ h1

/-- The normalized information scales with the norming. -/
lemma centNuisCov_Γn_norm (n : ℕ) (η : P3Vec r) (a b : Fin (p + 2)) :
    ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).Γn n η a b =
      (Δ2 n a / Δ1 n a) * (Δ2 n b / Δ1 n b) *
        ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).Γn n η a b := by
  rw [P3CovData.Γn_toModel, P3CovData.Γn_toModel,
    centNuisCov_Sig_norm hH hU hUc hx₀ N Δ1 Δ2 noise h m hΔ1 hΔ2 hh hh1 hm n η]
  simp only [centNuisCov_dSig_norm hH hU hUc hx₀ N Δ1 Δ2 noise h m hΔ1 hΔ2 hh hh1 hm n η]
  have e1 : (centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.Δ = Δ1 := rfl
  have e2 : (centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.Δ = Δ2 := rfl
  simp only [e1, e2]
  have h1 := (hΔ1 n a).ne'
  have h2 := (hΔ1 n b).ne'
  simp only [Matrix.of_apply]
  exact info_scale_aux _ _ _ _ _ _ _ h1 h2

set_option maxHeartbeats 1600000 in
/-- **`lem:pc-norm` for the nuisance model**: an expansion in the norming `Δ₁` gives the expansion in the norming
`Δ₂` when `Δ₁/Δ₂ → 1` and `Γₙ(η₀) → Γ` in both normings (`Zₙ(η) ⇒ N(0,Γ)` in the norming `Δ₁`). -/
theorem centNuisCov_expand_norm {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ} (hΓ : Γ.PosDef) (η : P3Vec r)
    (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2))
    (hr : ∀ a, Tendsto (fun n => Δ1 n a / Δ2 n a) atTop (𝓝 1))
    (hΓ1 : Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).Γn n
      η0) atTop (𝓝 Γ))
    (hΓ2 : Tendsto (fun n => ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).Γn n
      η0) atTop (𝓝 Γ))
    (hclt1 : TendstoInDistribution
      (fun n => ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).Z n η) atTop id
      (fun _ => ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).QM η)
      (multivariateGaussian 0 Γ))
    (hexp1 : ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).Expand uh η) :
    ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).Expand
      (fun n ω => P3act (Matrix.diagonal fun a => Δ1 n a / Δ2 n a) (uh n ω)) η := by
  have hD := P3act_diag_tendsto_one hr
  have hE := P3act_diag_tendsto_one (r := fun n a => Δ2 n a / Δ1 n a)
    (fun a => by simpa [inv_div] using (hr a).inv₀ one_ne_zero)
  have hdet : Γ.det ≠ 0 := hΓ.det_pos.ne'
  have hG1 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓ1 hdet)
  have hG2 := (continuous_P3act.tendsto _).comp (P3_tendsto_inv hΓ2 hdet)
  have hcoef := (((hD.mul hG1).sub (hG2.mul hE)).norm)
  simp only [one_mul, mul_one, sub_self, norm_zero] at hcoef
  have hOP := p3OP_of_tendstoInDistribution hclt1
  have hbd : ∀ᶠ n in atTop, ‖P3act (Matrix.diagonal fun a => Δ1 n a / Δ2 n a)‖ ≤
      ‖(1 : P3Vec (p + 2) →L[ℝ] P3Vec (p + 2))‖ + 1 :=
    (hD.norm.eventually (gt_mem_nhds (by linarith : ‖(1 : P3Vec (p + 2) →L[ℝ] P3Vec (p + 2))‖ <
      ‖(1 : P3Vec (p + 2) →L[ℝ] P3Vec (p + 2))‖ + 1))).mono fun n hn => hn.le
  have hexp1' : TendstoInMeasure (α := ∀ k, Fin (N k) → ℝ) (((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).QM η)
      (fun n ω => uh n ω - P3act (((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).Γn n ((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).η0)⁻¹ (((centNuisCov hH hU hUc hx₀ N Δ1 noise h m hΔ1 hh hh1 hm).toCovData.toModel A1).Z n η ω)) atTop 0 := hexp1
  have hsum := tendstoInMeasure_add_zero (tendstoInMeasure_clm_of_bdd (by positivity) hbd hexp1')
    (tendstoInMeasure_clm_of_OP hcoef hOP)
  show TendstoInMeasure (α := ∀ k, Fin (N k) → ℝ) (((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).QM η)
    (fun n ω => P3act (Matrix.diagonal fun a => Δ1 n a / Δ2 n a) (uh n ω) -
      P3act (((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).Γn n ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).η0)⁻¹ (((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).Z n η ω)) atTop 0
  rw [centNuisCov_QM_norm hH hU hUc hx₀ N Δ1 Δ2 noise h m hΔ1 hΔ2 hh hh1 hm A1 A2 η]
  refine hsum.congr_left (fun n => Filter.Eventually.of_forall fun ω => ?_)
  have eZ := centNuisCov_Z_norm hH hU hUc hx₀ N Δ1 Δ2 noise h m hΔ1 hΔ2 hh hh1 hm A1 A2 n η ω
  exact (clm_sub_aux _ _ _ _ _ _).trans (congrArg (fun z => P3act (Matrix.diagonal fun a => Δ1 n a / Δ2 n a)
    (uh n ω) - P3act (((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).Γn n ((centNuisCov hH hU hUc hx₀ N Δ2 noise h m hΔ2 hh hh1 hm).toCovData.toModel A2).η0)⁻¹ z) eZ.symm)

end normChange

set_option maxHeartbeats 3200000 in
/-- **`thm:globalmle` with the nuisance held at `η*`, the paper's norming `Δ_h = Δ_h(η₀)`** (hypotheses of
`centNuis_globalmle_transfer`, plus Assumption G at the truth `η₀`, with the same limit `Γ`). With
`Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = diag(Δ_h(η*)/Δ_h(η₀))ûₙ` (`ûₙ = Δ_h(η*)⁻¹(ϑ̂^c-ϑ^c₀)`), for every `η ∈ H`, in the nuisance
model `P⁰` normed by `Δ_h(η₀)`: `Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable,
`⇒ N(0,Γ⁻¹)` there (`lem:pc-norm`: `Δ_h(η*)/Δ_h(η₀) → 1` from `Γₙ(η₀) → Γ` in both normings). -/
theorem centNuis_globalmle_transfer_norm0 (hd : 1 ≤ d)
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
    (nobs : ℕ → ℝ)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (B : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N) :
    let P := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.toModel A
    let D0 := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    let P0 := D0.toModel B
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) Cs A0)
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax Ps.L (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh → D0.IsStageStat uh →
        ∀ η ∈ H,
          P0.Expand (fun n ω => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) η ∧
          ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) (P0.QM η)) →
            TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n ω)) atTop id
              (fun _ => P0.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro P D0 P0
  have hΔs := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  have hΔ0 := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  obtain ⟨Cs, hC⟩ := centNuis_globalmle_transfer hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hK hG hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs A
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨hΓ00, -, -, -, -, hcondH0⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ B
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps uh eh hmax hs η hη
  have hs' : (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m hΔs hh hh1 hm).toCovData.IsStageStat
      uh := fun n ω ω' hω => hs n ω ω' hω
  obtain ⟨hexp1, -⟩ := hC A0 uh eh hmax hs' η hη
  -- `lem:pc-norm`: `Δ_h(η*)/Δ_h(η₀) → 1`
  have hdiag : ∀ a, 0 < Γ a a := fun a => hΓ.diag_pos
  have hent : ∀ (f : ℕ → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ), Tendsto f atTop (𝓝 Γ) → ∀ a,
      Tendsto (fun n => f n a a) atTop (𝓝 (Γ a a)) := fun f hf a =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hf a) a
  have hr : ∀ a, Tendsto (fun n => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) atTop (𝓝 1) := by
    intro a
    have t1 := hent _ hΓ0 a
    have t0 := hent _ hΓ00 a
    have hq : Tendsto (fun n => P.Γn n P.η0 a a / P0.Γn n P0.η0 a a) atTop (𝓝 1) := by
      have := t1.div t0 (hdiag a).ne'
      rwa [div_self (hdiag a).ne'] at this
    have hsq : (fun n => P.Γn n P.η0 a a / P0.Γn n P0.η0 a a) =ᶠ[atTop]
        fun n => (centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) ^ 2 := by
      filter_upwards [t0.eventually_ne (hdiag a).ne'] with n hn
      have e := centNuisCov_Γn_norm hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) (centDelta Dd (L η0) x₀ h) none h m
        hΔs hΔ0 hh hh1 hm A B n η0 a a
      have e' : P0.Γn n P0.η0 a a = (centDelta Dd (L η0) x₀ h n a / centDelta Dd (L ηs) x₀ h n a) *
          (centDelta Dd (L η0) x₀ h n a / centDelta Dd (L ηs) x₀ h n a) * P.Γn n P.η0 a a := e
      rw [e'] at hn ⊢
      have h1 := (hΔs n a).ne'
      have h2 := (hΔ0 n a).ne'
      have h3 : P.Γn n P.η0 a a ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
      field_simp
    have h2 := hq.congr' hsq
    have h3 := ((Real.continuous_sqrt.tendsto 1).comp h2)
    rw [Real.sqrt_one] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply]
    exact Real.sqrt_sq (div_pos (hΔs n a) (hΔ0 n a)).le
  obtain ⟨-, -, -, hclt1⟩ := hcondH η hη
  have hexp0 := centNuisCov_expand_norm hH hU hUc hx₀ N _ _ none h m hΔs hΔ0 hh hh1 hm A B hΓ η uh hr hΓ0 hΓ00
    hclt1 hexp1
  obtain ⟨-, -, -, hclt0⟩ := hcondH0 η hη
  exact ⟨hexp0, fun hm' => P0.asN_of_expand hexp0 hclt0 hΓ00 hΓ hm'⟩

end transfer

end MLEJets.Bridge

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
/-- **`thm:grid` clause 4 (unknown smoothness, global ML), Matérn `1 ≤ d ≤ 3`, range as a nuisance** (`ass:K` on the
paper's box `Θ' = (τl, τu) × (βl, βu)`, `d < 2βl`; `ass:H` with `H = B̄(c,ρ)`, `ρ < ρ' < c`). Truth `(ϑ₀, η₀)`,
`η₀ ∈ H`; the likelihood is maximised over the compact convex neighbourhood `Θ ⊆ Θ'` of `ϑ₀` with the range held at
any `η* ∈ H` (`thm:globalmle` with `H₁ = {η*}`, `ex:globalmatern`). Every such maximiser that is a statistic of the
stage-`n` grid data satisfies, for every range `η ∈ H`, `ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and
`ûₙ ⇒ N(0, gram2⁻¹)` there (norming `Δ_h(η*)`, as in the paper). All of Assumptions E, F, G, H and `ass:K`(i)–(iii)
are discharged. -/
theorem matern_clause4_nuis (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nBox τl τu βl βu) (nobs : ℕ → ℝ)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) none h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
        (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend))
      hh hh1 hm).toCovData.N) :
    type_of% (centNuis_globalmle_transfer (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
      (ncentAssKi_box (pos_of_mem_H hρ hc hηs) hβl)
      (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend)
      (gram2_posDef hd (by linarith)) hΘc hΘv hΘn hΘU
      (ncentBandK_box hd (pos_of_mem_H hρ hc hηs) hβl hβlo hβhi hh htend hΘU)
      (ncentKiii_box hd (pos_of_mem_H hρ hc hηs) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘU) nobs A) :=
  centNuis_globalmle_transfer (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
      (ncentAssKi_box (pos_of_mem_H hρ hc hηs) hβl)
      (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend)
      (gram2_posDef hd (by linarith)) hΘc hΘv hΘn hΘU
      (ncentBandK_box hd (pos_of_mem_H hρ hc hηs) hβl hβlo hβhi hh htend hΘU)
      (ncentKiii_box hd (pos_of_mem_H hρ hc hηs) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘU) nobs A

set_option maxHeartbeats 3200000 in
/-- **`thm:grid` clause 4 with the range as a nuisance, Matérn `1 ≤ d ≤ 3`, in the paper's norming `Δ_h(η₀)`**
(`thm:globalmle`, second sentence): hypotheses of `matern_clause4_nuis`, `B` the atoms of the nuisance model normed by
`Δ_h(η₀)`. For every maximiser `ûₙ = Δ_h(η*)⁻¹(ϑ̂^c-ϑ^c₀)` over `Θ` with the range held at `η* ∈ H` (a stage
statistic) and every `η ∈ H`: `Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = diag(Δ_h(η*)/Δ_h(η₀))ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under
`P_{ϑ₀,η}` (`Zₙ(η)`, `Γₙ` in the norming `Δ_h(η₀)`, `Γₙ → gram2`) and `⇒ N(0, gram2⁻¹)` there. -/
theorem matern_clause4_nuis_norm0 (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ} (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nBox τl τu βl βu) (nobs : ℕ → ℝ)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) none h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
        (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend))
      hh hh1 hm).toCovData.N)
    (B : P3Atoms (0 + 2) 1 (centNuisCov (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) none h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
        (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl)
          (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).η0_mem) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend))
      hh hh1 hm).toCovData.N) :
    type_of% (centNuis_globalmle_transfer_norm0 (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
      (ncentAssKi_box (pos_of_mem_H hρ hc hηs) hβl)
      (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend)
      (gram2_posDef hd (by linarith)) hΘc hΘv hΘn hΘU
      (ncentBandK_box hd (pos_of_mem_H hρ hc hηs) hβl hβlo hβhi hh htend hΘU)
      (ncentKiii_box hd (pos_of_mem_H hρ hc hηs) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘU) nobs A
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) B) :=
  centNuis_globalmle_transfer_norm0 (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
      (ncentAssKi_box (pos_of_mem_H hρ hc hηs) hβl)
      (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend)
      (gram2_posDef hd (by linarith)) hΘc hΘv hΘn hΘU
      (ncentBandK_box hd (pos_of_mem_H hρ hc hηs) hβl hβlo hβhi hh htend hΘU)
      (ncentKiii_box hd (pos_of_mem_H hρ hc hηs) hτl hτu hβl hβlo hDd0 hh hh1 htend hΘU) nobs A
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)
      (nhG2 hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) B

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open GaussianLean.L2Compression MLEJets.Partials19b Microergodic ProbabilityTheory AsymptoticStats GaussianLean.TaperGrid
open MLEJets.Bridge.MaternNuisD3 MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel MLEJets.Bridge.MaternC5b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
/-- **Main-text `thm:grid`, Matérn `1 ≤ d ≤ 3`, all clauses, clause 4 also with the range as a nuisance**:
`matern_thm_grid_all_KKbox` (clauses 1–4, clause 4 at the true range) together with `matern_clause4_nuis` (clause 4
with the range held at any `η* ∈ H = B̄(c,ρ)` during the maximisation and the expansion/normal limit under
`P_{ϑ₀,η}` for every `η ∈ H`). -/
theorem matern_thm_grid_all_KKnuis {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}
    (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ0 : 0 < ρ)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ)
    (A5 : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {lo hi : Fin (0 + 1) → ℝ} (hL : τ₀ - 1 < lo 0) (hlo : lo 0 < τ₀) (hhi : τ₀ < hi 0) (hR : hi 0 < τ₀ + 1)
    {hiβ : ℝ} (hhiβ : β₀ < hiβ) {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2)))
    {τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu) (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {Θ : Set (Jet 0)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 (nX0 τ₀ β₀))
    (hΘU : Θ ⊆ nBox τl τu βl βu)
    -- atoms of the nuisance model of clause 4 (data)
    (A6 : P3Atoms (0 + 2) 1 (centNuisCov (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) none h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
        (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend))
      hh hh1 hm).toCovData.N)
    (B : P3Atoms (0 + 2) 1 (centNuisCov (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
      (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (nBox_isOpen τl τu βl βu) (nBox_convex τl τu βl βu)
      (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) none h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3
        (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl)
          (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).η0_mem) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hη0) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend))
      hh hh1 hm).toCovData.N) :
    type_of% (matern_thm_grid_all_KKbox hd hd3 hβ hρ0 hρ hc hη0 hηs N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid hcl A As nobs A5 hL hlo hhi hR hhiβ hη1 hη2 hτl hτu hβl hβlo hβhi hΘc hΘv hΘn hΘU) ∧
    type_of% (matern_clause4_nuis hd hd3 hτl hτu hβl hβlo hβhi hρ hc hη0 hηs N hN h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs A6) ∧
    type_of% (matern_clause4_nuis_norm0 hd hd3 hτl hτu hβl hβlo hβhi hρ hc hη0 hηs N hN h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs A6 B) :=
  ⟨matern_thm_grid_all_KKbox hd hd3 hβ hρ0 hρ hc hη0 hηs N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid hcl A As nobs A5 hL hlo hhi hR hhiβ hη1 hη2 hτl hτu hβl hβlo hβhi hΘc hΘv hΘn hΘU,
    matern_clause4_nuis hd hd3 hτl hτu hβl hβlo hβhi hρ hc hη0 hηs N hN h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs A6,
    matern_clause4_nuis_norm0 hd hd3 hτl hτu hβl hβlo hβhi hρ hc hη0 hηs N hN h m hh hh1 hm htend hDm hDd
      hDd0 hDf hgrid hΘc hΘv hΘn hΘU nobs A6 B⟩

end MLEJets.Bridge
