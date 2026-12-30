import MLEJets.Bridge.GridMaternClause4Nuis
import MLEJets.Bridge.GridCentNuisPcNorm_51h

/-!
# `thm:globalmle` with a nuisance: the local Assumption H domain decoupled from `Θ'` (review 53z, defects G1, G2)

In `centNuis_globalmle_transfer{,_norm0}` one set `U` was the domain of Assumption H (`AssHS`), of `ass:K`(i) at `η*`
and the container of `Θ`, so `ass:H` was required on a set containing the whole box `Θ`. In the paper,
`thm:globalmle` assumes `ass:H` on the (local) `U` of Assumption F and `ass:K` only for the model at `η*` on `Θ'`.
Here the two domains are separate:

* `U` (local, convex open, `ϑ₀ ∈ U`): `AssHS` (ass:H(i) on `U × H'`, E–F at every `η ∈ H` on `U`), used only by the
  nuisance model `centNuisCov` and the transfer (`lem:pc-norm`, `cor:adaptive`(b));
* `Θ'` (convex open, `ϑ₀ ∈ Θ' ⊇ Θ`): Assumptions E, F and `ass:K`(i) for `ϑ ↦ f_{ϑ,η*}` only, used only by the
  unclipped model `cgMU` at `η*` whose likelihood is maximised.

The link lemmas between the two models are at `u = 0` (both are `f_{ϑ₀,η*}` folded), so they hold whatever the
domains (`centNuisCov_*_eq_53z`).

* `centNuis_globalmle_transfer_53z`: norming `Δ_h(η*)`.
* `centNuis_globalmle_transfer_norm0_53z`: the paper's norming `Δ_h(η₀)` (G at `η₀` and at `η*`, same limit).
* **`thm_globalmle_paper_53z`** (G2): Assumption G only at the truth `η₀` (limit `Γ`) and the growth part of G at
  `η*`: the limit at `η*` is derived (`AssHS.assG_eta_of_eta0`, `lem:pc-norm`), not assumed equal.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.GlobalMLER53z

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U U₂ : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

section models

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hx₀₂ : x₀ ∈ U₂)
    (hK₂ : centAssKi (L ηs) U₂ γ)
    {r' : ℕ} (η' : P3Vec r')

/-- At `u = 0`, nuisance `η* ∈ H`: the folded density of the nuisance model (domain `U`) is that of the unclipped
model at `η*` (domain `Θ'`). -/
lemma centNuisCov_F_zero_eq_53z (n : ℕ) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 ηs =
      (centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1 hm).toFoldCov.F n 0 η' := by
  show foldE (h n) ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm ηs).fθ n
      ((centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm ηs).ptS n 0)) =
    foldE (h n) ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise
      h m hΔ hh hh1 hm).fθ n ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise
      h m hΔ hh hh1 hm).ptS n 0))
  rw [P3FoldModelN.ptS_zero, P3FoldModelN.ptS_zero]
  show foldE (h n) (fun ω => Real.exp (L (cnH H η0 ηs) (cent x₀.2.2 (h n) (ofJet x₀)) ω)) =
    foldE (h n) (fun ω => Real.exp (L ηs (cent x₀.2.2 (h n) (ofJet x₀)) ω))
  rw [cnH_of_mem hηs]

lemma centNuisCov_dF_eq_53z (n : ℕ) (a : Fin (p + 2)) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n ηs a =
      (centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1 hm).toFoldCov.dF n η' a := by
  show foldE (h n) (fun ω => Real.exp (L (cnH H η0 ηs) (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd (L (cnH H η0 ηs)) (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω) =
    foldE (h n) (fun ω => Real.exp (L ηs (cent x₀.2.2 (h n) (ofJet x₀)) ω) *
      pd (L ηs) (cent x₀.2.2 (h n) (ofJet x₀)) (centLin (h n) (EuclideanSpace.single a 1)) ω)
  rw [cnH_of_mem hηs]

lemma centNuisCov_Sig_zero_eq_53z (n : ℕ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.Sig n 0 ηs :
      Matrix (Fin (N n)) (Fin (N n)) ℝ) =
      (centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.Sig n 0 η' := by
  show specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).F n 0 ηs)) =
    specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.F n 0 η'))
  rw [centNuisCov_F_zero_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η' n]

lemma centNuisCov_dSig_eq_53z (n : ℕ) (a : Fin (p + 2)) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.dSig n ηs a :
      Matrix (Fin (N n)) (Fin (N n)) ℝ) =
      (centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.dSig n η' a := by
  show specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).dF n ηs a)) =
    specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.dF n η' a))
  rw [centNuisCov_dF_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η' n a]

variable (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    (A' : P3Atoms (p + 2) r' (centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise
      h m hΔ hh hh1 hm).toFoldCov.toCovData.N)

lemma centNuisCov_Z_eq_53z (n : ℕ) (ω : ∀ k, Fin (N k) → ℝ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Z n ηs ω =
      ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.toModel A').Z n η' ω := by
  unfold P3Model.Z
  rw [P3CovData.score_zero _ A n ηs ω, P3CovData.score_zero _ A' n η' ω,
    centNuisCov_Sig_zero_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η' n]
  simp only [centNuisCov_dSig_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η' n]
  rfl

lemma centNuisCov_Γn_eq_53z (n : ℕ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Γn n ηs =
      ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.toModel A').Γn n η' := by
  rw [P3CovData.Γn_toModel, P3CovData.Γn_toModel,
    centNuisCov_Sig_zero_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η' n]
  simp only [centNuisCov_dSig_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η' n]
  rfl

lemma centNuisCov_law_eq_53z :
    (fun n => ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 ηs :
      Measure (Fin (N n) → ℝ))) =
      fun n => ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.law n 0 η' : Measure (Fin (N n) → ℝ)) := by
  funext n
  unfold P3CovData.law
  rw [centNuisCov_Sig_zero_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η' n]
  rfl

set_option maxHeartbeats 1000000 in
lemma centNuisCov_QM_eq_53z :
    (((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).QM ηs :
      Measure (∀ k, Fin (N k) → ℝ)) =
      ((centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.toModel A').QM η' := by
  show Measure.infinitePi (X := fun n => Fin (N n) → ℝ)
      (fun n => (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.law n 0 ηs) =
    Measure.infinitePi (X := fun n => Fin (N n) → ℝ)
      (fun n => (centModelU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N η' Δ noise h m hΔ hh hh1
        hm).toFoldCov.toCovData.law n 0 η')
  rw [centNuisCov_law_eq_53z hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ η']

end models

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 3200000 in
/-- **`thm:globalmle` with the nuisance held at `η* ∈ H`, decoupled domains, norming `Δ_h(η*)`.** Hypotheses:
Assumption H on the local `U ∋ ϑ₀` (`hH`); Assumptions E, F and `ass:K`(i) for `ϑ ↦ f_{ϑ,η*}` on `Θ' ⊇ Θ`
(`hE₂`, `hF₂`, `hK₂`; `Θ'` convex open); G at `η*`; `ass:K`(ii)–(iii) at `η*` on `Θ`; `Θ` a compact convex
neighbourhood of `ϑ₀` in `Θ'`. Every maximiser over `Θ` of the likelihood of the model at `η*` (on `Θ'`) that is a
stage statistic satisfies, for every `η ∈ H`, `ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and `⇒ N(0,Γ⁻¹)`. -/
theorem centNuis_globalmle_transfer_53z (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U₂)
    (hband : centBandK (L ηs) x₀ Θ h) (hKiii : centKiii (L ηs) x₀ Θ h (centDelta Dd (L ηs) x₀ h))
    (nobs : ℕ → ℝ)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) none h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    ∃ Cs : ℝ, ∀ A0 : P3Atoms (p + 2) r
        (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG) Cs A0)
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh, Ps.IsMax Ps.L (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh →
        D.IsStageStat uh →
        ∀ η ∈ H, P.Expand uh η ∧ ((∀ n, AEMeasurable (fun ω : P.Ω => uh n ω) (P.QM η)) →
          TendstoInDistribution (fun n (ω : P.Ω) => uh n ω) atTop id (fun _ => P.QM η)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro D P
  have hΔ := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG
  obtain ⟨Cs, hC⟩ := grid_paper_globalmle_unknown_box hE₂ hF₂ hU₂ hUc₂ hx₀₂
    (hH.logScale ηs hηs) hK₂ hd N hN ηs h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ hΘc hΘv hΘn hΘU
    hband hKiii nobs
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps uh eh hmax hs η hη
  have hexpS := (hC A0 uh eh hmax).1
  have e1 := centNuisCov_QM_eq_53z hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs hE₂ hF₂ hU₂ hx₀₂ hK₂ ηs A
    (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm hΔ Cs A0)
  have e2 : (fun n (ω : ∀ k, Fin (N k) → ℝ) => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) =
      fun n ω => uh n ω - P3act (Ps.Γn n Ps.η0)⁻¹ (Ps.Z n Ps.η0 ω) := by
    funext n ω
    rw [show P.Γn n ηs = Ps.Γn n Ps.η0 from centNuisCov_Γn_eq_53z hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs
      hE₂ hF₂ hU₂ hx₀₂ hK₂ ηs A
      (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm hΔ Cs A0) n,
      show P.Z n ηs ω = Ps.Z n Ps.η0 ω from centNuisCov_Z_eq_53z hH hU hUc hx₀ N _ none h m hΔ hh hh1 hm hηs
      hE₂ hF₂ hU₂ hx₀₂ hK₂ ηs A
      (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm hΔ Cs A0) n ω]
  have hT1 : TendstoInMeasure (α := ∀ k, Fin (N k) → ℝ) (P.QM ηs)
      (fun n ω => uh n ω - P3act (P.Γn n ηs)⁻¹ (P.Z n ηs ω)) atTop 0 := by
    rw [show (P.QM ηs : Measure (∀ k, Fin (N k) → ℝ)) = Ps.QM Ps.η0 from e1, e2]
    exact hexpS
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
  obtain ⟨c0, C0, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  have hK' : ∀ᶠ n in atTop, ∀ v, ‖P3act ((D.toModel A).Γn n D.η0)⁻¹ v‖ ≤ c0⁻¹ * ‖v‖ :=
    hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v
  obtain ⟨hMC, hZη, -, hclt⟩ := hcondH η hη
  have hexp : P.Expand uh η := D.expand_transfer_stat_from A hMCs.1 hZs hMC.2 hZη hK' hs hT2
  exact ⟨hexp, fun hm' => P.asN_of_expand hexp hclt hΓ0 hΓ hm'⟩

set_option maxHeartbeats 3200000 in
/-- **`thm:globalmle` with the nuisance held at `η*`, the paper's norming `Δ_h = Δ_h(η₀)`** (hypotheses of
`centNuis_globalmle_transfer`, plus Assumption G at the truth `η₀`, with the same limit `Γ`). With
`Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = diag(Δ_h(η*)/Δ_h(η₀))ûₙ` (`ûₙ = Δ_h(η*)⁻¹(ϑ̂^c-ϑ^c₀)`), for every `η ∈ H`, in the nuisance
model `P⁰` normed by `Δ_h(η₀)`: `Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable,
`⇒ N(0,Γ⁻¹)` there (`lem:pc-norm`: `Δ_h(η*)/Δ_h(η₀) → 1` from `Γₙ(η₀) → Γ` in both normings). -/
theorem centNuis_globalmle_transfer_norm0_53z (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U₂)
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
        (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG) Cs A0)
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
  obtain ⟨Cs, hC⟩ := centNuis_globalmle_transfer_53z hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hE₂ hF₂ hU₂ hUc₂ hx₀₂ hK₂ hG hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs A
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


set_option maxHeartbeats 3200000 in
/-- **`thm:globalmle`, nuisance sentence (review 53z G1 + G2)**: the nuisance held at `η* ∈ H`; Assumption H on the
local `U ∋ ϑ₀` only; Assumptions E, F, `ass:K`(i) for `ϑ ↦ f_{ϑ,η*}` on `Θ' ⊇ Θ`, `ass:K`(ii)–(iii) at `η*` on `Θ`;
Assumption G at the truth `η₀` with limit `Γ` (`hG0`, `hG20`) and the growth part of G at `η*` (`hG`). The limit of
the normalised information at `η*` is not assumed: it is `Γ` by `lem:pc-norm` (`AssHS.assG_eta_of_eta0`). In the
paper's norming `Δ_h = Δ_h(η₀)`, every stage-statistic maximiser satisfies, for every `η ∈ H`,
`Δ_h⁻¹(ϑ̂^c − ϑ^c₀) = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and `⇒ N(0,Γ⁻¹)` there. -/
theorem thm_globalmle_paper_53z (hd : 1 ≤ d)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hE₂ : AssE (L ηs) x₀ U₂) (hF₂ : AssF (L ηs) x₀ U₂ γ) (hU₂ : IsOpen U₂) (hUc₂ : Convex ℝ U₂)
    (hx₀₂ : x₀ ∈ U₂) (hK₂ : centAssKi (L ηs) U₂ γ)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hΓ : Γ.PosDef)
    {Θ : Set (Jet p)} (hΘc : IsCompact Θ) (hΘv : Convex ℝ Θ) (hΘn : Θ ∈ 𝓝 x₀) (hΘU : Θ ⊆ U₂)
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
        (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.N,
      let Ps := (cgMU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toModel
        (cgAU hE₂ hF₂ hU₂ hx₀₂ (hH.logScale ηs hηs) hK₂ N ηs none h m hh hh1 hm
          (centDelta_pos hF₂ hd hh hh1 hDd0 hG) Cs A0)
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
  have hF := hH.F ηs hηs
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF.order j).1
  obtain ⟨CG, hCG⟩ := hG
  have hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω :=
    fun n a => centJ_pos hγ hd (hh n) (hh1 n) (div_pos hDd0 (pow_pos (by positivity) _)) a (hCG n a)
  have hG2 := (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).2.1
  exact centNuis_globalmle_transfer_norm0_53z hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hE₂ hF₂ hU₂ hUc₂ hx₀₂ hK₂ ⟨CG, hCG⟩ hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs A hG0 hG20 B

end MLEJets.Bridge.GlobalMLER53z
