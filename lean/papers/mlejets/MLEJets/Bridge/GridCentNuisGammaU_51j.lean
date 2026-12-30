import MLEJets.Bridge.GridCentNuisOneStepU_51j
import MLEJets.Bridge.P3CentNuisGamma
import MLEJets.Bridge.P3CentModelULanS

/-!
# G1' groundwork: `P3CentNuisGamma` (`Γₙ(η)` of the model is that of the slice) on the UNCLIPPED model

Re-run on `centNuisCovU` of the model-dependent part of `P3CentNuisGamma.lean`, names suffixed `U`.

No `sorry`, no `axiom`.
-/


namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false

namespace P3CovData

variable {q r : ℕ} (D : P3CovData q r)

end P3CovData

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section congr

variable {U : Set (Jet p)} {γ : Fin p → ℝ} {x₀ : Jet p} (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

end congr

section congrU

variable {U : Set (Jet p)} {γ : Fin p → ℝ} {x₀ : Jet p} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `Σₙ(0,η)` of the centred model: `Σ[1_{C_h}(e^{L(ϑ₀)})_h]` (independent of the norming and the base nuisance). -/
lemma centModelU_Sig_zero' {L : Jet p → (Fin d → ℝ) → ℝ} (hE : AssE L x₀ U) (hF : AssF L x₀ U γ)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ) (e : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (n : ℕ) (η : P3Vec r) :
    (centModelU hE hF hU hx₀ hLS hK N e Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.Sig n 0 η =
      specCov volume (fun j => h n • zE (m n j))
        ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L x₀ ω)))) := by
  show P3FoldCov.Sig (centModelU hE hF hU hx₀ hLS hK N e Δ noise h m hΔ hh hh1 hm).toFoldCov n 0 η = _
  rw [P3FoldCov.Sig, centModelU_F_zero]
  rfl

/-- `Σ'ₐ(η)` of the centred model: `Σ[1_{C_h}(e^{L(ϑ₀)}∂_{A_he_a}L(ϑ₀))_h]`. -/
lemma centModelU_dSig' {L : Jet p → (Fin d → ℝ) → ℝ} (hE : AssE L x₀ U) (hF : AssF L x₀ U γ)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hK : centAssKi L U γ) (e : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    (centModelU hE hF hU hx₀ hLS hK N e Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.dSig n η a =
      specCov volume (fun j => h n • zE (m n j))
        ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L x₀ ω) *
          pd L x₀ (centLin (h n) (EuclideanSpace.single a 1)) ω))) := by
  show P3FoldCov.dSig (centModelU hE hF hU hx₀ hLS hK N e Δ noise h m hΔ hh hh1 hm).toFoldCov n η a = _
  rw [P3FoldCov.dSig, centModelU_dF]
  rfl

/-- **`rawInfo` of the centred model depends only on the log-density and the grid** (not on the norming or the
base nuisance). -/
lemma centModelU_rawInfo_congr {L₁ L₂ : Jet p → (Fin d → ℝ) → ℝ} (hL : L₁ = L₂)
    (hE₁ : AssE L₁ x₀ U) (hF₁ : AssF L₁ x₀ U γ) (hLS₁ : ∀ x ω, L₁ x ω = x.1 + L₁ (0, x.2) ω)
    (hK₁ : centAssKi L₁ U γ)
    (hE₂ : AssE L₂ x₀ U) (hF₂ : AssF L₂ x₀ U γ) (hLS₂ : ∀ x ω, L₂ x ω = x.1 + L₂ (0, x.2) ω)
    (hK₂ : centAssKi L₂ U γ)
    (e₁ e₂ : P3Vec r) (Δ₁ Δ₂ : ℕ → Fin (p + 2) → ℝ) (hΔ₁ : ∀ n a, 0 < Δ₁ n a) (hΔ₂ : ∀ n a, 0 < Δ₂ n a)
    (n : ℕ) (η η' : P3Vec r) :
    (centModelU hE₁ hF₁ hU hx₀ hLS₁ hK₁ N e₁ Δ₁ noise h m hΔ₁ hh hh1 hm).toFoldCov.toCovData.rawInfo n η =
      (centModelU hE₂ hF₂ hU hx₀ hLS₂ hK₂ N e₂ Δ₂ noise h m hΔ₂ hh hh1 hm).toFoldCov.toCovData.rawInfo n η' := by
  subst hL
  ext a b
  simp only [P3CovData.rawInfo, Matrix.of_apply]
  rw [centModelU_Sig_zero', centModelU_Sig_zero', centModelU_dSig', centModelU_dSig', centModelU_dSig',
    centModelU_dSig']
  rfl

end congrU

section cnGamma

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hKη : ∀ e ∈ H, centAssKi (L e) U γ) (hU : IsOpen U)
    (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `rawInfo` of the nuisance model at `e ∈ H` is that of the centred model of `L e`. -/
lemma centNuis_rawInfo_eqU {e : P3Vec r} (he : e ∈ H) (e' : P3Vec r) (Δ' : ℕ → Fin (p + 2) → ℝ)
    (hΔ' : ∀ n a, 0 < Δ' n a) (n : ℕ) :
    (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.rawInfo n e =
      (centModelU (hH.E e he) (hH.F e he) hU hx₀ (hH.logScale e he) (hKη e he) N e' Δ' noise h m hΔ' hh hh1 hm
        ).toFoldCov.toCovData.rawInfo n e := by
  change (centSliceU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.toCovData.rawInfo n e = _
  exact centModelU_rawInfo_congr hU hx₀ N noise h m hh hh1 hm (by rw [cnH_of_mem he]) _ _ _ _ _ _ _ _ _ _ _ _ _ _ n e e

/-- **`Γₙ(e)` of the nuisance model is `Γₙ(e)` of the centred model of `L e` with the same norming**, `e ∈ H`. -/
lemma centNuis_Γn_eqU (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    {e : P3Vec r} (he : e ∈ H) (e' : P3Vec r)
    (A' : P3Atoms (p + 2) r (centModelU (hH.E e he) (hH.F e he) hU hx₀ (hH.logScale e he) (hKη e he) N e' Δ noise h m hΔ
      hh hh1 hm).toFoldCov.toCovData.N) (n : ℕ) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Γn n e =
      ((centModelU (hH.E e he) (hH.F e he) hU hx₀ (hH.logScale e he) (hKη e he) N e' Δ noise h m hΔ hh hh1 hm
        ).toFoldCov.toCovData.toModel A').Γn n e := by
  rw [P3CovData.Γn_toModel_raw, P3CovData.Γn_toModel_raw,
    centNuis_rawInfo_eqU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm he e' Δ hΔ n]
  rfl

/-- `Iₙ(0,e)` of the nuisance model is that of the centred model of `L e` (any norming), `e ∈ H`. -/
lemma centNuis_Info_zero_eqU (A : P3Atoms (p + 2) r (centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    {e : P3Vec r} (he : e ∈ H) (e' : P3Vec r) (Δ' : ℕ → Fin (p + 2) → ℝ) (hΔ' : ∀ n a, 0 < Δ' n a)
    (A' : P3Atoms (p + 2) r (centModelU (hH.E e he) (hH.F e he) hU hx₀ (hH.logScale e he) (hKη e he) N e' Δ' noise h m hΔ'
      hh hh1 hm).toFoldCov.toCovData.N) (n : ℕ) :
    ((centNuisCovU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Info n 0 e =
      ((centModelU (hH.E e he) (hH.F e he) hU hx₀ (hH.logScale e he) (hKη e he) N e' Δ' noise h m hΔ' hh hh1 hm
        ).toFoldCov.toCovData.toModel A').Info n 0 e := by
  rw [P3CovData.Info_zero_toModel, P3CovData.Info_zero_toModel,
    centNuis_rawInfo_eqU hH hKη hU hx₀ N Δ noise h m hΔ hh hh1 hm he e' Δ' hΔ' n]

end cnGamma

end MLEJets.Bridge
