import MLEJets.Bridge.P3CentNuisOneStep

/-!
# `thm:onestep` with nuisance, unknown smoothness: the information of the nuisance model is that of the slices

Paper: `supp/part3.tex`, `thm:onestep`, `prop:uniform` (Assumptions E–G at `η*`, Assumption H), on the centred model
with nuisance `centNuisCov`.

* `P3CovData.rawInfo`: `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)` at `(0,η)` (no norming); `P3CovData.Γn_toModel_raw`:
  `Γₙ(η)_{ab} = Δₙₐ Δₙ_b rawInfo_{ab}`; `P3CovData.Info_zero_toModel`: `Iₙ(0,η) = rawInfo` (the information at
  `u = 0` in the original coordinates);
* `centModel_rawInfo_congr`: for two centred models with the same log-density, the same grid and any norming / base
  nuisance, `rawInfo` agrees (`Σₙ(0,η)` and `Σ'(η)` depend only on `L`, `x₀`, the grid: `centModel_F_zero`,
  `centModel_dF`); the proof never rewrites under the integral over `ℝ^{Nₙ}` (the equality of the log-densities is
  substituted first, and the matrices are compared as matrices of the same type);
* `centNuis_Γn_eq`, `centNuis_Info_zero_eq`: at `e ∈ H`, `Γₙ(e)` and `Iₙ(0,e)` of `centNuisCov` are those of the
  centred model of `ϑ ↦ L e ϑ` (Assumptions E–F at `e`), any norming, any atoms — so `thm:lanS` / `thm:infoS` at `e`
  transport to the nuisance model.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b

set_option linter.unusedSectionVars false

namespace P3CovData

variable {q r : ℕ} (D : P3CovData q r)

/-- The information at `(0,η)` without norming: `½tr(Σ⁻¹Σ'ₐΣ⁻¹Σ'_b)`, `Σ = Σₙ(0,η)`, `Σ'ₐ = Σ'ₐ(η)`. -/
noncomputable def rawInfo (n : ℕ) (η : P3Vec r) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ((D.Sig n 0 η)⁻¹ * D.dSig n η a * (D.Sig n 0 η)⁻¹ * D.dSig n η b).trace / 2

lemma Γn_toModel_raw (A : P3Atoms q r D.N) (n : ℕ) (η : P3Vec r) :
    (D.toModel A).Γn n η = Matrix.of fun a b => D.Δ n a * D.Δ n b * D.rawInfo n η a b := by
  rw [D.Γn_toModel A]
  ext a b
  simp only [Matrix.of_apply, rawInfo, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma Info_zero_toModel (A : P3Atoms q r D.N) (n : ℕ) (η : P3Vec r) :
    (D.toModel A).Info n 0 η = D.rawInfo n η := by
  ext a b
  show D.infoU n 0 η a b / (D.Δ n a * D.Δ n b) = _
  have ha := (D.Δ_pos n a).ne'
  have hb := (D.Δ_pos n b).ne'
  rw [D.infoU_zero]
  simp only [rawInfo, Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  field_simp

end P3CovData

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section congr

variable {U : Set (Jet p)} {γ : Fin p → ℝ} {x₀ : Jet p} (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `Σₙ(0,η)` of the centred model: `Σ[1_{C_h}(e^{L(ϑ₀)})_h]` (independent of the norming and the base nuisance). -/
lemma centModel_Sig_zero' {L : Jet p → (Fin d → ℝ) → ℝ} (hE : AssE L x₀ U) (hF : AssF L x₀ U γ)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (e : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (n : ℕ) (η : P3Vec r) :
    (centModel hE hF hU hUc hx₀ hLS N e Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.Sig n 0 η =
      specCov volume (fun j => h n • zE (m n j))
        ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L x₀ ω)))) := by
  show P3FoldCov.Sig (centModel hE hF hU hUc hx₀ hLS N e Δ noise h m hΔ hh hh1 hm).toFoldCov n 0 η = _
  rw [P3FoldCov.Sig, centModel_F_zero]
  rfl

/-- `Σ'ₐ(η)` of the centred model: `Σ[1_{C_h}(e^{L(ϑ₀)}∂_{A_he_a}L(ϑ₀))_h]`. -/
lemma centModel_dSig' {L : Jet p → (Fin d → ℝ) → ℝ} (hE : AssE L x₀ U) (hF : AssF L x₀ U γ)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (e : P3Vec r) (Δ : ℕ → Fin (p + 2) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (n : ℕ) (η : P3Vec r) (a : Fin (p + 2)) :
    (centModel hE hF hU hUc hx₀ hLS N e Δ noise h m hΔ hh hh1 hm).toFoldCov.toCovData.dSig n η a =
      specCov volume (fun j => h n • zE (m n j))
        ((Ch (h n) : Set E).indicator (foldE (h n) (fun ω => Real.exp (L x₀ ω) *
          pd L x₀ (centLin (h n) (EuclideanSpace.single a 1)) ω))) := by
  show P3FoldCov.dSig (centModel hE hF hU hUc hx₀ hLS N e Δ noise h m hΔ hh hh1 hm).toFoldCov n η a = _
  rw [P3FoldCov.dSig, centModel_dF]
  rfl

/-- **`rawInfo` of the centred model depends only on the log-density and the grid** (not on the norming or the
base nuisance). -/
lemma centModel_rawInfo_congr {L₁ L₂ : Jet p → (Fin d → ℝ) → ℝ} (hL : L₁ = L₂)
    (hE₁ : AssE L₁ x₀ U) (hF₁ : AssF L₁ x₀ U γ) (hLS₁ : ∀ x ω, L₁ x ω = x.1 + L₁ (0, x.2) ω)
    (hE₂ : AssE L₂ x₀ U) (hF₂ : AssF L₂ x₀ U γ) (hLS₂ : ∀ x ω, L₂ x ω = x.1 + L₂ (0, x.2) ω)
    (e₁ e₂ : P3Vec r) (Δ₁ Δ₂ : ℕ → Fin (p + 2) → ℝ) (hΔ₁ : ∀ n a, 0 < Δ₁ n a) (hΔ₂ : ∀ n a, 0 < Δ₂ n a)
    (n : ℕ) (η η' : P3Vec r) :
    (centModel hE₁ hF₁ hU hUc hx₀ hLS₁ N e₁ Δ₁ noise h m hΔ₁ hh hh1 hm).toFoldCov.toCovData.rawInfo n η =
      (centModel hE₂ hF₂ hU hUc hx₀ hLS₂ N e₂ Δ₂ noise h m hΔ₂ hh hh1 hm).toFoldCov.toCovData.rawInfo n η' := by
  subst hL
  ext a b
  simp only [P3CovData.rawInfo, Matrix.of_apply]
  rw [centModel_Sig_zero', centModel_Sig_zero', centModel_dSig', centModel_dSig', centModel_dSig',
    centModel_dSig']
  rfl

end congr

section cnGamma

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (N : ℕ → ℕ) (Δ : ℕ → Fin (p + 2) → ℝ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hΔ : ∀ n a, 0 < Δ n a) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n))

/-- `rawInfo` of the nuisance model at `e ∈ H` is that of the centred model of `L e`. -/
lemma centNuis_rawInfo_eq {e : P3Vec r} (he : e ∈ H) (e' : P3Vec r) (Δ' : ℕ → Fin (p + 2) → ℝ)
    (hΔ' : ∀ n a, 0 < Δ' n a) (n : ℕ) :
    (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.rawInfo n e =
      (centModel (hH.E e he) (hH.F e he) hU hUc hx₀ (hH.logScale e he) N e' Δ' noise h m hΔ' hh hh1 hm
        ).toFoldCov.toCovData.rawInfo n e := by
  change (centSlice hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm e).toFoldCov.toCovData.rawInfo n e = _
  exact centModel_rawInfo_congr hU hUc hx₀ N noise h m hh hh1 hm (by rw [cnH_of_mem he]) _ _ _ _ _ _ _ _ _ _ _ _ n e e

/-- **`Γₙ(e)` of the nuisance model is `Γₙ(e)` of the centred model of `L e` with the same norming**, `e ∈ H`. -/
lemma centNuis_Γn_eq (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    {e : P3Vec r} (he : e ∈ H) (e' : P3Vec r)
    (A' : P3Atoms (p + 2) r (centModel (hH.E e he) (hH.F e he) hU hUc hx₀ (hH.logScale e he) N e' Δ noise h m hΔ
      hh hh1 hm).toFoldCov.toCovData.N) (n : ℕ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Γn n e =
      ((centModel (hH.E e he) (hH.F e he) hU hUc hx₀ (hH.logScale e he) N e' Δ noise h m hΔ hh hh1 hm
        ).toFoldCov.toCovData.toModel A').Γn n e := by
  rw [P3CovData.Γn_toModel_raw, P3CovData.Γn_toModel_raw,
    centNuis_rawInfo_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he e' Δ hΔ n]
  rfl

/-- `Iₙ(0,e)` of the nuisance model is that of the centred model of `L e` (any norming), `e ∈ H`. -/
lemma centNuis_Info_zero_eq (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.N)
    {e : P3Vec r} (he : e ∈ H) (e' : P3Vec r) (Δ' : ℕ → Fin (p + 2) → ℝ) (hΔ' : ∀ n a, 0 < Δ' n a)
    (A' : P3Atoms (p + 2) r (centModel (hH.E e he) (hH.F e he) hU hUc hx₀ (hH.logScale e he) N e' Δ' noise h m hΔ'
      hh hh1 hm).toFoldCov.toCovData.N) (n : ℕ) :
    ((centNuisCov hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm).toCovData.toModel A).Info n 0 e =
      ((centModel (hH.E e he) (hH.F e he) hU hUc hx₀ (hH.logScale e he) N e' Δ' noise h m hΔ' hh hh1 hm
        ).toFoldCov.toCovData.toModel A').Info n 0 e := by
  rw [P3CovData.Info_zero_toModel, P3CovData.Info_zero_toModel,
    centNuis_rawInfo_eq hH hU hUc hx₀ N Δ noise h m hΔ hh hh1 hm he e' Δ' hΔ' n]

end cnGamma

end MLEJets.Bridge
