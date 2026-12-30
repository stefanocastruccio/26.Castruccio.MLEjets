import MLEJets.Bridge.GridCentRemlNuis50c
import MLEJets.Bridge.GridCentProfNuis50e
import MLEJets.Bridge.GridCentNuisPcNorm_51h

/-!
# `thm:globalmle` (unknown smoothness, nuisance held at `η*`), REML and profile ML, in the paper's norming `Δ_h(η₀)`

`centNuis_globalmle_transfer_reml_norm0_51h`, `centNuis_globalmle_transfer_prof_norm0_51h`: the REML / profile-ML
counterparts of `centNuis_globalmle_transfer_norm0`. `thm:globalmle` (supp/part3.tex l.720–725)
states the expansion "with the norming `Δ_h = Δ_h(η₀)` and the matrix `Γ` of the truth"; the earlier REML / profile
transfers (`centNuis_globalmle_transfer_reml`, `_prof`) were in the norming `Δ_h(η*)`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section transfer

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 3200000 in
/-- **`thm:globalmle`, REML, nuisance held at `η*`, the paper's norming `Δ_h = Δ_h(η₀)`**: the
REML counterpart of `centNuis_globalmle_transfer_norm0` (hypotheses of `centNuis_globalmle_transfer_reml` plus Assumption G at the truth
`η₀` with the same `Γ`); `lem:pc-norm` (`centNuisCov_expand_norm`) applied to the conclusion of `centNuis_globalmle_transfer_reml`. -/
theorem centNuis_globalmle_transfer_reml_norm0_51h (hd : 1 ≤ d)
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
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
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
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) Cs
          (A0.withReml (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
            (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData Ac
            (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))))
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax Ps.Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh → D0.IsStageStat uh →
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
  obtain ⟨Cs, hC⟩ := centNuis_globalmle_transfer_reml hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hK hG hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs X hX Ac hspan hk A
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
/-- **`thm:globalmle`, profile ML, nuisance held at `η*`, the paper's norming `Δ_h = Δ_h(η₀)`**: the
profile ML counterpart of `centNuis_globalmle_transfer_norm0` (hypotheses of `centNuis_globalmle_transfer_prof` plus Assumption G at the truth
`η₀` with the same `Γ`); `lem:pc-norm` (`centNuisCov_expand_norm`) applied to the conclusion of `centNuis_globalmle_transfer_prof`. -/
theorem centNuis_globalmle_transfer_prof_norm0_51h (hd : 1 ≤ d)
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
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = N n)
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
          (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) Cs
          (A0.withReml (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
            (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData Ac
            (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))))
      let Dm := meanDataOfSpan (cgMU (hH.E ηs hηs) (hH.F ηs hηs) hU hx₀ (hH.logScale ηs hηs) hK N ηs none h m hh hh1 hm
            (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG)).toFoldCov.toCovData.toCovData X hX Ac hspan hk
      ∀ (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax (p3Lpr (M := Ps) Dm) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh → D0.IsStageStat uh →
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
  obtain ⟨Cs, hC⟩ := centNuis_globalmle_transfer_prof hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hK hG hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs X hX Ac hspan hk A
  obtain ⟨hΓ0, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨hΓ00, -, -, -, -, hcondH0⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ B
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps Dm uh eh hmax hs η hη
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
