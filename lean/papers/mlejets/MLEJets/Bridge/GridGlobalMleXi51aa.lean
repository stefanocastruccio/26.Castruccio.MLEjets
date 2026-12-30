import MLEJets.Bridge.GridCentRemlNuis50c
import MLEJets.Bridge.GridCentProfNuis50e
import MLEJets.Bridge.GridCentNuisPcNorm_51h
import MLEJets.Bridge.GridCentNuisTransferNorm0_51h
import MLEJets.Bridge.CorRemlGridXi51t

/-!
# `thm:globalmle` (nuisance held at `η*`), REML and profile ML, under every value of `ξ`

`centNuis_globalmle_{reml,prof}_xi_51aa`: the conclusions of `centNuis_globalmle_transfer_{reml,prof}_norm0_51h`
(thm:globalmle's own hypotheses: ass:H, ass:K at `η*`, G at `η*` and `η₀`; norming `Δ_h(η₀)`) for the estimator
computed from the data `ωₙ + Xₙξ` (`regShift N X ξ ω`, noise `ω`), for every `ξ`, centred at the score of the noise.
The REML / profile criteria do not see `Xₙξ` (`P3Atoms.withReml_shift`, `lpr_add_regressors`), so the shifted
estimator is again an exact maximiser, and stage statistics stay stage statistics.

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

section xi51aa

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

variable (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)

set_option maxHeartbeats 6400000 in
/-- **`thm:globalmle`, REML, nuisance held at `η*`, every `ξ`**: the conclusion of
`centNuis_globalmle_transfer_reml_norm0_51h` for the estimator computed from the data `ωₙ + Xₙξ`, same hypotheses. -/
theorem centNuis_globalmle_reml_xi_51aa (hd : 1 ≤ d)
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
      ∀ (ξ : Fin r₀ → ℝ) (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax Ps.Lreml (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh → D0.IsStageStat uh →
        ∀ η ∈ H,
          P0.Expand (fun n ω => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) η ∧
          ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) (P0.QM η)) →
            TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) atTop id
              (fun _ => P0.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro P D0 P0
  obtain ⟨Cs, hC⟩ := centNuis_globalmle_transfer_reml_norm0_51h hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hK hG hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs X hX Ac hspan hk A hG0 hG20 B
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps ξ uh eh hmax hs
  have hC' := hC A0
  refine hC' (fun n ω => uh n (regShift N X ξ ω)) (fun n ω => eh n (regShift N X ξ ω)) ?_ ?_
  · intro n ω
    obtain ⟨h1, h2, h3⟩ := hmax n (regShift N X ξ ω)
    refine ⟨h1, h2, fun u hu η hη => ?_⟩
    have := h3 u hu η hη
    exact (P3Atoms.withReml_shift A0 _ Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) X hspan n u η (ω n) ξ).symm.trans_le
      (this.trans_eq (P3Atoms.withReml_shift A0 _ Ac (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)) X hspan n
        (uh n (regShift N X ξ ω)) (eh n (regShift N X ξ ω)) (ω n) ξ))
  · intro n ω ω' hω
    exact hs n _ _ (by simp only [regShift, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hω]; rfl)

set_option maxHeartbeats 6400000 in
/-- **`thm:globalmle`, profile ML, nuisance held at `η*`, every `ξ`**: the conclusion of
`centNuis_globalmle_transfer_prof_norm0_51h` for the estimator computed from the data `ωₙ + Xₙξ`, same hypotheses. -/
theorem centNuis_globalmle_prof_xi_51aa (hd : 1 ≤ d)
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
      ∀ (ξ : Fin r₀ → ℝ) (uh : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)) eh,
        Ps.IsMax (p3Lpr (M := Ps) Dm) (centU x₀ Θ h (centDelta Dd (L ηs) x₀ h)) {Ps.η0} uh eh → D0.IsStageStat uh →
        ∀ η ∈ H,
          P0.Expand (fun n ω => P3act (Matrix.diagonal fun a =>
            centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) η ∧
          ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) (P0.QM η)) →
            TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a =>
              centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (uh n (regShift N X ξ ω))) atTop id
              (fun _ => P0.QM η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro P D0 P0
  obtain ⟨Cs, hC⟩ := centNuis_globalmle_transfer_prof_norm0_51h hH hU hUc hx₀ hd N hN h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
    hηs hK hG hG2 hΓ hΘc hΘv hΘn hΘU hband hKiii nobs X hX Ac hspan hk A hG0 hG20 B
  refine ⟨Cs, fun A0 => ?_⟩
  intro Ps Dm ξ uh eh hmax hs
  have hC' := hC A0
  refine hC' (fun n ω => uh n (regShift N X ξ ω)) (fun n ω => eh n (regShift N X ξ ω)) ?_ ?_
  · intro n ω
    obtain ⟨h1, h2, h3⟩ := hmax n (regShift N X ξ ω)
    refine ⟨h1, h2, fun u hu η hη => ?_⟩
    have := h3 u hu η hη
    exact (lpr_add_regressors _ X hX Ac hspan hk n u.ofLp η (ω n) ξ).symm.trans_le
      (this.trans_eq (lpr_add_regressors _ X hX Ac hspan hk n
        (uh n (regShift N X ξ ω)).ofLp (eh n (regShift N X ξ ω)) (ω n) ξ))
  · intro n ω ω' hω
    exact hs n _ _ (by simp only [regShift, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hω]; rfl)

end xi51aa

end MLEJets.Bridge
