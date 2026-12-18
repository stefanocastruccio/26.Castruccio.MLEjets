import MLEJets.Bridge.P3CentLocalM
import MLEJets.Bridge.P3L2LanPaper
import MLEJets.Bridge.P3InfoSChain

/-!
# `thm:lanS`: local asymptotic normality in centred coordinates

Paper: `supp/part3.tex`, `thm:lanS` (E–G case, unknown smoothness).

* `P3FoldModelN.p3PaperHyp0L2_of_localM`: `P3PaperHyp0L2` (with `H = ∅`) for the model of any `P3FoldModelN`,
  `V = sqrtW`, the matrices of an `L²(C_h)` representation `l2Rep DrN D2r (C_sΔ·Me) ρ` with `LocalM`
  (`Me` measurable, `≥ 0`, bounded for each `n`).
* `P3_thm_lanS`: **`thm:lanS`**: for the centred model with the paper's norming `Δ_h = diag(J_h)^{-1/2}`,
  `Γₙ → Γ`, `log dP_{ϑ₀^c+Δ_hu}/dP_{ϑ₀^c} = uᵀZₙ - ½uᵀΓu + o_P(1)` and `Zₙ ⇝ N(0,Γ)`, from Assumptions E, F, G
  (first part `hG`; second part `Δ_hJ_hΔ_h → Γ ≻ 0`), the log-scale structure and the setting.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelN

variable {q r : ℕ} (M : P3FoldModelN q r d)

/-- **`P3PaperHyp0L2` for a `P3FoldModelN`** (`H = ∅`, `V = sqrtW`) from `LocalM` of its `L²(C_h)`
representation with `∂_ur = DrN` and envelopes `M_a = C_sΔ_aa Me_a`. -/
theorem p3PaperHyp0L2_of_localM (A : P3Atoms q r M.toFoldCov.toCovData.N)
    {D2r : ℕ → Fin q → (Fin q → ℝ) → P3Vec r → E × Fin 2 → ((Fin q → ℝ) →L[ℝ] ℝ)}
    {ρ : ℕ → E × Fin 2 → ℝ} {Me : ℕ → Fin q → (Fin d → ℝ) → ℝ} (Cs : ℝ)
    (hMm : ∀ n a, Measurable (Me n a)) (hM0 : ∀ n a ω, 0 ≤ Me n a ω) (hMB : ∀ n a, ∃ B, ∀ ω, Me n a ω ≤ B)
    (hL : (M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).LocalM) :
    P3PaperHyp0L2 (M.toFoldCov.toCovData.toModel A) (fun n u => M.toFoldCov.toCovData.Sig n u M.toFoldCov.η0)
      (fun n a => M.toFoldCov.toCovData.dSig n M.toFoldCov.η0 a)
      (M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).E
      (M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).D
      (M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).Eeta
      (M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ).Beta ∅ M.sqrtW := by
  set R := M.l2Rep M.DrN D2r (fun n a x => Cs * (M.Δ n a * P3FoldCov.l2EnvG Me n a x)) ρ
  have hR : R.Reg := M.l2Rep_reg_env Cs hMm hM0 hMB
  have hW : R.WhitensCov M.toFoldCov.toCovData.SigU M.sqrtW :=
    P3FoldCov.l2Rep_whitens (hpos := M.F_zero_pos) (hmeas := M.F_zero_meas) (hW := M.sqrtW_unit)
      (hWW := M.sqrtW_mul)
  have hMm' : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n) := fun n a =>
    (measurable_const.mul (measurable_const.mul
      ((hMm n a).comp ((WithLp.measurable_ofLp _ _).comp measurable_fst)))).aestronglyMeasurable
  refine ⟨fun n => ⟨M.sqrtW_unit n, M.sqrtW_mul n⟩, fun n u => (hW n).2.2 u M.toFoldCov.η0, ?_,
    fun n a => M.toFoldCov.toCovData.toCovData_isDeriv n M.toFoldCov.η0 a, ?_⟩
  · exact R.repD_of_localM hL hR hMm' hW (fun n a => M.toFoldCov.toCovData.toCovData_isDeriv n M.toFoldCov.η0 a)
  · exact L2Rep.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := d) _ hL hR
      fun η hη => absurd hη (Set.notMem_empty η)

end P3FoldModelN

variable {p r : ℕ}

/-- **`thm:lanS`** (local asymptotic normality in centred coordinates, unknown smoothness). The centred model
`F^c(·;ϑ^c) = f_{A_hϑ^c}` (`centModel`) with the paper's norming `Δ_h = diag(J_h)^{-1/2}` (`centDelta`), any atoms
`A`: `Γₙ → Γ`, and for every `u`, `log dP_{ϑ₀^c+Δ_hu}/dP_{ϑ₀^c} = uᵀZₙ - ½uᵀΓu + o_P(1)`, `Zₙ ⇝ N(0,Γ)`. Hypotheses:
Assumption E (`hE`), Assumption F (`hF`, on a convex open `U ∋ ϑ₀`), Assumption G (first part `hG`, second part
`hG2`, `hΓ`), the log-scale structure `log f = τ + log g_{θ,β}` (`hLS`), and the setting: `d ≥ 1`, the grid
`G_h = hℤ^d ∩ D` (`D` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`), `0 < h ≤ 1`, `h → 0`. -/
theorem P3_thm_lanS {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hE : AssE L x₀ U) (hF : AssF L x₀ U γ) (hU : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hLS : ∀ x ω, L x ω = x.1 + L (0, x.2) ω) (hd : 1 ≤ d)
    (N : ℕ → ℕ) (η0 : P3Vec r) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd L x₀ h n a)
      (p3JmatS h (fun n a => centSym L x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.N) :
    let P := (centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
      (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm).toFoldCov.toCovData.toModel A
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    (∀ u : P3Vec (p + 2), TendstoInMeasure (P.QM P.η0) (fun n ω => P.L n u P.η0 ω - P.L n 0 P.η0 ω -
      (inner ℝ u (P.Z n P.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro P
  set M := centModel hE hF hU hUc hx₀ hLS N η0 (centDelta Dd L x₀ h) noise h m
    (centDelta_pos hF hd hh hh1 hDd0 hG) hh hh1 hm
  have hI := P3_thm_infoS' hE hF hU hUc hx₀ hLS hd N η0 noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG A
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := P3_Gamma_tendsto _ _ _ Γ hI hG2
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨Cb, -, hLoc⟩ := centModel_localM_paper hE hF hU hUc hx₀ hLS N η0 noise h m hh hh1 hm hd htend hDd hDd0
    hgrid' hG
  have h0 := M.p3PaperHyp0L2_of_localM A (max Cb 1) (fun n a => (continuous_centEnv (hh n) a).measurable)
    (fun n a ω => centEnv_nonneg _ a ω)
    (fun n a => (centEnv_bdd (fun j => (hF.order j).1) (hh n) (hh1 n)).imp fun B hB ω => hB a ω)
    (hLoc (fun _ _ => 0))
  have hc := M.toFoldCov.toCovData.isCovAt_toModel A
  have hLAN := hc.lan (p3GaussCond0_of_repMat hc h0)
  exact ⟨hΓn, fun u => P.LAN_limit hLAN hΓn u, P.clt_of_LAN hLAN hΓn⟩

end MLEJets.Bridge
