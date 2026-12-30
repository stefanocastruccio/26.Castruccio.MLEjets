import MLEJets.Bridge.GridCentNuisPcNorm_51h
import MLEJets.Bridge.GridThmGridBundle47
import MLEJets.Bridge.GridThmGridRemlCov50c
import MLEJets.Bridge.GridCompanion5bFallback
import MLEJets.Bridge.GridMaternClause4Nuis
import MLEJets.Bridge.GridMaternClause4Nuis

/-!
# Main-text `thm:grid`(c), unknown smoothness, with Assumption G only at the truth `η₀`

The unknown-smoothness clauses with the nuisance held at `η* ∈ H` (information, minimax, one-step from any pilot or
from the companion spectral moment pilot, coverage) were stated with Assumption G at `η*`. By `lem:pc-norm` it follows from Assumption G at `η₀` (the paper's assumption, Section
`sec:setting`/`ass:G`), given `hJpos` (`Δ_h(η*)` defined at every stage):
`grid_paper_F_unknown_G0_51h`, `grid_paper_F_unknown_companion5b_ev_HB_G0_51h`,
`grid_paper_F_unknown_companion5b_ev_FB_G0_51h`, `grid_paper_F_unknown_coverage_G0_51h`.

No `sorry`, no `axiom`.
-/

noncomputable section

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats Microergodic MLEJets.Partials19b ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section unknownG0

variable {p r d : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1600000 in
/-- **grid_paper_F_unknown_G0_51h** (main-text `thm:grid`, (c)(a) information, minimax, (c)(b) one-step from any pilot; Assumption G only at `η₀`): `grid_paper_F_unknown` with Assumption G at the
fixed nuisance value `η*` (`hG`, `hG2`) derived from Assumption G at the truth `η₀` (`hG0`, `hG20`, same `Γ`) by
`lem:pc-norm` (`AssHS.assG_eta_of_eta0`); extra input `hJpos` (`J_{h,aa}(η*) > 0` at every stage, so that
`Δ_h(η*)` is defined; automatic for large `n`). For `η* = η₀` take `grid_paper_F_unknown` with `ηs := η₀`. -/
theorem grid_paper_F_unknown_G0_51h (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
      noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm
    -- (a) information
    (Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0)) atTop (𝓝 Γ) ∧
      ∀ η ∈ H, Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - Mw.JwS cD n 0)) atTop (𝓝 0)) ∧
    -- no estimator does better
    (∀ η ∈ H, LamMinimaxAt D.covData.toExper η ∧ Tendsto (fun n => D.covData.toExper.Γ n η) atTop (𝓝 Γ)) ∧
    -- (b) the one-step estimator
    (∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => Mw.JwS cD n (ut n ω))) →
      P.IsOneStep ηs (centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  have GS := AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  exact grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ A

set_option maxHeartbeats 1600000 in
/-- **grid_paper_F_unknown_companion5b_ev_HB_G0_51h** (main-text `thm:grid`, (c)(b) one-step from the companion spectral moment pilot (HB explicit); Assumption G only at `η₀`): `grid_paper_F_unknown_companion5b_ev_HB` with Assumption G at the
fixed nuisance value `η*` (`hG`, `hG2`) derived from Assumption G at the truth `η₀` (`hG0`, `hG20`, same `Γ`) by
`lem:pc-norm` (`AssHS.assG_eta_of_eta0`); extra input `hJpos` (`J_{h,aa}(η*) > 0` at every stage, so that
`Δ_h(η*)` is defined; automatic for large `n`). For `η* = η₀` take `grid_paper_F_unknown_companion5b_ev_HB` with `ηs := η₀`. -/
theorem grid_paper_F_unknown_companion5b_ev_HB_G0_51h (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData.N)
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    -- HB: measurability of the taper-basis coefficients in `β'`, for every tail design
    (HB : ∀ N₀ n j (k : Fin d → ℤ),
      Measurable fun β' => C5b.Bh ((gridDes h N m Lc K₀ cc χ (bβ β)).shift N₀) bβ n β' j k)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    type_of% (grid_paper_F_unknown_companion5b_ev hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
      hgrid hηs (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).2.1 hΓ A (fun N₀ => C5b.thm5b'_of_HB (HB N₀)) hreg Mc hD hη1 hη2 hg) := by
  have GS := AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  exact grid_paper_F_unknown_companion5b_ev_HB hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ A HB hreg Mc hD hη1 hη2 hg

set_option maxHeartbeats 1600000 in
/-- **grid_paper_F_unknown_companion5b_ev_FB_G0_51h** (main-text `thm:grid`, (c)(b) one-step from the companion fallback 5(b) pilot, no HB; Assumption G only at `η₀`): `grid_paper_F_unknown_companion5b_ev_FB` with Assumption G at the
fixed nuisance value `η*` (`hG`, `hG2`) derived from Assumption G at the truth `η₀` (`hG0`, `hG20`, same `Γ`) by
`lem:pc-norm` (`AssHS.assG_eta_of_eta0`); extra input `hJpos` (`J_{h,aa}(η*) > 0` at every stage, so that
`Δ_h(η*)` is defined; automatic for large `n`). For `η* = η₀` take `grid_paper_F_unknown_companion5b_ev_FB` with `ηs := η₀`. -/
theorem grid_paper_F_unknown_companion5b_ev_FB_G0_51h (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData.N)
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    -- the fallback value of the pilot
    {b₀ : ℝ} (hb₀ : b₀ ∈ Ioo lo hi)
    (hreg : C5b.RegC2 bβ eβ (centFC L η0 x₀) lo hi)
    (Mc : GridModelPaperEv (C5b.withBasis (gridDes h N m Lc K₀ cc χ (bβ β)) (bβ β)) (centFC L η0 x₀) μ (eβ β) β
      γc γR)
    (hD : C5b.AssD bβ eβ ℓ lo hi β γc γR)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β) < η) (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 γc γR) 2)))
    {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec (p + 2)}
    (hg : LinkOK5b (centDelta Dd (L ηs) x₀ h) (ofJet x₀)
      (fun n => GaussianLean.gramDiag ((gridDes h N m Lc K₀ cc χ (bβ β)).K n)
        (C5b.aE (gridDes h N m Lc K₀ cc χ (bβ β)) bβ n μ β)) (C5b.snoc μ β) g) :
    type_of% (fun Ihat T =>
      (grid_paper_F_unknown hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).2.1 hΓ
        A).2.2 (centPilot5bFB x₀ N (centDelta Dd (L ηs) x₀ h) h m Lc K₀ cc χ bβ β η lo hi b₀ g) Ihat T
        (centPilot5bFB_OP_ev hH hU hUc hx₀ N _ noise h m _ hh hh1 hm hb₀ hreg Mc hD hη1 hη2 hg A)
        (centPilot5bFB_stage hH hU hUc hx₀ N _ noise h m _ hh hh1 hm)) := by
  have GS := AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  exact grid_paper_F_unknown_companion5b_ev_FB hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ A hb₀ hreg Mc hD hη1 hη2 hg

set_option maxHeartbeats 1600000 in
/-- **grid_paper_F_unknown_coverage_G0_51h** (main-text `thm:grid`, standard errors and coverage, unknown smoothness; Assumption G only at `η₀`): `grid_paper_F_unknown_coverage` with Assumption G at the
fixed nuisance value `η*` (`hG`, `hG2`) derived from Assumption G at the truth `η₀` (`hG0`, `hG20`, same `Γ`) by
`lem:pc-norm` (`AssHS.assG_eta_of_eta0`); extra input `hJpos` (`J_{h,aa}(η*) > 0` at every stage, so that
`Δ_h(η*)` is defined; automatic for large `n`). For `η* = η₀` take `grid_paper_F_unknown_coverage` with `ηs := η₀`. -/
theorem grid_paper_F_unknown_coverage_G0_51h (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData.N) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData
    let P := D.toModel A
    ∀ η (T : ℕ → P.Ω → P3Vec (p + 2)), TendstoInDistribution T atTop id (fun _ => P.QM η)
        (multivariateGaussian 0 Γ⁻¹) → ∀ a : Fin (p + 2),
      (∀ i j, TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop
        (fun n ω => P3norm (P.Δ n) (P.Info n (T n ω) ηs) i j) (Γ i j)) ∧
      0 < Γ⁻¹ a a ∧
      TendstoInProb (Ω := fun _ => P.Ω) (fun _ => P.QM η) atTop (fun n ω => P3Model.seLoc P ηs a n (T n ω))
        (Real.sqrt (Γ⁻¹ a a)) ∧
      ((∀ n, AEMeasurable (fun ω => P3Model.seLoc P ηs a n (T n ω)) (P.QM η)) →
        TendstoInDistribution (fun n ω => T n ω a / P3Model.seLoc P ηs a n (T n ω)) atTop id
          (fun _ => P.QM η) (gaussianReal 0 1) ∧
        ∀ z : ℝ, Tendsto (fun n => P.QM η {ω | |T n ω a| ≤ z * P3Model.seLoc P ηs a n (T n ω)}) atTop
          (𝓝 (gaussianReal 0 1 (Icc (-z) z)))) := by
  have GS := AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  exact grid_paper_F_unknown_coverage hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ A

set_option maxHeartbeats 3200000 in
/-- **grid_paper_F_unknown_onestep_norm0_51h** (main-text `thm:grid`(c)(b) with `thm:efficiency`(b): the one-step
estimator at a fixed nuisance value `η* ∈ H`, unknown smoothness, in the paper's norming `Δ_h = Δ_h(η₀)`, Assumption G
only at `η₀`): for every pilot `O_P(1)` computed from the grid data and `Î` the exact or the Whittle information at
`(ũ, η*)`, the one-step estimator `T` (local coordinates `Δ_h(η*)⁻¹(ϑ̂^c-ϑ^c₀)`) satisfies, for every true `η ∈ H`,
`Δ_h(η₀)⁻¹(ϑ̂^c-ϑ^c₀) = diag(Δ_h(η*)/Δ_h(η₀))T = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` in the model normed by
`Δ_h(η₀)`, and `⇒ N(0,Γ⁻¹)` when measurable. Inputs as `grid_paper_F_unknown_G0_51h` (`hJpos` for `η* ≠ η₀`). -/
theorem grid_paper_F_unknown_onestep_norm0_51h (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG20 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hJpos : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω)
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData.N)
    (B : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
      noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm
    let D0 := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0) hh hh1 hm).toCovData
    let P0 := D0.toModel B
    ∀ (ut : ℕ → P.Ω → P3Vec (p + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ)
      (T : ℕ → (∀ k, Fin (N k) → ℝ) → P3Vec (p + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => Mw.JwS cD n (ut n ω))) →
      P.IsOneStep ηs (centCalU (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 (AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos).1) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P0.Expand (fun n (ω : ∀ k, Fin (N k) → ℝ) => P3act (Matrix.diagonal fun a => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (T n ω)) η ∧
        ((∀ n, AEMeasurable (fun ω : P0.Ω => P3act (Matrix.diagonal fun a => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (T n ω)) (P0.QM η)) →
          TendstoInDistribution (fun n (ω : P0.Ω) => P3act (Matrix.diagonal fun a => centDelta Dd (L ηs) x₀ h n a / centDelta Dd (L η0) x₀ h n a) (T n ω)) atTop id (fun _ => P0.QM η)
            (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD D P Mw D0 P0 ut Ihat T hp hs hI hT η hη
  have GS := AssHS.assG_eta_of_eta0 hH hU hx₀ hd hh hh1 htend hDd0 hG0 hG20 hηs hJpos
  have hΔs := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 GS.1
  have hΔ0 := centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0
  obtain ⟨-, -, hb⟩ := grid_paper_F_unknown_G0_51h hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hηs hG0 hG20 hJpos hΓ A
  obtain ⟨hexp1, -⟩ := hb ut Ihat T hp hs hI hT η hη
  obtain ⟨hΓs, -, -, -, -, hcondS⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs GS.1 GS.2.1 hΓ A
  obtain ⟨hΓ0, -, -, -, -, hcond0⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hH.η0_mem hG0 hG20 hΓ B
  obtain ⟨-, -, -, hclt1⟩ := hcondS η hη
  have hexp0 := centNuisCov_expand_norm hH hU hUc hx₀ N _ _ noise h m hΔs hΔ0 hh hh1 hm A B hΓ η T GS.2.2 hΓs hΓ0
    hclt1 hexp1
  obtain ⟨-, -, -, hclt0⟩ := hcond0 η hη
  exact ⟨hexp0, fun hm' => P0.asN_of_expand hexp0 hclt0 hΓ0 hΓ hm'⟩

end unknownG0

end MLEJets.Bridge
