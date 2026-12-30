import MLEJets.Bridge.P3GridLam
import MLEJets.Bridge.P3CentNuisPaper
import MLEJets.Bridge.P3MaternNuisD3
import MLEJets.Bridge.MaternGridLam
import MLEJets.Bridge.GridPilotDelta

/-!
# Main-text `thm:grid` for a general grid model (`paper/sections/part1.tex`, label `thm:grid`)

"Let the conditions of Section `sec:setting` hold, with the Whittle information nondegenerate … Theorems
`thm:efficiency` and `thm:main1` apply. In addition: (a) Information … `Δ_h{I_h(ϑ_rem) - Ĩ_h(ϑ₀,ϑ_rem,0)}Δ_h → 0`;
(b) one scoring step from the spectral moment estimator … with the Whittle information in place of the Fisher
information, is efficient under the conditions of [companion, Theorem 5]; (c) parts (a), (b) hold with the
smoothness unknown."

Precise form (`supp/outlines.tex`, `sec:outline-thm3`; `supp/part3.tex`): known smoothness = Assumptions A–C,
Assumption H for the nuisance (`thm:nuislan`, `thm:onestep`); unknown smoothness = Assumptions E–G in centred
coordinates and Assumption H (`thm:infoS`, `thm:lanS`, `thm:onestep`). "No estimator does better" = the local
asymptotic minimax bound `LamMinimaxAt` (`cor:adaptive`(a), `cor:boundsS`).

* **`grid_paper_F_known`** (known smoothness, general `P3FoldModelABH`, nuisance `η ∈ H`): (a) for every `η ∈ H`,
  `Δ_h{Ĩ_h(η) - Ĩ_h(η₀)}Δ_h → 0` and `Δ_h{I_h(η) - Ĩ_h(η₀)}Δ_h → 0`; minimax bound at every `η ∈ H`; (b) the one-step
  estimator at any `η* ∈ H`, from any pilot `O_P(1)` (exact or Whittle information), is efficient under every `η ∈ H`.
* **`grid_paper_F_unknown`** (unknown smoothness, centred coordinates, general `AssHS`): (a) at `η*` (= the paper's
  statement for `η* = η₀`), the minimax bound at every `η ∈ H` (**new**: `NuisCondEigen` of the centred nuisance model,
  `centNuis_conds`, gives `LamMinimaxAt`), (b) the one-step estimator.
* **`grid_paper_F`**: both.
* `grid_paper_F_witness_known`, `grid_paper_F_witness_unknown`: the Matérn grid (`d ≤ 3`, range a nuisance), known
  and unknown `ν`, every hypothesis discharged except the pilot.

The pilot enters as the paper's "pilot condition" `Δ_h⁻¹(ϑ̃ - ϑ₀) = O_P(1)` under `P₀` (`thm:onestep`), computed from
the grid data. That the spectral moment estimator satisfies it is the companion's Theorem 5 (cited by the paper);
see `GridPilotDelta.lean` for the delta-method step of `sec:onestep` ("The pilot").

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section unknown

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **The minimax bound at every `η ∈ H`, unknown smoothness** (Assumptions E–G at `η*`, Assumption H; centred
coordinates, norming `Δ_h(η*)`): `LamMinimaxAt` at `η` for the Gaussian experiment of the grid data, and
`Γₙ(η) → Γ`. -/
theorem gridS_lamMinimax_nuis (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    {η : P3Vec r} (hη : η ∈ H) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    LamMinimaxAt D.covData.toExper η ∧ Tendsto (fun n => D.covData.toExper.Γ n η) atTop (𝓝 Γ) := by
  intro D
  obtain ⟨-, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨CG, hCG⟩ := hG
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 ⟨CG, hCG⟩
  have hES := centEnv_gridEnvSys_of_assF (hH.F ηs hηs) hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨-, hcond⟩ := centNuis_conds hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m hΔpos hh hh1 hm hDd
    hDd0 hgrid' hES A
  have hcm := D.isCovModel_toModel A
  obtain ⟨hE, -⟩ := hcond η hη
  obtain ⟨-, -, hΓη, -⟩ := hcondH η hη
  refine ⟨lamMinimaxAt_of_nuisCondEigen hcm.cov.isCovExper_toExper hE, ?_⟩
  exact hΓη.congr fun n => (D.covData_info_eq_Γn A n η).symm

/-- **Main-text `thm:grid`(c): parts (a) and (b), and the minimax bound, with the smoothness unknown**, for a general
model with Assumptions E–G (at `η*`, centred coordinates) and Assumption H (`AssHS`), on the grid `hℤ^d ∩ D`:
(a) `Δ_hĨ_h(ϑ₀,η*)Δ_h → Γ` and, for every `η ∈ H`, `Δ_h{I_h(η) - Ĩ_h(ϑ₀,η*)}Δ_h → 0` (the paper's statement is
`η* = η₀`); no estimator does better than `N(0,Γ⁻¹)` at any `η ∈ H` (`LamMinimaxAt`, `Γₙ(η) → Γ`);
(b) the one-step estimator at `η*` from any pilot `Δ_h⁻¹(ϑ̃^c - ϑ₀^c) = O_P(1)` under `P₀` computed from the grid
data, with the exact or the Whittle information, is efficient under every `η ∈ H`. -/
theorem grid_paper_F_unknown (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L ηs) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L ηs) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L ηs) x₀ h) noise h m
      (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) hU hUc hx₀ (hH.logScale ηs hηs) N ηs (centDelta Dd (L ηs) x₀ h)
      noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm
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
        (centDelta Dd (L ηs) x₀ h) noise h m (centDelta_pos (hH.F ηs hηs) hd hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      ∀ η ∈ H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  intro cD D P Mw
  obtain ⟨hΓ0, -, -, hJw, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd
    hDd0 hDf hgrid hηs hG hG2 hΓ A
  have hd0 : Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0) - P.Γn n P.η0) atTop (𝓝 0) :=
    MaternNuisD3.tendsto_zero_of_entries fun ε hε => (hJw 0 ε hε).mono fun n hn i j => hn 0 (by simp) i j
  have hJ : Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0)) atTop (𝓝 Γ) := by
    have := hd0.add hΓ0
    rw [zero_add] at this
    exact this.congr fun n => sub_add_cancel _ _
  refine ⟨⟨hJ, fun η hη => ?_⟩, fun η hη => gridS_lamMinimax_nuis hH hU hUc hx₀ hd N noise h m hh hh1 hm htend
    hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ A hη,
    P3_thm_onestepS_nuis_paper hH hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs hG hG2 hΓ A⟩
  obtain ⟨-, -, hΓη, -⟩ := hcondH η hη
  have := hΓη.sub hJ
  rw [sub_self] at this
  refine this.congr fun n => ?_
  rw [P3norm_sub]; rfl

end unknown

section known

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

/-- **Main-text `thm:grid`, known smoothness, general model** (`P3FoldModelABH`: Assumptions A–B and the
`C²`-in-`ϑ` clause on `U × H`, (B2) at `(ϑ₀,e)`, `e ∈ H`, evenness at the truth, Assumption C at `η₀` = growth and
nondegeneracy of the Whittle information `hC1`, `hC2`, `Γ ≻ 0`, Assumption H(i) on `U × H'` (`P3AssHi`); the grid
`hℤ^d ∩ D`, `h → 0`; norming `Δ_h = diag(Ĩ_h(η₀))^{-1/2}`):
(a) for every `η ∈ H`: `Δ_h{Ĩ_h(η) - Ĩ_h(η₀)}Δ_h → 0` and `Δ_h{I_h(η) - Ĩ_h(η₀)}Δ_h → 0` (`thm:nuislan`(a));
no estimator does better than `N(0,Γ⁻¹)` at any `η ∈ H` (`LamMinimaxAt`, `Γₙ(η) → Γ`);
(b) for every `η* ∈ H` and every pilot `Δ_h⁻¹(ϑ̃ - ϑ₀) = O_P(1)` under `P₀` computed from the grid data, the one-step
estimator at `η*` with the exact or the Whittle information is efficient under every `η ∈ H`. -/
theorem grid_paper_F_known (M : P3FoldModelABH q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n)
    (A : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    -- (a) information
    (∀ η, ∀ hη : η ∈ M.H,
      Tendsto (fun n => P3norm (P.Δ n) ((M.toAB.rebase η (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem)).Jmat cD n -
        M.toAB.Jmat cD n)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.toAB.Jmat cD n)) atTop (𝓝 0)) ∧
    -- no estimator does better
    (∀ η ∈ M.H, LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 Γ)) ∧
    -- (b) the one-step estimator
    (∀ ηs ∈ M.H, ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM P.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      P.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  intro cD M' P
  refine ⟨fun η hη => ?_, fun η hη => ?_, fun ηs hηs => ?_⟩
  · obtain ⟨h1, h2, -⟩ := P3_thm_nuislan_paper_H M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω
      hgω' hh0 hγd hC1 hnoise nobs hC2 hΓ hJ hfH hfH' hη
    exact ⟨h1, h2⟩
  · exact grid_lamMinimax_nuis_H M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
      hnoise nobs hC2 hΓ hJ hfH hfH' hη
  · exact P3_thm_onestep_nuis_paper M hq hN A hB hd hDm hDd hDd0 hDf hgrid hAω hfω hfω' hfe hde hgω hgω' hh0 hγd
      hC1 hnoise nobs hC2 hΓ hJ hfH hfH' hηs

end P3FoldModelABH

end known

section maternKnown

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

open MaternGrid

/-- **`grid_paper_F_known` on the Matérn grid model** (`1 ≤ d ≤ 3`, known `ν`, range `α ∈ H` a nuisance, jet
`ϑ = log(C_νσ²α^{2ν})`, `Γ = 1`): every model hypothesis discharged; kept: the design (`D`, the grid, `h → 0`). -/
theorem MaternGrid.MaternParams.grid_paper_F_matern (P : MaternParams d) (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.model.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) :
    let M := P.model
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    (∀ η, ∀ hη : η ∈ M.H,
      Tendsto (fun n => P3norm (Pm.Δ n) ((M.toAB.rebase η (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem)).Jmat cD n -
        M.toAB.Jmat cD n)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (Pm.Δ n) (Pm.Info n 0 η - M.toAB.Jmat cD n)) atTop (𝓝 0)) ∧
    (∀ η ∈ M.H, LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 1)) ∧
    (∀ ηs ∈ M.H, ∀ (ut : ℕ → Pm.Ω → P3Vec 1) (Ihat : ℕ → Pm.Ω → Matrix (Fin 1) (Fin 1) ℝ) (T : ℕ → Pm.Ω → P3Vec 1),
      P3OP (Pm.QM Pm.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => Pm.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      Pm.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, Pm.Expand T η ∧ ((∀ n, AEMeasurable (T n) (Pm.QM η)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹))) := by
  intro M cD M' Pm
  have hcD := cD_pos hDd0
  have h0 := P.mem0
  exact P3FoldModelABH.grid_paper_F_known P.model one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf hgrid
    P.Aω_nonneg (fun η => P.hasFDeriv_ω _ (P.ne_H_mem h0) η) (fun η => P.norm_fω_le _ (P.abs_H_mem h0) η)
    (fun η => P.evenH _ h0 η) (fun a η => P.evenH _ h0 η)
    (g' := fun _ => P.fω (P.ϑ0, P.η0)) (fun a η _ => P.hasFDeriv_ω _ (P.ne_H_mem h0) η)
    (fun a η _ => by
      show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
      rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fω_le _ (P.abs_H_mem h0) η)
    hh0 (fun _ => by simp [MaternParams.model]) (P.hC1 hcD) rfl 0 (P.hC2 hcD) Matrix.PosDef.one (P.assHi hd3)
    (fH := fun e => P.fω (P.ϑ0, e))
    (fun e he ω => P.hasFDeriv_ω _ (P.ne_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω)
    (fun e he ω => P.norm_fω_le _ (P.abs_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω)

/-- **Witness**: `grid_paper_F_matern` on `gridParams d` (`D = [0,1]^d`, `h = 1/(n+1)`, `1 ≤ d ≤ 3`): all
hypotheses discharged. -/
theorem grid_paper_F_witness_known (hd : 1 ≤ d) (hd3 : d ≤ 3) :
    let P := gridParams d
    let M := P.model
    let cD := (volume (closure (cubeD d))).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (((trivAtoms 1 1 M.N).withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    (∀ η, ∀ hη : η ∈ M.H,
      Tendsto (fun n => P3norm (Pm.Δ n) ((M.toAB.rebase η (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem)).Jmat cD n -
        M.toAB.Jmat cD n)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (Pm.Δ n) (Pm.Info n 0 η - M.toAB.Jmat cD n)) atTop (𝓝 0)) ∧
    (∀ η ∈ M.H, LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 1)) ∧
    (∀ ηs ∈ M.H, ∀ (ut : ℕ → Pm.Ω → P3Vec 1) (Ihat : ℕ → Pm.Ω → Matrix (Fin 1) (Fin 1) ℝ) (T : ℕ → Pm.Ω → P3Vec 1),
      P3OP (Pm.QM Pm.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => Pm.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      Pm.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, Pm.Expand T η ∧ ((∀ n, AEMeasurable (T n) (Pm.QM η)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹))) := by
  obtain ⟨hN, hDm, hDd, hDd0, hDf, hgrid, -, -, -, -, hh0, -⟩ := gridWitness_hyps (d := d)
  exact (gridParams d).grid_paper_F_matern hd hd3 hN (trivAtoms 1 1 _) hDm hDd hDd0 hDf hgrid hh0

end maternKnown

namespace MaternNuisD3

variable {d : ℕ} {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

/-- **`grid_paper_F_unknown` on the Matérn model with `ν` unknown, `1 ≤ d ≤ 3`** (jet `(τ^c, β)`, range `a = α²` a
nuisance in `H = [c-ρ, c+ρ] ⊂ (0,∞)`, `Γ = gram2`): Assumptions E–H and G at `a*` discharged (`nassHS`, `nhG_seq`,
`nhG2`, `gram2_posDef`); kept: the design. -/
theorem maternNuis_grid_paper_F (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) (by omega) hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N) :
    let hH := nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0
    let hG := nhG_seq hd (pos_of_mem_H hρ hc hηs) (τ₀ := τ₀) hβ hDd0 hh hh1 htend
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let D := (centNuisCov hH (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h)
      noise h m (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm).toCovData
    let P := D.toModel A
    let Mw := centModel (hH.E ηs hηs) (hH.F ηs hηs) (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀)
      (hH.logScale ηs hηs) N ηs (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h)
      noise h m (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm
    (Tendsto (fun n => P3norm (P.Δ n) (Mw.JwS cD n 0)) atTop (𝓝 (gram2 d β₀)) ∧
      ∀ η ∈ Metric.closedBall c ρ, Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - Mw.JwS cD n 0)) atTop (𝓝 0)) ∧
    (∀ η ∈ Metric.closedBall c ρ, LamMinimaxAt D.covData.toExper η ∧
      Tendsto (fun n => D.covData.toExper.Γ n η) atTop (𝓝 (gram2 d β₀))) ∧
    (∀ (ut : ℕ → P.Ω → P3Vec (0 + 2)) (Ihat : ℕ → P.Ω → Matrix (Fin (0 + 2)) (Fin (0 + 2)) ℝ)
      (T : ℕ → P.Ω → P3Vec (0 + 2)),
      P3OP (P.QM P.η0) ut → D.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => Mw.JwS cD n (ut n ω))) →
      P.IsOneStep ηs (centCalU (hH.E ηs hηs) (hH.F ηs hηs) (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀)
        (hH.logScale ηs hηs) N ηs (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
        (centDelta_pos (hH.F ηs hηs) (by omega) hh hh1 hDd0 hG) hh hh1 hm) ut Ihat T →
      ∀ η ∈ Metric.closedBall c ρ, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (gram2 d β₀)⁻¹))) :=
  grid_paper_F_unknown (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
    (nX0_mem τ₀ β₀) (by omega) N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hηs
    (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)
    (nhG2 hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh htend) (gram2_posDef hd hβ) A

end MaternNuisD3

/-- **Main-text `thm:grid` (general grid models): the known-smoothness statement (a), the minimax bound and (b), and
part (c) (the same with the smoothness unknown, centred coordinates).** -/
theorem grid_paper_F :
    (type_of% @P3FoldModelABH.grid_paper_F_known) ∧ (type_of% @grid_paper_F_unknown) :=
  ⟨@P3FoldModelABH.grid_paper_F_known, @grid_paper_F_unknown⟩

/-- **The Matérn witnesses of `grid_paper_F`** (`d ≤ 3`, range a nuisance; known `ν` on the concrete grid
`gridParams d`, unknown `ν` for any grid design). -/
theorem grid_paper_F_witness :
    (type_of% @grid_paper_F_witness_known) ∧ (type_of% @MaternNuisD3.maternNuis_grid_paper_F) :=
  ⟨@grid_paper_F_witness_known, @MaternNuisD3.maternNuis_grid_paper_F⟩

end MLEJets.Bridge
