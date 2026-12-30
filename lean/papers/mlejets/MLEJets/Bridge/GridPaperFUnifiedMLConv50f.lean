import MLEJets.Bridge.GridPaperFUnifiedMLGlobal
import MLEJets.Bridge.GridProjEtaML50f

/-!
# Main-text `thm:grid` for one family with the ML clause: any compact convex nuisance set (gap 6)

**`grid_paper_F_unified_ML_conv`**, **`grid_paper_F_unified_ML_global_conv`**: `grid_paper_F_unified_ML` /
`grid_paper_F_unified_ML_global` without `(interior H).Nonempty` (through `grid_paper_F_known_ML_conv`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "wE" => MLEJets.Partials19b.wEnv

section unifiedML

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}


/-- `grid_paper_F_unified_ML` for any compact convex `H` (no interior point; gap 6). Original docstring: **Main-text `thm:grid` for one family, with "Theorem `thm:main1` applies"** (`AssHSU`; Assumption G at `η₀`;
the grid `hℤ^d ∩ D`). Known smoothness (the `β = β₀` slice): the conclusion of `grid_paper_F_known_ML` ((a), the
minimax bound, (b), maximum likelihood with the nuisance fixed at any `η* ∈ H` and jointly over `U_s × H`).
Unknown smoothness: the conclusion of `grid_paper_F_unknown` ((a), the minimax bound, (b)).
Kept, for the ML clause: (B2) of the slice on `U_s × H` (`hB2`), Assumption D at `η₀` (`hAssD`), a box in `U_s`,
`H` convex with nonempty interior. -/
theorem grid_paper_F_unified_ML_conv (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (As : P3Atoms (p + 1) r N) (nobs : ℕ → ℝ)
    -- the ML clause (`thm:main1`): (B2) on `U_s × H`, a box, Assumption D at `η₀`, `H` convex with interior
    {f' : P3Vec (p + 1) × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec (p + 1) × P3Vec r → Fin (p + 1) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ}
    (hB2 : (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).P3AssB2OnH f' d' Aω)
    {lo hi : Fin (p + 1) → ℝ} (hlo : ∀ b, lo b < (slOf x₀).ofLp b) (hhi : ∀ b, (slOf x₀).ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ sliceU U x₀)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec (p + 1),
      P3FoldModelAB.InBox lo hi (((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1
        hm).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E),
        (foldE (h n) (sliceF L x₀.2.2 (((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh
          hh1 hm).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u η0)) ω /
          foldE (h n) (sliceF L x₀.2.2 (slOf x₀, η0)) ω - 1) ^ 2)
    (hHv : Convex ℝ H) :
    (type_of% (P3FoldModelABH.grid_paper_F_known_ML_conv
      (M := sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) (Nat.succ_pos p) hN As
      (sliceModel_assBC2H hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) hd hDm hDd hDd0 hDf
      hgrid hB2 (hH.slice_evenH hU hUc hx₀ N h m hh hh1 hm) hlo hhi hΘ htend hH.slγ_le
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).1
      rfl nobs
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.1
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.2
      hAssD (hH.slice_assHi hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).choose_spec.choose_spec.2
      hHv)) ∧
    (type_of% (grid_paper_F_unknown hH.toAssHS hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hH.η0_mem hG hG2 hΓ A)) :=
  ⟨P3FoldModelABH.grid_paper_F_known_ML_conv
      (M := sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) (Nat.succ_pos p) hN As
      (sliceModel_assBC2H hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm) hd hDm hDd hDd0 hDf
      hgrid hB2 (hH.slice_evenH hU hUc hx₀ N h m hh hh1 hm) hlo hhi hΘ htend hH.slγ_le
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).1
      rfl nobs
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.1
      (sliceModel_assC_of_G hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm hd hDd0 hG hG2 hΓ).2.2
      hAssD (hH.slice_assHi hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).choose_spec.choose_spec.2
      hHv,
    grid_paper_F_unknown hH.toAssHS hU hUc hx₀ hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hH.η0_mem hG hG2 hΓ A⟩


end unifiedML

section global

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}


/-- `grid_paper_F_unified_ML_global` for any compact convex `H` (no interior point; gap 6). Original docstring: **Main-text `thm:grid` for one family with the ML clause under the paper's `ass:global`**: the conclusion of
`grid_paper_F_unified_ML` (known smoothness: (a), minimax, (b), ML with the nuisance fixed at any `η* ∈ H` and
jointly over `U_s × H`; unknown smoothness: (a), minimax, (b)), with (B2) on `U_s × H` derived from the gradient
clause of `ass:global` (`AssHSU.slice_B2OnH`). Kept: exactly `ass:global` (gradient clause `hgr`, the box `[lo, hi]`
around `ϑ₀` inside `U_s`, the identifiability inequality `hAssD`, `H` convex with nonempty interior), besides the
data of `grid_paper_F_unified''`. -/
theorem grid_paper_F_unified_ML_global_conv (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (As : P3Atoms (p + 1) r N) (nobs : ℕ → ℝ)
    -- `ass:global`: the `ω`-gradient clause, the box `Θ`, the identifiability inequality, `H` convex with interior
    (hgr : GridGradGlobal L x₀ U γ H)
    {lo hi : Fin (p + 1) → ℝ} (hlo : ∀ b, lo b < (slOf x₀).ofLp b) (hhi : ∀ b, (slOf x₀).ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ sliceU U x₀)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec (p + 1),
      P3FoldModelAB.InBox lo hi (((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1
        hm).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (h n) : Set E),
        (foldE (h n) (sliceF L x₀.2.2 (((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh
          hh1 hm).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u η0)) ω /
          foldE (h n) (sliceF L x₀.2.2 (slOf x₀, η0)) ω - 1) ^ 2)
    (hHv : Convex ℝ H) :
    ∃ (f' : P3Vec (p + 1) × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
      (d' : P3Vec (p + 1) × P3Vec r → Fin (p + 1) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ) (Aω : ℝ)
      (hB2 : (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).P3AssB2OnH f' d' Aω),
      type_of% (grid_paper_F_unified_ML_conv hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG
        hG2 hΓ A As nobs hB2 hlo hhi hΘ hAssD hHv) := by
  obtain ⟨f', d', Aω, hB2⟩ := hH.slice_B2OnH hU hUc hx₀ N h m hh hh1 hm hgr
  exact ⟨f', d', Aω, hB2, grid_paper_F_unified_ML_conv hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf
    hgrid hG hG2 hΓ A As nobs hB2 hlo hhi hΘ hAssD hHv⟩


end global

end MLEJets.Bridge
