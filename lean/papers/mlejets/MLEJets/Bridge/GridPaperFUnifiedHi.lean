import MLEJets.Bridge.GridSliceHi
import MLEJets.Bridge.GridPaperFUnified

/-!
# Main-text `thm:grid` (a)–(c) for one family, with `ass:H`(i) of the slice derived; the Matérn instance

* **`grid_paper_F_unified''`**: `grid_paper_F_unified'` with `ass:H`(i) of the `β = β₀` slice discharged
  (`AssHSU.slice_assHi`). Hypotheses: `AssHSU` (`ass:H` with the uniform-constant clause), `U` open convex, `ϑ₀ ∈ U`,
  Assumption G at `η₀` (`hG`, `hG2`, `Γ ≻ 0`), the grid design, the atoms. No slice hypothesis is left.
* **`MaternNuisD3.grid_paper_F_unified_matern`**: the full Matérn instance (`1 ≤ d ≤ 3`, jet `(τ, β)`, the range
  `a = α²` a nuisance in `H = B̄(c,ρ)`): `AssHSU` from `nassHSU`, G at `η₀` from `nhG_seq`, `nhG2`, `gram2_posDef`;
  kept: the design (any grid `hℤ^d ∩ D`) and the atoms (data, any value, e.g. `trivAtoms`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section unified

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid` (a)–(c) for one family, every slice hypothesis derived**: `grid_paper_F_unified'` with
`ass:H`(i) of the `β = β₀` slice in the density form supplied by `AssHSU.slice_assHi` (on `H'' = H' ∩ B(η₀,R+1)`,
`γ'' = γ'`). Conclusion: known smoothness (the slice, `Γ_s = Γ_{(τ,θ),(τ,θ)}`): (a), minimax, (b); unknown
smoothness (part (c), `η* = η₀`): (a), minimax, (b). The pilot enters (b) as `P3OP ∧ IsStageStat`. -/
theorem grid_paper_F_unified'' (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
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
    (As : P3Atoms (p + 1) r N) (nobs : ℕ → ℝ) :
    type_of% (grid_paper_F_unified' hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
      A As (hH.slice_assHi hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).choose_spec.choose_spec.2
      nobs) :=
  grid_paper_F_unified' hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
      A As (hH.slice_assHi hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).choose_spec.choose_spec.2
      nobs

end unified

namespace MaternNuisD3

variable {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}

/-- **The Matérn instance of `grid_paper_F_unified''`** (`1 ≤ d ≤ 3`; jet `(τ, β)` with `ν` unknown, the range
`a = α²` a nuisance in `H = B̄(c,ρ)`, `ρ < ρ' < c₀`; known `ν` = the slice `β = β₀`, coordinate `τ`):
`AssHSU` is `nassHSU`; Assumption G at `η₀` is `nhG_seq`, `nhG2` with `Γ = gram2 d β₀` (`gram2_posDef`); the
slice's `ass:H`(i) is `AssHSU.slice_assHi`. Kept: the grid design and the atoms (data; `trivAtoms` is one choice). -/
theorem grid_paper_F_unified_matern (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ) :
    type_of% (grid_paper_F_unified'' (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend)
      (gram2_posDef hd hβ) A As nobs) :=
  grid_paper_F_unified'' (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh htend)
      (gram2_posDef hd hβ) A As nobs

/-- The Matérn instance with the trivial atoms (`trivAtoms`): only the design is kept. -/
theorem grid_paper_F_unified_matern_triv (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (nobs : ℕ → ℝ) :
    type_of% (grid_paper_F_unified_matern (τ₀ := τ₀) hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid (trivAtoms _ _ _) (trivAtoms _ _ _) nobs) :=
  grid_paper_F_unified_matern hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0
      hDf hgrid (trivAtoms _ _ _) (trivAtoms _ _ _) nobs

end MaternNuisD3

end MLEJets.Bridge
