import MLEJets.GaussianMorrey
import MLEJets.AffineParam

/-!
# The residual condition of (d3), nuisance in the affine hull of `H`, derivatives within (Morrey route)

Version of `LkSupMatCondD1` (`MLEJets.GaussianMorreyCore`) with all regularity local and the nuisance in the affine
hull of `H` (the paper's (P)): the nuisance is reparametrized by `ψ(p) = L p + η₀`, `p ∈ ℝ^r` (`MLEJets.AffineParam`,
`r = dim` of the affine hull, `r = 0` for a point), and for the reparametrized covariance data `C.comp ψ 0` the
whitened residual matrix and constant are `C¹` on `K_T = [-T,T]^q × Hc` (`Hc ⊆ ℝ^r` convex compact with nonempty
interior) with derivatives **within `K_T`** (`AsymptoticStats.MatC1On`), for every `T` and **eventually in `n`**; the
moment conditions are integrals over `K_T` of the Hilbert–Schmidt moment proxies of the residual and of its directional
derivatives along the standard basis (`AsymptoticStats.unifQuadApproxOn_of_convex_gaussian_morrey` in dimension
`q + r`).

## Main results

* `LkSupMatCondWithin`, `unifQuadApproxOn_of_lkSupMatCondWithin` (in `MLEJets.Bridge.MorreyWithinCond`) and
  `unifQuadApproxOn_of_lkSupMatCondWithin_comp` (in `MLEJets.AffineParam`): the condition ⇒ the (d3) conclusion
  `UnifQuadApproxOn` on `H₁`.
* `LkSupMatWithin`, `lkD3_of_lkSupMatWithin`: for every admissible `H₁` ⇒ `LkD3 X R`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (chaosMom dirMat MatC1On UnifQuadApproxOn)
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **The residual condition of (d3), for every admissible `H₁`, in the affine hull of `H`** (the paper's (P): `H`
has nonempty interior in its affine hull, possibly a point, and derivatives in `η` are taken there): under `AllHyp`,
there are `r`, an affine parametrization `ψ(p) = L p + η₀` of `H` by `ℝ^r` (`L` linear), a convex compact
`Hc ⊆ ℝ^r` with nonempty interior and `H₁' ⊆ ℝ^r` with `H₁ ⊆ ψ(H₁')`, `s` and derivatives such that the
reparametrized covariance data `C.comp ψ 0` satisfy `LkSupMatCondWithin` (Lebesgue measure, standard basis
`stdBasis q r`, `K_T = [-T,T]^q × Hc`). No interior condition in `N`. -/
def LkSupMatWithin (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) {d : ℕ} (R : Rep q N d)
    (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r))) (s : ℝ)
      (M' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ)
      (c' : ℕ → (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ),
      H₁ ⊆ (fun p => L p + C.η₀) '' H₁' ∧
      LkSupMatCondWithin (C.comp (fun p => L p + C.η₀) 0) H₁' volume (stdBasis q r) Hc s M' c'

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **`LkD3` from the convex-set residual condition**. -/
theorem lkD3_of_lkSupMatWithin (hX : IsCovExper X C) {d : ℕ} {R : Rep q N d} (h : LkSupMatWithin X R C) :
    LkD3 X R := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨r, L, H₁', Hc, s, M', c', hH, hc⟩ := h U 𝒰 H H₁ hAll
  exact unifQuadApproxOn_of_lkSupMatCondWithin_comp hX _ (by simp) hH hc

end MLEJets.Bridge
