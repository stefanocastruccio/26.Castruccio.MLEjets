import MLEJets.Bridge.ComposeLikThm
import MLEJets.GaussianD1Core

/-!
# (d3) for the covariance model from matrix-derivative bounds on the joint cube `(u, v)`

Derives the named hypothesis `LkD3` of `Bridge/ComposeLikThm.lean` (the uniform expansion on compacts uniformly in
`η ∈ H₁`, `thm:lk-main`(d3) of `source/tool_lik.tex`) for the Gaussian experiment of covariance data `C`
(`IsCovExper X C`) from concrete matrix conditions, following Step 3 of the proof of (d): `lem:lk-sup` (here the
elementary mixed-derivative Sobolev bound, `AsymptoticStats.unifQuadApproxOn_of_jointCube_gaussian`) is applied on the
joint cube in `(u, v)`, the nuisance being parametrized as `η = φ(v)`, `v ∈ [-T₀,T₀]^r`, with `H₁ ⊆ φ([-T₀,T₀]^r)`.

## The remainder in matrix form (exact, `residual_eq`)

With `Σ₀ = Σₙ(0,η₀)`, `Σ_η = Σₙ(0,η)`, `Σ_{u,η} = Σₙ(u,η)`, `Σ'ₐ = Σ'ₐ(η₀)`, under `P₀ = N(0,Σ₀)`:
`Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ(η₀) - ½uᵀΓₙ(η₀)u) = ½(yᵀAy - tr(AΣ₀)) + c`, where
* `A = resA = Σ_η⁻¹ - Σ_{u,η}⁻¹ - ∑ₐ uₐ Σ₀⁻¹Σ'ₐΣ₀⁻¹` (the random part),
* `c = resConst = ½tr((Σ_η⁻¹ - Σ_{u,η}⁻¹)Σ₀) - ½(log det Σ_{u,η} - log det Σ_η) + ½uᵀΓₙ(η₀)u` (its mean).
In the whitened coordinates `z = Σ₀^{-1/2}y ~ N(0,I)` the random part is `½(zᵀNz - tr N)` with
`N = resMat = Σ₀^{1/2} A Σ₀^{1/2}`.

## The residual matrix condition (`LkSupMatCond`)

Matrix fields `Nₙ,S(w)` and scalars `cₙ,S(w)`, `S ⊆ Fin q ⊕ Fin r`, `w = (u,v)`, which are the mixed partials
(`∂_S`, each coordinate of `S` once; entrywise for `N`) of `Nₙ,∅(u,v) = resMat(u, φ v)` and
`cₙ,∅(u,v) = resConst(u, φ v)`, symmetric, with
`∑_{S ⊆ Fin q ⊕ Fin r} ∫_{[-T,T]^S} (√(2 tr(Nₙ,S²)) + |cₙ,S|)(w_S, 0) dw_S → 0` for every `T`.
This is the input of `lem:lk-sup` that the paper derives from (F2)–(F5), (E), (N) (moment bounds of the derivatives of
the chaos field `Gₙ(u,η)` in `(u,η)`, with `s > q + r`).

## Main results

* `CovData.residual_eq`, `CovData.residual_eq_whitened`: the exact form of the remainder.
* `unifQuadApproxOn_of_lkSupMatCond`: `LkSupMatCond` ⇒ the (d3) conclusion `UnifQuadApproxOn` on `H₁`.
* `LkSupMat`, `lkD3_of_lkSupMat`: the condition for every `H₁` admissible under `AllHyp` ⇒ `LkD3 X R`.

The matrix-level part (`CovData.residual_eq`, `LkSupMatCond`, `unifQuadApproxOn_of_lkSupMatCond`) lives in
`MLEJets.GaussianD1Core` (no `Exper`-level imports).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}
variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **The residual matrix condition for every admissible `H₁`**: under `AllHyp`, there are a dimension `r`, a
parametrization `φ : ℝ^r → N` and `T₀` with `H₁ ⊆ φ([-T₀,T₀]^r)`, and mixed-partial families `Np`, `cp` satisfying
`LkSupMatCond` (the paper's `lem:lk-sup` input, Step 3 of the proof of (d)). -/
def LkSupMat (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (R : Rep q N d) (C : CovData m q N) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
    ∃ (r : ℕ) (φ : (Fin r → ℝ) → N) (T₀ : ℝ)
      (Np : ∀ n, Finset (Fin q ⊕ Fin r) → (Fin q ⊕ Fin r → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
      (cp : ℕ → Finset (Fin q ⊕ Fin r) → (Fin q ⊕ Fin r → ℝ) → ℝ), LkSupMatCond C H₁ φ T₀ Np cp

/-- **`LkD3` from the residual matrix condition** (class 1): for the Gaussian experiment of `C`, `LkSupMat X R C`
implies the named hypothesis (d3) `LkD3 X R`. -/
theorem lkD3_of_lkSupMat (hX : IsCovExper X C) {R : Rep q N d} (h : LkSupMat X R C) : LkD3 X R := by
  intro U 𝒰 H H₁ hAll
  obtain ⟨r, φ, T₀, Np, cp, hc⟩ := h U 𝒰 H H₁ hAll
  exact unifQuadApproxOn_of_lkSupMatCond hX hc

end MLEJets.Bridge
