import MLEJets.GaussianMorreyCore
import AsymptoticStats.MorreyWithin

/-!
# The residual condition of (d3), convex nuisance set, derivatives within: the condition and its consequence

Split from `MLEJets.GaussianMorreyWithin` so that the leaf `MLEJets.GaussianD1P23` (Parts 2 and 3) can use it
without importing `MLEJets.GaussianMorrey` (import-path budget of that leaf).

## Main results

* `LkSupMatCondWithin`: the residual matrix condition of (d3) with the nuisance in a convex compact set `Hc ⊇ H₁` with
  nonempty interior of a finite-dimensional `N`, `C¹` regularity and moments within `K_T = [-T,T]^q × Hc`.
* `unifQuadApproxOn_of_lkSupMatCondWithin`: the condition ⇒ the (d3) conclusion `UnifQuadApproxOn` on `H₁`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (chaosMom dirMat MatC1On UnifQuadApproxOn)
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- **The residual matrix condition of (d3), convex nuisance set, derivatives within.** For a convex compact
`Hc ⊇ H₁` with nonempty interior, a basis `bE` of `(Fin q → ℝ) × N`, `K_T = [-T,T]^q × Hc`: for every `T`, eventually
in `n`, `w = (u,η) ↦ resMat n u η` and `w ↦ resConst n u η` are `C¹` on `K_T` with derivatives `M' n`, `c' n` within
`K_T` and symmetric matrices (`MatC1On`); for one `s > max 1 (q + dim N)` and every `T`,
`∫_{K_T} ((2 tr resMat²)^{s/2} + |resConst|^s) d(volume ⊗ ν) → 0` and
`∫_{K_T} ∑ᵢ ((2 tr (∂_{bᵢ}resMat)²)^{s/2} + |∂_{bᵢ}resConst|^s) d(volume ⊗ ν) → 0`. -/
structure LkSupMatCondWithin (C : CovData m q N) (H₁ : Set N) (ν : Measure N) {ι : Type*} [Fintype ι]
    (bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)) (Hc : Set N) (s : ℝ)
    (M' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ)
    (c' : ℕ → (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ) : Prop where
  /-- `H₁ ⊆ Hc`. -/
  cover : H₁ ⊆ Hc
  /-- `Hc` is convex. -/
  convex : Convex ℝ Hc
  /-- `Hc` is compact. -/
  compact : IsCompact Hc
  /-- `Hc` has nonempty interior. -/
  interior_nonempty : (interior Hc).Nonempty
  /-- `C¹` within `K_T`, eventually in `n`. -/
  reg : ∀ T : ℝ, ∀ᶠ n in atTop, MatC1On ((Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ Hc)
    (fun w => C.resMat n w.1 w.2) (M' n) (fun w => C.resConst n w.1 w.2) (c' n)
  /-- `s > 1`. -/
  one_lt : 1 < s
  /-- `s > q + dim N` (Morrey). -/
  dim_lt : ((q + Module.finrank ℝ N : ℕ) : ℝ) < s
  /-- moments of the residual on `K_T` tend to `0`. -/
  lim0 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in (Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ Hc,
    chaosMom s (C.resMat n w.1 w.2) (C.resConst n w.1 w.2) ∂(volume.prod ν)) atTop (𝓝 0)
  /-- moments of the directional derivatives on `K_T` tend to `0`. -/
  lim1 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in (Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ Hc,
    ∑ i, chaosMom s (dirMat (M' n w) (bE i)) (c' n w (bE i)) ∂(volume.prod ν)) atTop (𝓝 0)

variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **(d3) on `H₁` from the convex-set residual condition**: `LkSupMatCondWithin` gives
`sup_{‖u‖≤T, η∈H₁}|Lₙ(u,η) - Lₙ(0,η) - (uᵀZₙ(η₀) - ½uᵀΓₙ(η₀)u)| = o_P(1)` under `P₀` (`UnifQuadApproxOn`), by
`AsymptoticStats.unifQuadApproxOn_of_convex_gaussian_morrey` on `Hc` and monotonicity in `H₁`. -/
theorem unifQuadApproxOn_of_lkSupMatCondWithin (hX : IsCovExper X C) {H₁ : Set N} {ν : Measure N}
    [ν.IsAddHaarMeasure] {ι : Type*} [Fintype ι] {bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)} {Hc : Set N}
    {s : ℝ} {M' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    {c' : ℕ → (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (h : LkSupMatCondWithin C H₁ ν bE Hc s M' c') :
    UnifQuadApproxOn (Pb X X.η₀) (fun n u η ω => X.L n u η ω - X.L n 0 η ω)
      (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) H₁ := by
  have hP : Pb X X.η₀ = fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀) :=
    funext fun n => by simp only [Pb, hX.P_eq, hX.η₀_eq]
  rw [hP, hX.L_eq, hX.Z_eq, hX.Γ_eq, hX.η₀_eq]
  have hc := AsymptoticStats.unifQuadApproxOn_of_convex_gaussian_morrey ν bE
    (fun n => (C.Sig_pd n 0 C.η₀).posSemidef) (fun n => C.wh_whiten n C.η₀)
    (G := fun n u η y => C.logLik n u η y - C.logLik n 0 η y) (Z := fun n => C.score n C.η₀)
    (Γ := fun n => C.info n C.η₀) (M := fun n w => C.resMat n w.1 w.2) (c := fun n w => C.resConst n w.1 w.2)
    h.convex h.compact h.interior_nonempty (fun n y u η _ => C.residual_eq_whitened n u η y) h.reg h.one_lt
    h.dim_lt h.lim0 h.lim1
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc T ε hε) (fun _ => zero_le)
    fun n => measure_mono fun y ⟨u, hu, η, hη, hεu⟩ => ⟨u, hu, η, h.cover hη, hεu⟩

end MLEJets.Bridge
