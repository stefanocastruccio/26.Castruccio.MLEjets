import MLEJets.Bridge.MorreyWithinCond
import GaussianLean.Convex.AffineParam

/-!
# Affine parametrization of the nuisance set (the affine hull of `H`)

The paper's (P): `H` is compact, convex, contains `η₀`, has nonempty interior **in its affine hull** (of dimension
`r_H`, possibly `0`), and derivatives in `η` are taken in that affine hull. The within-`K_T` Morrey route
(`AsymptoticStats.unifQuadApproxOn_of_convex_gaussian_morrey`) needs a convex compact set with nonempty interior in the
parameter space. Here the nuisance is reparametrized by an injective affine map
`φ(p) = L p + η₀`, `L : ℝ^{r_H} →L[ℝ] N` a linear isomorphism onto the direction of the affine hull, and
`H' = φ⁻¹(H) ⊆ ℝ^{r_H}` is convex, compact, with nonempty interior and `φ(H') = H`; for `r_H = 0` (a point),
`ℝ^0` is a point and `K_T = [-T,T]^q × {0}`.

## Main results

* `AffParam`, `exists_affParam`, `stdBasis`: general, in `GaussianLean.Convex.AffineParam` (re-exported here).
* `CovData.comp`: the covariance data in the parameter `p` (`Σ'(u,p) = Σ(u, φ p)`), with
  `comp_logLik`, `comp_score`, `comp_info`, `comp_resMat`, `comp_resConst`.
* `unifQuadApproxOn_of_lkSupMatCondWithin_comp`: `LkSupMatCondWithin` for the reparametrized data on `H₁' ⊆ ℝ^{r}` with
  `H₁ ⊆ φ(H₁')` gives the (d3) conclusion `UnifQuadApproxOn` on `H₁` for the original experiment.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (chaosMom dirMat MatC1On UnifQuadApproxOn)

export GaussianLean (AffParam exists_affParam stdBasis stdBasis_inl stdBasis_inr)

/-! ### The covariance data in the parameter `p` -/

namespace CovData

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {P : Type*}

/-- **The covariance data in a new nuisance parameter**: `Σ'(u,p) = Σ(u, ψ p)`, `Σ'ₐ(p) = Σₐ(ψ p)`, base point
`p₀`. -/
def comp (C : CovData m q N) (ψ : P → N) (p₀ : P) : CovData m q P where
  Sig n u p := C.Sig n u (ψ p)
  dSig n p a := C.dSig n (ψ p) a
  η₀ := p₀
  Sig_pd n u p := C.Sig_pd n u (ψ p)
  dSig_symm n p a := C.dSig_symm n (ψ p) a

variable (C : CovData m q N) (ψ : P → N) {p₀ : P} (hψ : ψ p₀ = C.η₀)
include hψ

lemma comp_logLik (n : ℕ) (u : Fin q → ℝ) (p : P) (y : EuclideanSpace ℝ (Fin (m n))) :
    (C.comp ψ p₀).logLik n u p y = C.logLik n u (ψ p) y := by
  unfold CovData.logLik; simp only [CovData.comp, hψ]

lemma comp_score (n : ℕ) (y : EuclideanSpace ℝ (Fin (m n))) :
    (C.comp ψ p₀).score n p₀ y = C.score n C.η₀ y := by
  unfold CovData.score; simp only [CovData.comp, hψ]

lemma comp_info (n : ℕ) : (C.comp ψ p₀).info n p₀ = C.info n C.η₀ := by
  unfold CovData.info; simp only [CovData.comp, hψ]

lemma comp_resMat (n : ℕ) (u : Fin q → ℝ) (p : P) :
    (C.comp ψ p₀).resMat n u p = C.resMat n u (ψ p) := by
  unfold CovData.resMat CovData.resA; simp only [CovData.comp, hψ]

lemma comp_resConst (n : ℕ) (u : Fin q → ℝ) (p : P) :
    (C.comp ψ p₀).resConst n u p = C.resConst n u (ψ p) := by
  unfold CovData.resConst
  rw [show (C.comp ψ p₀).η₀ = p₀ from rfl, show (C.comp ψ p₀).info n p₀ = C.info n C.η₀ from C.comp_info ψ hψ n]
  simp only [CovData.comp, hψ]

end CovData

/-! ### (d3) through the parametrization -/

variable {m : ℕ → ℕ} {q : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- **(d3) on `H₁` through a parametrization of the nuisance**: if `ψ p₀ = η₀`, `H₁ ⊆ ψ(H₁')` and the residual
condition `LkSupMatCondWithin` holds for the reparametrized data `C.comp ψ p₀` on `H₁'` (convex compact `Hc ⊆ P` with
nonempty interior, derivatives within `[-T,T]^q × Hc`), then `UnifQuadApproxOn` holds on `H₁` for `X`. -/
theorem unifQuadApproxOn_of_lkSupMatCondWithin_comp (hX : IsCovExper X C) (ψ : P → N) {p₀ : P}
    (hψ : ψ p₀ = C.η₀) {H₁ : Set N} {H₁' : Set P} (hH : H₁ ⊆ ψ '' H₁') {ν : Measure P} [ν.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] {bE : Module.Basis ι ℝ ((Fin q → ℝ) × P)} {Hc : Set P} {s : ℝ}
    {M' : ∀ n, (Fin q → ℝ) × P → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × P) →L[ℝ] ℝ}
    {c' : ℕ → (Fin q → ℝ) × P → ((Fin q → ℝ) × P) →L[ℝ] ℝ}
    (h : LkSupMatCondWithin (C.comp ψ p₀) H₁' ν bE Hc s M' c') :
    UnifQuadApproxOn (Pb X X.η₀) (fun n u η ω => X.L n u η ω - X.L n 0 η ω)
      (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀) H₁ := by
  have h' := unifQuadApproxOn_of_lkSupMatCondWithin (C.comp ψ p₀).isCovExper_toExper h
  have hP : Pb X X.η₀ = Pb (C.comp ψ p₀).toExper (C.comp ψ p₀).toExper.η₀ :=
    funext fun n => by simp only [Pb, hX.P_eq, hX.η₀_eq, CovData.toExper, CovData.comp, hψ]
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h' T ε hε) (fun _ => zero_le) fun n => ?_
  rw [hP]
  refine measure_mono fun y ⟨u, hu, η, hη, hεu⟩ => ?_
  obtain ⟨p, hp, rfl⟩ := hH hη
  refine ⟨u, hu, p, hp, ?_⟩
  simp only [CovData.toExper] at hεu ⊢
  rw [hX.L_eq, hX.Z_eq, hX.Γ_eq, hX.η₀_eq] at hεu
  rwa [show (C.comp ψ p₀).η₀ = p₀ from rfl, C.comp_logLik ψ hψ, C.comp_logLik ψ hψ, C.comp_score ψ hψ, C.comp_info ψ hψ]

end MLEJets.Bridge
