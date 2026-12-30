import MLEJets.Bridge.L2ResUnif

/-!
# The (d3) matrix condition in convex-set form, `L²(C_h)` form

Mirror of `lkSupMatWithin_fin` (`MLEJets.DeriveP23Sup`) for the paper's representation `V ⊂ L²(νₙ)` (`L2Rep`): the
affine parametrization `ψ(p) = Lp + η₀` of `H` (`exists_affParam`), the derivative fields of the covariances within
`K_T` from the `L²` representation (`sigC1Within_of_l2`), their uniform smallness (`der_small_l2`), the residual itself
(`res_of_der`) and the moments (`lkSupMatCondWithin_of_unif`).

* `lkSupMatWithin_l2`: the body of `LkSupMatWithin` for one admissible `(𝒰, H, H₁)` from the `L²` hypotheses.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean.Skeleton.LK MLEJets.DeriveSup MLEJets.DeriveRes
open MLEJets.HSAnalysis AsymptoticStats
open AsymptoticStats (dirMat MatC1On)

set_option linter.unusedSectionVars false

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {X : Type*} [MeasurableSpace X]

/-- **The (d3) matrix condition in convex-set form from the `L²` hypotheses** (as `lkSupMatWithin_fin`): the whitening
`R.WhitensCov C.Sig V` (`R.η₀ = C.η₀`), `C.IsDeriv`, (F2) at `η₀`, (P) for `𝒰`, `H`, `H₁`, (F1) on `𝒰ₙ × H`
(`R.SpecOn`), (F4), (F5), `HW`, (N) (first order and mixed), (E) and the joint `C¹` of the symbols on `𝒰ₙ × H`, with
the regularity side conditions `RegEnv`, `BddOn`, `RegDer` ((F3) holds for every `L²` representation). -/
theorem lkSupMatWithin_l2 {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hdv : C.IsDeriv) (h2 : R.HF2 {R.η₀})
    {𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n) (hconv : Convex ℝ H)
    (hcpt : IsCompact H) (hη₀ : C.η₀ ∈ H) (hsub : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : R.SpecOn 𝒰 H c₁ C₁)
    (h4 : R.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d') (hw : R.HW w) (hreg : R.RegEnv w)
    (hbdd : R.BddOn 𝒰 H) (hN1 : R.HN1on w 𝒰 H) (hE : R.HE 𝒰 H) (hC1 : R.HC1on 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} (hmix : R.HNmixOn w 𝒰 H Lη) (hder : R.RegDer 𝒰 H Lη) :
    ∃ (r : ℕ) (L : EuclideanSpace ℝ (Fin r) →L[ℝ] N) (H₁' Hc : Set (EuclideanSpace ℝ (Fin r))) (s : ℝ)
      (M' : ∀ n, (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → Fin (m n) → Fin (m n) →
        ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ)
      (c' : ℕ → (Fin q → ℝ) × EuclideanSpace ℝ (Fin r) → ((Fin q → ℝ) × EuclideanSpace ℝ (Fin r)) →L[ℝ] ℝ),
      H₁ ⊆ (fun p => L p + C.η₀) '' H₁' ∧
      LkSupMatCondWithin (C.comp (fun p => L p + C.η₀) 0) H₁' volume (stdBasis q r) Hc s M' c' := by
  obtain ⟨r, L, hL⟩ := exists_affParam hconv hcpt hη₀
  obtain ⟨S', S0', hS⟩ := sigC1Within_of_l2 hW hball hC1 hbdd L hL.convex
  have hder' := der_small_l2 hW hη hdv h2 h𝒰c hball hconv hcpt hη₀ hc₁ hspec h4 h5 hw hreg hbdd hN1 hE hmix
    hder hL hS
  have hreg' : ∀ T : ℝ, ∀ᶠ n in atTop, MatC1On (kT T (parSet L C.η₀ H))
      (fun w => (C.comp (fun p => L p + C.η₀) 0).resMat n w.1 w.2)
      (resM' (C.comp (fun p => L p + C.η₀) 0) S' S0' n)
      (fun w => (C.comp (fun p => L p + C.η₀) 0).resConst n w.1 w.2)
      (resC' (C.comp (fun p => L p + C.η₀) 0) S' S0' n) := fun T =>
    (hS T).mono fun n hn => Res.matC1On_resMat hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  have hU' : ResUnifSmall (C.comp (fun p => L p + C.η₀) 0) (stdBasis q r) (parSet L C.η₀ H) _ _ :=
    ⟨res_of_der _ (stdBasis q r) hL.convex hreg' hder', hder'⟩
  refine ⟨r, L, (fun p => L p + C.η₀) ⁻¹' H₁, parSet L C.η₀ H, _, _, _, ?_,
    lkSupMatCondWithin_of_unif volume (stdBasis q r) (fun p hp => hsub hp) hL.convex hL.compact
      hL.interior_nonempty hS hU'⟩
  intro η hη1
  obtain ⟨p, hp⟩ := hL.onto η (hsub hη1)
  exact ⟨p, by simpa [hp] using hη1, hp⟩

end MLEJets.Bridge
