import MLEJets.Skeleton.Tools

/-!
# Identifiability on quasi-uniform designs (`prop:quident`), conditional form

The proof of `prop:quident` (Remark `rem:kl-uses`(3)) is a chain of three inequalities, uniform over the parameter set:
1. `lem:kl-main`(a): under `ass:nlglobal`, `1 + r_ϑ ∈ [c, C]`, so both divergences are at least `c' tr(E²)`
   (`klDiv_multivariateGaussian_comparable` in the library, class 1; here an input since the Kullback–Leibler divergences of
   `Rep` are abstract);
2. step (b) of the proof of `prop:nlkl` without noise, with Construction 3 at `K = ε/h` (`lem:kl-main`(b), `cor:kl-int`,
   `lem:tv-sum`, `lem:quclose`): `tr(E²) ≥ c₁ Q_K(ϑ) - C₁` (named hypothesis: Fourier construction, not formalized);
3. the orders (`prop:quorders` and its upper bound, `K ≍ n^{1/d}`): `Q_K(ϑ) ≥ c₂ |Δₙ⁻¹(ϑ - ϑ₀)|²`.
They give (K) of `sec:lk-hyp` (`HK`), i.e. `M-ass:ident`. Lean checks the chain, the signs of the constants and the
uniformity (one `n₀` for all `u ∈ Uₙ`).
-/

namespace GaussianLean.R1

open Filter
open GaussianLean.Skeleton.LK

variable {q : ℕ} {N : Type*} {d : ℕ}

/-- **`prop:quident` (class 2).** `trE n u = tr(E²)` at `ϑ₀ + Δₙ u` (noise absent, `η = η₀`), `Q n u = Q_K(ϑ)`.
Hypotheses: `hA` (`lem:kl-main`(a) under `ass:nlglobal`), `hB` (step (b) with Construction 3; named, Fourier),
`hC` (orders). Conclusion: (K) on `Uₙ`, both directions. -/
theorem prop_quident (R : Rep q N d) (U : ℕ → Set (Fin q → ℝ)) (trE Q : ℕ → (Fin q → ℝ) → ℝ)
    (hA : ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c' * trE n u ≤ R.kl₁ n u ∧ c' * trE n u ≤ R.kl₂ n u)
    (hB : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c₁ * Q n u - C₁ ≤ trE n u)
    (hC : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c₂ * ‖u‖ ^ 2 ≤ Q n u) :
    HK R U := by
  obtain ⟨c', hc', hA⟩ := hA
  obtain ⟨c₁, C₁, hc₁, hB⟩ := hB
  obtain ⟨c₂, hc₂, hC⟩ := hC
  refine ⟨c' * c₁ * c₂, c' * C₁, by positivity, ?_⟩
  filter_upwards [hA, hB, hC] with n hAn hBn hCn u hu
  have h1 := hAn u hu
  have h2 := hBn u hu
  have h3 := hCn u hu
  have key : c' * c₁ * c₂ * ‖u‖ ^ 2 - c' * C₁ ≤ c' * trE n u := by
    have : c₁ * (c₂ * ‖u‖ ^ 2) ≤ c₁ * Q n u := mul_le_mul_of_nonneg_left h3 hc₁.le
    have : c' * (c₁ * (c₂ * ‖u‖ ^ 2) - C₁) ≤ c' * trE n u := mul_le_mul_of_nonneg_left (by linarith) hc'.le
    linarith
  exact ⟨key.trans h1.1, key.trans h1.2⟩

end GaussianLean.R1
