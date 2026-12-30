import MLEJets.Bridge.L2KLLower
import MLEJets.Bridge.L2RemlContr

/-!
# the KL lower bound of the contrast data from that of the full data (compression)

* `klM_contr_lower`: `𝒦ᴬ(u,η) ≥ 𝒦(u,η) − r₀((min c₁ 1)⁻¹ + max C₁ 1)` on `Uₙ × H` (`klPart_compress_ge` on the
  compressed representation, spectra in `[c₁,C₁]` by (F1) on `𝒰ₙ ⊇ Uₙ`), hence (K) for the contrasts from (K) for the
  full data. No envelope condition is used.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean.L2Compression GaussianLean.Skeleton GaussianLean Set
open MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*} {X : Type*} [MeasurableSpace X]

/-- **(K) for the contrasts from (K) for the full data** (see the module docstring). -/
theorem klM_contr_lower {C : CovData m q N} (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hint : ∀ n u η, R.IntSymb n (R.r n u η)) {r₀ : ℕ}
    (hk : ∀ n, k n + r₀ = m n) {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H : Set N} {c₁ C₁ : ℝ} (hc₁ : 0 < c₁)
    (hspec : R.SpecOn 𝒰 H c₁ C₁) (hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov C A hA).klM n u η := by
  obtain ⟨ck, Ck, hck, hKev⟩ := hkl
  have hQ : ∀ n, contrQ C A hA V n * (contrQ C A hA V n)ᵀ = 1 := contrQ_mul_transpose_l2 C A hA hW hη
  have hWA := R.whitens_contr C A hA hW hη hint
  refine ⟨ck, Ck + r₀ * ((min c₁ 1)⁻¹ + max C₁ 1), hck, ?_⟩
  filter_upwards [hKev, hspec, hU] with n hKn hspn hUn u hu η hη'
  have hfull := hKn u hu η hη'
  have hS0 := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)
  have hcmp := klPart_compress_ge (hk n) hS0 (hQ n) hc₁ fun i =>
    ⟨(hspn _ (hUn hu) _ hη' i).1, (hspn _ (hUn hu) _ hη' i).2⟩
  have e1 : C.klM n u η = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u η)) := C.klM_eq_klPart_l2Mat hW hη n u η
  have e2 : (contrCov C A hA).klM n u η =
      klPart (contrQ C A hA V n * l2Mat (R.ν n) (R.φ n) (R.r n u η) * (contrQ C A hA V n)ᵀ) := by
    rw [(contrCov C A hA).klM_eq_klPart_l2Mat hWA hη]
    exact congrArg klPart (R.contr_l2Mat (hint n u η))
  rw [e2]
  refine le_trans ?_ hcmp
  rw [← e1]
  linarith

end MLEJets.Bridge
