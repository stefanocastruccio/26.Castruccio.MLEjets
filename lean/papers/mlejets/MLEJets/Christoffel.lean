import GaussianLean.Traces.Compressions
import GaussianLean.Matrices.ChristoffelBound

/-!
# Finite-dimensional cores of `lem:nlsigma`, `lem:gdsigma`, `lem:nlmass`

(Labels: the former `lem:nlsigma` and `lem:gdsigma` are now parts (c) and (d) of `lem:tr-sigma`.)

**Christoffel function (finite-dimensional core).** A unit vector of `V` is `w = ∑_k c_k v_k` with
`‖w‖² = c* Σ₀ c` (`Σ₀` the Gram matrix of the observation vectors, the covariance matrix), and its field component at the
frequency `ω` is `w₁(ω) = ∑_k c_k e^{i⟨t_k,ω⟩}`. Cauchy–Schwarz gives `|w₁(ω)|² ≤ n |c|²` (`norm_sum_mul_sq_le`), so
`ϰ = sup |w₁(ω)|² ≤ n / λ` whenever `c* Σ₀ c ≥ λ |c|²` (`christoffel_le`). This is the whole proof of `lem:nlsigma`
(`Σ₀ = Σ_f + σ_ε² I`, `Σ_f ⪰ 0`, so `λ = σ_ε²`) and of the first step of `lem:gdsigma` (`λ = λ_min(Σ₀)`); the frequencies
enter only through `|e^{i⟨t_k,ω⟩}| = 1`, so the statements are for any unit complex numbers `e_k`.

* `nlsigma`, `nlsigma_restricted`: `ϰ ≤ n/σ_ε²`, and the restricted-norm bound of `lem:tr-sigma` with `ϰ = n/σ_ε²`
  (from `restricted_norm_le`). The final `(log n)^k` bound needs the tail integral `∫_{|ω|>A} g² f₀ dω`, which is
  calculus not formalized here.
* `gdsigma`: `ϰ ≤ n λ_min(Σ₀)⁻¹`, and with Wendland's bound `λ_min(Σ₀) ≥ c ϱ^{2β₀-d}` (a named hypothesis:
  `[Theorem 12.3]{Wendland2005}` with `Σ₀ ⪰ c'Σ_M`, not in Mathlib) `ϰ ≤ C n ϱ^{d-2β₀}`; if `ϱ ≥ n^{-C₀}`,
  `λ_min ≥ c n^{-C₀(2β₀-d)}` and `ϰ ≤ c⁻¹ n^{1 + C₀(2β₀-d)}`.

`norm_sum_mul_sq_le`, `quadC`, `christoffel_le`, `quadC_add_smul_one` are in `GaussianLean.Matrices.ChristoffelBound`.
-/

namespace GaussianLean.R1

open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate

set_option linter.unusedSectionVars false

/-! ## The Christoffel function bound -/

section Christoffel

variable {n : ℕ}

/-- **`lem:nlsigma`.** With measurement error, `Σ₀ = Σ_f + σ_ε² I` with `Σ_f ⪰ 0`; for every `w ∈ V` with `‖w‖ ≤ 1`,
`|w₁(ω)|² ≤ n/σ_ε²`, i.e. `ϰ ≤ n/σ_ε²`. -/
theorem nlsigma (Sf : Matrix (Fin n) (Fin n) ℂ) (hSf : ∀ c, 0 ≤ quadC Sf c) (σ2 : ℝ) (hσ : 0 < σ2)
    (e : Fin n → ℂ) (he : ∀ k, ‖e k‖ = 1) (c : Fin n → ℂ) (hc : quadC (Sf + (σ2 : ℂ) • 1) c ≤ 1) :
    ‖∑ k, c k * e k‖ ^ 2 ≤ n / σ2 :=
  christoffel_le _ σ2 hσ (fun c => by rw [quadC_add_smul_one]; linarith [hSf c]) e he c hc

/-- **`lem:nlsigma`, restricted norms.** `lem:tr-sigma` with `ϰ = n/σ_ε²`: for `w = (w₁, w₂) ∈ V`, `‖w‖ ≤ 1`, with
`a = |w₁|² ≤ n/σ_ε²` pointwise (`nlsigma`), `‖G w‖² ≤ sup_{|ω|≤A} g² + c² + (n/σ_ε²) ∫_{|ω|>A} g² f₀`. -/
theorem nlsigma_restricted {X : Type*} [MeasurableSpace X] (ν : Measure X) (S : Set X) (hS : MeasurableSet S)
    (g2 a : X → ℝ≥0∞) (hg2 : Measurable g2) (ha : Measurable a) (M c2 s : ℝ≥0∞) (σ2 : ℝ)
    (hgS : ∀ x ∈ S, g2 x ≤ M) (haκ : ∀ x, a x ≤ ENNReal.ofReal (n / σ2)) (hw : ∫⁻ x, a x ∂ν + s ≤ 1) :
    ∫⁻ x, g2 x * a x ∂ν + c2 * s ≤ M + c2 + ENNReal.ofReal (n / σ2) * ∫⁻ x in Sᶜ, g2 x ∂ν :=
  restricted_norm_le ν S hS g2 a hg2 ha M _ c2 s hgS haκ hw

/-- **`lem:gdsigma`, first part.** Without noise, `ϰ ≤ n λ_min(Σ₀)⁻¹`: if `c* Σ₀ c ≥ λ|c|²`, unit `w` have
`|w(ω)|² ≤ n/λ`. With Wendland's bound `λ ≥ c_W ϱ^{2β₀-d}` (hypothesis `hWend`), `ϰ ≤ c_W⁻¹ n ϱ^{d-2β₀}`. -/
theorem gdsigma (S0 : Matrix (Fin n) (Fin n) ℂ) (lam cW ϱ s : ℝ) (hcW : 0 < cW) (hϱ : 0 < ϱ)
    (hS : ∀ c, lam * ∑ k, ‖c k‖ ^ 2 ≤ quadC S0 c)
    (hWend : cW * ϱ ^ s ≤ lam)
    (e : Fin n → ℂ) (he : ∀ k, ‖e k‖ = 1) (c : Fin n → ℂ) (hc : quadC S0 c ≤ 1) :
    ‖∑ k, c k * e k‖ ^ 2 ≤ n / lam ∧ ‖∑ k, c k * e k‖ ^ 2 ≤ cW⁻¹ * n * ϱ ^ (-s) := by
  have hpos : 0 < cW * ϱ ^ s := mul_pos hcW (Real.rpow_pos_of_pos hϱ s)
  have hlam : 0 < lam := lt_of_lt_of_le hpos hWend
  have h1 := christoffel_le S0 lam hlam hS e he c hc
  refine ⟨h1, h1.trans ?_⟩
  calc (n : ℝ) / lam ≤ n / (cW * ϱ ^ s) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hWend
    _ = cW⁻¹ * n * ϱ ^ (-s) := by
        rw [Real.rpow_neg hϱ.le]; field_simp

/-- **`lem:gdsigma`, second part.** If moreover `ϱ ≥ n^{-C₀}` (`n ≥ 1`, `s = 2β₀ - d ≥ 0`), then
`λ_min(Σ₀) ≥ c_W n^{-C₀ s}` and `ϰ ≤ c_W⁻¹ n^{1 + C₀ s}`. -/
theorem gdsigma_poly (lam cW ϱ s C₀ : ℝ) (hcW : 0 < cW) (hs : 0 ≤ s) (hn : 1 ≤ (n : ℝ))
    (hϱ : (n : ℝ) ^ (-C₀) ≤ ϱ) (hWend : cW * ϱ ^ s ≤ lam) :
    cW * (n : ℝ) ^ (-(C₀ * s)) ≤ lam ∧ (n : ℝ) / lam ≤ cW⁻¹ * (n : ℝ) ^ (1 + C₀ * s) := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlow : cW * (n : ℝ) ^ (-(C₀ * s)) ≤ lam := by
    refine le_trans ?_ hWend
    apply mul_le_mul_of_nonneg_left _ hcW.le
    calc (n : ℝ) ^ (-(C₀ * s)) = ((n : ℝ) ^ (-C₀)) ^ s := by
          rw [← Real.rpow_mul hn0.le]; ring_nf
      _ ≤ ϱ ^ s := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hϱ hs
  refine ⟨hlow, ?_⟩
  have hpos : 0 < cW * (n : ℝ) ^ (-(C₀ * s)) := mul_pos hcW (Real.rpow_pos_of_pos hn0 _)
  calc (n : ℝ) / lam ≤ n / (cW * (n : ℝ) ^ (-(C₀ * s))) := div_le_div_of_nonneg_left hn0.le hpos hlow
    _ = cW⁻¹ * (n : ℝ) ^ (1 + C₀ * s) := by
        rw [Real.rpow_neg hn0.le, Real.rpow_add hn0, Real.rpow_one]; field_simp

end Christoffel

end GaussianLean.R1
