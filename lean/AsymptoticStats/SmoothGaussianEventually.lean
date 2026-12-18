import AsymptoticStats.SmoothGaussian

/-!
# Smooth whitened Gaussian experiments: the remainder condition only for large `n`

`AsymptoticStats.SmoothGaussian` derives the LAN hypotheses (H1)–(H3) from (S1) and (S2), with (S2) required for
**every** `n`. Since (H1) and (H2) are limits, only the tail of the sequence matters; here (S2) is required only
eventually:

* (S2, eventual) for every `T` there is `ρₙ → 0` with, for all large `n`, `tr(gRem E D n u ²) ≤ ρₙ` whenever
  `‖u‖ ≤ T` (sup norm on `Fin q → ℝ`);
* (S2', eventual) `√tr(gRem E D n u ²) ≤ K ‖u‖² ηₙ` for all `u` and all large `n`, with `ηₙ → 0`.

(S1) (`tr(D_{n,a}²) ≤ C`, `‖D_{n,a}‖ ≤ δₙ → 0`, spectral norm) is still assumed for all `n`: the bound `tr(D²) ≤ C`
enters the conclusion of `gaussian_partA` through (H3), which is required for every `n`.

## Main results

* `tendsto_trace_gRem_of_smooth_eventually`: (S2, eventual) ⇒ (H2);
* `tendsto_norm_of_smooth_eventually`: (S1) + (S2, eventual) ⇒ (H1);
* `smoothRem_of_quadratic_eventually`: (S2', eventual) ⇒ (S2, eventual);
* `smooth_gaussian_partA_eventually`: under (S1) and (S2, eventual), the conclusion of `smooth_gaussian_partA`
  (LAN for bounded `uₙ`, exact score moments, score CLT);
* `smooth_gaussian_partA_of_quadratic_eventually`: the same under (S1) and (S2', eventual).
-/

open MeasureTheory Filter ProbabilityTheory Matrix GaussianLean
open scoped Topology Matrix.Norms.L2Operator

namespace AsymptoticStats

variable {m : ℕ → ℕ} {q : ℕ}

/-- **(S2, eventual) ⇒ (H2).** If for every `T` there is `ρₙ → 0` such that, for all large `n`,
`tr(gRem E D n u ²) ≤ ρₙ` whenever `‖u‖ ≤ T`, then `tr(gRem E D n uₙ ²) → 0` along every bounded `uₙ`. -/
theorem tendsto_trace_gRem_of_smooth_eventually {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v)
    (hS2 : ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n)
    {u : ℕ → Fin q → ℝ} (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := hu
  obtain ⟨ρ, hρ, hbd⟩ := hS2 T
  exact squeeze_zero' (Eventually.of_forall fun n => trace_gRem_mul_self_nonneg hD hE n (u n))
    (hbd.mono fun n hn => hn (u n) (hT n)) hρ

/-- **(S1) + (S2, eventual) ⇒ (H1).** If `‖D n a‖ ≤ δₙ → 0` and (S2) holds for large `n`, then `‖E n uₙ‖ → 0` along
every bounded `uₙ` (`‖E‖ ≤ ∑ₐ |uₐ| ‖D_a‖ + √tr(R²) ≤ q T δₙ + √tr(R²)`). -/
theorem tendsto_norm_of_smooth_eventually {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hDδ : ∀ n a, ‖D n a‖ ≤ δ n)
    (hS2 : ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n)
    {u : ℕ → Fin q → ℝ} (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0) := by
  have h2 := tendsto_trace_gRem_of_smooth_eventually hD hE hS2 hu
  obtain ⟨T, hT⟩ := hu
  have hb : Tendsto (fun n => (q * T) * δ n + √(gRem E D n (u n) * gRem E D n (u n)).trace)
      atTop (𝓝 0) := by
    simpa using (hδ.const_mul (q * T)).add h2.sqrt
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  refine (norm_le_gLin_add_sqrt_trace_gRem hD hE n (u n)).trans (add_le_add_left ?_ _)
  have hta : ∀ a, |u n a| ≤ T := fun a => (norm_le_pi_norm (u n) a).trans (hT n)
  calc ∑ a, |u n a| * ‖D n a‖ ≤ ∑ _a : Fin q, T * δ n :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul (hta a) (hDδ n a) (norm_nonneg _) ((abs_nonneg _).trans (hta a))
    _ = (q * T) * δ n := by simp [mul_assoc]

/-- **(S2', eventual) ⇒ (S2, eventual).** If, for all large `n`, `√tr(gRem E D n u ²) ≤ K ‖u‖² ηₙ` for every `u`,
with `ηₙ → 0`, then for every `T`, `tr(gRem E D n u ²) ≤ ρₙ := (K ηₙ)² T⁴ → 0` for large `n` and `‖u‖ ≤ T`. -/
theorem smoothRem_of_quadratic_eventually {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {K : ℝ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, ∀ u, √(gRem E D n u * gRem E D n u).trace ≤ K * ‖u‖ ^ 2 * η n) :
    ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n := by
  intro T
  refine ⟨fun n => (K * η n) ^ 2 * T ^ 4, by simpa using ((hη.const_mul K).pow 2).mul_const (T ^ 4),
    hK.mono fun n hn u hu => ?_⟩
  have h0 := trace_gRem_mul_self_nonneg hD hE n u
  have h1 : (gRem E D n u * gRem E D n u).trace ≤ (K * ‖u‖ ^ 2 * η n) ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hn u) 2
  have h4 : ‖u‖ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hu 4
  calc _ ≤ (K * ‖u‖ ^ 2 * η n) ^ 2 := h1
    _ = (K * η n) ^ 2 * ‖u‖ ^ 4 := by ring
    _ ≤ (K * η n) ^ 2 * T ^ 4 := by gcongr

/-- **Part (a) for smooth whitened Gaussian experiments, remainder condition for large `n`.** Let `E n v`, `D n a` be
symmetric and assume (S1) `tr(D_{n,a}²) ≤ C`, `‖D_{n,a}‖ ≤ δₙ → 0` for all `n` (spectral norm), and (S2, eventual): for
every `T` some `ρₙ → 0` bounds `tr(gRem E D n u ²)` on `‖u‖ ≤ T` for all large `n`. Then the conclusion of
`smooth_gaussian_partA` holds: LAN along every bounded `uₙ`, exact score moments and the score CLT along every bounded
`tₙ`. -/
theorem smooth_gaussian_partA_eventually {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {C : ℝ} (hC : ∀ n a, (D n a * D n a).trace ≤ C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hDδ : ∀ n a, ‖D n a‖ ≤ δ n)
    (hS2 : ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (fun _ => multivariateGaussian 0 1)
        (fun n z => gLogLik E n (u n) z - (u n ⬝ᵥ gScore D n z - (u n ⬝ᵥ (gInfo D n *ᵥ u n)) / 2))) ∧
    (∀ n a b, ∫ z, gScore D n z a ∂multivariateGaussian 0 1 = 0 ∧
      ∫ z, gScore D n z a * gScore D n z b ∂multivariateGaussian 0 1 = gInfo D n a b) ∧
    (∀ t : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖t n‖ ≤ T) →
      Tendsto (fun n => ‖(∫ z, Complex.exp (Complex.I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ))
          ∂multivariateGaussian 0 1) - Complex.exp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))‖)
        atTop (𝓝 0)) :=
  gaussian_partA hD hE (fun _ hu => tendsto_norm_of_smooth_eventually hD hE hδ hDδ hS2 hu)
    (fun _ hu => tendsto_trace_gRem_of_smooth_eventually hD hE hS2 hu) ⟨C, hC⟩
    (fun a => squeeze_zero (fun _ => norm_nonneg _) (fun n => hDδ n a) hδ)

/-- **Part (a) under the quadratic remainder bound for large `n`**: (S1) for all `n` and (S2', eventual)
`√tr(gRem E D n u ²) ≤ K ‖u‖² ηₙ` for all `u` and all large `n`, `ηₙ → 0`, give the conclusion of
`smooth_gaussian_partA`. -/
theorem smooth_gaussian_partA_of_quadratic_eventually
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {C : ℝ} (hC : ∀ n a, (D n a * D n a).trace ≤ C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hDδ : ∀ n a, ‖D n a‖ ≤ δ n)
    {K : ℝ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, ∀ u, √(gRem E D n u * gRem E D n u).trace ≤ K * ‖u‖ ^ 2 * η n) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (fun _ => multivariateGaussian 0 1)
        (fun n z => gLogLik E n (u n) z - (u n ⬝ᵥ gScore D n z - (u n ⬝ᵥ (gInfo D n *ᵥ u n)) / 2))) ∧
    (∀ n a b, ∫ z, gScore D n z a ∂multivariateGaussian 0 1 = 0 ∧
      ∫ z, gScore D n z a * gScore D n z b ∂multivariateGaussian 0 1 = gInfo D n a b) ∧
    (∀ t : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖t n‖ ≤ T) →
      Tendsto (fun n => ‖(∫ z, Complex.exp (Complex.I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ))
          ∂multivariateGaussian 0 1) - Complex.exp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))‖)
        atTop (𝓝 0)) :=
  smooth_gaussian_partA_eventually hD hE hC hδ hDδ (smoothRem_of_quadratic_eventually hD hE hη hK)

end AsymptoticStats
