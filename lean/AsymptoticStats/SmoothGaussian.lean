import AsymptoticStats.GaussianLAN
import AsymptoticStats.MatrixExpansions

/-!
# Smooth whitened Gaussian experiments satisfy (H1)–(H3)

In the whitened setting of `AsymptoticStats.GaussianLAN` (perturbations `E n u`, `E n 0 = 0`, symmetric derivative
matrices `D n a`, linear part `gLin D n u = ∑ₐ uₐ D_a`, remainder `gRem E D n u = E n u - gLin D n u`), the LAN
hypotheses (H1) `‖E n uₙ‖ → 0`, (H2) `tr(gRem² ) → 0` for bounded `uₙ`, (H3) `tr(D_a²) ≤ C` follow from two
*smoothness* conditions:

* (S1) `tr(D_{n,a}²) ≤ C` and `‖D_{n,a}‖ ≤ δₙ` with `δₙ → 0` (spectral norm: bounded information per direction, no
  dominating eigen-direction);
* (S2) for every `T` there is `ρₙ → 0` with `tr(gRem E D n u ²) ≤ ρₙ` whenever `‖u‖ ≤ T` (sup norm on `Fin q → ℝ`),
  or the stronger quadratic form (S2') `√tr(gRem E D n u ²) ≤ K ‖u‖² ηₙ` with `ηₙ → 0`.

Matrix norms `‖·‖` in statements are spectral norms (`Matrix.Norms.L2Operator`); the calculus part uses the Frobenius
norm internally only (its statements involve no matrix norm: `HasDerivAt` only depends on the topology of matrices).

## Main results

* `norm_le_sqrt_trace_mul_self`: `‖A‖ ≤ √tr(A²)` for symmetric `A`;
* `norm_gLin_le`: `‖∑ₐ uₐ D_a‖ ≤ ∑ₐ |uₐ| ‖D_a‖`;
* `norm_le_gLin_add_sqrt_trace_gRem`: `‖E n u‖ ≤ ∑ₐ |uₐ| ‖D_a‖ + √tr(gRem²)`;
* `tendsto_trace_gRem_of_smooth` ((S2) ⇒ (H2)), `tendsto_norm_of_smooth` ((S1)+(S2) ⇒ (H1));
* `smoothRem_of_quadratic`: (S2') ⇒ (S2);
* `smooth_gaussian_partA`: under (S1)–(S2), the full conclusion of `gaussian_partA` (LAN for bounded `uₙ`, exact score
  moments, score CLT);
* `smooth_gaussian_partA_of_quadratic`: the same under (S1)–(S2');
* `sqrt_trace_gRem_le_of_hasDerivAt` (**calculus**): if `t ↦ E n (t • u)` has derivative `E₁ t` on `[0,1]`,
  `E₁ 0 = ∑ₐ uₐ D_a`, `E₁` has derivative `E₂ t` on `[0,1]` with `E₂ t` symmetric and `√tr(E₂ t ²) ≤ M`, then
  `√tr(gRem E D n u ²) ≤ M` (mean value inequality twice, in the Frobenius norm);
* `quadratic_of_hasDerivAt`: (S2') from such curves with `M = K ‖u‖² ηₙ`;
* `smooth_gaussian_partA_of_hasDerivAt`: the conclusion of `gaussian_partA` under (S1) and the curve hypotheses.
-/

open MeasureTheory Filter ProbabilityTheory Matrix GaussianLean Set
open scoped Topology

namespace AsymptoticStats

variable {m : ℕ → ℕ} {q : ℕ}

section Spectral

open scoped Matrix.Norms.L2Operator

/-- `‖A‖ ≤ √tr(A²)` for a real symmetric matrix (spectral norm ≤ Hilbert–Schmidt norm). -/
theorem norm_le_sqrt_trace_mul_self {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) :
    ‖A‖ ≤ √(A * A).trace :=
  (le_abs_self _).trans (Real.abs_le_sqrt (norm_sq_le_trace_mul_self hA))

/-- `‖∑ₐ uₐ D_a‖ ≤ ∑ₐ |uₐ| ‖D_a‖` (spectral norm). -/
theorem norm_gLin_le (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (n : ℕ) (u : Fin q → ℝ) :
    ‖gLin D n u‖ ≤ ∑ a, |u a| * ‖D n a‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- `‖E n u‖ ≤ ∑ₐ |uₐ| ‖D_a‖ + √tr(R²)` with `R = gRem E D n u`, for symmetric `E n u` and `D n a`. -/
theorem norm_le_gLin_add_sqrt_trace_gRem {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) (n : ℕ) (u : Fin q → ℝ) :
    ‖E n u‖ ≤ ∑ a, |u a| * ‖D n a‖ + √(gRem E D n u * gRem E D n u).trace := by
  have hR : (gRem E D n u).IsHermitian :=
    (isHermitian_of_transpose_eq (hE n u)).sub (isHermitian_of_transpose_eq (gLin_transpose hD n u))
  have hsplit : E n u = gLin D n u + gRem E D n u := (add_sub_cancel _ _).symm
  calc ‖E n u‖ = ‖gLin D n u + gRem E D n u‖ := by rw [← hsplit]
    _ ≤ ‖gLin D n u‖ + ‖gRem E D n u‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_gLin_le D n u) (norm_le_sqrt_trace_mul_self hR)

/-- `tr(gRem²) ≥ 0` for symmetric `E n u`, `D n a`. -/
lemma trace_gRem_mul_self_nonneg {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) (n : ℕ) (u : Fin q → ℝ) :
    0 ≤ (gRem E D n u * gRem E D n u).trace :=
  trace_mul_self_nonneg
    ((isHermitian_of_transpose_eq (hE n u)).sub (isHermitian_of_transpose_eq (gLin_transpose hD n u)))

/-- **(S2) ⇒ (H2).** If for every `T` there is `ρₙ → 0` with `tr(gRem E D n u ²) ≤ ρₙ` for `‖u‖ ≤ T`, then
`tr(gRem E D n uₙ ²) → 0` along every bounded `uₙ`. -/
theorem tendsto_trace_gRem_of_smooth {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v)
    (hS2 : ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ n u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n)
    {u : ℕ → Fin q → ℝ} (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := hu
  obtain ⟨ρ, hρ, hbd⟩ := hS2 T
  exact squeeze_zero (fun n => trace_gRem_mul_self_nonneg hD hE n (u n)) (fun n => hbd n (u n) (hT n)) hρ

/-- **(S1) + (S2) ⇒ (H1).** If `‖D n a‖ ≤ δₙ → 0` and (S2) holds, then `‖E n uₙ‖ → 0` along every bounded `uₙ`
(`‖E‖ ≤ ∑ₐ |uₐ| ‖D_a‖ + √tr(R²) ≤ q T δₙ + √ρₙ`). -/
theorem tendsto_norm_of_smooth {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hDδ : ∀ n a, ‖D n a‖ ≤ δ n)
    (hS2 : ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ n u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n)
    {u : ℕ → Fin q → ℝ} (hu : ∃ T, ∀ n, ‖u n‖ ≤ T) :
    Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0) := by
  have h2 := tendsto_trace_gRem_of_smooth hD hE hS2 hu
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

/-- **(S2') ⇒ (S2).** If `√tr(gRem E D n u ²) ≤ K ‖u‖² ηₙ` for all `n`, `u`, with `ηₙ → 0`, then for every `T`,
`tr(gRem E D n u ²) ≤ ρₙ := (K ηₙ)² T⁴ → 0` whenever `‖u‖ ≤ T`. -/
theorem smoothRem_of_quadratic {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {K : ℝ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hK : ∀ n u, √(gRem E D n u * gRem E D n u).trace ≤ K * ‖u‖ ^ 2 * η n) :
    ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ n u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n := by
  intro T
  refine ⟨fun n => (K * η n) ^ 2 * T ^ 4, by simpa using ((hη.const_mul K).pow 2).mul_const (T ^ 4),
    fun n u hu => ?_⟩
  have h0 := trace_gRem_mul_self_nonneg hD hE n u
  have h1 : (gRem E D n u * gRem E D n u).trace ≤ (K * ‖u‖ ^ 2 * η n) ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hK n u) 2
  have h4 : ‖u‖ ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hu 4
  calc _ ≤ (K * ‖u‖ ^ 2 * η n) ^ 2 := h1
    _ = (K * η n) ^ 2 * ‖u‖ ^ 4 := by ring
    _ ≤ (K * η n) ^ 2 * T ^ 4 := by gcongr

/-- **Part (a) for smooth whitened Gaussian experiments.** Let `E n v`, `D n a` be symmetric and assume
(S1) `tr(D_{n,a}²) ≤ C`, `‖D_{n,a}‖ ≤ δₙ → 0` (spectral norm), and (S2) for every `T` some `ρₙ → 0` bounds
`tr(gRem E D n u ²)` on `‖u‖ ≤ T`. Then the conclusion of `gaussian_partA` holds: LAN along every bounded `uₙ`,
exact score moments and the score CLT along every bounded `tₙ`. -/
theorem smooth_gaussian_partA {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {C : ℝ} (hC : ∀ n a, (D n a * D n a).trace ≤ C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hDδ : ∀ n a, ‖D n a‖ ≤ δ n)
    (hS2 : ∀ T : ℝ, ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) ∧
      ∀ n u, ‖u‖ ≤ T → (gRem E D n u * gRem E D n u).trace ≤ ρ n) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (fun _ => multivariateGaussian 0 1)
        (fun n z => gLogLik E n (u n) z - (u n ⬝ᵥ gScore D n z - (u n ⬝ᵥ (gInfo D n *ᵥ u n)) / 2))) ∧
    (∀ n a b, ∫ z, gScore D n z a ∂multivariateGaussian 0 1 = 0 ∧
      ∫ z, gScore D n z a * gScore D n z b ∂multivariateGaussian 0 1 = gInfo D n a b) ∧
    (∀ t : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖t n‖ ≤ T) →
      Tendsto (fun n => ‖(∫ z, Complex.exp (Complex.I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ))
          ∂multivariateGaussian 0 1) - Complex.exp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))‖)
        atTop (𝓝 0)) :=
  gaussian_partA hD hE (fun _ hu => tendsto_norm_of_smooth hD hE hδ hDδ hS2 hu)
    (fun _ hu => tendsto_trace_gRem_of_smooth hD hE hS2 hu) ⟨C, hC⟩
    (fun a => squeeze_zero (fun _ => norm_nonneg _) (fun n => hDδ n a) hδ)

/-- **Part (a) under the quadratic remainder bound** (S2') `√tr(gRem E D n u ²) ≤ K ‖u‖² ηₙ`, `ηₙ → 0`, together
with (S1): the conclusion of `gaussian_partA`. -/
theorem smooth_gaussian_partA_of_quadratic {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) {C : ℝ} (hC : ∀ n a, (D n a * D n a).trace ≤ C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hDδ : ∀ n a, ‖D n a‖ ≤ δ n)
    {K : ℝ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hK : ∀ n u, √(gRem E D n u * gRem E D n u).trace ≤ K * ‖u‖ ^ 2 * η n) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (fun _ => multivariateGaussian 0 1)
        (fun n z => gLogLik E n (u n) z - (u n ⬝ᵥ gScore D n z - (u n ⬝ᵥ (gInfo D n *ᵥ u n)) / 2))) ∧
    (∀ n a b, ∫ z, gScore D n z a ∂multivariateGaussian 0 1 = 0 ∧
      ∫ z, gScore D n z a * gScore D n z b ∂multivariateGaussian 0 1 = gInfo D n a b) ∧
    (∀ t : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖t n‖ ≤ T) →
      Tendsto (fun n => ‖(∫ z, Complex.exp (Complex.I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ))
          ∂multivariateGaussian 0 1) - Complex.exp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))‖)
        atTop (𝓝 0)) :=
  smooth_gaussian_partA hD hE hC hδ hDδ (smoothRem_of_quadratic hD hE hη hK)

end Spectral

/-! ### The Taylor remainder from a twice differentiable curve -/

section Calculus

/-- For a real symmetric matrix, the Frobenius norm is `√tr(A²)` (local Frobenius instance). -/
private lemma frobenius_norm_eq_sqrt_trace {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) :
    @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup (m := Fin k) (n := Fin k) (α := ℝ)).toNorm A =
      √(A * A).trace := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin k) (n := Fin k) (α := ℝ)
  have h : ‖A‖ ^ 2 = (A * Aᴴ).trace := Matrix.frobenius_norm_sq_eq_trace A
  rw [hA.eq] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- **Taylor remainder from a twice differentiable curve.** Fix `n`, `u`. If `E n 0 = 0`, `t ↦ E n (t • u)` has
derivative `E₁ t` at every `t ∈ [0,1]`, `E₁ 0 = gLin D n u = ∑ₐ uₐ D_a`, `E₁` has derivative `E₂ t` at every
`t ∈ [0,1]`, and each `E₂ t` (`t ∈ [0,1]`) is symmetric with `√tr(E₂ t ²) ≤ M`, then `√tr(gRem E D n u ²) ≤ M`
(for symmetric `E n u` and `D n a`). Proof: mean value inequality for `E₁` and then for `t ↦ E n (t • u) - t E₁ 0`,
in the Frobenius norm. -/
theorem sqrt_trace_gRem_le_of_hasDerivAt {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) (hE0 : ∀ n, E n 0 = 0) (n : ℕ) (u : Fin q → ℝ)
    {E₁ E₂ : ℝ → Matrix (Fin (m n)) (Fin (m n)) ℝ} {M : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => E n (s • u)) (E₁ t) t)
    (h10 : E₁ 0 = gLin D n u)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt E₁ (E₂ t) t)
    (h2s : ∀ t ∈ Icc (0 : ℝ) 1, (E₂ t)ᵀ = E₂ t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, √(E₂ t * E₂ t).trace ≤ M) :
    √(gRem E D n u * gRem E D n u).trace ≤ M := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin (m n)) (n := Fin (m n)) (α := ℝ)
  let _ := Matrix.frobeniusNormedSpace (m := Fin (m n)) (n := Fin (m n)) (α := ℝ) (R := ℝ)
  have hR : (gRem E D n u).IsHermitian :=
    (isHermitian_of_transpose_eq (hE n u)).sub (isHermitian_of_transpose_eq (gLin_transpose hD n u))
  -- step 1: `‖E₁ t - E₁ 0‖ ≤ M t` on `[0,1]`
  have hstep1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖E₁ t - E₁ 0‖ ≤ M * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (h2 t ht).hasDerivWithinAt)
      (fun t ht => by
        rw [frobenius_norm_eq_sqrt_trace (isHermitian_of_transpose_eq (h2s t (Ico_subset_Icc_self ht)))]
        exact hM t (Ico_subset_Icc_self ht))
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  -- step 2: the curve `g t = E n (t • u) - t • E₁ 0`
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => E n (s • u) - s • E₁ 0)
      (E₁ t - E₁ 0) (Icc 0 1) t := fun t ht => by
    have := (h1 t ht).sub ((hasDerivAt_id' t).smul_const (E₁ 0))
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have hstep2 := norm_image_sub_le_of_norm_deriv_le_segment' hg
    (fun t ht => (hstep1 t (Ico_subset_Icc_self ht)).trans (by
      have := ht.2.le; nlinarith)) 1 ⟨zero_le_one, le_rfl⟩
  have heq : (E n ((1 : ℝ) • u) - (1 : ℝ) • E₁ 0) - (E n ((0 : ℝ) • u) - (0 : ℝ) • E₁ 0) = gRem E D n u := by
    rw [one_smul, one_smul, zero_smul, zero_smul, hE0, h10, sub_zero, sub_zero]; rfl
  rw [heq, frobenius_norm_eq_sqrt_trace hR] at hstep2
  simpa using hstep2

/-- **(S2') from twice differentiable curves.** If for all `n`, `u` the curve `t ↦ E n (t • u)` has derivative
`E₁ n u t` on `[0,1]` with `E₁ n u 0 = ∑ₐ uₐ D_a`, and `E₁ n u` has derivative `E₂ n u t` on `[0,1]`, symmetric with
`√tr((E₂ n u t)²) ≤ K ‖u‖² ηₙ`, then `√tr(gRem E D n u ²) ≤ K ‖u‖² ηₙ` for all `n`, `u`. -/
theorem quadratic_of_hasDerivAt {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) (hE0 : ∀ n, E n 0 = 0)
    {E₁ E₂ : ∀ n, (Fin q → ℝ) → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℝ} {K : ℝ} {η : ℕ → ℝ}
    (h1 : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => E n (s • u)) (E₁ n u t) t)
    (h10 : ∀ n u, E₁ n u 0 = gLin D n u)
    (h2 : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (E₁ n u) (E₂ n u t) t)
    (h2s : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, (E₂ n u t)ᵀ = E₂ n u t)
    (hK : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, √(E₂ n u t * E₂ n u t).trace ≤ K * ‖u‖ ^ 2 * η n) (n : ℕ)
    (u : Fin q → ℝ) :
    √(gRem E D n u * gRem E D n u).trace ≤ K * ‖u‖ ^ 2 * η n :=
  sqrt_trace_gRem_le_of_hasDerivAt hD hE hE0 n u (h1 n u) (h10 n u) (h2 n u) (h2s n u) (hK n u)

open scoped Matrix.Norms.L2Operator in
/-- **Part (a) for twice differentiable whitened Gaussian experiments.** Under (S1) (`tr(D_{n,a}²) ≤ C`,
`‖D_{n,a}‖ ≤ δₙ → 0`, spectral norm) and the curve hypotheses of `quadratic_of_hasDerivAt` with `ηₙ → 0`, the
conclusion of `gaussian_partA` holds. -/
theorem smooth_gaussian_partA_of_hasDerivAt {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hD : ∀ n a, (D n a)ᵀ = D n a)
    (hE : ∀ n v, (E n v)ᵀ = E n v) (hE0 : ∀ n, E n 0 = 0) {C : ℝ}
    (hC : ∀ n a, (D n a * D n a).trace ≤ C)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hDδ : ∀ n a, ‖D n a‖ ≤ δ n)
    {E₁ E₂ : ∀ n, (Fin q → ℝ) → ℝ → Matrix (Fin (m n)) (Fin (m n)) ℝ} {K : ℝ} {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (h1 : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => E n (s • u)) (E₁ n u t) t)
    (h10 : ∀ n u, E₁ n u 0 = gLin D n u)
    (h2 : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (E₁ n u) (E₂ n u t) t)
    (h2s : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, (E₂ n u t)ᵀ = E₂ n u t)
    (hK : ∀ n u, ∀ t ∈ Icc (0 : ℝ) 1, √(E₂ n u t * E₂ n u t).trace ≤ K * ‖u‖ ^ 2 * η n) :
    (∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      ConvP (fun _ => multivariateGaussian 0 1)
        (fun n z => gLogLik E n (u n) z - (u n ⬝ᵥ gScore D n z - (u n ⬝ᵥ (gInfo D n *ᵥ u n)) / 2))) ∧
    (∀ n a b, ∫ z, gScore D n z a ∂multivariateGaussian 0 1 = 0 ∧
      ∫ z, gScore D n z a * gScore D n z b ∂multivariateGaussian 0 1 = gInfo D n a b) ∧
    (∀ t : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖t n‖ ≤ T) →
      Tendsto (fun n => ‖(∫ z, Complex.exp (Complex.I * ((t n ⬝ᵥ gScore D n z : ℝ) : ℂ))
          ∂multivariateGaussian 0 1) - Complex.exp (-((t n ⬝ᵥ (gInfo D n *ᵥ t n)) / 2 : ℝ))‖)
        atTop (𝓝 0)) :=
  smooth_gaussian_partA_of_quadratic hD hE hC hδ hDδ hη
    (quadratic_of_hasDerivAt hD hE hE0 h1 h10 h2 h2s hK)

end Calculus

end AsymptoticStats
