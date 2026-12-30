import AsymptoticStats.ProbLimits
import AsymptoticStats.GaussianLAN
import AsymptoticStats.GaussianScore
import AsymptoticStats.Contiguity
import AsymptoticStats.MatrixExpansions
import GaussianLean.GaussianMeasures.LinearImage

/-!
# Gaussian experiments: change of coordinates, information and score differences

General lemmas (split from the MLE-jets file `MLEJets.GaussianPartC`).

* `ConvP.comp_of_map`: `ConvP (Pₙ ∘ gₙ⁻¹) X → ConvP P (X ∘ g)` for a.e.-measurable `gₙ` (outer measure inequality
  `P(g⁻¹ s) ≤ (P ∘ g⁻¹)(s)`; no measurability of `X`);
* `convP_map_iff`: the equivalence, when each `Xₙ` is measurable;
* `convP_map_measurableEquiv_iff`: the equivalence for arbitrary `Xₙ` when each `gₙ` is a measurable equivalence;
* `euclideanMEquiv`: an invertible matrix as a measurable equivalence of `EuclideanSpace`;
* `quadForm_toEuclideanCLM`: `quadForm A (B y) = quadForm (Bᵀ A B) y`;
* `tendsto_gInfo_sub`: `gInfo D' - gInfo D → 0` entrywise if `tr((D'ₐ - Dₐ)²) → 0` and `tr(Dₐ²) ≤ C`;
* `convP_norm_half_quadForm_sub`: `‖(½(zᵀMₙₐz - cₙₐ))ₐ‖ = o_P(1)` under `N(0,I)` if `tr(Mₙₐ²) → 0` and
  `cₙₐ - tr Mₙₐ → 0`.
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean
open scoped Matrix.Norms.L2Operator

namespace AsymptoticStats

/-! ### Change of coordinates for `ConvP` -/

section ChangeOfCoordinates

variable {Ω β : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]

/-- **Pull-back of `o_P(1)` along a change of coordinates.** If `gₙ` is a.e.-measurable and `Xₙ = o_P(1)` under the
image laws `gₙ(Pₙ)`, then `Xₙ ∘ gₙ = o_P(1)` under `Pₙ` (for arbitrary `Xₙ`: `Pₙ(gₙ⁻¹ s) ≤ gₙ(Pₙ)(s)` for every set). -/
theorem ConvP.comp_of_map {P : ∀ n, Measure (Ω n)} {g : ∀ n, Ω n → β n} (hg : ∀ n, AEMeasurable (g n) (P n))
    {X : ∀ n, β n → ℝ} (h : ConvP (fun n => (P n).map (g n)) X) : ConvP P (fun n ω => X n (g n ω)) := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    (fun n => Measure.le_map_apply (hg n) {y | ε ≤ |X n y|})

/-- **Change of coordinates for `ConvP`** (measurable `Xₙ`): for a.e.-measurable `gₙ`,
`Xₙ = o_P(1)` under `gₙ(Pₙ)` iff `Xₙ ∘ gₙ = o_P(1)` under `Pₙ`. -/
theorem convP_map_iff {P : ∀ n, Measure (Ω n)} {g : ∀ n, Ω n → β n} (hg : ∀ n, AEMeasurable (g n) (P n))
    {X : ∀ n, β n → ℝ} (hX : ∀ n, Measurable (X n)) :
    ConvP (fun n => (P n).map (g n)) X ↔ ConvP P (fun n ω => X n (g n ω)) := by
  have h : ∀ n (ε : ℝ), (P n).map (g n) {y | ε ≤ |X n y|} = P n {ω | ε ≤ |X n (g n ω)|} := fun n ε =>
    Measure.map_apply_of_aemeasurable (hg n) (measurableSet_le measurable_const (hX n).abs)
  simp only [ConvP, h]

/-- **Change of coordinates for `ConvP`** (arbitrary `Xₙ`): for measurable equivalences `gₙ`,
`Xₙ = o_P(1)` under `gₙ(Pₙ)` iff `Xₙ ∘ gₙ = o_P(1)` under `Pₙ`. -/
theorem convP_map_measurableEquiv_iff {P : ∀ n, Measure (Ω n)} (g : ∀ n, Ω n ≃ᵐ β n) {X : ∀ n, β n → ℝ} :
    ConvP (fun n => (P n).map (g n)) X ↔ ConvP P (fun n ω => X n (g n ω)) := by
  have h : ∀ n (ε : ℝ), (P n).map (g n) {y | ε ≤ |X n y|} = P n {ω | ε ≤ |X n (g n ω)|} := fun n ε =>
    (g n).map_apply _
  simp only [ConvP, h]

end ChangeOfCoordinates

/-! ### Invertible matrices on `EuclideanSpace` -/

section Euclid

variable {k : ℕ}

/-- `B(A y) = (BA) y` for the continuous linear maps of matrices on `EuclideanSpace`. -/
lemma toEuclideanCLM_toEuclideanCLM (A B : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    toEuclideanCLM (𝕜 := ℝ) B (toEuclideanCLM (𝕜 := ℝ) A y) = toEuclideanCLM (𝕜 := ℝ) (B * A) y := by
  rw [map_mul]; rfl

/-- An invertible matrix `W` acting on `EuclideanSpace ℝ (Fin k)`, as a measurable equivalence (inverse `W⁻¹`). -/
noncomputable def euclideanMEquiv (W : Matrix (Fin k) (Fin k) ℝ) (hW : IsUnit W.det) :
    EuclideanSpace ℝ (Fin k) ≃ᵐ EuclideanSpace ℝ (Fin k) where
  toFun := toEuclideanCLM (𝕜 := ℝ) W
  invFun := toEuclideanCLM (𝕜 := ℝ) W⁻¹
  left_inv y := by
    rw [toEuclideanCLM_toEuclideanCLM, nonsing_inv_mul _ hW, map_one]; rfl
  right_inv y := by
    rw [toEuclideanCLM_toEuclideanCLM, mul_nonsing_inv _ hW, map_one]; rfl
  measurable_toFun := (toEuclideanCLM (𝕜 := ℝ) W).continuous.measurable
  measurable_invFun := (toEuclideanCLM (𝕜 := ℝ) W⁻¹).continuous.measurable

/-- The function underlying `euclideanMEquiv W hW` is `y ↦ W y`. -/
@[simp] lemma coe_euclideanMEquiv (W : Matrix (Fin k) (Fin k) ℝ) (hW : IsUnit W.det) :
    ⇑(euclideanMEquiv W hW) = toEuclideanCLM (𝕜 := ℝ) W := rfl

/-- Change of variables in a quadratic form: `quadForm A (B y) = quadForm (Bᵀ A B) y`. -/
lemma quadForm_toEuclideanCLM (A B : Matrix (Fin k) (Fin k) ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    quadForm A (toEuclideanCLM (𝕜 := ℝ) B y) = quadForm (Bᵀ * A * B) y := by
  simp only [quadForm, ofLp_toEuclideanCLM]
  rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]

end Euclid

/-! ### Information matrices: Cauchy–Schwarz on traces -/

section Info

variable {m : ℕ → ℕ} {q : ℕ}

/-- **Convergence of information matrices.** If `D n a`, `D' n a` are symmetric, `tr((D'ₐ - Dₐ)²) → 0` for every `a`
and `tr(Dₐ²) ≤ C`, then `gInfo D' n a b - gInfo D n a b → 0` (write `D' = D + Δ` and use
`|tr(AB)| ≤ √tr(A²)√tr(B²)` on the three cross terms). -/
theorem tendsto_gInfo_sub {D D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hD : ∀ n a, (D n a)ᵀ = D n a) (hD' : ∀ n a, (D' n a)ᵀ = D' n a)
    (hΔ : ∀ a, Tendsto (fun n => ((D' n a - D n a) * (D' n a - D n a)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C) (a b : Fin q) :
    Tendsto (fun n => gInfo D' n a b - gInfo D n a b) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hC
  set Δ : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n a => D' n a - D n a with hΔdef
  have hDh : ∀ n a, (D n a).IsHermitian := fun n a => isHermitian_of_transpose_eq (hD n a)
  have hΔh : ∀ n a, (Δ n a).IsHermitian := fun n a =>
    (isHermitian_of_transpose_eq (hD' n a)).sub (hDh n a)
  have hsq : ∀ a, Tendsto (fun n => √((Δ n a) * (Δ n a)).trace) atTop (𝓝 0) := fun a => by
    simpa using (hΔ a).sqrt
  have hb : Tendsto (fun n => (√C * √(Δ n b * Δ n b).trace + √(Δ n a * Δ n a).trace * √C +
      √(Δ n a * Δ n a).trace * √(Δ n b * Δ n b).trace) / 2) atTop (𝓝 0) := by
    have := ((((hsq b).const_mul √C).add ((hsq a).mul_const √C)).add ((hsq a).mul (hsq b))).div_const 2
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) hb
  have hexp : gInfo D' n a b - gInfo D n a b =
      ((D n a * Δ n b).trace + (Δ n a * D n b).trace + (Δ n a * Δ n b).trace) / 2 := by
    have h1 : D' n a = D n a + Δ n a := by simp [hΔdef]
    have h2 : D' n b = D n b + Δ n b := by simp [hΔdef]
    rw [gInfo_apply, gInfo_apply, h1, h2]
    simp only [add_mul, mul_add, trace_add]
    ring
  have hsa : √(D n a * D n a).trace ≤ √C := Real.sqrt_le_sqrt (hC n a)
  have hsb : √(D n b * D n b).trace ≤ √C := Real.sqrt_le_sqrt (hC n b)
  have e1 := abs_trace_mul_le (hDh n a) (hΔh n b)
  have e2 := abs_trace_mul_le (hΔh n a) (hDh n b)
  have e3 := abs_trace_mul_le (hΔh n a) (hΔh n b)
  have p1 : √(D n a * D n a).trace * √(Δ n b * Δ n b).trace ≤ √C * √(Δ n b * Δ n b).trace := by gcongr
  have p2 : √(Δ n a * Δ n a).trace * √(D n b * D n b).trace ≤ √(Δ n a * Δ n a).trace * √C := by gcongr
  rw [hexp, Real.norm_eq_abs, abs_div, abs_two]
  gcongr
  calc |(D n a * Δ n b).trace + (Δ n a * D n b).trace + (Δ n a * Δ n b).trace|
      ≤ |(D n a * Δ n b).trace| + |(Δ n a * D n b).trace| + |(Δ n a * Δ n b).trace| := abs_add_three _ _ _
    _ ≤ _ := by linarith

end Info

/-! ### Differences of Gaussian scores -/

section Score

variable {m : ℕ → ℕ} {q : ℕ}

/-- **Centred quadratic forms with deterministic shifts.** If `Mₙₐ` is symmetric, `tr(Mₙₐ²) → 0` and
`cₙₐ - tr Mₙₐ → 0` for every `a`, then `‖(½(zᵀMₙₐz - cₙₐ))ₐ‖ = o_P(1)` under `N(0, I)` (sup norm on `Fin q → ℝ`;
Chebyshev coordinatewise and `convP_norm_iff`). -/
theorem convP_norm_half_quadForm_sub {M : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} {c : ℕ → Fin q → ℝ}
    (hM : ∀ n a, (M n a)ᵀ = M n a) (htr : ∀ a, Tendsto (fun n => (M n a * M n a).trace) atTop (𝓝 0))
    (hc : ∀ a, Tendsto (fun n => c n a - (M n a).trace) atTop (𝓝 0)) :
    ConvP (fun _ => multivariateGaussian 0 1)
      (fun n (z : EuclideanSpace ℝ (Fin (m n))) => ‖fun a => (quadForm (M n a) z - c n a) / 2‖) := by
  refine convP_norm_iff.2 fun a => ?_
  have h := ((convP_quadForm_sub (M := fun n => M n a) (Eventually.of_forall fun n => hM n a) (htr a)).sub
    (ConvP.of_tendsto (hc a))).mul_const (1 / 2)
  refine h.of_abs_le fun n z => le_of_eq ?_
  congr 1
  ring

end Score

end AsymptoticStats
