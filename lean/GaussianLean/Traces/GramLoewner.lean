import Mathlib

/-!
# Covariance matrices of spectral densities: quadratic forms and Loewner order

For points `t : ι → F` (the design `T_n ⊂ ℝ^d`), frequencies in `E` with a measure `μ` (Lebesgue measure), a continuous
bilinear pairing `B` (`⟨ω, t⟩ = ω·t`; `E = F = ℝ^d` with any norm, e.g. the Euclidean `innerSL` or the dot product on
`Fin d → ℝ`) and a real integrable `g` (a spectral density), the covariance matrix
`Σ[g]_{ij} = ∫ g(ω) cos⟨ω, t_i - t_j⟩ dμ(ω)` is the
paper's `K_g(t_i - t_j) = ∫ e^{iω·(t_i-t_j)} g(ω) dω` for even `g` (the imaginary part vanishes). We prove:

* `covMat_quad`: `bᵀ Σ[g] b = ∫ g(ω) |b̂(ω)|² dμ`, with `|b̂(ω)|² = (∑ b_i cos⟨ω,t_i⟩)² + (∑ b_i sin⟨ω,t_i⟩)²`
  (the identity `b^*Σ[g]b = ∫ g |b̂|²` used in `lem:far-brackets`(i), cf. `eq:form`);
* `covMat_posSemidef_of_form_le`: an inequality of quadratic forms gives the Loewner order of the matrices, in the form
  used by `prop_far` (`(c • Σ[g₂] - Σ[g₁]).PosSemidef`); `covMat_loewner_of_le`: pointwise order of densities gives
  matrix order (`lem:far-brackets`(i): "pointwise order gives matrix order");
* `gramForm_le_card`: `bᵀ Σ[g] b ≤ n (∫ g) |b|²` for `g ≥ 0` (`‖Σ[g]‖ ≤ n ∫ g`, `lem:far-brackets`(iii));
* `integral_norm_rpow_tail`: `∫_{|ω|>A} |ω|^{-s} dω = d|B₁| A^{d-s}/(s-d)` (polar coordinates, any additive Haar measure).
-/

set_option linter.unusedSectionVars false

namespace GaussianLean

open MeasureTheory Real Finset Matrix
open scoped InnerProductSpace

section Gram

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure E) (B : E →L[ℝ] F →L[ℝ] ℝ) {ι : Type*} [Fintype ι] (t : ι → F)

/-- The covariance matrix `Σ[g]_{ij} = ∫ g(ω) cos⟨ω, t_i - t_j⟩ dμ(ω)`. -/
noncomputable def covMat (g : E → ℝ) : Matrix ι ι ℝ := fun i j => ∫ ω, g ω * cos (B ω (t i - t j)) ∂μ

/-- `|b̂(ω)|² = (∑ b_i cos⟨ω,t_i⟩)² + (∑ b_i sin⟨ω,t_i⟩)²`. -/
noncomputable def bhatSq (b : ι → ℝ) (ω : E) : ℝ :=
  (∑ i, b i * cos (B ω (t i))) ^ 2 + (∑ i, b i * sin (B ω (t i))) ^ 2

/-- The quadratic form `∫ g |b̂|² dμ`. -/
noncomputable def gramForm (g : E → ℝ) (b : ι → ℝ) : ℝ := ∫ ω, g ω * bhatSq B t b ω ∂μ

lemma bhatSq_nonneg (b : ι → ℝ) (ω : E) : 0 ≤ bhatSq B t b ω := by unfold bhatSq; positivity

lemma continuous_bhatSq (b : ι → ℝ) : Continuous (bhatSq B t b) := by
  unfold bhatSq; fun_prop

/-- `|b̂(ω)|² ≤ n |b|²` (Cauchy–Schwarz). -/
lemma bhatSq_le (b : ι → ℝ) (ω : E) : bhatSq B t b ω ≤ Fintype.card ι * ∑ i, b i ^ 2 := by
  unfold bhatSq
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq univ b (fun i => cos (B ω (t i)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ b (fun i => sin (B ω (t i)))
  have h3 : ∑ i, cos (B ω (t i)) ^ 2 + ∑ i, sin (B ω (t i)) ^ 2 = Fintype.card ι := by
    rw [← Finset.sum_add_distrib]; simp [cos_sq_add_sin_sq]
  calc _ ≤ (∑ i, b i ^ 2) * ∑ i, cos (B ω (t i)) ^ 2 + (∑ i, b i ^ 2) * ∑ i, sin (B ω (t i)) ^ 2 := add_le_add h1 h2
    _ = Fintype.card ι * ∑ i, b i ^ 2 := by rw [← mul_add, h3, mul_comm]

lemma bhatSq_expand (b : ι → ℝ) (ω : E) :
    bhatSq B t b ω = ∑ i, ∑ j, b i * b j * cos (B ω (t i - t j)) := by
  unfold bhatSq
  simp_rw [map_sub, cos_sub, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma integrable_mul_bdd {g : E → ℝ} (hg : Integrable g μ) {F : E → ℝ} (hF : Continuous F) {c : ℝ}
    (hc : ∀ ω, |F ω| ≤ c) : Integrable (fun ω => g ω * F ω) μ :=
  hg.mul_bdd hF.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hc ω)

lemma integrable_gramForm {g : E → ℝ} (hg : Integrable g μ) (b : ι → ℝ) :
    Integrable (fun ω => g ω * bhatSq B t b ω) μ :=
  integrable_mul_bdd μ hg (continuous_bhatSq B t b) fun ω => by
    rw [abs_of_nonneg (bhatSq_nonneg B t b ω)]; exact bhatSq_le B t b ω

/-- **Quadratic form of a covariance matrix**: `bᵀ Σ[g] b = ∫ g |b̂|² dμ`. -/
theorem covMat_quad {g : E → ℝ} (hg : Integrable g μ) (b : ι → ℝ) :
    b ⬝ᵥ (covMat μ B t g *ᵥ b) = gramForm μ B t g b := by
  have hint : ∀ i j, Integrable (fun ω => g ω * (b i * b j * cos (B ω (t i - t j)))) μ := by
    intro i j
    refine integrable_mul_bdd μ hg (c := |b i * b j|) (by fun_prop) fun ω => ?_
    rw [abs_mul]
    calc |b i * b j| * |cos (B ω (t i - t j))| ≤ |b i * b j| * 1 := by gcongr; exact abs_cos_le_one _
      _ = |b i * b j| := mul_one _
  unfold gramForm
  simp_rw [bhatSq_expand, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [dotProduct, mulVec, covMat]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_mul_const, ← integral_const_mul]
  congr 1; funext ω; ring

lemma covMat_apply_symm (g : E → ℝ) (i j : ι) : covMat μ B t g i j = covMat μ B t g j i := by
  show ∫ ω, g ω * cos (B ω (t i - t j)) ∂μ = ∫ ω, g ω * cos (B ω (t j - t i)) ∂μ
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← cos_neg, ← map_neg, neg_sub]

lemma covMat_symm (g : E → ℝ) : (covMat μ B t g).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by rw [star_trivial]; exact covMat_apply_symm μ B t g j i

/-- **Forms to matrices**: if `∫ g₁|b̂|² ≤ c ∫ g₂|b̂|²` for every `b`, then `c Σ[g₂] - Σ[g₁] ≥ 0`. -/
theorem covMat_posSemidef_of_form_le {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) (c : ℝ)
    (h : ∀ b : ι → ℝ, gramForm μ B t g₁ b ≤ c * gramForm μ B t g₂ b) :
    (c • covMat μ B t g₂ - covMat μ B t g₁).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun b => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, covMat_apply_symm μ B t g₂ j i,
      covMat_apply_symm μ B t g₁ j i]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, covMat_quad μ B t h₁,
      covMat_quad μ B t h₂, smul_eq_mul]
    linarith [h b]

/-- Pointwise order of densities gives order of quadratic forms. -/
theorem gramForm_mono {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) (hle : ∀ ω, g₁ ω ≤ g₂ ω)
    (b : ι → ℝ) : gramForm μ B t g₁ b ≤ gramForm μ B t g₂ b :=
  integral_mono (integrable_gramForm μ B t h₁ b) (integrable_gramForm μ B t h₂ b) fun ω =>
    mul_le_mul_of_nonneg_right (hle ω) (bhatSq_nonneg B t b ω)

/-- **`lem:far-brackets`(i), matrix order**: `g₁ ≤ g₂` pointwise gives `Σ[g₁] ≤ Σ[g₂]`, for every design. -/
theorem covMat_loewner_of_le {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ)
    (hle : ∀ ω, g₁ ω ≤ g₂ ω) : (covMat μ B t g₂ - covMat μ B t g₁).PosSemidef := by
  have := covMat_posSemidef_of_form_le μ B t h₁ h₂ 1 fun b => by
    rw [one_mul]; exact gramForm_mono μ B t h₁ h₂ hle b
  simpa using this

/-- **Operator bound** (`lem:far-brackets`(iii)): for `g ≥ 0`, `∫ g|b̂|² ≤ n (∫ g) |b|²`, i.e. `‖Σ[g]‖ ≤ n ∫ g`. -/
theorem gramForm_le_card {g : E → ℝ} (hg : Integrable g μ) (hg0 : ∀ ω, 0 ≤ g ω) (b : ι → ℝ) :
    gramForm μ B t g b ≤ Fintype.card ι * (∫ ω, g ω ∂μ) * ∑ i, b i ^ 2 := by
  unfold gramForm
  calc ∫ ω, g ω * bhatSq B t b ω ∂μ ≤ ∫ ω, g ω * (Fintype.card ι * ∑ i, b i ^ 2) ∂μ :=
        integral_mono (integrable_gramForm μ B t hg b) (hg.mul_const _) fun ω =>
          mul_le_mul_of_nonneg_left (bhatSq_le B t b ω) (hg0 ω)
    _ = Fintype.card ι * (∫ ω, g ω ∂μ) * ∑ i, b i ^ 2 := by rw [integral_mul_const]; ring

lemma gramForm_add {g₁ g₂ : E → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) (b : ι → ℝ) :
    gramForm μ B t (g₁ + g₂) b = gramForm μ B t g₁ b + gramForm μ B t g₂ b := by
  unfold gramForm
  rw [← integral_add (integrable_gramForm μ B t h₁ b) (integrable_gramForm μ B t h₂ b)]
  congr 1; funext ω; simp only [Pi.add_apply]; ring

lemma gramForm_smul {g : E → ℝ} (c : ℝ) (b : ι → ℝ) :
    gramForm μ B t (fun ω => c * g ω) b = c * gramForm μ B t g b := by
  unfold gramForm
  rw [← integral_const_mul]; congr 1; funext ω; ring

lemma gramForm_nonneg {g : E → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (b : ι → ℝ) : 0 ≤ gramForm μ B t g b :=
  integral_nonneg fun ω => mul_nonneg (hg0 ω) (bhatSq_nonneg B t b ω)

end Gram

section Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Tail of a power, in polar coordinates**: for `s > d = dim E` and `A > 0`, `ω ↦ 1_{|ω|>A} |ω|^{-s}` is integrable
and `∫_{|ω|>A} |ω|^{-s} dμ = d μ(B₁) A^{d-s}/(s-d)`. -/
theorem integral_norm_rpow_tail {s A : ℝ} (hs : (Module.finrank ℝ E : ℝ) < s) (hA : 0 < A) :
    Integrable ((fun ω : E => ‖ω‖) ⁻¹' Set.Ioi A |>.indicator fun ω => ‖ω‖ ^ (-s)) μ ∧
    ∫ ω, ((fun ω : E => ‖ω‖) ⁻¹' Set.Ioi A |>.indicator fun ω => ‖ω‖ ^ (-s)) ω ∂μ =
      Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) *
        (A ^ ((Module.finrank ℝ E : ℝ) - s) / (s - Module.finrank ℝ E)) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  set φ : ℝ → ℝ := (Set.Ioi A).indicator fun y => y ^ (-s)
  have hcomp : ((fun ω : E => ‖ω‖) ⁻¹' Set.Ioi A).indicator (fun ω => ‖ω‖ ^ (-s)) = fun ω => φ ‖ω‖ := by
    funext ω; simp only [φ, Set.indicator, Set.mem_preimage]
  have hφ : ∀ y, y ^ (d - 1) • φ y = (Set.Ioi A).indicator (fun y => y ^ ((d : ℝ) - 1 - s)) y := by
    intro y
    by_cases hy : y ∈ Set.Ioi A
    · have hy0 : 0 < y := lt_trans hA hy
      simp only [φ, Set.indicator_of_mem hy, smul_eq_mul]
      rw [← rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← rpow_add hy0]; ring_nf
    · simp [φ, Set.indicator_of_notMem hy]
  have hexp : (d : ℝ) - 1 - s < -1 := by linarith
  have hsub : Set.Ioi A ⊆ Set.Ioi (0 : ℝ) := fun y hy => lt_trans hA hy
  rw [hcomp]
  constructor
  · rw [integrable_fun_norm_addHaar μ]
    have : (fun y => y ^ (d - 1) • φ y) = (Set.Ioi A).indicator (fun y => y ^ ((d : ℝ) - 1 - s)) := funext hφ
    rw [this]
    exact ((integrableOn_Ioi_rpow_of_lt hexp hA).integrable_indicator measurableSet_Ioi).integrableOn
  · rw [integral_fun_norm_addHaar μ]
    have : (fun y => y ^ (d - 1) • φ y) = (Set.Ioi A).indicator (fun y => y ^ ((d : ℝ) - 1 - s)) := funext hφ
    rw [this, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 hsub,
      integral_Ioi_rpow_of_lt hexp hA, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    congr 2
    rw [show (d : ℝ) - 1 - s + 1 = d - s by ring]
    have : (d : ℝ) - s ≠ 0 := by linarith
    have : s - (d : ℝ) ≠ 0 := by linarith
    field_simp
    ring

end Tail

end GaussianLean
