import GaussianLean.Traces.Projections

/-!
# Compressions of multiplication operators (`lem:gdhs`(a)) and restricted norms (`lem:tr-sigma`)

**Matrix form of `lem:gdhs`(a).** A multiplication operator `G = g ⊕ cI` acts diagonally; in matrix form it is
`diagonal d` on `ℝ^ι`, and in block form `diagonal (Sum.elim g (fun _ => c))` on `ℝ^α ⊕ ℝ^β` (field block `α`, noise block `β`).
The spectral measure of the design is the diagonal of `Π`: `μ{a} = Π_{aa}` (`a ∈ α`), the discrete form of
`dμ = Π(ω,ω) dω`, `k f₀ = Π(ω, ω)` (eq. `christoffel`), and `∑_{b∈β} Π_{bb} = σ_ε² tr(Σ₀⁻¹) ≤ tr Π = n` is the noise part.
Then
* `‖Π G Π‖_op ≤ max{‖g‖_∞, |c|}`;
* `‖Π G Π‖²_HS = tr((ΠGΠ)²) ≤ ∑ g_a² μ{a} + c² ∑_b Π_bb ≤ ∑ g_a² μ{a} + c² n`;
* `tr(Π |G| Π) = ∑ |g_a| μ{a} + |c| ∑_b Π_bb`; without noise `tr(Π g Π) = ∑ g_a μ{a}`.

**`lem:tr-sigma`, first part**, at the level of the measure: for `w = (w₁, w₂) ∈ V` of norm `≤ 1`
(`∫ |w₁|² f₀ + ‖w₂‖² ≤ 1`) with `|w₁(ω)|² ≤ ϰ`, `‖G w‖² = ∫ g² |w₁|² f₀ + c² ‖w₂‖² ≤ sup_{|ω| ≤ A} g² + c² + ϰ ∫_{|ω| > A} g² f₀`.
It is stated for any measure `ν` (`ν = f₀ dω`) and any measurable set `S` (`S = {|ω| ≤ A}`), with `ℝ≥0∞`-valued integrands.
-/

namespace GaussianLean

open Matrix

section Compressions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `tr(Π X Π) = tr(Π X)` for an idempotent `Π`. -/
lemma trace_proj_sandwich (P X : Matrix ι ι ℝ) (hP : P * P = P) : (P * X * P).trace = (P * X).trace :=
  (trace_mul_proj P X hP).symm

/-- `tr(Π diag(d)) = ∑ dᵢ Πᵢᵢ`. -/
lemma trace_proj_diagonal (P : Matrix ι ι ℝ) (d : ι → ℝ) : (P * diagonal d).trace = ∑ i, d i * P i i := by
  simp [Matrix.trace, Matrix.mul_diagonal, mul_comm]

/-- **`lem:gdhs`(a), trace.** `tr(Π diag(d) Π) = ∑ dᵢ Πᵢᵢ = ∫ g dμ`. -/
theorem gdhs_trace (P : Matrix ι ι ℝ) (hP : P * P = P) (d : ι → ℝ) :
    (P * diagonal d * P).trace = ∑ i, d i * P i i := by
  rw [trace_proj_sandwich P _ hP, trace_proj_diagonal]

/-- The diagonal of an orthogonal projection is nonnegative (`μ ≥ 0`). -/
lemma proj_diag_nonneg (P : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (i : ι) : 0 ≤ P i i := by
  have : P i i = ∑ k, P k i * P k i := by
    conv_lhs => rw [← hP]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show P i k = Pᵀ k i from rfl, hPt]
  rw [this]; exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- **`lem:gdhs`(a), Hilbert–Schmidt norm.** `‖Π diag(d) Π‖²_HS = tr((ΠGΠ)²) ≤ ∑ dᵢ² Πᵢᵢ = ‖GΠ‖²_HS`. -/
theorem gdhs_hs (P : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (d : ι → ℝ) :
    ((P * diagonal d * P) * (P * diagonal d * P)).trace ≤ ∑ i, d i ^ 2 * P i i := by
  have hDt : (diagonal d)ᵀ = diagonal d := diagonal_transpose d
  set D : Matrix ι ι ℝ := diagonal d
  have e : ((P * D * P) * (P * D * P)).trace = (P * D * P * D).trace := by
    calc ((P * D * P) * (P * D * P)).trace = (P * D * (P * P) * D * P).trace := by
          simp only [Matrix.mul_assoc]
      _ = (P * D * P * D * P).trace := by rw [hP]
      _ = (P * (P * D * P * D)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((P * P) * D * P * D).trace := by simp only [Matrix.mul_assoc]
      _ = (P * D * P * D).trace := by rw [hP]
  rw [e]
  refine (trace_proj_mul_le P D hP hPt hDt).trans (le_of_eq ?_)
  rw [Matrix.mul_assoc, diagonal_mul_diagonal, trace_proj_diagonal]
  simp [sq]

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **`lem:gdhs`(a), trace, block form.** For `G = g ⊕ cI`, `tr(Π G Π) = ∑ g_a μ{a} + c ∑_b Π_bb`; with `|g|, |c|`
this is `tr(Π|G|Π) = ∫|g| dμ + |c| σ_ε² tr(Σ₀⁻¹)`. -/
theorem gdhs_trace_blocks (P : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : P * P = P) (g : α → ℝ) (c : ℝ) :
    (P * diagonal (Sum.elim g fun _ => c) * P).trace =
      ∑ a, g a * P (Sum.inl a) (Sum.inl a) + c * ∑ b, P (Sum.inr b) (Sum.inr b) := by
  rw [gdhs_trace P hP, Fintype.sum_sum_type, Finset.mul_sum]
  simp

/-- **`lem:gdhs`(a), Hilbert–Schmidt norm, block form.** `‖Π(g ⊕ cI)Π‖²_HS ≤ ∫ g² dμ + c² ∑_b Π_bb ≤ ∫ g² dμ + c² n`. -/
theorem gdhs_hs_blocks (P : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (g : α → ℝ) (c : ℝ) :
    ((P * diagonal (Sum.elim g fun _ => c) * P) * (P * diagonal (Sum.elim g fun _ => c) * P)).trace ≤
      ∑ a, g a ^ 2 * P (Sum.inl a) (Sum.inl a) + c ^ 2 * ∑ b, P (Sum.inr b) (Sum.inr b) ∧
    ∑ a, g a ^ 2 * P (Sum.inl a) (Sum.inl a) + c ^ 2 * ∑ b, P (Sum.inr b) (Sum.inr b) ≤
      ∑ a, g a ^ 2 * P (Sum.inl a) (Sum.inl a) + c ^ 2 * P.trace := by
  constructor
  · refine (gdhs_hs P hP hPt _).trans (le_of_eq ?_)
    rw [Fintype.sum_sum_type, Finset.mul_sum]; simp
  · have hb : ∑ b, P (Sum.inr b) (Sum.inr b) ≤ P.trace := by
      unfold Matrix.trace
      rw [Fintype.sum_sum_type]
      have := Finset.sum_nonneg fun a (_ : a ∈ (Finset.univ : Finset α)) => proj_diag_nonneg P hP hPt (Sum.inl a)
      simp only [Matrix.diag]; linarith
    nlinarith [sq_nonneg c]

open scoped Matrix.Norms.L2Operator

/-- An orthogonal projection has operator norm at most one. -/
lemma l2_opNorm_proj_le_one {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ)
    (hP : P * P = P) (hPt : Pᵀ = P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hPt, hP] at h
  have := norm_nonneg P
  nlinarith

/-- **`lem:gdhs`(a), operator norm.** `‖Π diag(d) Π‖_op ≤ m` when all `|dᵢ| ≤ m`. -/
theorem gdhs_op (P : Matrix ι ι ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (d : ι → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hd : ∀ i, |d i| ≤ m) : ‖P * diagonal d * P‖ ≤ m := by
  have h1 := l2_opNorm_proj_le_one P hP hPt
  have h2 : ‖(diagonal d : Matrix ι ι ℝ)‖ ≤ m := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hm).mpr fun i => by simpa [Real.norm_eq_abs] using hd i
  calc ‖P * diagonal d * P‖ ≤ ‖P * diagonal d‖ * ‖P‖ := l2_opNorm_mul _ _
    _ ≤ (‖P‖ * ‖(diagonal d : Matrix ι ι ℝ)‖) * ‖P‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ (1 * m) * 1 := by gcongr
    _ = m := by ring

/-- **`lem:gdhs`(a), operator norm, block form.** `‖Π(g ⊕ cI)Π‖_op ≤ max{‖g‖_∞, |c|}`. -/
theorem gdhs_op_blocks (P : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hP : P * P = P) (hPt : Pᵀ = P) (g : α → ℝ) (c : ℝ) :
    ‖P * diagonal (Sum.elim g fun _ => c) * P‖ ≤ max (⨆ a, |g a|) |c| := by
  refine gdhs_op P hP hPt _ _ (le_max_of_le_right (abs_nonneg c)) fun i => ?_
  rcases i with a | b
  · show |g a| ≤ _
    exact le_max_of_le_left (le_ciSup (f := fun a => |g a|) (Set.finite_range _).bddAbove a)
  · exact le_max_right _ _

end Compressions

section RestrictedNorm

open MeasureTheory
open scoped ENNReal

/-- **`lem:tr-sigma`, first part.** Let `ν = f₀ dω`, `S = {|ω| ≤ A}`, `a = |w₁|²` and `g2 = g²` (with values in `[0, ∞]`),
`s = ‖w₂‖²`. If `∫ a dν + s ≤ 1` (`‖w‖ ≤ 1`), `a ≤ ϰ` pointwise (the Christoffel bound) and `g2 ≤ M` on `S`, then
`‖G w‖² = ∫ g2 · a dν + c² s ≤ M + c² + ϰ ∫_{Sᶜ} g2 dν`. Taking the supremum over `w` gives
`σ(G)² ≤ sup_{|ω|≤A} g² + c² + ϰ ∫_{|ω|>A} g² f₀`. -/
theorem restricted_norm_le {X : Type*} [MeasurableSpace X] (ν : Measure X) (S : Set X) (hS : MeasurableSet S)
    (g2 a : X → ℝ≥0∞) (hg2 : Measurable g2) (ha : Measurable a) (M κ c2 s : ℝ≥0∞)
    (hgS : ∀ x ∈ S, g2 x ≤ M) (haκ : ∀ x, a x ≤ κ) (hw : ∫⁻ x, a x ∂ν + s ≤ 1) :
    ∫⁻ x, g2 x * a x ∂ν + c2 * s ≤ M + c2 + κ * ∫⁻ x in Sᶜ, g2 x ∂ν := by
  have ha1 : ∫⁻ x, a x ∂ν ≤ 1 := le_trans le_self_add hw
  have hs1 : s ≤ 1 := le_trans le_add_self hw
  rw [← lintegral_add_compl (fun x => g2 x * a x) hS]
  have hin : ∫⁻ x in S, g2 x * a x ∂ν ≤ M := by
    calc ∫⁻ x in S, g2 x * a x ∂ν ≤ ∫⁻ x in S, M * a x ∂ν :=
          lintegral_mono_ae ((ae_restrict_iff' hS).mpr (ae_of_all _ fun x hx => by gcongr; exact hgS x hx))
      _ = M * ∫⁻ x in S, a x ∂ν := lintegral_const_mul M ha
      _ ≤ M * ∫⁻ x, a x ∂ν := mul_le_mul_right (setLIntegral_le_lintegral S a) M
      _ ≤ M * 1 := by gcongr
      _ = M := mul_one M
  have hout : ∫⁻ x in Sᶜ, g2 x * a x ∂ν ≤ κ * ∫⁻ x in Sᶜ, g2 x ∂ν := by
    calc ∫⁻ x in Sᶜ, g2 x * a x ∂ν ≤ ∫⁻ x in Sᶜ, g2 x * κ ∂ν := lintegral_mono fun x => by gcongr; exact haκ x
      _ = (∫⁻ x in Sᶜ, g2 x ∂ν) * κ := lintegral_mul_const κ hg2
      _ = κ * ∫⁻ x in Sᶜ, g2 x ∂ν := mul_comm _ _
  have hc : c2 * s ≤ c2 := by
    calc c2 * s ≤ c2 * 1 := by gcongr
      _ = c2 := mul_one c2
  calc ∫⁻ x in S, g2 x * a x ∂ν + ∫⁻ x in Sᶜ, g2 x * a x ∂ν + c2 * s
      ≤ M + κ * ∫⁻ x in Sᶜ, g2 x ∂ν + c2 := add_le_add (add_le_add hin hout) hc
    _ = M + c2 + κ * ∫⁻ x in Sᶜ, g2 x ∂ν := by ring

end RestrictedNorm

end GaussianLean
