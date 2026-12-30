import MLEJets.NlBetaInfo

/-!
# `ass:nlbeta`(ii) and (iv): statements, and the two-function Gram bound used for Matérn

Paper: `supp/part2.tex`, `ass:nlbeta`(ii), (iv) and the Matérn verification after it:

> "(ii) […] the normalised Gram matrix of `1`, `s_β^{(K)}` and the `s_a` in `L²({1≤|ω|≤K})` has eigenvalues bounded
> away from zero as `K → ∞`. […] after `ω = Kξ`, `1` and `log(K/|ω|)` are fixed linearly independent functions on
> the unit ball, giving (ii) for `d ≤ 3`."

* `AssNlBetaNondeg`: `ass:nlbeta`(ii) as a predicate on a `K`-indexed family of functions: eventually in `K`,
  `cΣᵢyᵢ²∫_{S_K}φᵢ² ≤ ∫_{S_K}(Σᵢyᵢφᵢ)²`.
* `AssNlBetaIdent`: `ass:nlbeta`(iv) as a predicate on a family of density ratios and a quadratic form `Q^{(K)}`.
* **`two_gram_lower`**: if `X² ≤ (1−c)²AB`, `A, B ≥ 0`, `0 ≤ c ≤ 1`, then
  `x²A + 2xyX + y²B ≥ c(x²A + y²B)`. With `A = ‖f‖²`, `B = ‖g‖²`, `X = ⟨f,g⟩`, this is the step "the normalised
  correlation is bounded away from one, so the normalised Gram matrix has eigenvalues `≥ c`" of the Matérn
  verification of (ii) and (iv).
* **`assNlBetaNondeg_two`**: `AssNlBetaNondeg` for two square-integrable functions whose normalised correlation is
  eventually at most `1 − c`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set

/-- **`ass:nlbeta`(ii)** (nondegeneracy of the normalised Gram matrix): for the functions `φ K i` on the sets
`S K` (the paper: `1`, `s_β^{(K)}`, `s_a` on `{1 ≤ |ω| ≤ K}`), eventually in `K`,
`cΣᵢyᵢ²∫_{S_K}φᵢ² ≤ ∫_{S_K}(Σᵢyᵢφᵢ)²`. -/
def AssNlBetaNondeg {d : ℕ} {ι : Type*} [Fintype ι] (S : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (φ : ℝ → ι → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ c K₀ : ℝ, 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ y : ι → ℝ,
    c * ∑ i, y i ^ 2 * ∫ ω in S K, φ K i ω ^ 2 ≤ ∫ ω in S K, (∑ i, y i * φ K i ω) ^ 2

/-- **`ass:nlbeta`(iv)** (identifiability near the truth): for every `C₀` there are `c, C₁ > 0` such that, for large
`K` and `ϑ ∈ Θ` with `|β − β₀| ≤ C₀/log K`, `∫_{|ω|≤K}(f_ϑ/f_{ϑ₀} − 1)² ≥ cQ^{(K)}(ϑ) − C₁`. -/
def AssNlBetaIdent {d : ℕ} {Θt : Type*} (ratio : Θt → EuclideanSpace ℝ (Fin d) → ℝ) (β : Θt → ℝ) (ϑ₀ : Θt)
    (Θ : Set Θt) (Q : ℝ → Θt → ℝ) : Prop :=
  ∀ C₀ : ℝ, ∃ c C₁ K₀ : ℝ, 0 < c ∧ ∀ K : ℝ, K₀ ≤ K → ∀ ϑ ∈ Θ, |β ϑ - β ϑ₀| ≤ C₀ / Real.log K →
    c * Q K ϑ - C₁ ≤ ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ‖ω‖ ≤ K}, (ratio ϑ ω - 1) ^ 2

/-- **Two-function Gram bound**: `X² ≤ (1−c)²AB` gives `x²A + 2xyX + y²B ≥ c(x²A + y²B)`. -/
theorem two_gram_lower {A B X c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hX : X ^ 2 ≤ (1 - c) ^ 2 * (A * B)) (x y : ℝ) :
    c * (x ^ 2 * A + y ^ 2 * B) ≤ x ^ 2 * A + 2 * x * y * X + y ^ 2 * B := by
  set S := x ^ 2 * A + y ^ 2 * B
  have hS : 0 ≤ S := by positivity
  have hamgm : 4 * (x ^ 2 * A) * (y ^ 2 * B) ≤ S ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2 * A - y ^ 2 * B)]
  have hsq : (2 * x * y * X) ^ 2 ≤ ((1 - c) * S) ^ 2 := by
    calc (2 * x * y * X) ^ 2 = 4 * x ^ 2 * y ^ 2 * X ^ 2 := by ring
      _ ≤ 4 * x ^ 2 * y ^ 2 * ((1 - c) ^ 2 * (A * B)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (1 - c) ^ 2 * (4 * (x ^ 2 * A) * (y ^ 2 * B)) := by ring
      _ ≤ (1 - c) ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)
      _ = ((1 - c) * S) ^ 2 := by ring
  have h1c : 0 ≤ (1 - c) * S := mul_nonneg (by linarith) hS
  have habs := abs_le_of_sq_le_sq' hsq h1c
  nlinarith [habs.1]

/-- **`ass:nlbeta`(ii) for two functions from a correlation bound**: if `f_K, g_K` are square integrable on `S_K`
and eventually `(∫fg)² ≤ (1−c)²∫f²∫g²`, then the normalised Gram matrix of `f_K, g_K` has eigenvalues `≥ c`. -/
theorem assNlBetaNondeg_two {d : ℕ} (S : ℝ → Set (EuclideanSpace ℝ (Fin d)))
    (f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) {c K₀ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hf : ∀ K, K₀ ≤ K → MemLp (f K) 2 (volume.restrict (S K)))
    (hg : ∀ K, K₀ ≤ K → MemLp (g K) 2 (volume.restrict (S K)))
    (hcorr : ∀ K, K₀ ≤ K → (∫ ω in S K, f K ω * g K ω) ^ 2 ≤
      (1 - c) ^ 2 * ((∫ ω in S K, f K ω ^ 2) * ∫ ω in S K, g K ω ^ 2)) :
    AssNlBetaNondeg S (fun K (i : Fin 2) => ![f K, g K] i) := by
  refine ⟨c, K₀, hc0, fun K hK y => ?_⟩
  have hf2 := (hf K hK).integrable_sq
  have hg2 := (hg K hK).integrable_sq
  have hfg : Integrable (fun ω => f K ω * g K ω) (volume.restrict (S K)) := (hf K hK).integrable_mul (hg K hK)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hexp : (fun ω => (y 0 * f K ω + y 1 * g K ω) ^ 2) =
      fun ω => y 0 ^ 2 * f K ω ^ 2 + 2 * y 0 * y 1 * (f K ω * g K ω) + y 1 ^ 2 * g K ω ^ 2 := by
    funext ω; ring
  rw [hexp, integral_add (by exact (hf2.const_mul _).add (hfg.const_mul _)) (hg2.const_mul _),
    integral_add (hf2.const_mul _) (hfg.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  have := two_gram_lower (integral_nonneg fun ω => sq_nonneg (f K ω))
    (integral_nonneg fun ω => sq_nonneg (g K ω)) hc0.le hc1 (hcorr K hK) (y 0) (y 1)
  linarith

end MLEJets.NlBeta
