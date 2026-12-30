import GaussianLean.Traces.NoisyBasisTrace

/-!
# The Hilbert–Schmidt link of the noisy whitened basis for unbounded symbols

`hs_l2Mat_noisyBasisN` (`lem:gdhs`(a) with measurement error) needs a bounded symbol. The smoothness score has a
logarithmic envelope and is unbounded; this file removes the boundedness, keeping only `g²w ∈ L¹`.

* `sum_sq_l2Mat_le_of_memLp`: Bessel for the compression, `∑ᵢₗ (∫ gφᵢφₗ)² ≤ ∫ g²Π(ω,ω)`, for any `g` with
  `gφᵢ ∈ L²` (no bound on `g`).
* `sq_csBasis_le`: `φᵢ(ω,j)² ≤ (∑ₛ|Bᵢₛ|)² w(ω)`.
* **`hs_l2Mat_noisyBasisN_L2`**: `‖ΠGΠ‖²_HS ≤ ∫ g² dμ^ε_T` for `G = g ⊕ 0`, `g` measurable with `g²w` integrable.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.L2Noisy

open MeasureTheory Matrix GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped InnerProductSpace

section General

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ}

/-- **Bessel for the compression, `L²` symbol**: `∑ᵢₗ (∫ gφᵢφₗ)² ≤ ∫ g²Π(ω,ω)` whenever every `gφᵢ ∈ L²`. -/
lemma sum_sq_l2Mat_le_of_memLp {φ : Fin k → X → ℝ} (hφ : L2Ortho ν φ) {g : X → ℝ}
    (hg : ∀ i, MemLp (fun x => g x * φ i x) 2 ν) :
    ∑ i, ∑ l, l2Mat ν φ g i l ^ 2 ≤ ∫ x, g x ^ 2 * chrW φ x ∂ν := by
  have hrow : ∀ i, ∑ l, l2Mat ν φ g i l ^ 2 ≤ ∫ x, (g x * φ i x) ^ 2 ∂ν := fun i => by
    have e : ∀ l, l2Mat ν φ g i l = ∫ x, (g x * φ i x) * φ l x ∂ν := fun l => by
      simp only [l2Mat, of_apply]; congr 1; ext x; ring
    simp_rw [e]
    exact bessel hφ (hg i)
  have hi : ∀ i, Integrable (fun x => (g x * φ i x) ^ 2) ν := fun i => (hg i).integrable_sq
  have e : (fun x => g x ^ 2 * chrW φ x) = fun x => ∑ i, (g x * φ i x) ^ 2 := by
    ext x; simp only [chrW, Finset.mul_sum, mul_pow]
  rw [e, integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_le_sum fun i _ => hrow i

end General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {N : ℕ} {w : V → ℝ}

lemma sq_csWave_le (hw : ∀ ω, 0 ≤ w ω) (x : V) (p : V × Fin 2) : csWave w x p ^ 2 ≤ w p.1 := by
  have := abs_csWave_mul_le hw x x p
  rw [abs_mul_self] at this
  simpa [sq] using this

/-- `φᵢ(ω,j)² ≤ (∑ₛ|Bᵢₛ|)² w(ω)`. -/
lemma sq_csBasis_le (hw : ∀ ω, 0 ≤ w ω) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (p : V × Fin 2) : csBasis w x B i p ^ 2 ≤ (∑ s, |B i s|) ^ 2 * w p.1 := by
  have hab : |csBasis w x B i p| ≤ (∑ s, |B i s|) * Real.sqrt (w p.1) := by
    unfold csBasis
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (sq_csWave_le hw (x s) p)
  have h0 : 0 ≤ (∑ s, |B i s|) * Real.sqrt (w p.1) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
  calc csBasis w x B i p ^ 2 = |csBasis w x B i p| ^ 2 := (sq_abs _).symm
    _ ≤ ((∑ s, |B i s|) * Real.sqrt (w p.1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
    _ = (∑ s, |B i s|) ^ 2 * w p.1 := by rw [mul_pow, Real.sq_sqrt (hw _)]

lemma measurable_csBasis (hwm : Measurable w) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    Measurable (csBasis w x B i) := by
  unfold csBasis
  exact Finset.measurable_sum _ fun s _ => (measurable_csWave hwm (x s)).const_mul _

/-- **Hilbert–Schmidt link with measurement error, unbounded symbol**: for `g` measurable with `g²w ∈ L¹`,
`‖ΠGΠ‖²_HS ≤ ∫ g² dμ^ε_T`, `G = g ⊕ 0`. -/
theorem hs_l2Mat_noisyBasisN_L2 (hw : ∀ ω, 0 < w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : IsUnit W.det) {s0 : ℝ} (hs0 : 0 < s0)
    (hWW : W * Wᵀ = specCov μ x w + s0 • 1) {g : V → ℝ} (hgm : Measurable g)
    (hg2 : Integrable (fun ω => g ω ^ 2 * w ω) μ) :
    ∑ i, ∑ l, l2Mat (noisyMeasN μ N) (noisyBasisN w x W⁻¹ s0) (Sum.elim (fun p => g p.1) fun _ => 0) i l ^ 2 ≤
      ∫ ω, g ω ^ 2 * gramDensEps μ x w s0 ω ∂μ := by
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => (hw ω).le
  have hφ := l2Ortho_noisyBasisN (μ := μ) hw0 hwm hwi x W⁻¹ hs0.le (inv_whiten_eq hW hWW)
  set B := W⁻¹
  set G : (V × Fin 2) ⊕ ℕ → ℝ := Sum.elim (fun p => g p.1) fun _ => 0
  -- `g(ω)φᵢ(ω,j)` is in `L²(μ)`
  have hcomp : ∀ i (j : Fin 2), MemLp (fun ω => g ω * csBasis w x B i (ω, j)) 2 μ := fun i j => by
    have hm : AEStronglyMeasurable (fun ω => g ω * csBasis w x B i (ω, j)) μ :=
      (hgm.mul ((measurable_csBasis hwm x B i).comp (emb j).measurable)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    refine (hg2.const_mul ((∑ s, |B i s|) ^ 2)).mono' (hm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have := sq_csBasis_le hw0 x B i (ω, j)
    calc g ω ^ 2 * csBasis w x B i (ω, j) ^ 2 ≤ g ω ^ 2 * ((∑ s, |B i s|) ^ 2 * w ω) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (∑ s, |B i s|) ^ 2 * (g ω ^ 2 * w ω) := by ring
  have hG : ∀ i, MemLp (fun z => G z * noisyBasisN w x B s0 i z) 2 (noisyMeasN μ N) := fun i => by
    refine memLp_sumMeas ?_ ?_
    · exact memLp_csMeas (hcomp i 0) (hcomp i 1)
    · simp only [G, Sum.elim_inr, zero_mul]; exact MemLp.zero
  refine (sum_sq_l2Mat_le_of_memLp hφ hG).trans (le_of_eq ?_)
  -- `∫ G² Π = ∫ g²(Π(·,0) + Π(·,1)) dμ = ∫ g² k^ε_T w dμ`
  have hint : ∀ j : Fin 2, Integrable (fun ω => g ω ^ 2 * chrW (noisyBasisN w x B s0) (Sum.inl (ω, j))) μ :=
    fun j => by
      have e : (fun ω => g ω ^ 2 * chrW (noisyBasisN w x B s0) (Sum.inl (ω, j))) =
          fun ω => ∑ i, (g ω * csBasis w x B i (ω, j)) ^ 2 := by
        funext ω; simp only [chrW, Finset.mul_sum, mul_pow]; rfl
      rw [e]
      exact integrable_finsetSum _ fun i _ => (hcomp i j).integrable_sq
  have hinl : Integrable (fun p : V × Fin 2 => G (Sum.inl p) ^ 2 * chrW (noisyBasisN w x B s0) (Sum.inl p))
      (csMeas μ) := integrable_csMeas (hint 0) (hint 1)
  have hinr : Integrable (fun j : ℕ => G (Sum.inr j) ^ 2 * chrW (noisyBasisN w x B s0) (Sum.inr j))
      (natMeas N) := integrable_natMeas _
  rw [noisyMeasN, integral_sumMeas (f := fun z => G z ^ 2 * chrW (noisyBasisN w x B s0) z) hinl hinr,
    integral_csMeas (f := fun p => G (Sum.inl p) ^ 2 * chrW (noisyBasisN w x B s0) (Sum.inl p)) (hint 0) (hint 1)]
  simp only [G, Sum.elim_inr, Sum.elim_inl, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    integral_zero, add_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← mul_add, chrW_noisyBasisN_add_eq_gramDensEps hw0 x W hWW ω]

end GaussianLean.L2Noisy
