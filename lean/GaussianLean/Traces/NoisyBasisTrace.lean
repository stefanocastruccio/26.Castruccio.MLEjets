import GaussianLean.Matrices.L2NoisyBasis
import GaussianLean.Traces.CsBasisGramDens
import GaussianLean.Traces.NoisyDesignTrace

/-!
# The trace link of the noisy whitened basis (`lem:gdhs`(a) with measurement error)

For the whitened basis `φ = noisyBasisN w x W⁻¹ s₀` of `L²(μ ⊗ count) ⊕ ℓ²(T)` (`WWᵀ = Σ₀ = Σ[w] + s₀I`, `w > 0`)
and a symbol `G = g ⊕ c` (`g` bounded measurable on the frequency space, `c` constant on the noise part):

* `chrW_noisyBasisN_add_eq_gramDensEps`: on the field part the Christoffel weight is the noisy design density,
  `Π((ω,0)) + Π((ω,1)) = k^ε_Tw(ω)` (`gramDensEps`), the analogue of `chrW_csBasis_add_eq_gramDens`;
* `trace_l2Mat_noisyBasisN`: `tr(ΠGΠ) = ∫ g dμ^ε_T + c s₀ tr(Σ₀⁻¹)`, `μ^ε_T = k^ε_T w dω`;
* `hs_l2Mat_noisyBasisN`: `‖ΠGΠ‖²_HS ≤ ∫ g² dμ^ε_T + c² s₀ tr(Σ₀⁻¹)`.

These are the trace identities of `lem:gdhs`(a) for the paper's representation `ℋ = L²(f) ⊕ ℓ²(T_n)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.L2Noisy

open MeasureTheory Matrix GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {N : ℕ} {w : V → ℝ}

/-- **The Christoffel weight of the noisy whitened basis on the field part is the noisy design density**:
`Π((ω,0)) + Π((ω,1)) = k^ε_Tw(ω)` for `WWᵀ = Σ[w] + s₀I`. -/
theorem chrW_noisyBasisN_add_eq_gramDensEps (hw : ∀ ω, 0 ≤ w ω) (x : Fin N → V) (W : Matrix (Fin N) (Fin N) ℝ)
    {s0 : ℝ} (hWW : W * Wᵀ = specCov μ x w + s0 • 1) (ω : V) :
    chrW (noisyBasisN w x W⁻¹ s0) (Sum.inl (ω, 0)) + chrW (noisyBasisN w x W⁻¹ s0) (Sum.inl (ω, 1)) =
      gramDensEps μ x w s0 ω := by
  have e : ∀ p, chrW (noisyBasisN w x W⁻¹ s0) (Sum.inl p) = chrW (csBasis w x W⁻¹) p := fun p => rfl
  rw [e, e, chrW_csBasis_add hw, gramDensEps, ← hWW, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]

lemma inv_whiten_eq {W S : Matrix (Fin N) (Fin N) ℝ} (hW : IsUnit W.det) (hWW : W * Wᵀ = S) :
    W⁻¹ * S * W⁻¹ᵀ = 1 := by
  rw [← hWW, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW, Matrix.one_mul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ hW, Matrix.transpose_one]

/-- **Trace link with measurement error**: `tr(ΠGΠ) = ∫ g dμ^ε_T + c s₀ tr(Σ₀⁻¹)` for `G = g ⊕ c`. -/
theorem trace_l2Mat_noisyBasisN (hw : ∀ ω, 0 < w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : IsUnit W.det) {s0 : ℝ} (hs0 : 0 < s0)
    (hWW : W * Wᵀ = specCov μ x w + s0 • 1) {g : V → ℝ} (hgm : Measurable g) {B : ℝ} (hg : ∀ ω, |g ω| ≤ B)
    (c : ℝ) :
    (l2Mat (noisyMeasN μ N) (noisyBasisN w x W⁻¹ s0) (Sum.elim (fun p => g p.1) fun _ => c)).trace =
      ∫ ω, g ω * gramDensEps μ x w s0 ω ∂μ + c * s0 * ((specCov μ x w + s0 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹).trace := by
  have hgw : Integrable (fun ω => g ω * w ω) μ :=
    hwi.bdd_mul (c := B) hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hg ω)
  rw [l2Mat_noisyBasisN (fun ω => (hw ω).le) hwm hgm.aestronglyMeasurable hgw x W⁻¹ hs0.le c,
    Matrix.trace_mul_cycle]
  have hinv : W⁻¹ᵀ * W⁻¹ = (specCov μ x w + s0 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
    rw [← hWW, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hinv, Matrix.mul_add, Matrix.trace_add, trace_inv_mul_specCov_eq_gramDensEps x hw s0 hgw,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  have := (hw ω).ne'
  field_simp

/-- **Hilbert–Schmidt link with measurement error**: `‖ΠGΠ‖²_HS ≤ ∫ g² dμ^ε_T + c² s₀ tr(Σ₀⁻¹)`. -/
theorem hs_l2Mat_noisyBasisN (hw : ∀ ω, 0 < w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : IsUnit W.det) {s0 : ℝ} (hs0 : 0 < s0)
    (hWW : W * Wᵀ = specCov μ x w + s0 • 1) {g : V → ℝ} (hgm : Measurable g) {B : ℝ} (hg : ∀ ω, |g ω| ≤ B)
    (c : ℝ) :
    ∑ i, ∑ l, l2Mat (noisyMeasN μ N) (noisyBasisN w x W⁻¹ s0) (Sum.elim (fun p => g p.1) fun _ => c) i l ^ 2 ≤
      ∫ ω, g ω ^ 2 * gramDensEps μ x w s0 ω ∂μ +
        c ^ 2 * s0 * ((specCov μ x w + s0 • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹).trace := by
  have hφ := l2Ortho_noisyBasisN (μ := μ) (fun ω => (hw ω).le) hwm hwi x W⁻¹ hs0.le (inv_whiten_eq hW hWW)
  have hGm : Measurable (Sum.elim (fun p : V × Fin 2 => g p.1) fun _ : ℕ => c) :=
    Measurable.sumElim (hgm.comp measurable_fst) measurable_const
  have hG : BddSymb (noisyMeasN μ N) (Sum.elim (fun p : V × Fin 2 => g p.1) fun _ : ℕ => c) (max B |c|) :=
    ⟨hGm.aestronglyMeasurable, ae_of_all _ fun z => by
      cases z with
      | inl p => exact (hg p.1).trans (le_max_left _ _)
      | inr j => exact le_max_right _ _⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg 0)
  have hg2 : ∀ ω, |g ω ^ 2| ≤ B ^ 2 := fun ω => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg ω) 2
  have hsq : (fun z => Sum.elim (fun p : V × Fin 2 => g p.1) (fun _ : ℕ => c) z ^ 2) =
      Sum.elim (fun p : V × Fin 2 => g p.1 ^ 2) fun _ : ℕ => c ^ 2 := by
    funext z; cases z <;> rfl
  have hG2 : BddSymb (noisyMeasN μ N) (fun z => Sum.elim (fun p : V × Fin 2 => g p.1) (fun _ : ℕ => c) z ^ 2)
      (max B |c| ^ 2) :=
    ⟨(hGm.pow_const 2).aestronglyMeasurable, ae_of_all _ fun z => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by
        cases z with
        | inl p => exact (hg p.1).trans (le_max_left _ _)
        | inr j => exact le_max_right _ _) 2⟩
  refine (sum_sq_l2Mat_le hφ hG).trans (le_of_eq ?_)
  rw [← trace_l2Mat hφ hG2, hsq, trace_l2Mat_noisyBasisN hw hwm hwi x W hW hs0 hWW (hgm.pow_const 2) hg2]

end GaussianLean.L2Noisy
