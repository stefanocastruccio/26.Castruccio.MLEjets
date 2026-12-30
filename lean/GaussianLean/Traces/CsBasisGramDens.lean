import GaussianLean.Matrices.L2CosSin

/-!
# The Christoffel weight of the cosine/sine whitened basis is the design density

For the whitened cosine/sine basis `φ = csBasis w x W⁻¹` of `L²(μ ⊗ count)` (`WWᵀ = Σ[w] = specCov μ x w`), the
Christoffel weight `Π(x,x) = ∑ᵢφᵢ(x)²` summed over the two components is the design density
`k_T w = w · e*Σ⁻¹e` (`gramDens`):

* `chrW_csBasis_add`: `Π((ω,0)) + Π((ω,1)) = w(ω) ∑_{st}(BᵀB)_{st}cos⟨ω,x_s − x_t⟩` for any `B`;
* `chrW_csBasis_add_eq_gramDens`: with `B = W⁻¹`, `WWᵀ = Σ[w]`, this is `gramDens μ x w ω`.

Hence the spectral measure `μ_T = D dω` of the design (`D = k_T w`) is the push-forward of `Π dν` to the frequency
space: the trace link `tr(ΠgΠ) = ∫ g dμ_T` (used in `MLEJets.Bridge.P1L2VerifyLink`). Class 1.
-/

set_option linter.unusedSectionVars false

namespace GaussianLean.L2CosSin

open MeasureTheory Matrix GaussianLean.L2Compression
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {N : ℕ} {w : V → ℝ}

lemma chrW_csBasis_eq (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (p : V × Fin 2) :
    chrW (csBasis w x B) p = ∑ s, ∑ t, (Bᵀ * B) s t * (csWave w (x s) p * csWave w (x t) p) := by
  simp only [chrW, csBasis, sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `Π((ω,0)) + Π((ω,1)) = w(ω) ∑_{st}(BᵀB)_{st}cos⟨ω,x_s − x_t⟩`. -/
theorem chrW_csBasis_add (hw : ∀ ω, 0 ≤ w ω) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (ω : V) :
    chrW (csBasis w x B) (ω, 0) + chrW (csBasis w x B) (ω, 1) =
      w ω * ∑ s, ∑ t, (Bᵀ * B) s t * Real.cos ⟪ω, x s - x t⟫_ℝ := by
  rw [chrW_csBasis_eq, chrW_csBasis_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_add, csWave_pair hw]
  ring

/-- **The Christoffel weight of the whitened basis is the design density**: for `WWᵀ = Σ[w]`,
`Π((ω,0)) + Π((ω,1)) = k_T w(ω)` (`gramDens`). -/
theorem chrW_csBasis_add_eq_gramDens (hw : ∀ ω, 0 ≤ w ω) {μ : Measure V} (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hWW : W * Wᵀ = specCov μ x w) (ω : V) :
    chrW (csBasis w x W⁻¹) (ω, 0) + chrW (csBasis w x W⁻¹) (ω, 1) = gramDens μ x w ω := by
  rw [chrW_csBasis_add hw, gramDens, ← hWW, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]

lemma gramDens_nonneg_of_whiten (hw : ∀ ω, 0 ≤ w ω) {μ : Measure V} (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hWW : W * Wᵀ = specCov μ x w) (ω : V) : 0 ≤ gramDens μ x w ω := by
  rw [← chrW_csBasis_add_eq_gramDens hw x W hWW]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end GaussianLean.L2CosSin
