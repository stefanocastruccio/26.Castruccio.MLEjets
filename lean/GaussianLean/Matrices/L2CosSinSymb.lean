import GaussianLean.Matrices.L2CosSin

/-!
# Integrability of symbols against products of the whitened trigonometric basis

`integrable_symb_csBasis`: if `g w` is integrable (`w ≥ 0` measurable, `g` a.e. strongly measurable), then
`g(ω)φᵢ(ω,ε)φₗ(ω,ε)` is integrable for the whitened basis `φ = csBasis w x B`, for every coefficient matrix `B`.
(The products `φᵢφₗ` are combinations of `ψ_{x_s}ψ_{x_t}`, each dominated by `w`.) This is the side condition under
which the compression `l2Mat(Qφ, g) = Q l2Mat(φ, g) Qᵀ` holds for a symbol that need not be bounded.
-/

namespace GaussianLean.L2CosSin

open MeasureTheory Matrix GaussianLean.L2Compression
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} {w : V → ℝ} {N : ℕ}

/-- **`g φᵢ φₗ` is integrable** for the whitened basis `φ = csBasis w x B` when `g w` is integrable. -/
theorem integrable_symb_csBasis (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) {g : V → ℝ}
    (hgm : AEStronglyMeasurable g μ) (hgw : Integrable (fun ω => g ω * w ω) μ) (x : Fin N → V)
    (B : Matrix (Fin N) (Fin N) ℝ) (i l : Fin N) :
    Integrable (fun p => g p.1 * (csBasis w x B i p * csBasis w x B l p)) (csMeas μ) := by
  have hexp : (fun p : V × Fin 2 => g p.1 * (csBasis w x B i p * csBasis w x B l p)) =
      fun p => ∑ t, ∑ s, B i s * B l t * (g p.1 * (csWave w (x s) p * csWave w (x t) p)) := by
    funext p
    simp only [csBasis, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hexp]
  exact integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ =>
    (integrable_symb_csWave hw hwm hgm hgw (x s) (x t)).const_mul _

end GaussianLean.L2CosSin
