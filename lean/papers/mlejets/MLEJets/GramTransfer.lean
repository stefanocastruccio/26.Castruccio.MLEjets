import GaussianLean.Tapers.SpectralGram
import GaussianLean.Matrices.RealGram

/-!
# From the continuum Gram bound to the real hypothesis `hGt` of `tv_generic_c_full`

`gram_op_asymp` (`gd-lem:taperc`(3)) bounds the complex quadratic form of the normalized taper Gram matrix
`G̃_{kl} = gramT f χ (lat L n_k) (lat L n_l)`. If the real vectors `ũ_k` of the finite-rank setting realize
its real part (`ũ_k · ũ_l = Re G̃_{kl}`), the hypothesis `hGt` of `tv_generic_c_full` (and `tv_sum_d`)
holds with `γ̃ = L^d B²/∫χ² + η` once all frequencies satisfy `|k| ≥ ρ(η)`.
-/

namespace GaussianLean.TaperGrid

open MeasureTheory Matrix GaussianLean.Taper

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hGt_of_gram_op_asymp {f : E → ℝ} {Cf Mf : ℝ} (hf : GaussianLean.Taper.DensityRatio f Cf Mf)
    (hii : GaussianLean.Taper.SlowVar f) {χ : E → ℝ} (hχ : GaussianLean.Taper.IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    (hsupp : Function.support χ ⊆ cube a L) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {K α : Type} [Fintype K] [Fintype α] (n : K → (Fin d → ℤ)),
      Function.Injective n → (∀ k, ρ ≤ ‖lat L (n k)‖) → ∀ ut : K → α → ℝ,
      (∀ k l, ut k ⬝ᵥ ut l = (gramT f χ (lat L (n k)) (lat L (n l))).re) →
      ∀ c : K → ℝ, (∑ k, c k • ut k) ⬝ᵥ (∑ k, c k • ut k) ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * ∑ k, c k ^ 2 := by
  classical
  intro η hη
  obtain ⟨ρ, hρ⟩ := gram_op_asymp hf hii hχ hne a hL hsupp η hη
  refine ⟨ρ, fun {K α} _ _ n hn hρn ut hut c => ?_⟩
  refine GaussianLean.real_quad_le_of_complex ut _ hut (fun c => ?_) c
  set S := Finset.univ.image n
  have hS : ∀ m ∈ S, ρ ≤ ‖lat L m‖ := by
    intro m hm; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hm; exact hρn k
  let c' : (Fin d → ℤ) → ℂ := fun m => if h : ∃ k, n k = m then c h.choose else 0
  have hc' : ∀ k, c' (n k) = c k := by
    intro k
    have h : ∃ k', n k' = n k := ⟨k, rfl⟩
    simp only [c', dite_eq_left h]; rw [hn h.choose_spec]
  have := hρ S hS B hB c'
  simp only [S, Finset.sum_image (fun x _ y _ hxy => hn hxy), hc'] at this
  exact this

end GaussianLean.TaperGrid
