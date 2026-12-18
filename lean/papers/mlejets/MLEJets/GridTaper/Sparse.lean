import MLEJets.GridTaper.TaperLemma
import GaussianLean.Tapers.LaurentSymbol
import GaussianLean.Tapers.CubeExponentials

/-!
# Tapered exponentials IV: the Laurent symbol and sparse lattices (`gd-lem:taperc`(3), `lem:far-sparse`) (route 4)

* **Laurent symbol** (`hasSum_laurent_symbol`, the identity in the proof of `gd-lem:taperc`(3)): for a real taper `χ`
  and `Λ = (2π/L)ℤ^d`, `∑_{m∈Λ} ĉ(m) e^{i⟨m,y⟩} = L^d ∑_{p∈ℤ^d} χ(y+Lp)²`, which is `L^d χ(y)²` when only `p = 0`
  contributes (`laurent_symbol_eq`, e.g. `y ∈ Q_L` and `supp χ ⊂ Q_L°`), by dual-lattice Poisson summation.
* **Sums over separated lattice points** (`lattice_sep_sum`): for `M > d`,
  `∑_{q∈T} (1+|a q|)^{-M} ≤ C_M a^{-M}` for every finite `T ⊂ ℤ^d∖{0}`, `a > 0`.
* **Schur row sums for `lem:far-sparse`** (`far_sparse_rowsum`): for points of `C_h^δ` of the form `l = k + a q`,
  `q ∈ ℤ^d∖{0}` (distinct points of `𝒦_R`, `a = 2πR/L_χ`, and, for pseudo-covariances, `-l` with `k+l ∈ aℤ^d∖{0}`),
  `∑_l |⟨u_k,u_l⟩| ≤ C_M a^{-M} + C_M #S h^M`: the off-diagonal step of the proof of `lem:far-sparse`.

The Laurent symbol and `lattice_sep_sum` are in `GaussianLean.Tapers.LaurentSymbol` (general); this file keeps
`far_sparse_rowsum`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Schur row sums of the normalized Gram matrix on a separated set** (off-diagonal step of `lem:far-sparse`):
for `M > d` there are `C` and `h₀ > 0` with, for `h ≤ h₀`, `a > 0`, `k ∈ C_h^δ` and every finite `S ⊂ C_h^δ` whose points
are `k + a q`, `q ∈ ℤ^d∖{0}`, `∑_{l∈S} |⟨u_k,u_l⟩| ≤ C a^{-M} + C #S h^M`. -/
theorem far_sparse_rowsum {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ a : ℝ, 0 < a → ∀ k ∈ Chd h δ,
      ∀ S : Finset E, (∀ l ∈ S, l ∈ Chd h δ) → (∀ l ∈ S, ∃ q : Fin d → ℤ, q ≠ 0 ∧ l = k + a • zE q) →
        ∑ l ∈ S, ‖Pkl (F h) h χ k l‖ / Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) ≤
          C * a ^ (-M) + C * S.card * h ^ M := by
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM.le
  obtain ⟨C2, hC2, h0, hh0, hbound⟩ := taper_two hF hχ hne hδ hδ1 M hM0
  obtain ⟨C3, hC3, hsep⟩ := lattice_sep_sum hM
  refine ⟨C2 * C3 + C2, by positivity, h0, hh0, fun h hh hh0' a ha k hk S hS hSq => ?_⟩
  choose! qf hqf0 hqf using hSq
  have hinj : Set.InjOn qf S := by
    intro l hl l' hl' he
    rw [hqf l hl, hqf l' hl', he]
  have hT : (0 : Fin d → ℤ) ∉ S.image qf := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro l hl h0'; exact hqf0 l hl h0'
  have hhM : 0 ≤ h ^ M := Real.rpow_nonneg hh.le M
  calc ∑ l ∈ S, ‖Pkl (F h) h χ k l‖ / Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l)
      ≤ ∑ l ∈ S, (C2 * (1 + ‖a • zE (qf l)‖) ^ (-M) + C2 * h ^ M) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have := hbound h hh hh0' k hk l (hS l hl)
        have e : ‖k - l‖ = ‖a • zE (qf l)‖ := by
          conv_lhs => rw [hqf l hl]
          rw [sub_add_cancel_left, norm_neg]
        rwa [e] at this
    _ = C2 * ∑ q ∈ S.image qf, (1 + ‖a • zE q‖) ^ (-M) + C2 * S.card * h ^ M := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_image hinj, Finset.sum_const,
          nsmul_eq_mul]
        ring
    _ ≤ C2 * (C3 * a ^ (-M)) + C2 * S.card * h ^ M := by
        gcongr
        exact hsep a ha _ hT
    _ ≤ (C2 * C3 + C2) * a ^ (-M) + (C2 * C3 + C2) * S.card * h ^ M := by
        have ha' : 0 ≤ a ^ (-M) := Real.rpow_nonneg ha.le _
        have : 0 ≤ (S.card : ℝ) * h ^ M := by positivity
        nlinarith [mul_nonneg hC2 hC3, mul_nonneg (mul_nonneg hC2 hC3) ha',
          mul_nonneg (mul_nonneg hC2 hC3) this]

end GaussianLean.TaperGrid
