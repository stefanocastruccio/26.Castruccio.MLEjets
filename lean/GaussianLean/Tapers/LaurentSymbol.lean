import GaussianLean.Tapers.GridAliasing
import GaussianLean.Tapers.CubeExponentials

/-!
# Laurent symbol of a taper and sums over separated lattice points

Moved from `MLEJets.GridTaper.Sparse` (general part):
* **Laurent symbol** (`hasSum_laurent_symbol`): for a real taper `χ` and `Λ = (2π/L)ℤ^d`,
  `∑_{m∈Λ} ĉ(m) e^{i⟨m,y⟩} = L^d ∑_{p∈ℤ^d} χ(y+Lp)²`, which is `L^d χ(y)²` when only `p = 0` contributes
  (`laurent_symbol_eq`), by dual-lattice Poisson summation;
* `lattice_sep_sum`: `∑_{q∈T} (1+|aq|)^{-M} ≤ C_M a^{-M}` for finite `T ⊂ ℤ^d∖{0}`, `M > d`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma lat_eq (L : ℝ) (n : Fin d → ℤ) : lat L n = (2 * π / L) • zE n := by
  ext i; simp [lat, zE]

/-- `ĉ(m) = 𝓕(χ²)(-m)`. -/
lemma chat_eq_angFT (χ : E → ℝ) (m : E) : chat χ m = angFT (cplx fun x => χ x ^ 2) (-m) := by
  unfold chat angFT
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [cplx, inner_neg_right, Complex.ofReal_neg, neg_mul]
  ring

lemma _root_.GaussianLean.Taper.IsTaper.sq {χ : E → ℝ} (hχ : IsTaper χ) : IsTaper fun x => χ x ^ 2 := by
  have e : (fun x => χ x ^ 2) = fun x => χ x * χ x := by funext x; ring
  rw [e]
  exact ⟨hχ.smooth.mul hχ.smooth, hχ.compact.mul_left (f' := χ)⟩

/-- **Laurent symbol** (`gd-lem:taperc`(3)): `∑_{n∈ℤ^d} ĉ((2π/L)n) e^{i⟨(2π/L)n,y⟩} = L^d ∑_p χ(y+Lp)²`. -/
theorem hasSum_laurent_symbol {χ : E → ℝ} (hχ : IsTaper χ) {L : ℝ} (hL : 0 < L) (y : E) :
    HasSum (fun n : Fin d → ℤ => chat χ (lat L n) * Complex.exp ((((⟪lat L n, y⟫ : ℝ)) : ℂ) * I))
      ((L ^ d : ℝ) * ∑' p : Fin d → ℤ, ((χ (y + L • zE p) ^ 2 : ℝ) : ℂ)) := by
  have hg := hχ.sq.cplx
  have hN : (Fintype.card (Fin d) : ℝ) < d + 1 := by rw [card_fin_d]; linarith
  have hP := hasSum_poisson_dual hg.smooth.continuous hN (hg.decay_self (by positivity))
    (hg.decay_FT _) hL y
  simp only [Fintype.card_fin] at hP
  convert hP using 1
  · funext n
    rw [chat_eq_angFT, lat_eq]
  · simp [cplx]

/-- If only `p = 0` contributes (`χ(y+Lp) = 0` for `p ≠ 0`), the symbol is `L^d χ(y)²`. -/
theorem laurent_symbol_eq {χ : E → ℝ} (hχ : IsTaper χ) {L : ℝ} (hL : 0 < L) (y : E)
    (hy : ∀ p : Fin d → ℤ, p ≠ 0 → χ (y + L • zE p) = 0) :
    ∑' n : Fin d → ℤ, chat χ (lat L n) * Complex.exp ((((⟪lat L n, y⟫ : ℝ)) : ℂ) * I) =
      ((L ^ d * χ y ^ 2 : ℝ) : ℂ) := by
  rw [(hasSum_laurent_symbol hχ hL y).tsum_eq]
  rw [tsum_eq_single 0 (fun p hp => by simp [hy p hp])]
  have hz : zE (0 : Fin d → ℤ) = (0 : E) := by ext i; simp [zE]
  simp [hz]

/-! ### Separated lattice points -/

/-- `∑_{q∈T} (1+|aq|)^{-M} ≤ C_M a^{-M}` for finite `T ⊂ ℤ^d∖{0}`, `M > d`. -/
theorem lattice_sep_sum {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ T : Finset (Fin d → ℤ), (0 : Fin d → ℤ) ∉ T →
      ∑ q ∈ T, (1 + ‖a • zE q‖) ^ (-M) ≤ C * a ^ (-M) := by
  have hN : (Fintype.card (Fin d) : ℝ) < M := by rw [card_fin_d]; exact hM
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM.le
  have hS := summable_one_add_norm_zvec (ι := Fin d) hN
  set S := ∑' q : Fin d → ℤ, (1 + ‖zvec q‖) ^ (-M)
  refine ⟨(2 : ℝ) ^ M * S, by
    have : 0 ≤ S := tsum_nonneg fun q => (Real.rpow_pos_of_pos (one_add_norm_pos' _) _).le
    positivity, fun a ha T hT => ?_⟩
  have hterm : ∀ q ∈ T, (1 + ‖a • zE q‖) ^ (-M) ≤ (2 : ℝ) ^ M * a ^ (-M) * (1 + ‖zvec q‖) ^ (-M) := by
    intro q hq
    have hq0 : q ≠ 0 := fun h => hT (h ▸ hq)
    have h1 := one_le_norm_zvec hq0
    have h2 : ‖zvec q‖ ≤ ‖(zE q : E)‖ := norm_le_norm_toLp (zvec q)
    have hlow : a / 2 * (1 + ‖zvec q‖) ≤ 1 + ‖a • zE q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      nlinarith
    calc (1 + ‖a • zE q‖) ^ (-M) ≤ (a / 2 * (1 + ‖zvec q‖)) ^ (-M) :=
          decay_rpow_mono (by have := one_add_norm_pos' (zvec q); positivity) hlow hM0
      _ = (2 : ℝ) ^ M * a ^ (-M) * (1 + ‖zvec q‖) ^ (-M) := by
          rw [Real.mul_rpow (by positivity) (one_add_norm_pos' _).le, Real.div_rpow ha.le (by norm_num),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
          ring
  calc ∑ q ∈ T, (1 + ‖a • zE q‖) ^ (-M) ≤ ∑ q ∈ T, (2 : ℝ) ^ M * a ^ (-M) * (1 + ‖zvec q‖) ^ (-M) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ M * a ^ (-M) * ∑ q ∈ T, (1 + ‖zvec q‖) ^ (-M) := by rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ M * a ^ (-M) * S := by
        gcongr
        exact hS.sum_le_tsum T fun q _ => (Real.rpow_pos_of_pos (one_add_norm_pos' _) _).le
    _ = (2 : ℝ) ^ M * S * a ^ (-M) := by ring

end GaussianLean.TaperGrid
