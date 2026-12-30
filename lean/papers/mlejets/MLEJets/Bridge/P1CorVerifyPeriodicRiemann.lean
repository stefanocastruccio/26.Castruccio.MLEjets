import MLEJets.Bridge.P1CorVerifyPeriodicRatesDiag
import GaussianLean.Fourier.Tiling

/-!
# `cor:verify`(b), periodic designs, part 53: towards the Riemann sum of the taper bound

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound*: "the lattice sum is compared with
`∫tr𝔅²` as in Lemma `lem:tv-gridsum`".

* `lat_eq_lcPt`: the block frequencies `k_m = (2π/L)m` are the points of `GaussianLean.latticeCell`;
* **`lattice_sum_ge_integral_lat`**: from `lattice_sum_comparison_cells`,
  `∫_ΩF − (2π/L)^d(ρΣ_SG_m + Σ_BF_m) ≤ (2π/L)^dΣ_{m∈S}F(k_m)` (the form used after
  `taperCols_info_ge_rate_diag_trI` with `F = trI_h(f,g,g)`);
* **`abs_quad_Gp_sub_le`**: additive slow variation of `G'_h[g]`: if `|g(ω_q) − g(κ_q)| ≤ ε f(κ_q)` for every alias,
  `|Re(y^*G'_h[g](ω)y) − Re(y^*G'_h[g](κ)y)| ≤ ε Re(y^*G'_h[f](κ)y)` (with `quad_Gp_le`, the input of the
  oscillation bound of `trI` on a lattice cell).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Set Metric GaussianLean GaussianLean.Taper Matrix

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

omit P in
lemma lat_eq_lcPt (L : ℝ) (m : Fin d → ℤ) : lat L m = lcPt d (2 * Real.pi / L) m := rfl

omit P in
/-- **Riemann lower bound at the block frequencies** (`a = 2π/L`, cells `latticeCell`, half-diagonal
`ρ = a√d/2`), under the hypotheses of `lattice_sum_comparison_cells`. -/
theorem lattice_sum_ge_integral_lat {L : ℝ} (hL : 0 < L) {Ω : Set E} (hΩ : MeasurableSet Ω)
    (S B : Finset (Fin d → ℤ))
    (hS_in : ∀ m, closedBall (lat L m) (2 * Real.pi / L * √d / 2) ⊆ Ω → m ∈ S)
    (hS_out : ∀ m ∈ S, (closedBall (lat L m) (2 * Real.pi / L * √d / 2) ∩ closure Ω).Nonempty)
    (hB : ∀ m, (closedBall (lat L m) (2 * Real.pi / L * √d / 2) ∩ frontier Ω).Nonempty → m ∈ B)
    {F : E → ℝ} {W : Set E} (hF : IntegrableOn F W) (hΩW : Ω ⊆ W)
    (hSW : ∀ m ∈ S, latticeCell d (2 * Real.pi / L) m ⊆ W) (hBW : ∀ m ∈ B, latticeCell d (2 * Real.pi / L) m ⊆ W)
    (G Fs : (Fin d → ℤ) → ℝ)
    (hG : ∀ m ∈ S, ∀ ω ∈ latticeCell d (2 * Real.pi / L) m,
      |F ω - F (lat L m)| ≤ (2 * Real.pi / L * √d / 2) * G m)
    (hFs : ∀ m ∈ B, ∀ ω ∈ latticeCell d (2 * Real.pi / L) m, |F ω| ≤ Fs m) :
    (∫ ω in Ω, F ω) - (2 * Real.pi / L) ^ d * ((2 * Real.pi / L * √d / 2) * ∑ m ∈ S, G m + ∑ m ∈ B, Fs m) ≤
      (2 * Real.pi / L) ^ d * ∑ m ∈ S, F (lat L m) := by
  have ha : 0 < 2 * Real.pi / L := by positivity
  have h := lattice_sum_comparison_cells ha hΩ S B hS_in hS_out hB hF hΩW hSW hBW G Fs hG hFs
  have h1 := (abs_le.1 h).1
  have hpos : 0 < (2 * Real.pi / L) ^ d := by positivity
  have e : (2 * Real.pi / L) ^ d * ((2 * Real.pi / L) ^ d)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [mul_sub, ← mul_assoc, e, one_mul] at h2
  simp only [lat_eq_lcPt]
  linarith

/-- **Additive slow variation of `G'_h[g]`**: if `|g(ω_q) − g(κ_q)| ≤ ε f(κ_q)` for every alias `q`, then
`|Re(y^*G'_h[g](ω)y) − Re(y^*G'_h[g](κ)y)| ≤ ε·Re(y^*G'_h[f](κ)y)`. -/
theorem abs_quad_Gp_sub_le {h ε : ℝ} (hh : h ≠ 0) {f g : (Fin d → ℝ) → ℝ} {ω κ : Fin d → ℝ}
    (hgω : Summable fun k => g (P.als h ω k)) (hgκ : Summable fun k => g (P.als h κ k))
    (hfκ : Summable fun k => f (P.als h κ k))
    (hle : ∀ k, |g (P.als h ω k) - g (P.als h κ k)| ≤ ε * f (P.als h κ k)) (y : Fin p → ℂ) :
    |(star y ⬝ᵥ (P.Gp h g ω *ᵥ y)).re - (star y ⬝ᵥ (P.Gp h g κ *ᵥ y)).re| ≤
      ε * (star y ⬝ᵥ (P.Gp h f κ *ᵥ y)).re := by
  rw [P.quad_Gp hh hgω, P.quad_Gp hh hgκ, P.quad_Gp hh hfκ, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_re, ← tsum_mul_left]
  have hs1 : Summable fun k => g (P.als h ω k) * Complex.normSq (P.uq k y) := by
    simpa only [P.zq_Dph hh] using P.summable_quad hgω (P.Dph h ω *ᵥ y)
  have hs2 : Summable fun k => g (P.als h κ k) * Complex.normSq (P.uq k y) := by
    simpa only [P.zq_Dph hh] using P.summable_quad hgκ (P.Dph h κ *ᵥ y)
  have hs3 : Summable fun k => ε * (f (P.als h κ k) * Complex.normSq (P.uq k y)) := by
    have := P.summable_quad hfκ (P.Dph h κ *ᵥ y)
    simp only [P.zq_Dph hh] at this
    exact this.mul_left ε
  rw [← hs1.tsum_sub hs2, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs3.hasSum fun k => ?_
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle k) (Complex.normSq_nonneg _)

end MLEJets.Periodic.PerPattern
