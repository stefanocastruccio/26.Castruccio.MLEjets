import GaussianLean.Covering.BallCountSchur
import GaussianLean.Covering.RadialShiftLimit

/-!
# `prop:density`(a): the Schur step (named input `hSchur` of `P2_density_upper`)

Paper: `supp/part2.tex`, proof of `prop:density`(a), paragraph "A smaller stationary noise", with `eq:pd-balls`.
The stationary noise matrix is `(Σ_e)_{jk} = (1-δ)λ₊Ω^dκ(Ω|t_j-t_k|)`, `κ` the radial profile of the Matérn
covariance `ψ̌` (antitone, continuous, `∫κ(|y|)dy = (2π)^d =: I₀`), and `λ₊ϱ₊nI₀ = σ_ε²`. The hypothesis of (a) gives,
for large `n`, `N_y = #{k : |t_k-y| ≤ r_n} ≤ (1+δ/4)ϱ₊n|B_{r_n}|` for every `y`.

* `P2_density_rowsum`: `(∑_kκ(Ω|t_j-t_k|))|B_r| ≤ S Ω^{-d}∫κ((|y|-Ωr)₊)dy` whenever all `N_y ≤ S`
  (from `GaussianLean.radial_sum_mul_ball_le`, translation and scaling; no integration by parts).
* `P2_density_schur_noise`: if `Ω_nr_n → 0` then `Σ_e ⪯ (1-δ/2)σ_ε²I` for large `n`
  (`GaussianLean.tendsto_lintegral_radial_shift` and Schur's test `posSemidef_smul_one_sub_of_rowsum`).
* `P2_density_hSchur`: with `Σ = Σ_f + σ_ε²I`, `Σ' = Σ_f + Σ_e + (δ/2)σ_ε²I`, `Σ_f, Σ_e ⪰ 0`: for large `n`,
  `Σ' ≻ 0` and `Σ - Σ' ⪰ 0`, i.e. the conclusion `hSchur` used by `P2_density_upper`.

What stays an input: `Σ_e ⪰ 0` (Bochner: `ψ_e ≥ 0`), the Matérn facts on `κ` (antitone, continuous,
`∫κ((|y|-1)₊) < ∞`, `∫κ(|y|) = (2π)^d`), and the passage from the hypothesis of (a) to the ball counts at radius
`r_n` (immediate from `limsup ≤ ϱ₊`).
-/

namespace MLEJets

open MeasureTheory Metric Filter Topology Module Matrix GaussianLean
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Row sums from ball counts** (the integration-by-parts display of `prop:density`(a), as an inequality):
if every closed ball of radius `r` contains at most `S` points, then
`(∑_k κ(Ω|t_j-t_k|))·|B_r| ≤ S·Ω^{-d}·∫κ((|y|-Ωr)₊)dy`. -/
theorem P2_density_rowsum {m : ℕ} (t : Fin m → E) (κ : ℝ → ℝ≥0∞) (hκ : Antitone κ) (hκ0 : κ 0 ≠ ∞)
    {Ω r S : ℝ} (hΩ : 0 < Ω) (hS0 : 0 ≤ S)
    (hS : ∀ y : E, (((Finset.univ.filter fun k => dist (t k) y ≤ r).card : ℕ) : ℝ) ≤ S)
    (hfin : ∫⁻ y, κ (max (‖y‖ - Ω * r) 0) ∂μ ≠ ∞) (j : Fin m) :
    (∑ k, (κ (Ω * dist (t j) (t k))).toReal) * μ.real (closedBall 0 r) ≤
      S * (Ω ^ finrank ℝ E)⁻¹ * (∫⁻ y, κ (max (‖y‖ - Ω * r) 0) ∂μ).toReal := by
  classical
  set κ' : ℝ → ℝ≥0∞ := fun s => κ (Ω * s) with hκ'
  have hκ'a : Antitone κ' := fun a b hab => hκ (mul_le_mul_of_nonneg_left hab hΩ.le)
  have hS' : ∀ y : E, (((Finset.univ.filter fun k => dist (t k) y ≤ r).card : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal S := fun y => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (hS y)
  have h := radial_sum_mul_ball_le μ Finset.univ t κ' hκ'a r (ENNReal.ofReal S) hS' (t j)
  -- the integral: translation and scaling
  set G : E → ℝ≥0∞ := fun z => κ (max (‖z‖ - Ω * r) 0) with hG
  have hGm : Measurable G :=
    hκ.measurable.comp ((continuous_norm.sub continuous_const).max continuous_const).measurable
  have hint : ∫⁻ y, κ' (max (dist y (t j) - r) 0) ∂μ =
      ENNReal.ofReal |(Ω ^ finrank ℝ E)⁻¹| * ∫⁻ z, G z ∂μ := by
    have e1 : ∫⁻ y, κ' (max (dist y (t j) - r) 0) ∂μ = ∫⁻ y, G (Ω • y) ∂μ := by
      have : (fun y => κ' (max (dist y (t j) - r) 0)) =
          fun y => (fun z => G (Ω • z)) (y - t j) := by
        funext y
        simp only [hκ', hG, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hΩ]
        congr 1
        rw [mul_max_of_nonneg _ _ hΩ.le, mul_zero, mul_sub]
      rw [this]
      exact lintegral_sub_right_eq_self (fun z => G (Ω • z)) (t j)
    rw [e1, lintegral_comp_smul_addHaar μ hGm hΩ.ne']
  rw [hint] at h
  have hB : μ (closedBall (0 : E) r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hfin_k : ∀ k, κ' (dist (t j) (t k)) ≠ ∞ := fun k =>
    ne_top_of_le_ne_top hκ0 (hκ (mul_nonneg hΩ.le dist_nonneg))
  have hR : ENNReal.ofReal S * (ENNReal.ofReal |(Ω ^ finrank ℝ E)⁻¹| * ∫⁻ z, G z ∂μ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  have h2 := ENNReal.toReal_mono hR h
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun k _ => hfin_k k, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hS0, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (pow_pos hΩ _))] at h2
  simpa [measureReal_def, mul_assoc] using h2

/-- **`Σ_e ⪯ (1-δ/2)σ_ε²I` for large `n`** (the Schur test of `prop:density`(a)). -/
theorem P2_density_schur_noise {σ2 δ ϱp I0 : ℝ} (hσ : 0 < σ2) (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hI0 : 0 < I0) (κ : ℝ → ℝ≥0∞) (hκ : Antitone κ) (hκc : Continuous κ) (hκ0 : κ 0 ≠ ∞)
    (hfin1 : ∫⁻ y, κ (max (‖y‖ - 1) 0) ∂μ ≠ ∞) (hI : ∫⁻ y, κ ‖y‖ ∂μ = ENNReal.ofReal I0)
    {m : ℕ → ℕ} (t : ∀ n, Fin (m n) → E) (r Ω nn lam : ℕ → ℝ) (hΩ : ∀ n, 0 < Ω n)
    (hlam : ∀ n, lam n * ϱp * nn n * I0 = σ2) (hlam0 : ∀ n, 0 ≤ lam n)
    (hΩr : Tendsto (fun n => Ω n * r n) atTop (𝓝 0))
    (hcount : ∀ᶠ n in atTop, 0 < μ.real (closedBall (0 : E) (r n)) ∧ ∀ y : E,
      (((Finset.univ.filter fun k => dist (t n k) y ≤ r n).card : ℕ) : ℝ) ≤
        (1 + δ / 4) * ϱp * nn n * μ.real (closedBall (0 : E) (r n))) :
    ∀ᶠ n in atTop, (((1 - δ / 2) * σ2) • (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) -
      Matrix.of fun j k => (1 - δ) * lam n * Ω n ^ finrank ℝ E *
        (κ (Ω n * dist (t n j) (t n k))).toReal).PosSemidef := by
  set d := finrank ℝ E
  set Jn : ℕ → ℝ := fun n => (∫⁻ y, κ (max (‖y‖ - Ω n * r n) 0) ∂μ).toReal with hJn
  have hlim : Tendsto Jn atTop (𝓝 I0) := by
    have h1 := (tendsto_lintegral_radial_shift μ κ hκ hκc hfin1).comp hΩr
    rw [hI] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
    rwa [ENNReal.toReal_ofReal hI0.le] at h2
  set q : ℝ := (1 - δ / 2) / ((1 - δ) * (1 + δ / 4)) with hq
  have hq1 : 1 < q := by
    rw [hq, lt_div_iff₀ (by nlinarith)]; nlinarith
  have hJq : ∀ᶠ n in atTop, Jn n ≤ I0 * q :=
    hlim.eventually (ge_mem_nhds (by nlinarith))
  have hsmall : ∀ᶠ n in atTop, Ω n * r n ≤ 1 := hΩr.eventually (ge_mem_nhds one_pos)
  filter_upwards [hcount, hJq, hsmall] with n ⟨hV, hcn⟩ hJ hsm
  have hS0 : 0 ≤ (1 + δ / 4) * ϱp * nn n * μ.real (closedBall (0 : E) (r n)) :=
    le_trans (Nat.cast_nonneg _) (hcn 0)
  have hfin : ∫⁻ y, κ (max (‖y‖ - Ω n * r n) 0) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hfin1 (lintegral_mono fun y => hκ (max_le_max (by linarith) le_rfl))
  have hΩd : 0 < Ω n ^ d := pow_pos (hΩ n) _
  have hJ0 : 0 ≤ Jn n := ENNReal.toReal_nonneg
  have hlS : lam n * ϱp * nn n = σ2 / I0 := by rw [eq_div_iff hI0.ne', hlam n]
  refine posSemidef_smul_one_sub_of_rowsum _ ?_ ?_ fun j => ?_
  · ext j k; simp [dist_comm]
  · intro j k
    simp only [Matrix.of_apply]
    have h1 : 0 ≤ 1 - δ := by linarith
    have := mul_nonneg (mul_nonneg (mul_nonneg h1 (hlam0 n)) hΩd.le)
      (ENNReal.toReal_nonneg (a := κ (Ω n * dist (t n j) (t n k))))
    exact this
  · have hrow := P2_density_rowsum μ (t n) κ hκ hκ0 (hΩ n) hS0 hcn hfin j
    simp only [Matrix.of_apply]
    rw [← Finset.mul_sum]
    set Sk := ∑ k, (κ (Ω n * dist (t n j) (t n k))).toReal
    set V := μ.real (closedBall (0 : E) (r n))
    -- divide the row-sum bound by `V > 0` and multiply by `Ω^d`
    have hSk : Sk * Ω n ^ d ≤ (1 + δ / 4) * ϱp * nn n * Jn n := by
      have e : (1 + δ / 4) * ϱp * nn n * V * (Ω n ^ d)⁻¹ * Jn n =
          ((1 + δ / 4) * ϱp * nn n * Jn n * (Ω n ^ d)⁻¹) * V := by ring
      rw [e] at hrow
      have h3 := le_of_mul_le_mul_right hrow hV
      rw [← div_eq_mul_inv, le_div_iff₀ hΩd] at h3
      exact h3
    have hl0 : 0 ≤ (1 - δ) * lam n := mul_nonneg (by linarith) (hlam0 n)
    have hJ' : σ2 / I0 * Jn n ≤ σ2 * q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hI0]; nlinarith
    calc (1 - δ) * lam n * Ω n ^ d * Sk = (1 - δ) * lam n * (Sk * Ω n ^ d) := by ring
      _ ≤ (1 - δ) * lam n * ((1 + δ / 4) * ϱp * nn n * Jn n) :=
          mul_le_mul_of_nonneg_left hSk hl0
      _ = (1 - δ) * (1 + δ / 4) * (lam n * ϱp * nn n) * Jn n := by ring
      _ = (1 - δ) * (1 + δ / 4) * (σ2 / I0 * Jn n) := by rw [hlS]; ring
      _ ≤ (1 - δ) * (1 + δ / 4) * (σ2 * q) :=
          mul_le_mul_of_nonneg_left hJ' (by nlinarith)
      _ = (1 - δ / 2) * σ2 := by
          have h1 : (1 - δ) ≠ 0 := by linarith
          have h2 : (1 + δ / 4) ≠ 0 := by linarith
          rw [hq]; field_simp

/-- Matrix step: from `Σ_e ⪯ (1-δ/2)σ²I`, `Σ_f, Σ_e ⪰ 0`, get `Σ' ≻ 0` and `Σ ⪰ Σ'`. -/
theorem P2_density_hSchur_of_noise {K : Type*} [Fintype K] [DecidableEq K] {σ2 δ : ℝ} (hσ : 0 < σ2)
    (hδ : 0 < δ) {Sf Se : Matrix K K ℝ} (hSf : Sf.PosSemidef) (hSe : Se.PosSemidef)
    (hN : (((1 - δ / 2) * σ2) • (1 : Matrix K K ℝ) - Se).PosSemidef) :
    (Sf + Se + ((δ / 2) * σ2) • (1 : Matrix K K ℝ)).PosDef ∧
      ((Sf + σ2 • (1 : Matrix K K ℝ)) - (Sf + Se + ((δ / 2) * σ2) • (1 : Matrix K K ℝ))).PosSemidef := by
  refine ⟨PosDef.posSemidef_add (hSf.add hSe) (PosDef.one.smul (by positivity)), ?_⟩
  have e : (Sf + σ2 • (1 : Matrix K K ℝ)) - (Sf + Se + ((δ / 2) * σ2) • (1 : Matrix K K ℝ)) =
      ((1 - δ / 2) * σ2) • (1 : Matrix K K ℝ) - Se := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e]; exact hN

/-- **`hSchur` of `P2_density_upper`** (`prop:density`(a)): for `Σ = Σ_f + σ_ε²I`,
`Σ' = Σ_f + Σ_e + (δ/2)σ_ε²I` with `(Σ_e)_{jk} = (1-δ)λ₊Ω^dκ(Ω|t_j-t_k|)`, `Ω_nr_n → 0` and the ball counts
`N_y ≤ (1+δ/4)ϱ₊n|B_{r_n}|`: for large `n`, `Σ' ≻ 0` and `Σ - Σ' ⪰ 0`. -/
theorem P2_density_hSchur {σ2 δ ϱp I0 : ℝ} (hσ : 0 < σ2) (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hI0 : 0 < I0) (κ : ℝ → ℝ≥0∞) (hκ : Antitone κ) (hκc : Continuous κ) (hκ0 : κ 0 ≠ ∞)
    (hfin1 : ∫⁻ y, κ (max (‖y‖ - 1) 0) ∂μ ≠ ∞) (hI : ∫⁻ y, κ ‖y‖ ∂μ = ENNReal.ofReal I0)
    {m : ℕ → ℕ} (t : ∀ n, Fin (m n) → E) (r Ω nn lam : ℕ → ℝ) (hΩ : ∀ n, 0 < Ω n)
    (hlam : ∀ n, lam n * ϱp * nn n * I0 = σ2) (hlam0 : ∀ n, 0 ≤ lam n)
    (hΩr : Tendsto (fun n => Ω n * r n) atTop (𝓝 0))
    (hcount : ∀ᶠ n in atTop, 0 < μ.real (closedBall (0 : E) (r n)) ∧ ∀ y : E,
      (((Finset.univ.filter fun k => dist (t n k) y ≤ r n).card : ℕ) : ℝ) ≤
        (1 + δ / 4) * ϱp * nn n * μ.real (closedBall (0 : E) (r n)))
    (Sf : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (hSf : ∀ n, (Sf n).PosSemidef)
    (hSe : ∀ n, (Matrix.of fun j k => (1 - δ) * lam n * Ω n ^ finrank ℝ E *
        (κ (Ω n * dist (t n j) (t n k))).toReal : Matrix (Fin (m n)) (Fin (m n)) ℝ).PosSemidef) :
    ∀ᶠ n in atTop,
      (Sf n + (Matrix.of fun j k => (1 - δ) * lam n * Ω n ^ finrank ℝ E *
          (κ (Ω n * dist (t n j) (t n k))).toReal) + ((δ / 2) * σ2) • (1 : Matrix _ _ ℝ)).PosDef ∧
      ((Sf n + σ2 • (1 : Matrix _ _ ℝ)) - (Sf n + (Matrix.of fun j k => (1 - δ) * lam n *
          Ω n ^ finrank ℝ E * (κ (Ω n * dist (t n j) (t n k))).toReal) +
          ((δ / 2) * σ2) • (1 : Matrix _ _ ℝ))).PosSemidef := by
  filter_upwards [P2_density_schur_noise μ hσ hδ hδ4 hI0 κ hκ hκc hκ0 hfin1 hI t r Ω nn lam hΩ hlam
    hlam0 hΩr hcount] with n hn
  exact P2_density_hSchur_of_noise hσ hδ (hSf n) (hSe n) hn

end MLEJets
