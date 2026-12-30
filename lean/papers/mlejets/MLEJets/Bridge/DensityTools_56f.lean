import MLEJets.DensitySchur
import MLEJets.Density
import GaussianLean.Traces.NoisyDesignTrace
import GaussianLean.Traces.NoisyDesignChristoffel
import GaussianLean.Traces.DesignRatesUnif
import GaussianLean.Tapers.Spectral

/-!
# tools for `prop:density`(a)

Paper: `supp/part2.tex`, proof of `prop:density`(a).

* **`trace_bessel_noise_56f`** (`gd-lem:bessel`(b) with noise): `tr(Σ⁻¹M[sf]Σ⁻¹M[sf]) ≤ ∫ s² k^ε f`, `Σ = M[f]+σ²I`, any
  locations (repeats allowed), `s` bounded.
* the stationary noise: the paper's `ψ(u) = (1+|u|²)^{-p}` is replaced by the Gaussian `ψ(u) = exp(-|u|²/2)`, which has
  the same properties (`ψ̌` positive, radially nonincreasing, `∫ψ̌ = (2π)^dψ(0)`): `integral_cos_gauss_56f`, `gaussProf_56f`;
  **`hSchur_gauss_56f`**: `Σ ⪰ Σ' ≻ 0` for large `n` from the ball counts.
* `F_n = f + aₙ exp(-|ω|²/(2Ω_n²))`, `aₙΩ_n^s ≤ Cₐ`: `ratio_add_gauss_56f` (Peetre bound, constant independent of `n`) and
  **`slowUnif_add_gauss_56f`** (slow variation uniform in `n`).

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Filter Metric Set Matrix Module GaussianLean
open scoped Topology ENNReal RealInnerProductSpace

namespace MLEJets.DensityR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`gd-lem:bessel`(b) with noise**: `tr(Σ⁻¹M[sf]Σ⁻¹M[sf]) ≤ ∫ s² k^ε f dω`, `Σ = M[f]+σ²I`. -/
theorem trace_bessel_noise_56f {m : ℕ} (x : Fin m → E) {f s : E → ℝ} (hf : ∀ ω, 0 < f ω) (hfi : Integrable f)
    (hsm : Measurable s) {Cs : ℝ} (hs : ∀ ω, |s ω| ≤ Cs) {σ2 : ℝ} (hσ : 0 < σ2) :
    ((specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => s ω * f ω) *
      (specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov volume x (fun ω => s ω * f ω)).trace ≤
      ∫ ω, s ω ^ 2 * gramDensEps volume x f σ2 ω := by
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (hf ω).le
  have hsf : Integrable fun ω => s ω * f ω :=
    hfi.bdd_mul hsm.aestronglyMeasurable (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hs ω)
  have hssf : Integrable fun ω => s ω ^ 2 * f ω :=
    hfi.bdd_mul (c := Cs ^ 2) (hsm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hs ω) 2)
  set S := specCov volume x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ) with hS
  set B := specCov volume x (fun ω => s ω * f ω) with hB
  set C := specCov volume x (fun ω => s ω ^ 2 * f ω) with hC
  have hSp : S.PosDef := posDef_add_noise (specCov_posSemidef (μ := volume) x hf0 hfi) hσ
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hSp.det_pos.ne'
  have hBt : Bᵀ = B := specCov_symm x _
  have hSt : (S⁻¹)ᵀ = S⁻¹ := posSemidef_transpose_eq hSp.inv.posSemidef
  have hD : (C - B * S⁻¹ * B).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun b => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul, transpose_mul, hBt, hSt,
        hC, specCov_symm, Matrix.mul_assoc]
    · rw [star_trivial]
      set a : Fin m → ℝ := -(S⁻¹ *ᵥ (B *ᵥ b)) with ha
      have h := specCov_block_nonneg (μ := volume) x hf0 hfi hsf hssf a b
      have hSa : S *ᵥ a = -(B *ᵥ b) := by rw [ha, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
      have h1 : a ⬝ᵥ (specCov volume x f *ᵥ a) = a ⬝ᵥ (S *ᵥ a) - σ2 * (a ⬝ᵥ a) := by
        rw [hS, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have h2 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun j _ => mul_self_nonneg _
      have h3 : b ⬝ᵥ ((B * S⁻¹ * B) *ᵥ b) = -(a ⬝ᵥ (B *ᵥ b)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hBt, ha,
          neg_dotProduct, neg_neg, dotProduct_comm]
      rw [h1, hSa, dotProduct_neg] at h
      rw [sub_mulVec, dotProduct_sub, h3]
      nlinarith [mul_nonneg hσ.le h2]
  have htr := trace_mul_nonneg_of_posSemidef hSp.inv.posSemidef hD
  rw [Matrix.mul_sub, trace_sub] at htr
  have e1 : (S⁻¹ * C).trace = ∫ ω, s ω ^ 2 * gramDensEps volume x f σ2 ω := by
    rw [hS, hC, trace_inv_mul_specCov_eq_gramDensEps x hf σ2 hssf]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have := (hf ω).ne'
    simp only; field_simp
  rw [← e1]
  have e2 : S⁻¹ * B * S⁻¹ * B = S⁻¹ * (B * S⁻¹ * B) := by simp only [Matrix.mul_assoc]
  rw [e2]; linarith

/-! ### The Gaussian stationary noise -/

/-- `∫ cos⟨ω,w⟩ exp(-|ω|²/(2Ω²)) dω = Ω^d (2π)^{d/2} exp(-Ω²|w|²/2)`. -/
theorem integral_cos_gauss_56f {Ω : ℝ} (hΩ : 0 < Ω) (w : E) :
    ∫ ω : E, Real.cos ⟪ω, w⟫ * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω ^ 2))) =
      Ω ^ d * ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (-(Ω * ‖w‖) ^ 2 / 2)) := by
  set b : ℝ := 1 / (2 * Ω ^ 2) with hb
  have hb0 : 0 < b := by positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ)) (by simpa using hb0) Complex.I w
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ)) (by simpa using hb0) Complex.I w
  have hre := congrArg Complex.re h
  have e1 : (∫ v : E, Complex.exp (-(b : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪w, v⟫)).re =
      ∫ ω : E, Real.cos ⟪ω, w⟫ * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω ^ 2))) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hi]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    show (Complex.exp _).re = _
    rw [Complex.exp_re]
    have r0 : (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * ((⟪w, v⟫ : ℝ) : ℂ)) =
        ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) + ((⟪w, v⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have r1 : (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * ((⟪w, v⟫ : ℝ) : ℂ)).re = -b * ‖v‖ ^ 2 := by
      rw [r0, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    have r2 : (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * ((⟪w, v⟫ : ℝ) : ℂ)).im = ⟪w, v⟫ := by
      rw [r0, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    rw [r1, r2, real_inner_comm, mul_comm]
    congr 2; rw [hb]; ring
  rw [e1] at hre
  rw [hre]
  have e2 : ((Real.pi : ℂ) / (b : ℂ)) ^ ((finrank ℝ E : ℂ) / 2) * Complex.exp (Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (b : ℂ))) =
      (((Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-(Ω * ‖w‖) ^ 2 / 2) : ℝ) : ℂ) := by
    rw [finrank_euclideanSpace_fin, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    congr 1
    · push_cast; rfl
    · congr 1
      rw [Complex.I_sq, hb]
      push_cast
      have : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
      field_simp; ring
  rw [e2, Complex.ofReal_re, ← mul_assoc]
  congr 1
  rw [hb, show Real.pi / (1 / (2 * Ω ^ 2)) = Ω ^ 2 * (2 * Real.pi) by field_simp,
    Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast Ω 2, ← Real.rpow_mul hΩ.le, ← Real.rpow_natCast Ω d]
  congr 1; push_cast; ring

lemma integrable_gauss_56f {Ω : ℝ} (hΩ : 0 < Ω) : Integrable fun ω : E => Real.exp (-(‖ω‖ ^ 2 / (2 * Ω ^ 2))) := by
  have hb0 : 0 < 1 / (2 * Ω ^ 2) := by positivity
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := ((1 / (2 * Ω ^ 2) : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact hb0) 0 0).norm
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1; ring

/-- The radial profile `ψ̌(r) = (2π)^{d/2}exp(-r₊²/2)`. -/
def gaussProf_56f (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (-(max r 0) ^ 2 / 2))

lemma gaussProf_antitone_56f : Antitone (gaussProf_56f d) := by
  intro a b hab
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  have h1 := max_le_max_right 0 hab
  have h2 := pow_le_pow_left₀ (le_max_right a 0) h1 2
  linarith

lemma gaussProf_continuous_56f : Continuous (gaussProf_56f d) := by
  unfold gaussProf_56f
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

lemma gaussProf_norm_56f (y : E) : gaussProf_56f d ‖y‖ =
    ENNReal.ofReal ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 / (2 * (1 : ℝ) ^ 2)))) := by
  unfold gaussProf_56f
  rw [max_eq_left (norm_nonneg y)]
  congr 3; ring

lemma lintegral_gaussProf_56f : ∫⁻ y : E, gaussProf_56f d ‖y‖ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  simp_rw [gaussProf_norm_56f]
  have hi := (integrable_gauss_56f (d := d) one_pos).const_mul ((2 * Real.pi) ^ ((d : ℝ) / 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => by positivity), integral_const_mul]
  have h := integral_cos_gauss_56f (d := d) one_pos 0
  simp only [inner_zero_right, Real.cos_zero, one_mul, norm_zero, mul_zero, one_pow] at h
  simp only [one_pow]
  rw [h]
  congr 1
  rw [show -(0 : ℝ) ^ 2 / 2 = 0 by norm_num, Real.exp_zero, mul_one, ← Real.rpow_add (by positivity), add_halves,
    Real.rpow_natCast]

lemma lintegral_gaussProf_shift_56f : ∫⁻ y : E, gaussProf_56f d (max (‖y‖ - 1) 0) ≠ ∞ := by
  have hi := (integrable_gauss_56f (d := d) (Ω := Real.sqrt 2) (by positivity)).const_mul
    ((2 * Real.pi) ^ ((d : ℝ) / 2) * Real.exp (1 / 2))
  refine ne_top_of_le_ne_top (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => by positivity) |>.1 hi.2).ne
    (lintegral_mono fun y => ?_)
  unfold gaussProf_56f
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [Real.sq_sqrt (by norm_num), max_eq_left (le_max_right _ _)]
  have h1 : (max (‖y‖ - 1) 0) ^ 2 ≥ ‖y‖ ^ 2 / 2 - 1 := by
    rcases le_total (‖y‖ - 1) 0 with h | h
    · rw [max_eq_right h]; nlinarith [norm_nonneg y]
    · rw [max_eq_left h]; nlinarith [sq_nonneg (‖y‖ - 2)]
  linarith

/-- **`Σ ⪰ Σ' ≻ 0` for large `n`** (`prop:density`(a), "a smaller stationary noise"): `Σ' = M[f]+M[ψ_e]+(δ/2)σ²I`,
`ψ_e = (1-δ)λ₊exp(-|ω|²/(2Ω²))`, `λ₊ = σ²/((2π)^dnϱ₊)`, `Ω_nr_n → 0`, from the ball counts at radius `r_n`. -/
theorem hSchur_gauss_56f {σ2 δ ϱp : ℝ} (hσ : 0 < σ2) (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (hϱ : 0 < ϱp)
    {Kn : ℕ → ℕ} (hKn : Tendsto Kn atTop atTop) (x : ∀ n : ℕ, Fin (Kn n) → E) (r Ω : ℕ → ℝ) (hΩ : ∀ n, 0 < Ω n) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hΩr : Tendsto (fun n => Ω n * r n) atTop (𝓝 0))
    (hcount : ∀ᶠ n : ℕ in atTop, ∀ y : E, (((Finset.univ.filter fun k => dist (x n k) y ≤ r n).card : ℕ) : ℝ) ≤
      (1 + δ / 4) * ϱp * Kn n * volume.real (closedBall (0 : E) (r n)))
    {f : E → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f) :
    ∀ᶠ n : ℕ in atTop,
      (specCov volume (x n) (fun ω => f ω + (1 - δ) * (σ2 / ((2 * Real.pi) ^ d * Kn n * ϱp)) *
        Real.exp (-(‖ω‖ ^ 2 / (2 * Ω n ^ 2)))) + ((δ / 2) * σ2) • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ)).PosDef ∧
      ((specCov volume (x n) f + σ2 • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ)) -
        (specCov volume (x n) (fun ω => f ω + (1 - δ) * (σ2 / ((2 * Real.pi) ^ d * Kn n * ϱp)) *
          Real.exp (-(‖ω‖ ^ 2 / (2 * Ω n ^ 2)))) + ((δ / 2) * σ2) • (1 : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ))).PosSemidef := by
  -- at `n = 0` the matrices are empty; use a level `lam` with the exact identity for `n ≥ 1`
  set nn : ℕ → ℝ := fun n => max (Kn n : ℝ) 1 with hnn
  have hnn0 : ∀ n, 0 < nn n := fun n => lt_of_lt_of_le one_pos (le_max_right _ _)
  set lam : ℕ → ℝ := fun n => σ2 / ((2 * Real.pi) ^ d * nn n * ϱp) with hlam
  have hlam0 : ∀ n, 0 ≤ lam n := fun n => by have := hnn0 n; positivity
  have hent : ∀ n, (Matrix.of fun j k => (1 - δ) * lam n * Ω n ^ finrank ℝ E *
      (gaussProf_56f d (Ω n * dist (x n j) (x n k))).toReal : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ) =
      specCov volume (x n) (fun ω => (1 - δ) * lam n * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω n ^ 2)))) := by
    intro n
    ext j k
    simp only [Matrix.of_apply, specCov]
    have e : (fun ω : E => Real.cos ⟪ω, x n j - x n k⟫ * ((1 - δ) * lam n * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω n ^ 2))))) =
        fun ω => (1 - δ) * lam n * (Real.cos ⟪ω, x n j - x n k⟫ * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω n ^ 2)))) := by
      funext ω; ring
    rw [e, integral_const_mul, integral_cos_gauss_56f (hΩ n), finrank_euclideanSpace_fin, gaussProf_56f,
      ENNReal.toReal_ofReal (by positivity), max_eq_left (mul_nonneg (hΩ n).le dist_nonneg), dist_eq_norm]
    ring
  have hgi : ∀ n, Integrable fun ω : E => (1 - δ) * lam n * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω n ^ 2))) := fun n =>
    (integrable_gauss_56f (hΩ n)).const_mul _
  have h := MLEJets.P2_density_hSchur (volume : Measure E) hσ hδ hδ4 (by positivity : 0 < (2 * Real.pi) ^ d)
    (gaussProf_56f d) gaussProf_antitone_56f gaussProf_continuous_56f ENNReal.ofReal_ne_top
    lintegral_gaussProf_shift_56f lintegral_gaussProf_56f (ϱp := ϱp) x r Ω nn lam hΩ
    (fun n => by have := hnn0 n; simp only [hlam]; field_simp) hlam0 hΩr
    (by
      filter_upwards [hcount, hr] with n hn hrn
      refine ⟨ENNReal.toReal_pos (measure_closedBall_pos volume _ hrn).ne' measure_closedBall_lt_top.ne, fun y => ?_⟩
      refine (hn y).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    (fun n => specCov volume (x n) f) (fun n => specCov_posSemidef (μ := volume) (x n) hf0 hfi)
    (fun n => by
      rw [hent n]
      exact specCov_posSemidef (μ := volume) (x n)
        (fun ω => mul_nonneg (mul_nonneg (by linarith) (hlam0 n)) (Real.exp_pos _).le) (hgi n))
  filter_upwards [h, hKn.eventually_ge_atTop 1] with n hn hn1
  have hnn1 : nn n = Kn n := max_eq_left (by exact_mod_cast hn1)
  have hsum : specCov volume (x n) (fun ω => f ω + (1 - δ) * (σ2 / ((2 * Real.pi) ^ d * Kn n * ϱp)) *
        Real.exp (-(‖ω‖ ^ 2 / (2 * Ω n ^ 2)))) = specCov volume (x n) f +
      (Matrix.of fun j k => (1 - δ) * lam n * Ω n ^ finrank ℝ E *
        (gaussProf_56f d (Ω n * dist (x n j) (x n k))).toReal : Matrix (Fin (Kn n)) (Fin (Kn n)) ℝ) := by
    rw [hent n]
    ext j k
    simp only [specCov, Matrix.of_apply, Matrix.add_apply]
    have hb : ∀ {g : E → ℝ}, Integrable g → Integrable fun ω : E => Real.cos ⟪ω, x n j - x n k⟫ * g ω := fun hg =>
      hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [← integral_add (hb hfi) (hb (hgi n))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hlam, hnn1]; ring
  rw [hsum]
  exact hn

/-! ### The spectral density `F = f + ψ_e` -/

/-- `(1+u)^s exp(-u²/2) → 0`, as a bound beyond some `K`. -/
lemma poly_gauss_small_56f (s : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K ≥ (1 : ℝ), ∀ u ≥ K, (1 + u) ^ s * Real.exp (-(u ^ 2 / 2)) ≤ ε := by
  have h1 : Tendsto (fun v : ℝ => Real.exp 1 * (v ^ s * Real.exp (-(1 : ℝ) * v))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos).const_mul (Real.exp 1)
  have h2 : Tendsto (fun u : ℝ => 1 + u) atTop atTop := tendsto_atTop_add_const_left _ 1 tendsto_id
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((h1.comp h2).eventually (ge_mem_nhds hε))
  refine ⟨max K 2, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _), fun u hu => ?_⟩
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hu
  refine le_trans ?_ (hK u ((le_max_left _ _).trans hu))
  simp only [Function.comp_apply]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by linarith) _)
  nlinarith

lemma poly_gauss_bdd_56f {s : ℝ} (hs : 0 ≤ s) : ∃ H : ℝ, 0 < H ∧ ∀ u ≥ 0, (1 + u) ^ s * Real.exp (-(u ^ 2 / 2)) ≤ H := by
  obtain ⟨K, hK1, hK⟩ := poly_gauss_small_56f s one_pos
  refine ⟨(1 + K) ^ s + 1, by positivity, fun u hu => ?_⟩
  rcases le_total K u with h | h
  · have := hK u h
    have h2 : 0 ≤ (1 + K) ^ s := by positivity
    linarith
  · have h1 : (1 + u) ^ s ≤ (1 + K) ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs
    have h2 : Real.exp (-(u ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg u; linarith)
    have h3 : 0 ≤ (1 + u) ^ s := by positivity
    nlinarith [Real.exp_pos (-(u ^ 2 / 2))]

/-- `a exp(-|ω|²/(2Ω²)) ≤ (Cₐ/c)(1+u)^s exp(-u²/2) f(ω)`, `u = |ω|/Ω`, when `aΩ^s ≤ Cₐ`, `Ω ≥ 1`, `f ≥ c(1+|ω|)^{-s}`. -/
lemma gauss_le_f_56f {f : E → ℝ} {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hlo : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    {a Ω Ca : ℝ} (ha : 0 ≤ a) (hΩ : 1 ≤ Ω) (hCa : a * Ω ^ s ≤ Ca) (ω : E) :
    a * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω ^ 2))) ≤
      Ca / c * ((1 + ‖ω‖ / Ω) ^ s * Real.exp (-((‖ω‖ / Ω) ^ 2 / 2))) * f ω := by
  have hΩ0 : 0 < Ω := by linarith
  have hw : 0 < 1 + ‖ω‖ := by positivity
  have hCa0 : 0 ≤ Ca := le_trans (by positivity) hCa
  have e : ‖ω‖ ^ 2 / (2 * Ω ^ 2) = (‖ω‖ / Ω) ^ 2 / 2 := by field_simp
  rw [e]
  have h1 : (1 + ‖ω‖) ^ s ≤ Ω ^ s * (1 + ‖ω‖ / Ω) ^ s := by
    rw [← Real.mul_rpow hΩ0.le (by positivity)]
    refine Real.rpow_le_rpow hw.le ?_ hs
    rw [mul_add, mul_div_cancel₀ _ hΩ0.ne']; linarith
  have h2 : 1 ≤ (1 + ‖ω‖) ^ s * (f ω / c) := by
    have := hlo ω
    rw [Real.rpow_neg hw.le] at this
    have hp : 0 < (1 + ‖ω‖) ^ s := by positivity
    rw [mul_div_assoc', le_div_iff₀ hc, one_mul]
    calc c = (1 + ‖ω‖) ^ s * (c * ((1 + ‖ω‖) ^ s)⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hp.le
  have hf : 0 ≤ f ω / c := div_nonneg ((by positivity : 0 ≤ c * (1 + ‖ω‖) ^ (-s)).trans (hlo ω)) hc.le
  set X := Real.exp (-((‖ω‖ / Ω) ^ 2 / 2))
  have hX : 0 ≤ X := (Real.exp_pos _).le
  calc a * X ≤ a * X * ((1 + ‖ω‖) ^ s * (f ω / c)) := le_mul_of_one_le_right (by positivity) h2
    _ ≤ a * X * (Ω ^ s * (1 + ‖ω‖ / Ω) ^ s * (f ω / c)) := by gcongr
    _ = a * Ω ^ s * (X * (1 + ‖ω‖ / Ω) ^ s * (f ω / c)) := by ring
    _ ≤ Ca * (X * (1 + ‖ω‖ / Ω) ^ s * (f ω / c)) := mul_le_mul_of_nonneg_right hCa (by positivity)
    _ = _ := by ring

/-- **The ratio bound for `F = f + ψ_e`, constant independent of `n`**. -/
theorem ratio_add_gauss_56f {f : E → ℝ} {c s CF : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hCF : 0 ≤ CF)
    (hlo : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hratio : ∀ ω ζ, f ω ≤ CF * (1 + ‖ζ‖) ^ s * f (ω - ζ)) (Ca : ℝ) :
    ∃ CF' : ℝ, 0 ≤ CF' ∧ ∀ a Ω : ℝ, 0 ≤ a → 1 ≤ Ω → a * Ω ^ s ≤ Ca → ∀ ω ζ : E,
      f ω + a * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω ^ 2))) ≤
        CF' * (1 + ‖ζ‖) ^ s * (f (ω - ζ) + a * Real.exp (-(‖ω - ζ‖ ^ 2 / (2 * Ω ^ 2)))) := by
  obtain ⟨H, hH, hHb⟩ := poly_gauss_bdd_56f hs
  refine ⟨(1 + |Ca| / c * H) * CF, by positivity, fun a Ω ha hΩ hCa ω ζ => ?_⟩
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (by positivity : 0 ≤ c * (1 + ‖ω‖) ^ (-s)).trans (hlo ω)
  have h1 := gauss_le_f_56f hc hs hlo ha hΩ (hCa.trans (le_abs_self Ca)) ω
  have h2 : a * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω ^ 2))) ≤ |Ca| / c * H * f ω := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hHb _ (by positivity)) (by positivity)) (hf0 ω))
  have h3 := hratio ω ζ
  have h4 : 0 ≤ a * Real.exp (-(‖ω - ζ‖ ^ 2 / (2 * Ω ^ 2))) := by positivity
  calc _ ≤ (1 + |Ca| / c * H) * f ω := by linarith
    _ ≤ (1 + |Ca| / c * H) * (CF * (1 + ‖ζ‖) ^ s * f (ω - ζ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 + |Ca| / c * H) * CF * (1 + ‖ζ‖) ^ s * f (ω - ζ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Slow variation of `F = f + ψ_e`, uniform in `n`** (`aₙ ≥ 0`, `Ω_n ≥ 1`, `aₙΩ_n^s ≤ Cₐ`). -/
theorem slowUnif_add_gauss_56f {ι : Type*} {f : E → ℝ} {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hlo : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → f ω ≤ (1 + η) * f (ω - ζ)) (Ca : ℝ)
    (a Ω : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hΩ : ∀ i, 1 ≤ Ω i) (hCa : ∀ i, a i * Ω i ^ s ≤ Ca) :
    Christoffel.SlowUnif fun i (ω : E) => f ω + a i * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω i ^ 2))) := by
  intro R η hη
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (by positivity : 0 ≤ c * (1 + ‖ω‖) ^ (-s)).trans (hlo ω)
  set η' := min (η / 3) 1 with hη'
  have hη'0 : 0 < η' := lt_min (by positivity) one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  have hη'3 : η' ≤ η / 3 := min_le_left _ _
  have hprod : (1 + η') * (1 + η') ≤ 1 + η := by nlinarith
  obtain ⟨ρ₁, hρ₁⟩ := hslow R η' hη'0
  obtain ⟨K, hK1, hK⟩ := poly_gauss_small_56f s (ε := η' / (|Ca| / c + 1)) (by positivity)
  -- the exponent `(2KR'+R'²)/Ω ≤ log(1+η)` once `Ω ≥ ρ/K`
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set L := Real.log (1 + η) with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set Ω₀ := (K * R' + R' ^ 2) / L with hΩ₀
  refine ⟨max ρ₁ (K * (Ω₀ + 1)), fun i ω hω ζ hζ => ?_⟩
  have hΩi0 : 0 < Ω i := lt_of_lt_of_le one_pos (hΩ i)
  have hfω := hρ₁ ω ((le_max_left _ _).trans hω) ζ hζ
  have hψ0 : 0 ≤ a i * Real.exp (-(‖ω - ζ‖ ^ 2 / (2 * Ω i ^ 2))) := mul_nonneg (ha i) (Real.exp_pos _).le
  simp only
  rcases le_total K (‖ω‖ / Ω i) with hu | hu
  · -- `ψ_e(ω) ≤ η' f(ω)`
    have h1 := gauss_le_f_56f hc hs hlo (ha i) (hΩ i) ((hCa i).trans (le_abs_self Ca)) ω
    have h2 : |Ca| / c * ((1 + ‖ω‖ / Ω i) ^ s * Real.exp (-((‖ω‖ / Ω i) ^ 2 / 2))) ≤ η' := by
      calc _ ≤ |Ca| / c * (η' / (|Ca| / c + 1)) := mul_le_mul_of_nonneg_left (hK _ hu) (by positivity)
        _ = η' * (|Ca| / c / (|Ca| / c + 1)) := by ring
        _ ≤ η' * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hη'0.le
        _ = η' := mul_one _
    have h3 : a i * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω i ^ 2))) ≤ η' * f ω := h1.trans (mul_le_mul_of_nonneg_right h2 (hf0 ω))
    calc _ ≤ (1 + η') * f ω := by linarith
      _ ≤ (1 + η') * ((1 + η') * f (ω - ζ)) := mul_le_mul_of_nonneg_left hfω (by linarith)
      _ = (1 + η') * (1 + η') * f (ω - ζ) := by ring
      _ ≤ (1 + η) * f (ω - ζ) := mul_le_mul_of_nonneg_right hprod (hf0 _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · -- the ratio of the Gaussian parts
    have hωK : ‖ω‖ ≤ K * Ω i := by rwa [div_le_iff₀ hΩi0] at hu
    have hΩbig : Ω₀ + 1 ≤ Ω i := by
      have h1 := ((le_max_right _ _).trans hω).trans hωK
      exact le_of_mul_le_mul_left h1 (by linarith)
    have hζ' : ‖ζ‖ ≤ R' := hζ.trans (le_max_left _ _)
    have hnorm : ‖ω - ζ‖ ^ 2 ≤ ‖ω‖ ^ 2 + 2 * ‖ω‖ * R' + R' ^ 2 := by
      have h1 : ‖ω - ζ‖ ≤ ‖ω‖ + R' := (norm_sub_le _ _).trans (by linarith)
      nlinarith [norm_nonneg (ω - ζ), norm_nonneg ω]
    have hexp : -(‖ω‖ ^ 2 / (2 * Ω i ^ 2)) ≤ L + -(‖ω - ζ‖ ^ 2 / (2 * Ω i ^ 2)) := by
      have h1 : K * R' + R' ^ 2 ≤ L * Ω i := by
        have : (K * R' + R' ^ 2) / L ≤ Ω i := by linarith
        rw [div_le_iff₀ hL0] at this; linarith
      have h2 : ‖ω - ζ‖ ^ 2 - ‖ω‖ ^ 2 ≤ L * (2 * Ω i ^ 2) := by
        have h3 : 2 * ‖ω‖ * R' ≤ 2 * (K * Ω i) * R' := by gcongr
        have h4 : R' ^ 2 ≤ R' ^ 2 * Ω i := le_mul_of_one_le_right (sq_nonneg _) (hΩ i)
        have h5 : (K * R' + R' ^ 2) * Ω i ≤ L * Ω i * Ω i := mul_le_mul_of_nonneg_right h1 hΩi0.le
        nlinarith [mul_nonneg (sq_nonneg R') hΩi0.le]
      have h3 : (‖ω - ζ‖ ^ 2 - ‖ω‖ ^ 2) / (2 * Ω i ^ 2) ≤ L := by rw [div_le_iff₀ (by positivity)]; exact h2
      rw [sub_div] at h3; linarith
    have hψ : a i * Real.exp (-(‖ω‖ ^ 2 / (2 * Ω i ^ 2))) ≤
        (1 + η) * (a i * Real.exp (-(‖ω - ζ‖ ^ 2 / (2 * Ω i ^ 2)))) := by
      have h1 := Real.exp_le_exp.2 hexp
      rw [Real.exp_add, hL, Real.exp_log (by linarith)] at h1
      calc _ ≤ a i * ((1 + η) * Real.exp (-(‖ω - ζ‖ ^ 2 / (2 * Ω i ^ 2)))) := mul_le_mul_of_nonneg_left h1 (ha i)
        _ = _ := by ring
    have hf' : f ω ≤ (1 + η) * f (ω - ζ) := hfω.trans (mul_le_mul_of_nonneg_right (by linarith) (hf0 _))
    linarith

end MLEJets.DensityR56f
