import Mathlib
import GaussianLean.Moments.LintegralSquares

/-!
# Christoffel functions of a bounded domain (quantitative Landau density bound)

Paper labels: `gd-lem:christ` (`tool_trace.tex`, "Christoffel function of the domain"), `lem:christ`
(`notes/design/design_bound.tex`, part (b) of `thm:bound`).

Setting: `V` a finite-dimensional real inner product space (`ℝ^d`, `d = finrank ℝ V`) with Lebesgue measure, `D ⊆ V`
bounded, `F > 0` a weight with the ratio bound `F(ω) ≤ C_F (1+|ζ|)^M F(ω-ζ)`. For a trigonometric polynomial
`p = ∑_{t∈T} a_t e^{i⟨t,·⟩}`, `T ⊆ D` finite, and `‖p‖²_F = ∫|p|²F ≤ N`:

* `christoffel_bound` (part (1)): `F(ω)|p(ω)|² ≤ C₀ N`, `C₀` depending only on `C_F`, `M`, `D` (not on `F`, `T`, `ω`);
* `christoffel_sharp` (part (2)): for every `ε > 0` there are `R ≥ 0`, `η > 0` (depending only on `ε`, `C_F`, `M`, `D`)
  with `F(ω)|p(ω)|² ≤ (1+ε)|D̄|(2π)^{-d} N` wherever `κ_R(ω) = sup_{|ζ|≤R} F(ω)/F(ω-ζ) ≤ 1+η`;
* `christoffel_sharp_far`: under `ass:f`(ii) (`δ_R(ρ) → 1`), the sharp bound for `|ω| ≥ ρ`.

Proof (as in the paper): a cutoff `ψ ∈ C_c^∞`, `0 ≤ ψ ≤ 1`, `ψ = 1` on `D̄`, `∫ψ² ≤ |D̄| + η'` (`exists_christoffelKernel`,
from Mathlib's smooth Urysohn lemma `exists_contDiff_support_eq_eq_one_iff` and outer regularity); the kernel
`φ = (2π)^{-d} ψ̌` reproduces trigonometric polynomials with frequencies in `D` (Fourier inversion for Schwartz functions,
`reproduce`), has `∫|φ|² = (2π)^{-d}∫ψ²` (Plancherel) and rapid decay. Then the weighted Cauchy–Schwarz split at
`|ζ| = R` (`core_split`, which is stated with the two local-mass inputs `H1`, `H2` so that it also covers the periodic
case (b) of `gd-lem:christ`, used for `lem:christoffel`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Complex Set Filter Topology Module
open scoped ENNReal NNReal Real InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The plane wave `e_t(ω) = e^{i⟨t,ω⟩}`. -/
def wave (t ω : V) : ℂ := cexp (((⟪t, ω⟫_ℝ : ℝ) : ℂ) * I)

/-- The trigonometric polynomial `p(ω) = ∑_{t∈T} a_t e^{i⟨t,ω⟩}`. -/
def trigPoly (T : Finset V) (a : V → ℂ) (ω : V) : ℂ := ∑ t ∈ T, a t * wave t ω

lemma norm_wave (t ω : V) : ‖wave t ω‖ = 1 := by
  unfold wave; exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_wave (t : V) : Continuous (wave t) := by
  unfold wave; fun_prop

lemma wave_sub (t ω ζ : V) : wave t (ω - ζ) = wave t ω * wave t (-ζ) := by
  unfold wave
  rw [← Complex.exp_add, inner_sub_right, inner_neg_right]
  congr 1; push_cast; ring

lemma continuous_trigPoly (T : Finset V) (a : V → ℂ) : Continuous (trigPoly T a) := by
  unfold trigPoly
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (continuous_wave t)

/-- **Christoffel kernel** for `D` with `L²` mass `A`: a continuous `φ` with rapid decay that reproduces the plane
waves with frequencies in `D` (`∫ φ(ζ) e^{-i⟨t,ζ⟩} dζ = 1`, `t ∈ D`), with `∫|φ|² ≤ A`. The paper's
`φ = (2π)^{-d}ψ̌`; built in `exists_christoffelKernel` with `A = (2π)^{-d}(|D̄| + η)`. -/
structure ChristoffelKernel (D : Set V) (A : ℝ) where
  φ : V → ℂ
  cont : Continuous φ
  decay : ∀ N : ℕ, ∃ C : ℝ, ∀ ζ, (1 + ‖ζ‖) ^ N * ‖φ ζ‖ ≤ C
  repr : ∀ t ∈ D, ∫ ζ, φ ζ * wave t (-ζ) = 1
  l2 : ∫⁻ ζ, ‖φ ζ‖ₑ ^ 2 ≤ ENNReal.ofReal A

namespace ChristoffelKernel

variable {D : Set V} {A : ℝ}

lemma decay_rpow (K : ChristoffelKernel D A) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ, ‖K.φ ζ‖ ≤ C * (1 + ‖ζ‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, hC⟩ := K.decay N
  refine ⟨max C 0, le_max_right _ _, fun ζ => ?_⟩
  have hp : 0 < (1 + ‖ζ‖) ^ N := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  exact (hC ζ).trans (le_max_left _ _)

lemma integrable (K : ChristoffelKernel D A) : Integrable K.φ := by
  obtain ⟨C, -, hC⟩ := K.decay_rpow (finrank ℝ V + 1)
  have hi : Integrable (fun x : V => (1 + ‖x‖) ^ (-((finrank ℝ V + 1 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by push_cast; linarith)
  refine (hi.const_mul C).mono' K.cont.aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  exact hC ζ

/-- `∫|φ|²(1+|ζ|)^s < ∞` for every `s`. -/
lemma lintegral_weight_lt_top (K : ChristoffelKernel D A) (s : ℝ) :
    ∫⁻ ζ, ‖K.φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ s) < ∞ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((finrank ℝ V + s) / 2)
  obtain ⟨C, hC0, hC⟩ := K.decay_rpow N
  have hr : (finrank ℝ V : ℝ) < 2 * N - s := by linarith
  have hi : Integrable (fun x : V => C ^ 2 * (1 + ‖x‖) ^ (-(2 * N - s))) :=
    (integrable_one_add_norm hr).const_mul _
  refine lt_of_le_of_lt (lintegral_mono fun ζ => ?_) hi.lintegral_lt_top
  have h1 : 0 < 1 + ‖ζ‖ := by positivity
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hb := hC ζ
  have hb2 : ‖K.φ ζ‖ ^ 2 ≤ (C * (1 + ‖ζ‖) ^ (-(N : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  calc ‖K.φ ζ‖ ^ 2 * (1 + ‖ζ‖) ^ s ≤ (C * (1 + ‖ζ‖) ^ (-(N : ℝ))) ^ 2 * (1 + ‖ζ‖) ^ s := by gcongr
    _ = C ^ 2 * (1 + ‖ζ‖) ^ (-(2 * N - s)) := by
      rw [mul_pow, mul_assoc, ← Real.rpow_natCast ((1 + ‖ζ‖) ^ (-(N : ℝ))), ← Real.rpow_mul h1.le,
        ← Real.rpow_add h1]
      congr 2; push_cast; ring

/-- **Reproduction** (`p = (2π)^{-d}ψ̌ * p`): `∫ φ(ζ) p(ω-ζ) dζ = p(ω)` for `p` with frequencies in `D`. -/
theorem reproduce (K : ChristoffelKernel D A) {T : Finset V} (hT : ∀ t ∈ T, t ∈ D) (a : V → ℂ) (ω : V) :
    ∫ ζ, K.φ ζ * trigPoly T a (ω - ζ) = trigPoly T a ω := by
  simp_rw [trigPoly, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun t ht => ?_
    have e : (fun ζ => K.φ ζ * (a t * wave t (ω - ζ))) =
        fun ζ => (a t * wave t ω) * (K.φ ζ * wave t (-ζ)) := by
      funext ζ; rw [wave_sub]; ring
    rw [e, integral_const_mul, K.repr t (hT t ht), mul_one]
  · intro t _
    refine (K.integrable.norm.const_mul ‖a t‖).mono' ?_ (ae_of_all _ fun ζ => ?_)
    · exact (K.cont.mul (continuous_const.mul
        ((continuous_wave t).comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_wave, mul_one, mul_comm]

end ChristoffelKernel

/-! ## The weighted Cauchy–Schwarz split -/

/-- `a² ≤ s` in `ℝ≥0∞` gives `a ≤ √s`. -/
lemma le_ofReal_sqrt_of_sq_le {a : ℝ≥0∞} {s : ℝ} (hs : 0 ≤ s) (h : a ^ 2 ≤ ENNReal.ofReal s) :
    a ≤ ENNReal.ofReal (Real.sqrt s) := by
  have ha : a ≠ ∞ := by
    intro h'; rw [h'] at h; simp at h
  rw [← ENNReal.ofReal_toReal ha]
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  have := (ENNReal.toReal_le_toReal (by simpa using ha) ENNReal.ofReal_ne_top).2 h
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hs] at this


/-- **Weighted Cauchy–Schwarz split** (the analytic core of `gd-lem:christ`). Let `φ` reproduce `p` at `ω`
(`p(ω) = ∫ φ(ζ) p(ω-ζ) dζ`), `F > 0`, with `F(ω) ≤ κ F(ω-ζ)` for `|ζ| ≤ R` and `F(ω) ≤ C_F(1+|ζ|)^M F(ω-ζ)` for all
`ζ`. If the local masses of `|p|²F` satisfy `H1: ∫_{|ζ|≤R}|p(ω-ζ)|²F(ω-ζ) ≤ N` and
`H2: ∫|p(ω-ζ)|²F(ω-ζ)(1+|ζ|)^{-r} ≤ C_d N`, and `∫_{|ζ|≤R}|φ|² ≤ X`, `∫_{|ζ|>R}|φ|²(1+|ζ|)^{M+r} ≤ Y`, then
`F(ω)|p(ω)|² ≤ (√(κX) + √(C_F C_d Y))² N`. In case (a) of `gd-lem:christ` (`‖p‖²_F = ∫_{ℝ^d}|p|²F`), `H1`, `H2`
hold with `C_d = 1`, `r = 0`; in case (b) (periodic `F`, `‖p‖²_F = ∫_{C_h}|p|²F`) they are the embedding of
`B(ω,R)` into the torus and the lattice sum bound. -/
theorem core_split (φ p : V → ℂ) (hφ : Continuous φ) (hp : Continuous p) (ω : V)
    (hrep : ∫ ζ, φ ζ * p (ω - ζ) = p ω) (F : V → ℝ) (hF : ∀ x, 0 < F x) (hFm : Measurable F)
    {R r CF M κ X Y Cd N : ℝ} (hκ0 : 0 ≤ κ) (hCF : 0 ≤ CF) (hN : 0 ≤ N) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hCd : 0 ≤ Cd)
    (hκ : ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ κ * F (ω - ζ))
    (hratio : ∀ ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (H1 : ∫⁻ ζ in Metric.closedBall 0 R, ‖p (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ)) ≤ ENNReal.ofReal N)
    (H2 : ∫⁻ ζ, ‖p (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ) * (1 + ‖ζ‖) ^ (-r)) ≤ ENNReal.ofReal (Cd * N))
    (hXb : ∫⁻ ζ in Metric.closedBall 0 R, ‖φ ζ‖ₑ ^ 2 ≤ ENNReal.ofReal X)
    (hYb : ∫⁻ ζ in (Metric.closedBall 0 R)ᶜ, ‖φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r)) ≤
      ENNReal.ofReal Y) :
    F ω * ‖p ω‖ ^ 2 ≤ (√(κ * X) + √(CF * Cd * Y)) ^ 2 * N := by
  set B := Metric.closedBall (0 : V) R with hBdef
  have hB : MeasurableSet B := measurableSet_closedBall
  have hFω := hF ω
  have hsub : Measurable fun ζ : V => ω - ζ := measurable_const.sub measurable_id
  have hφm : Measurable fun ζ => ‖φ ζ‖ₑ := hφ.measurable.eNorm
  have hpm : Measurable fun ζ => ‖p (ω - ζ)‖ₑ := (hp.measurable.comp hsub).eNorm
  have hFs : Measurable fun ζ => F (ω - ζ) := hFm.comp hsub
  have hw : Measurable fun ζ : V => 1 + ‖ζ‖ := measurable_const.add measurable_norm
  have h0 : ‖p ω‖ₑ ≤ ∫⁻ ζ, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ := by
    rw [← hrep]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp_rw [eNorm_mul]
  -- near part
  have hnear : (ENNReal.ofReal √(F ω) * ∫⁻ ζ in B, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ) ^ 2 ≤
      ENNReal.ofReal (κ * X * N) := by
    have e : ENNReal.ofReal √(F ω) * ∫⁻ ζ in B, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ =
        ∫⁻ ζ in B, (‖φ ζ‖ₑ * ENNReal.ofReal √(F ω / F (ω - ζ))) *
          (‖p (ω - ζ)‖ₑ * ENNReal.ofReal √(F (ω - ζ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ζ => ?_
      have hz := hF (ω - ζ)
      have : ENNReal.ofReal √(F ω / F (ω - ζ)) * ENNReal.ofReal √(F (ω - ζ)) = ENNReal.ofReal √(F ω) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (div_nonneg hFω.le hz.le),
          div_mul_cancel₀ _ hz.ne']
      rw [← this]; ring
    rw [e]
    refine (GaussianLean.R1.lintegral_mul_sq_le _ ?_ ?_).trans ?_
    · exact (hφm.mul ((measurable_const.div hFs).sqrt.ennreal_ofReal)).aemeasurable
    · exact (hpm.mul hFs.sqrt.ennreal_ofReal).aemeasurable
    have hu : ∫⁻ ζ in B, (‖φ ζ‖ₑ * ENNReal.ofReal √(F ω / F (ω - ζ))) ^ 2 ≤ ENNReal.ofReal (κ * X) := by
      calc _ ≤ ∫⁻ ζ in B, ENNReal.ofReal κ * ‖φ ζ‖ₑ ^ 2 := by
            refine setLIntegral_mono' hB fun ζ hζ => ?_
            rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
              Real.sq_sqrt (div_nonneg hFω.le (hF _).le), mul_comm]
            gcongr
            rw [div_le_iff₀ (hF _)]
            exact hκ ζ (by simpa [hBdef] using hζ)
        _ = ENNReal.ofReal κ * ∫⁻ ζ in B, ‖φ ζ‖ₑ ^ 2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal κ * ENNReal.ofReal X := by gcongr
        _ = _ := (ENNReal.ofReal_mul hκ0).symm
    have hv : ∫⁻ ζ in B, (‖p (ω - ζ)‖ₑ * ENNReal.ofReal √(F (ω - ζ))) ^ 2 ≤ ENNReal.ofReal N := by
      refine le_trans (le_of_eq ?_) H1
      refine lintegral_congr fun ζ => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hF _).le]
    calc _ ≤ ENNReal.ofReal (κ * X) * ENNReal.ofReal N := by gcongr
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg hκ0 hX)).symm
  -- far part
  have hfar : (ENNReal.ofReal √(F ω) * ∫⁻ ζ in Bᶜ, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ) ^ 2 ≤
      ENNReal.ofReal (CF * Y * (Cd * N)) := by
    have e : ENNReal.ofReal √(F ω) * ∫⁻ ζ in Bᶜ, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ =
        ∫⁻ ζ in Bᶜ, (‖φ ζ‖ₑ * ENNReal.ofReal √(F ω / F (ω - ζ) * (1 + ‖ζ‖) ^ r)) *
          (‖p (ω - ζ)‖ₑ * ENNReal.ofReal √(F (ω - ζ) * (1 + ‖ζ‖) ^ (-r))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ζ => ?_
      have hz := hF (ω - ζ)
      have h1 : 0 < 1 + ‖ζ‖ := by positivity
      have hr1 : (1 + ‖ζ‖) ^ r * (1 + ‖ζ‖) ^ (-r) = 1 := by
        rw [← Real.rpow_add h1]; simp
      have : ENNReal.ofReal √(F ω / F (ω - ζ) * (1 + ‖ζ‖) ^ r) *
          ENNReal.ofReal √(F (ω - ζ) * (1 + ‖ζ‖) ^ (-r)) = ENNReal.ofReal √(F ω) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
        congr 2
        calc F ω / F (ω - ζ) * (1 + ‖ζ‖) ^ r * (F (ω - ζ) * (1 + ‖ζ‖) ^ (-r))
            = F ω * (F (ω - ζ) / F (ω - ζ)) * ((1 + ‖ζ‖) ^ r * (1 + ‖ζ‖) ^ (-r)) := by ring
          _ = F ω := by rw [hr1, div_self hz.ne']; ring
      rw [← this]; ring
    rw [e]
    refine (GaussianLean.R1.lintegral_mul_sq_le _ ?_ ?_).trans ?_
    · exact (hφm.mul (((measurable_const.div hFs).mul (hw.pow_const r)).sqrt.ennreal_ofReal)).aemeasurable
    · exact (hpm.mul ((hFs.mul (hw.pow_const (-r))).sqrt.ennreal_ofReal)).aemeasurable
    have hu : ∫⁻ ζ in Bᶜ, (‖φ ζ‖ₑ * ENNReal.ofReal √(F ω / F (ω - ζ) * (1 + ‖ζ‖) ^ r)) ^ 2 ≤
        ENNReal.ofReal (CF * Y) := by
      calc _ ≤ ∫⁻ ζ in Bᶜ, ENNReal.ofReal CF * (‖φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r))) := by
            refine lintegral_mono fun ζ => ?_
            have hz := hF (ω - ζ)
            have h1 : 0 < 1 + ‖ζ‖ := by positivity
            rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
              mul_left_comm, ← ENNReal.ofReal_mul hCF]
            refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by simp)
            rw [Real.rpow_add h1, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).2 (hratio ζ)) (by positivity)
        _ = ENNReal.ofReal CF * ∫⁻ ζ in Bᶜ, ‖φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal CF * ENNReal.ofReal Y := by gcongr
        _ = _ := (ENNReal.ofReal_mul hCF).symm
    have hv : ∫⁻ ζ in Bᶜ, (‖p (ω - ζ)‖ₑ * ENNReal.ofReal √(F (ω - ζ) * (1 + ‖ζ‖) ^ (-r))) ^ 2 ≤
        ENNReal.ofReal (Cd * N) := by
      refine (setLIntegral_le_lintegral _ _).trans (le_trans (le_of_eq ?_) H2)
      refine lintegral_congr fun ζ => ?_
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_pos (hF _) (Real.rpow_pos_of_pos (by positivity) _)).le]
    calc _ ≤ ENNReal.ofReal (CF * Y) * ENNReal.ofReal (Cd * N) := by gcongr
      _ = _ := (ENNReal.ofReal_mul (mul_nonneg hCF hY)).symm
  -- combine
  have hsum : ENNReal.ofReal (√(F ω) * ‖p ω‖) ≤
      ENNReal.ofReal (√(κ * X * N) + √(CF * Y * (Cd * N))) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm,
      ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    calc ENNReal.ofReal √(F ω) * ‖p ω‖ₑ ≤ ENNReal.ofReal √(F ω) * ∫⁻ ζ, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ := by
          gcongr
      _ = ENNReal.ofReal √(F ω) * (∫⁻ ζ in B, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ) +
          ENNReal.ofReal √(F ω) * ∫⁻ ζ in Bᶜ, ‖φ ζ‖ₑ * ‖p (ω - ζ)‖ₑ := by
          rw [← lintegral_add_compl _ hB, mul_add]
      _ ≤ _ := add_le_add (le_ofReal_sqrt_of_sq_le (by positivity) hnear)
          (le_ofReal_sqrt_of_sq_le (by positivity) hfar)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
  have hsq := pow_le_pow_left₀ (by positivity) hreal 2
  calc F ω * ‖p ω‖ ^ 2 = (√(F ω) * ‖p ω‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hFω.le]
    _ ≤ (√(κ * X * N) + √(CF * Y * (Cd * N))) ^ 2 := hsq
    _ = (√(κ * X) + √(CF * Cd * Y)) ^ 2 * N := by
      rw [Real.sqrt_mul (mul_nonneg hκ0 hX) N, show CF * Y * (Cd * N) = CF * Cd * Y * N by ring,
        Real.sqrt_mul (by positivity : 0 ≤ CF * Cd * Y) N, ← add_mul, mul_pow, Real.sq_sqrt hN]


/-! ## The cutoff and the kernel -/

/-- **Smooth cutoff.** For bounded `D` and `η > 0` there is `ψ ∈ C_c^∞`, `0 ≤ ψ ≤ 1`, `ψ = 1` on `D̄`, with
`∫ψ² ≤ |D̄| + η` (outer regularity of Lebesgue measure and the smooth Urysohn lemma
`exists_contDiff_support_eq_eq_one_iff`). -/
theorem exists_cutoff {D : Set V} (hD : Bornology.IsBounded D) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ closure D, ψ x = 1) ∧
      ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) ≤ volume (closure D) + ENNReal.ofReal η := by
  have hK : IsCompact (closure D) := hD.isCompact_closure
  obtain ⟨U, hKU, hUo, hUlt⟩ := (closure D).exists_isOpen_lt_of_lt
    (volume (closure D) + ENNReal.ofReal η)
    (ENNReal.lt_add_right hK.measure_lt_top.ne (by simpa using hη))
  obtain ⟨ρ, hρ⟩ := hD.closure.subset_ball (0 : V)
  set W := U ∩ Metric.ball (0 : V) ρ
  have hWo : IsOpen W := hUo.inter Metric.isOpen_ball
  have hKW : closure D ⊆ W := subset_inter hKU hρ
  obtain ⟨ψ, hψs, hψr, hψsupp, hψ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hWo isClosed_closure hKW
  refine ⟨ψ, hψs, ?_, fun x => hψr (mem_range_self x), fun x hx => (hψ1 x).1 hx, ?_⟩
  · unfold HasCompactSupport tsupport
    rw [hψsupp]
    exact (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
  · calc ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) ≤ ∫⁻ x, W.indicator 1 x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ W
          · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one]
            have := hψr (mem_range_self x)
            nlinarith [this.1, this.2]
          · have : ψ x = 0 := by
              rw [← Function.notMem_support, hψsupp]; exact hx
            simp [this]
      _ = volume W := lintegral_indicator_one hWo.measurableSet
      _ ≤ volume U := measure_mono inter_subset_left
      _ ≤ _ := hUlt.le

open FourierTransform SchwartzMap in
/-- **Existence of the kernel** `φ = (2π)^{-d}ψ̌`: for bounded `D` and `η > 0`, a Christoffel kernel with
`∫|φ|² ≤ (2π)^{-d}(|D̄| + η)`. Reproduction is Fourier inversion `𝓕(𝓕⁻ψ) = ψ` for Schwartz functions after the
change of variables `ζ = 2πv`; the `L²` bound is Plancherel `∫|𝓕⁻ψ|² = ∫|ψ|²`. -/
theorem exists_christoffelKernel {D : Set V} (hD : Bornology.IsBounded D) {η : ℝ} (hη : 0 < η) :
    Nonempty (ChristoffelKernel D (((2 * π) ^ finrank ℝ V)⁻¹ * ((volume (closure D)).toReal + η))) := by
  obtain ⟨ψ, hψs, hψc, hψr, hψ1, hψ2⟩ := exists_cutoff hD hη
  set d := finrank ℝ V
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set c₀ : ℝ := ((2 * π) ^ d)⁻¹ with hc₀
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψs
  have hcs : HasCompactSupport (fun x => (ψ x : ℂ)) := hψc.comp_left Complex.ofReal_zero
  set S : 𝓢(V, ℂ) := hcs.toSchwartzMap hsm
  have hS : ∀ x, S x = (ψ x : ℂ) := fun x => rfl
  set G : 𝓢(V, ℂ) := 𝓕⁻ S
  set L : V ≃L[ℝ] V := (LinearEquiv.smulOfNeZero ℝ V (2 * π)⁻¹ (inv_ne_zero h2π.ne')).toContinuousLinearEquiv
  set Φ : 𝓢(V, ℂ) := c₀ • compCLMOfContinuousLinearEquiv ℂ L G
  have hΦ : ∀ ζ, Φ ζ = (c₀ : ℂ) * G ((2 * π)⁻¹ • ζ) := fun ζ => by
    simp [Φ, L, Complex.real_smul]
  refine ⟨{ φ := Φ, cont := Φ.continuous, decay := ?_, repr := ?_, l2 := ?_ }⟩
  · intro N
    refine ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) Φ, fun ζ => ?_⟩
    simpa using one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) le_rfl le_rfl Φ ζ
  · intro t ht
    have hG : ∀ v, (𝓕 (G : V → ℂ)) v = (ψ v : ℂ) := fun v => by
      rw [← fourier_coe, show 𝓕 G = S from fourier_fourierInv_eq S, hS]
    set f : V → ℂ := fun v => (c₀ : ℂ) * (G v * wave t (-((2 * π) • v)))
    have e1 : (fun ζ => Φ ζ * wave t (-ζ)) = fun ζ => f ((2 * π)⁻¹ • ζ) := by
      funext ζ
      simp only [f, hΦ, smul_smul, mul_inv_cancel₀ h2π.ne', one_smul]
      ring
    rw [e1, Measure.integral_comp_inv_smul_of_nonneg volume _ h2π.le, integral_const_mul]
    have e2 : ∫ v, G v * wave t (-((2 * π) • v)) = 𝓕 (G : V → ℂ) t := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [wave, smul_eq_mul, inner_neg_right, inner_smul_right, real_inner_comm t v]
      rw [mul_comm]; congr 2; push_cast; ring
    rw [e2, hG, hψ1 t (subset_closure ht), Complex.ofReal_one, mul_one, Complex.real_smul, hc₀]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  · have hint : ∀ g : 𝓢(V, ℂ), Integrable (fun x => ‖g x‖ ^ 2) :=
      fun g => (g.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
    have hl : ∀ g : 𝓢(V, ℂ), ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := fun g => by
      rw [ofReal_integral_eq_lintegral_ofReal (hint g) (ae_of_all _ fun x => by positivity)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hPl : ∫ x, ‖G x‖ ^ 2 = ∫ x, ‖S x‖ ^ 2 := integral_norm_sq_fourierInv S
    have hΦ2 : ∫ ζ, ‖Φ ζ‖ ^ 2 = c₀ * ∫ x, ‖G x‖ ^ 2 := by
      have e : (fun ζ => ‖Φ ζ‖ ^ 2) = fun ζ => c₀ ^ 2 * ‖G ((2 * π)⁻¹ • ζ)‖ ^ 2 := by
        funext ζ
        rw [hΦ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [e, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖G x‖ ^ 2) h2π.le, smul_eq_mul,
        ← mul_assoc, hc₀]
      congr 1
      field_simp
      rfl
    have hS2 : ENNReal.ofReal (∫ x, ‖S x‖ ^ 2) ≤ ENNReal.ofReal ((volume (closure D)).toReal + η) := by
      rw [← hl S, ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le,
        ENNReal.ofReal_toReal (hD.isCompact_closure.measure_lt_top.ne)]
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hψ2
      rw [hS, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hS0 : 0 ≤ ∫ x, ‖S x‖ ^ 2 := integral_nonneg fun x => by positivity
    rw [hl Φ, hΦ2, hPl]
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hS2


/-! ## Case (a): the Christoffel function of the domain -/

/-- Tails of a finite lower integral: `∫_{|ζ|>R} g ≤ δ` for `R` large. -/
lemma exists_tail_le {g : V → ℝ≥0∞} (hg : Measurable g) (hfin : ∫⁻ ζ, g ζ ≠ ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∫⁻ ζ in (Metric.closedBall (0 : V) R)ᶜ, g ζ ≤ δ := by
  have hlim : Tendsto (fun n : ℕ => ∫⁻ ζ, (Metric.closedBall (0 : V) n)ᶜ.indicator g ζ) atTop
      (𝓝 (∫⁻ _ : V, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence g
      (fun n => hg.indicator measurableSet_closedBall.compl)
      (fun n => ae_of_all _ fun ζ => indicator_le_self _ _ ζ) hfin (ae_of_all _ fun ζ => ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖ζ‖⌉₊) fun n hn => ?_
    refine indicator_of_notMem ?_ _
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_not]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [lintegral_zero] at hlim
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_atTop_zero.1 hlim) δ hδ
  refine ⟨n, n.cast_nonneg, ?_⟩
  rw [← lintegral_indicator measurableSet_closedBall.compl]
  exact hn n le_rfl

/-- **Local-mass inputs** (`H1`, `H2` of `core_split`) for the weight `F`, the frequencies `T` and a squared norm
`nrm` on trigonometric polynomials (`∫_{ℝ^d}|p|²F` in case (a) of `gd-lem:christ`, `∫_{C_h}|p|²F` in case (b)):
radius `R`, exponent `r`, constant `C_d`. -/
def LocalMass (F : V → ℝ) (T : Finset V) (nrm : (V → ℂ) → ℝ≥0∞) (R r Cd : ℝ) : Prop :=
  ∀ (a : V → ℂ) (ω : V),
    ∫⁻ ζ in Metric.closedBall 0 R, ‖trigPoly T a (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ)) ≤
      nrm (trigPoly T a) ∧
    ∫⁻ ζ, ‖trigPoly T a (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ) * (1 + ‖ζ‖) ^ (-r)) ≤
      ENNReal.ofReal Cd * nrm (trigPoly T a)

/-- The squared weighted norm of case (a), `‖p‖²_F = ∫_{ℝ^d}|p|²F`. -/
def wnorm (F : V → ℝ) (p : V → ℂ) : ℝ≥0∞ := ∫⁻ x, ‖p x‖ₑ ^ 2 * ENNReal.ofReal (F x)

/-- **Local masses in case (a)**: for `‖p‖²_F = ∫_{ℝ^d}|p|²F`, `H1`, `H2` hold for every `R`, with `r = 0`, `C_d = 1`
(translation and reflection invariance of Lebesgue measure). -/
lemma localMass_wnorm (F : V → ℝ) (T : Finset V) (R : ℝ) :
    LocalMass F T (wnorm F) R 0 1 := by
  intro a ω
  have htr : ∫⁻ ζ, ‖trigPoly T a (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ)) = wnorm F (trigPoly T a) :=
    lintegral_sub_left_eq_self (fun x => ‖trigPoly T a x‖ₑ ^ 2 * ENNReal.ofReal (F x)) ω
  refine ⟨(setLIntegral_le_lintegral _ _).trans htr.le, ?_⟩
  rw [ENNReal.ofReal_one, one_mul, ← htr]
  refine lintegral_mono fun ζ => mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by simp)
  simp

lemma localMass_apply {F : V → ℝ} {T : Finset V} {nrm : (V → ℂ) → ℝ≥0∞} {R r Cd : ℝ} (hCd : 0 ≤ Cd)
    (hL : LocalMass F T nrm R r Cd) (a : V → ℂ) (ω : V) {N : ℝ} (hN : nrm (trigPoly T a) ≤ ENNReal.ofReal N) :
    ∫⁻ ζ in Metric.closedBall 0 R, ‖trigPoly T a (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ)) ≤
      ENNReal.ofReal N ∧
    ∫⁻ ζ, ‖trigPoly T a (ω - ζ)‖ₑ ^ 2 * ENNReal.ofReal (F (ω - ζ) * (1 + ‖ζ‖) ^ (-r)) ≤
      ENNReal.ofReal (Cd * N) := by
  obtain ⟨h1, h2⟩ := hL a ω
  refine ⟨h1.trans hN, h2.trans ?_⟩
  rw [ENNReal.ofReal_mul hCd]; gcongr

/-- **`gd-lem:christ`(1), general norm.** For bounded `D`, `C_F ≥ 0`, `M`, `r`, `C_d ≥ 0` there is `C₀` (depending
only on `D`, `C_F`, `M`, `r`, `C_d`) such that for every weight `F > 0` with `F(ω) ≤ C_F(1+|ζ|)^M F(ω-ζ)`, every
finite `T ⊆ D`, every squared norm `nrm` with the local-mass inputs at radius `0`, and every `p` with frequencies in
`T`, `nrm p ≤ N`: `F(ω)|p(ω)|² ≤ C₀ N`, i.e. `k_F F ≤ C₀`. -/
theorem christoffel_bound_gen {D : Set V} (hD : Bornology.IsBounded D) (CF M r Cd : ℝ) (hCF : 0 ≤ CF)
    (hCd : 0 ≤ Cd) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ nrm : (V → ℂ) → ℝ≥0∞, LocalMass F T nrm 0 r Cd →
      ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N → nrm (trigPoly T a) ≤ ENNReal.ofReal N →
      ∀ ω, F ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N := by
  obtain ⟨K⟩ := exists_christoffelKernel hD one_pos
  set A := ((2 * π) ^ finrank ℝ V)⁻¹ * ((volume (closure D)).toReal + 1)
  have hA : 0 ≤ A := by positivity
  set Y := (∫⁻ ζ, ‖K.φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r))).toReal
  refine ⟨(√(1 * A) + √(CF * Cd * Y)) ^ 2, by positivity,
    fun F hF hFm hratio T hT nrm hL a N hN0 hN ω => ?_⟩
  obtain ⟨H1, H2⟩ := localMass_apply hCd hL a ω hN
  refine core_split K.φ _ K.cont (continuous_trigPoly T a) ω (K.reproduce hT a ω) F hF hFm zero_le_one hCF hN0
    hA ENNReal.toReal_nonneg hCd (fun ζ hζ => ?_) (hratio ω) H1 H2
    ((setLIntegral_le_lintegral _ _).trans K.l2) ?_
  · rw [norm_le_zero_iff.1 hζ, sub_zero, one_mul]
  · rw [ENNReal.ofReal_toReal (K.lintegral_weight_lt_top _).ne]
    exact setLIntegral_le_lintegral _ _

/-- **`gd-lem:christ`(1) / `thm:bound`(b), first claim (case (a)).** `C₀` depends only on `D`, `C_F`, `M`: for every
`F > 0` with the ratio bound, every finite `T ⊆ D` and `p` with frequencies in `T`, `∫|p|²F ≤ N`:
`F(ω)|p(ω)|² ≤ C₀ N`. -/
theorem christoffel_bound {D : Set V} (hD : Bornology.IsBounded D) (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N →
      ∫⁻ x, ‖trigPoly T a x‖ₑ ^ 2 * ENNReal.ofReal (F x) ≤ ENNReal.ofReal N →
      ∀ ω, F ω * ‖trigPoly T a ω‖ ^ 2 ≤ C₀ * N := by
  obtain ⟨C₀, hC₀, h⟩ := christoffel_bound_gen hD CF M 0 1 hCF zero_le_one
  exact ⟨C₀, hC₀, fun F hF hFm hratio T hT a N hN0 hN =>
    h F hF hFm hratio T hT (wnorm F) (localMass_wnorm F T 0) a N hN0 hN⟩

/-- The parameter choice in `christoffel_sharp`. -/
lemma sharp_param {a A₀ e ε CF Cd δ : ℝ} (ha : 0 < a) (hA : 0 < A₀) (he0 : 0 < e) (he1 : e ≤ 1) (heε : e ≤ ε)
    (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd) (hδ : δ = e ^ 2 * a * A₀ / (16 * ((CF + 1) * (Cd + 1)))) :
    (√((1 + e / 8) * (a * (A₀ + e * A₀ / 8))) + √(CF * Cd * δ)) ^ 2 ≤ (1 + ε) * (a * A₀) := by
  set s := √((1 + e / 8) * (a * (A₀ + e * A₀ / 8)))
  set t := √(CF * Cd * δ)
  have hP : 0 < a * A₀ := mul_pos ha hA
  have hs2 : s ^ 2 = (1 + e / 8) ^ 2 * (a * A₀) := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have ht2 : t ^ 2 ≤ e ^ 2 * (a * A₀) / 16 := by
    rw [Real.sq_sqrt (by positivity), hδ]
    have hden : 0 < 16 * ((CF + 1) * (Cd + 1)) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
    have hc : CF * Cd ≤ (CF + 1) * (Cd + 1) := by nlinarith
    have : 0 ≤ e ^ 2 * a * A₀ := by positivity
    nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hcross : 2 * e * s * t ≤ e ^ 2 * s ^ 2 / 4 + 4 * t ^ 2 := by nlinarith [sq_nonneg (e * s / 2 - 2 * t)]
  have key : e * (s + t) ^ 2 ≤ e * ((1 + e) * (a * A₀)) := by
    calc e * (s + t) ^ 2 = e * s ^ 2 + 2 * e * s * t + e * t ^ 2 := by ring
      _ ≤ (e + e ^ 2 / 4) * s ^ 2 + (4 + e) * t ^ 2 := by nlinarith
      _ ≤ (e + e ^ 2 / 4) * ((1 + e / 8) ^ 2 * (a * A₀)) + (4 + e) * (e ^ 2 * (a * A₀) / 16) := by
          rw [hs2]; gcongr
      _ = e * ((1 + e / 4) * (1 + e / 8) ^ 2 + (4 + e) * e / 16) * (a * A₀) := by ring
      _ ≤ e * (1 + e) * (a * A₀) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ he0.le) hP.le
          nlinarith [mul_pos he0 he0, mul_pos (mul_pos he0 he0) he0]
      _ = _ := by ring
  have h1 := le_of_mul_le_mul_left key he0
  calc (s + t) ^ 2 ≤ (1 + e) * (a * A₀) := h1
    _ ≤ (1 + ε) * (a * A₀) := by gcongr

/-- **`gd-lem:christ`(2), general norm.** For bounded `D` with `|D̄| > 0` and every `ε > 0` there are `R ≥ 0`,
`η > 0`, depending only on `ε`, `C_F`, `M`, `r`, `C_d`, `D`, such that for every weight `F > 0` with the ratio bound
`(C_F, M)`, every finite `T ⊆ D`, every squared norm with the local-mass inputs at radius `R`, every `ω` with
`κ_R(ω) ≤ 1+η` (`F(ω) ≤ (1+η)F(ω-ζ)` for `|ζ| ≤ R`), and every `p` with frequencies in `T`, `nrm p ≤ N`:
`F(ω)|p(ω)|² ≤ (1+ε)|D̄|(2π)^{-d} N`. -/
theorem christoffel_sharp_gen {D : Set V} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M r Cd : ℝ) (hCF : 0 ≤ CF) (hCd : 0 ≤ Cd) :
    ∀ ε > 0, ∃ R η : ℝ, 0 ≤ R ∧ 0 < η ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ nrm : (V → ℂ) → ℝ≥0∞, LocalMass F T nrm R r Cd →
      ∀ ω, (∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ)) →
      ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N → nrm (trigPoly T a) ≤ ENNReal.ofReal N →
      F ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V) * N := by
  intro ε hε
  set e := min ε 1
  have he0 : 0 < e := lt_min hε one_pos
  set A₀ := (volume (closure D)).toReal
  set a := ((2 * π) ^ finrank ℝ V)⁻¹ with haDef
  have ha : 0 < a := by positivity
  obtain ⟨K⟩ := exists_christoffelKernel hD (η := e * A₀ / 8) (by positivity)
  set δ := e ^ 2 * a * A₀ / (16 * ((CF + 1) * (Cd + 1)))
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR0, hR⟩ := exists_tail_le (g := fun ζ => ‖K.φ ζ‖ₑ ^ 2 * ENNReal.ofReal ((1 + ‖ζ‖) ^ (M + r)))
    ((K.cont.measurable.eNorm.pow_const 2).mul (by fun_prop)) (K.lintegral_weight_lt_top _).ne
    (ENNReal.ofReal_pos.2 hδ)
  refine ⟨R, e / 8, hR0, by positivity, fun F hF hFm hratio T hT nrm hL ω hκ a' N hN0 hN => ?_⟩
  obtain ⟨H1, H2⟩ := localMass_apply hCd hL a' ω hN
  have hc := core_split K.φ _ K.cont (continuous_trigPoly T a') ω (K.reproduce hT a' ω) F hF hFm
    (by positivity) hCF hN0 (by positivity) hδ.le hCd hκ (hratio ω) H1 H2
    ((setLIntegral_le_lintegral _ _).trans K.l2) hR
  refine hc.trans ?_
  have hp := sharp_param ha hD0 he0 (min_le_right _ _) (min_le_left _ _) hCF hCd
    (show δ = e ^ 2 * a * A₀ / (16 * ((CF + 1) * (Cd + 1))) from rfl)
  refine (mul_le_mul_of_nonneg_right hp hN0).trans_eq ?_
  rw [haDef, div_eq_mul_inv]; ring

/-- **`gd-lem:christ`(2) / `thm:bound`(b), sharp constant (case (a)).** For bounded `D` with `|D̄| > 0` and every
`ε > 0` there are `R ≥ 0`, `η > 0`, depending only on `ε`, `C_F`, `M`, `D`, such that for every weight `F > 0` with the
ratio bound `(C_F, M)`, every `ω` with `κ_R(ω) ≤ 1+η`, every finite `T ⊆ D` and `p` with frequencies in `T`,
`∫|p|²F ≤ N`: `F(ω)|p(ω)|² ≤ (1+ε)|D̄|(2π)^{-d} N`. (`|D̄| = |D|` in the paper.) -/
theorem christoffel_sharp {D : Set V} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) :
    ∀ ε > 0, ∃ R η : ℝ, 0 ≤ R ∧ 0 < η ∧ ∀ F : V → ℝ, (∀ x, 0 < F x) → Measurable F →
      (∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ)) → ∀ ω, (∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ)) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N →
      ∫⁻ x, ‖trigPoly T a x‖ₑ ^ 2 * ENNReal.ofReal (F x) ≤ ENNReal.ofReal N →
      F ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V) * N := by
  intro ε hε
  obtain ⟨R, η, hR, hη, h⟩ := christoffel_sharp_gen hD hD0 CF M 0 1 hCF zero_le_one ε hε
  exact ⟨R, η, hR, hη, fun F hF hFm hratio ω hκ T hT a N hN0 hN =>
    h F hF hFm hratio T hT (wnorm F) (localMass_wnorm F T R) ω hκ a N hN0 hN⟩

/-- **`thm:bound`(b) under `ass:f`(ii)**: if `δ_R(ρ) → 1` (for every `R`, `η > 0` there is `ρ` with
`F(ω) ≤ (1+η)F(ω-ζ)` for `|ω| ≥ ρ`, `|ζ| ≤ R`), then for every `ε > 0` there is `ρ` with
`F(ω)|p(ω)|² ≤ (1+ε)|D̄|(2π)^{-d}‖p‖²_F` for `|ω| ≥ ρ` and every `p` with frequencies in `D`. -/
theorem christoffel_sharp_far {D : Set V} (hD : Bornology.IsBounded D) (hD0 : 0 < (volume (closure D)).toReal)
    (CF M : ℝ) (hCF : 0 ≤ CF) (F : V → ℝ) (hF : ∀ x, 0 < F x) (hFm : Measurable F)
    (hratio : ∀ ω ζ, F ω ≤ CF * (1 + ‖ζ‖) ^ M * F (ω - ζ))
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F ω ≤ (1 + η) * F (ω - ζ)) :
    ∀ ε > 0, ∃ ρ : ℝ, ∀ ω, ρ ≤ ‖ω‖ → ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ (a : V → ℂ) (N : ℝ), 0 ≤ N →
      ∫⁻ x, ‖trigPoly T a x‖ₑ ^ 2 * ENNReal.ofReal (F x) ≤ ENNReal.ofReal N →
      F ω * ‖trigPoly T a ω‖ ^ 2 ≤ (1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V) * N := by
  intro ε hε
  obtain ⟨R, η, -, hη, h⟩ := christoffel_sharp hD hD0 CF M hCF ε hε
  obtain ⟨ρ, hρ⟩ := hslow R η hη
  exact ⟨ρ, fun ω hω => h F hF hFm hratio ω (hρ ω hω)⟩

end GaussianLean.Christoffel
