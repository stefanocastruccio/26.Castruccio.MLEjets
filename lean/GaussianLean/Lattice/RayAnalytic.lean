import Mathlib
import GaussianLean.Lattice.FullPowerSums

/-!
# Analyticity of the lattice power sum along a ray, and the identity theorem

(MLE-jets paper, `lem:bandmatern`, Steps 1–2, `supp/part3.tex`.)

For a unit vector `e ∈ ℝ^d`, the restriction `t ↦ Ψ_b(te)` of `Ψ_b(w) = ∑_q |w + 2πq|^{-2b}` to the ray
`(0, π)` extends holomorphically to the sector `Ω = {z : 0 < Re z < π, |Im z| < Re z/2}`: with
`Q_q(z) = ∑_i (z e_i + 2πq_i)²` (so `Q_q(t) = |te + 2πq|²`), `Re Q_q(z) ≥ (3/4)|Re z · e + 2πq|²` on `Ω`, and
`∑_q Q_q(z)^{-b}`, `∑_q -log Q_q(z) · Q_q(z)^{-b}` converge uniformly on `Ω` away from the `q = 0` term
(`differentiableOn_rayExt`). The same holds for `∂_bΨ_b`.

By the identity theorem (`raySector_eqOn`), a relation `Ψ_β = κΨ_{β₀}` or `∂_bΨ_b = cΨ_b` on the segment
`π/4 < t < π/2` of the ray propagates to `0 < t < π`, where it contradicts the behaviour at `w → 0`
(`Lattice/FullPowerSums`): this gives `latPowSum_ray_not_prop` and `latPowSumD_ray_not_prop`.

Only one-variable complex analysis is used (Mathlib's `DifferentiableOn.analyticOnNhd` and
`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`): restricting to a ray avoids real-analyticity in
several variables, and also covers `d = 1`, where `ℝ ∖ 2πℤ` is not connected.
-/

open Metric Set Filter Topology
open scoped Real

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The sector `Ω = {z : 0 < Re z < π, |Im z| < Re z / 2}`. -/
def raySector : Set ℂ := {z | 0 < z.re ∧ z.re < π ∧ |z.im| < z.re / 2}

lemma isOpen_raySector : IsOpen raySector := by
  simp only [raySector, ofPred_and]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs (Complex.continuous_re.div_const 2)))

lemma convex_raySector : Convex ℝ raySector := by
  intro z₁ h₁ z₂ h₂ a b ha hb hab
  obtain ⟨h11, h12, h13⟩ := h₁
  obtain ⟨h21, h22, h23⟩ := h₂
  simp only [raySector, mem_ofPred_eq, Complex.add_re, Complex.smul_re, Complex.add_im,
    Complex.smul_im, smul_eq_mul]
  have hm := lt_min h11 h21
  have hM := max_lt h12 h22
  have e1 := mul_le_mul_of_nonneg_left (min_le_left z₁.re z₂.re) ha
  have e2 := mul_le_mul_of_nonneg_left (min_le_right z₁.re z₂.re) hb
  have e3 := mul_le_mul_of_nonneg_left (le_max_left z₁.re z₂.re) ha
  have e4 := mul_le_mul_of_nonneg_left (le_max_right z₁.re z₂.re) hb
  have hmin : min z₁.re z₂.re ≤ a * z₁.re + b * z₂.re := by nlinarith
  have hmax : a * z₁.re + b * z₂.re ≤ max z₁.re z₂.re := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  set m := min (z₁.re / 2 - |z₁.im|) (z₂.re / 2 - |z₂.im|)
  have hm' : 0 < m := lt_min (by linarith) (by linarith)
  have f1 := mul_le_mul_of_nonneg_left (min_le_left (z₁.re / 2 - |z₁.im|) (z₂.re / 2 - |z₂.im|)) ha
  have f2 := mul_le_mul_of_nonneg_left (min_le_right (z₁.re / 2 - |z₁.im|) (z₂.re / 2 - |z₂.im|)) hb
  calc |a * z₁.im + b * z₂.im| ≤ a * |z₁.im| + b * |z₂.im| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < (a * z₁.re + b * z₂.re) / 2 := by nlinarith

lemma ofReal_mem_raySector {t : ℝ} (ht0 : 0 < t) (htπ : t < π) : (t : ℂ) ∈ raySector := by
  simp only [raySector, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  exact ⟨ht0, htπ, by linarith⟩

/-- `Q_q(z) = ∑_i (z e_i + 2πq_i)²`, the complexification of `|te + 2πq|²`. -/
noncomputable def rayQ (e : Freq d) (q : Fin d → ℤ) (z : ℂ) : ℂ :=
  ∑ i, (z * (e i : ℂ) + (latticePt d (2 * π) q i : ℂ)) ^ 2

lemma rayQ_re (e : Freq d) (q : Fin d → ℤ) (z : ℂ) :
    (rayQ e q z).re = ‖z.re • e + latticePt d (2 * π) q‖ ^ 2 - z.im ^ 2 * ‖e‖ ^ 2 := by
  have h : ∀ i, ((z * (e i : ℂ) + (latticePt d (2 * π) q i : ℂ)) ^ 2).re =
      (z.re * e i + latticePt d (2 * π) q i) ^ 2 - z.im ^ 2 * (e i) ^ 2 := by
    intro i; simp [sq]; ring
  simp only [rayQ, Complex.re_sum, h, Finset.sum_sub_distrib, EuclideanSpace.real_norm_sq_eq,
    ← Finset.mul_sum, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

lemma rayQ_ofReal (e : Freq d) (q : Fin d → ℤ) (t : ℝ) :
    rayQ e q (t : ℂ) = ((‖t • e + latticePt d (2 * π) q‖ ^ 2 : ℝ) : ℂ) := by
  simp only [rayQ, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_pow,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]

lemma re_le_norm_add {e : Freq d} (he : ‖e‖ = 1) {z : ℂ} (hz : z ∈ raySector) (q : Fin d → ℤ) :
    z.re ≤ ‖z.re • e + latticePt d (2 * π) q‖ := by
  obtain ⟨h1, h2, _⟩ := hz
  have hn : ‖z.re • e‖ = z.re := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg h1.le]
  by_cases hq : q = 0
  · subst hq; simp [hn]
  · have := half_norm_le_norm_add (u := z.re • e) (by rw [hn]; exact h2.le) hq
    have := two_pi_le_norm_latticePt (d := d) hq
    linarith

/-- `Re Q_q(z) ≥ (3/4)|Re z · e + 2πq|²` on the sector. -/
lemma rayQ_re_ge {e : Freq d} (he : ‖e‖ = 1) {z : ℂ} (hz : z ∈ raySector) (q : Fin d → ℤ) :
    3 / 4 * ‖z.re • e + latticePt d (2 * π) q‖ ^ 2 ≤ (rayQ e q z).re := by
  rw [rayQ_re, he]
  have h1 := re_le_norm_add he hz q
  obtain ⟨h0, _, h3⟩ := hz
  have h4 : z.im ^ 2 ≤ (z.re / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3.le 2
  nlinarith

lemma rayQ_re_pos {e : Freq d} (he : ‖e‖ = 1) {z : ℂ} (hz : z ∈ raySector) (q : Fin d → ℤ) :
    0 < (rayQ e q z).re := by
  have h1 := re_le_norm_add he hz q
  have h2 := rayQ_re_ge he hz q
  have h0 := hz.1
  nlinarith

lemma rayQ_re_ge_lattice {e : Freq d} (he : ‖e‖ = 1) {z : ℂ} (hz : z ∈ raySector) {q : Fin d → ℤ}
    (hq : q ≠ 0) : 3 / 16 * ‖latticePt d (2 * π) q‖ ^ 2 ≤ (rayQ e q z).re := by
  have hn : ‖z.re • e‖ = z.re := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hz.1.le]
  have h1 := half_norm_le_norm_add (u := z.re • e) (by rw [hn]; exact hz.2.1.le) hq
  have h2 := rayQ_re_ge he hz q
  have h3 : 0 ≤ ‖latticePt d (2 * π) q‖ := norm_nonneg _
  nlinarith

/-- The holomorphic extension `g(Q_0(z)) + ∑_{q≠0} g(Q_q(z))`. -/
noncomputable def rayExt (g : ℂ → ℂ) (e : Freq d) (z : ℂ) : ℂ :=
  g (rayQ e 0 z) + ∑' p : {p : Fin d → ℤ // p ≠ 0}, g (rayQ e p z)

/-- **Holomorphy of the extension** on the sector, for `g` holomorphic on the right half-plane with
`|g(ζ)| ≤ K|ζ|^{-s}` for `|ζ| ≥ 1`, `2s > d`. -/
theorem differentiableOn_rayExt {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {ζ | 0 < ζ.re}) {K s : ℝ}
    (hK : 0 ≤ K) (hs : (d : ℝ) < 2 * s)
    (hgK : ∀ ζ : ℂ, 0 < ζ.re → 1 ≤ ‖ζ‖ → ‖g ζ‖ ≤ K * ‖ζ‖ ^ (-s)) {e : Freq d} (he : ‖e‖ = 1) :
    DifferentiableOn ℂ (rayExt g e) raySector := by
  have hs0 : 0 ≤ s := nonneg_of_dim_lt hs
  have hQd : ∀ q, Differentiable ℂ (rayQ e q) := by intro q; unfold rayQ; fun_prop
  have hterm : ∀ q, DifferentiableOn ℂ (fun z => g (rayQ e q z)) raySector := fun q =>
    hg.comp (hQd q).differentiableOn fun z hz => rayQ_re_pos he hz q
  refine (hterm 0).add (Complex.differentiableOn_tsum_of_summable_norm
    (u := fun p : {p : Fin d → ℤ // p ≠ 0} =>
      K * ((3 / 16 : ℝ) ^ (-s) * ‖latticePt d (2 * π) p‖ ^ (-(2 * s))))
    ((((summable_lattice_rpow_all (d := d) Real.two_pi_pos
      (by linarith : -(2 * s) < -(d : ℝ))).subtype _).mul_left _).mul_left K)
    (fun p => hterm p) isOpen_raySector fun p z hz => ?_)
  set Q := rayQ e p z
  set L := ‖latticePt d (2 * π) (p : Fin d → ℤ)‖
  have hL := two_pi_le_norm_latticePt (d := d) p.2
  have hQre := rayQ_re_ge_lattice he hz p.2
  have hQn : Q.re ≤ ‖Q‖ := Complex.re_le_norm Q
  have hpi : (6 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hL6 : 6 ≤ L := le_trans hpi hL
  have hpos : 0 < 3 / 16 * L ^ 2 := by positivity
  have h1 : 1 ≤ ‖Q‖ := by nlinarith
  refine (hgK Q (rayQ_re_pos he hz p) h1).trans (mul_le_mul_of_nonneg_left ?_ hK)
  calc ‖Q‖ ^ (-s) ≤ (3 / 16 * L ^ 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)
    _ = (3 / 16 : ℝ) ^ (-s) * L ^ (-(2 * s)) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring

/-- The power `ζ ↦ ζ^{-b}`. -/
noncomputable def cpowNeg (b : ℝ) (ζ : ℂ) : ℂ := ζ ^ (-(b : ℂ))

/-- The logarithmic power `ζ ↦ -log ζ · ζ^{-b}`. -/
noncomputable def cpowNegLog (b : ℝ) (ζ : ℂ) : ℂ := -Complex.log ζ * ζ ^ (-(b : ℂ))

lemma mem_slitPlane_of_re_pos {ζ : ℂ} (h : 0 < ζ.re) : ζ ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl h)

lemma differentiableOn_cpowNeg (b : ℝ) : DifferentiableOn ℂ (cpowNeg b) {ζ | 0 < ζ.re} :=
  fun _ hζ => (differentiableAt_id.cpow (differentiableAt_const _)
    (mem_slitPlane_of_re_pos hζ)).differentiableWithinAt

lemma differentiableOn_cpowNegLog (b : ℝ) : DifferentiableOn ℂ (cpowNegLog b) {ζ | 0 < ζ.re} :=
  fun _ hζ => ((differentiableAt_id.clog (mem_slitPlane_of_re_pos hζ)).neg.mul
    (differentiableAt_id.cpow (differentiableAt_const _)
      (mem_slitPlane_of_re_pos hζ))).differentiableWithinAt

lemma norm_cpowNeg (b : ℝ) (ζ : ℂ) : ‖cpowNeg b ζ‖ = ‖ζ‖ ^ (-b) := by
  rw [cpowNeg, show (-(b : ℂ)) = ((-b : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]

lemma norm_cpowNegLog_le {b ε : ℝ} (hε : 0 < ε) {ζ : ℂ} (h1 : 1 ≤ ‖ζ‖) :
    ‖cpowNegLog b ζ‖ ≤ (1 / ε + π) * ‖ζ‖ ^ (-(b - ε)) := by
  have hn : 0 < ‖ζ‖ := by linarith
  have hlog : ‖Complex.log ζ‖ ≤ (1 / ε + π) * ‖ζ‖ ^ ε := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg h1)]
    have h2 := Real.log_le_rpow_div hn.le hε
    have h3 := Complex.abs_arg_le_pi ζ
    have h4 : 1 ≤ ‖ζ‖ ^ ε := Real.one_le_rpow h1 hε.le
    have : ‖ζ‖ ^ ε / ε = 1 / ε * ‖ζ‖ ^ ε := by ring
    nlinarith [Real.pi_pos]
  rw [cpowNegLog, norm_mul, norm_neg, show (-(b : ℂ)) = ((-b : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real]
  calc ‖Complex.log ζ‖ * ‖ζ‖ ^ (-b) ≤ (1 / ε + π) * ‖ζ‖ ^ ε * ‖ζ‖ ^ (-b) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hn.le _)
    _ = (1 / ε + π) * ‖ζ‖ ^ (-(b - ε)) := by
        rw [mul_assoc, ← Real.rpow_add hn]; ring_nf

lemma differentiableOn_rayExt_cpowNeg {b : ℝ} (hb : (d : ℝ) < 2 * b) {e : Freq d} (he : ‖e‖ = 1) :
    DifferentiableOn ℂ (rayExt (cpowNeg b) e) raySector :=
  differentiableOn_rayExt (differentiableOn_cpowNeg b) zero_le_one hb
    (fun ζ _ _ => by rw [norm_cpowNeg, one_mul]) he

lemma differentiableOn_rayExt_cpowNegLog {b : ℝ} (hb : (d : ℝ) < 2 * b) {e : Freq d}
    (he : ‖e‖ = 1) : DifferentiableOn ℂ (rayExt (cpowNegLog b) e) raySector := by
  have hε : 0 < (2 * b - d) / 4 := by linarith
  refine differentiableOn_rayExt (differentiableOn_cpowNegLog b) (by positivity) (s := b - (2 * b - d) / 4)
    (by linarith) (fun ζ _ h1 => norm_cpowNegLog_le hε h1) he

lemma cpowNeg_ofReal_sq {x : ℝ} (hx : 0 ≤ x) (b : ℝ) :
    cpowNeg b ((x ^ 2 : ℝ) : ℂ) = ((x ^ (-(2 * b)) : ℝ) : ℂ) := by
  rw [cpowNeg, show (-(b : ℂ)) = ((-b : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (sq_nonneg x), ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 2; push_cast; ring

lemma cpowNegLog_ofReal_sq {x : ℝ} (hx : 0 ≤ x) (b : ℝ) :
    cpowNegLog b ((x ^ 2 : ℝ) : ℂ) = ((-2 * Real.log x * x ^ (-(2 * b)) : ℝ) : ℂ) := by
  have h := cpowNeg_ofReal_sq hx b
  rw [cpowNeg] at h
  rw [cpowNegLog, h, ← Complex.ofReal_log (sq_nonneg x), Real.log_pow]
  push_cast; ring

/-- On the ray, the extension of `cpowNeg b` is `Ψ_b(te)`. -/
lemma rayExt_cpowNeg_ofReal {b : ℝ} (hb : (d : ℝ) < 2 * b) {e : Freq d} (he : ‖e‖ = 1) {t : ℝ}
    (ht0 : 0 < t) (htπ : t ≤ π) : rayExt (cpowNeg b) e t = ((latPowSum b (t • e) : ℝ) : ℂ) := by
  have hn := norm_smul_unit he ht0.le
  rw [latPowSum_eq hb (by rw [hn]; exact htπ), rayExt, latPowTail, Complex.ofReal_add,
    Complex.ofReal_tsum]
  simp only [rayQ_ofReal, cpowNeg_ofReal_sq (norm_nonneg _), latticePt_zero_vec, add_zero]

/-- On the ray, the extension of `cpowNegLog b` is `∂_bΨ_b(te)`. -/
lemma rayExt_cpowNegLog_ofReal {b : ℝ} {e : Freq d} {t : ℝ} :
    rayExt (cpowNegLog b) e t = ((latPowSumD b (t • e) : ℝ) : ℂ) := by
  rw [rayExt, latPowSumD, latPowTailD, Complex.ofReal_add, Complex.ofReal_tsum]
  simp only [rayQ_ofReal, cpowNegLog_ofReal_sq (norm_nonneg _), latticePt_zero_vec, add_zero]

/-- **Identity theorem on the sector**: holomorphic functions on `Ω` that agree on `π/4 < t < π/2` agree
on `0 < t < π`. -/
theorem raySector_eqOn {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f raySector)
    (hg : DifferentiableOn ℂ g raySector) (h : ∀ t : ℝ, π / 4 < t → t < π / 2 → f t = g t) :
    ∀ t : ℝ, 0 < t → t < π → f t = g t := by
  have hfa := hf.analyticOnNhd isOpen_raySector
  have hga := hg.analyticOnNhd isOpen_raySector
  set x₀ : ℝ := 3 * π / 8
  have hx₀ : ((x₀ : ℝ) : ℂ) ∈ raySector :=
    ofReal_mem_raySector (by simp only [x₀]; positivity) (by simp only [x₀]; linarith [Real.pi_pos])
  have hfreq : ∃ᶠ z in 𝓝[≠] ((x₀ : ℝ) : ℂ), f z = g z := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] x₀) (𝓝[≠] ((x₀ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => by
        simpa using ht
    refine ht.frequently ?_
    have hI : Ioo (π / 4) (π / 2) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds (by simp only [x₀]; linarith [Real.pi_pos]) (by simp only [x₀]; linarith [Real.pi_pos])
    have : ∀ᶠ t : ℝ in 𝓝[≠] x₀, f (t : ℂ) = g (t : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds hI] with t ht
      exact h t ht.1 ht.2
    exact this.frequently
  have hEq := hfa.eqOn_of_preconnected_of_frequently_eq hga convex_raySector.isPreconnected hx₀ hfreq
  intro t ht0 htπ
  exact hEq (ofReal_mem_raySector ht0 htπ)

/-- `t^{2b₁}Ψ_{b₂}(te) → 0` as `t → 0+` for `b₂ < b₁`. -/
lemma tendsto_rpow_mul_latPowSum_zero {b₁ b₂ : ℝ} (hb₂ : (d : ℝ) < 2 * b₂) (h : b₂ < b₁)
    {e : Freq d} (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => t ^ (2 * b₁) * latPowSum b₂ (t • e)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_rpow_nhdsGT_zero (p := 2 * (b₁ - b₂)) (by linarith)).mul
    (tendsto_rpow_mul_latPowSum hb₂ he)
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← mul_assoc, ← Real.rpow_add ht]; ring_nf

/-- **Step 2, first half**: for `β ≠ β₀` the ratio `Ψ_β/Ψ_{β₀}` is not constant on the segment
`π/4 < t < π/2` of any ray. -/
theorem latPowSum_ray_not_prop {β β₀ : ℝ} (hβ : (d : ℝ) < 2 * β) (hβ₀ : (d : ℝ) < 2 * β₀)
    (hne : β ≠ β₀) {e : Freq d} (he : ‖e‖ = 1) (κ : ℝ) :
    ¬ ∀ t : ℝ, π / 4 < t → t < π / 2 → latPowSum β (t • e) = κ * latPowSum β₀ (t • e) := by
  intro h
  have hall : ∀ t : ℝ, 0 < t → t < π → latPowSum β (t • e) = κ * latPowSum β₀ (t • e) := by
    have := raySector_eqOn (f := rayExt (cpowNeg β) e) (g := fun z => (κ : ℂ) * rayExt (cpowNeg β₀) e z)
      (differentiableOn_rayExt_cpowNeg hβ he)
      ((differentiableOn_rayExt_cpowNeg hβ₀ he).const_mul _) (fun t h1 h2 => by
        have ht0 : 0 < t := by linarith [Real.pi_pos]
        have htπ : t ≤ π := by linarith [Real.pi_pos]
        rw [rayExt_cpowNeg_ofReal hβ he ht0 htπ, rayExt_cpowNeg_ofReal hβ₀ he ht0 htπ, h t h1 h2]
        push_cast; ring)
    intro t ht0 htπ
    have h' := this t ht0 htπ
    rw [rayExt_cpowNeg_ofReal hβ he ht0 htπ.le, rayExt_cpowNeg_ofReal hβ₀ he ht0 htπ.le] at h'
    exact_mod_cast h'
  have hev : ∀ b : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (2 * b) * latPowSum β (t • e) =
      κ * (t ^ (2 * b) * latPowSum β₀ (t • e)) := fun b => by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    rw [hall t ht.1 ht.2]; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `β < β₀`: first `κ = 0`, then a contradiction
    have h1 := tendsto_rpow_mul_latPowSum_zero hβ hlt he
    have h2 := ((tendsto_rpow_mul_latPowSum hβ₀ he).const_mul κ).congr' ((hev β₀).mono fun t ht => ht.symm)
    rw [mul_one] at h2
    have hκ : κ = 0 := tendsto_nhds_unique h2 h1
    have h3 := (tendsto_rpow_mul_latPowSum hβ he).congr' (hev β)
    have h4 : Tendsto (fun t : ℝ => κ * (t ^ (2 * β) * latPowSum β₀ (t • e))) (𝓝[>] 0) (𝓝 0) := by
      simp only [hκ, zero_mul]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique h3 h4)
  · have h1 := ((tendsto_rpow_mul_latPowSum_zero hβ₀ hgt he).const_mul κ)
    rw [mul_zero] at h1
    have h3 := (tendsto_rpow_mul_latPowSum hβ he).congr' (hev β)
    exact one_ne_zero (tendsto_nhds_unique h3 h1)

/-- **Step 2, second half**: `∂_bΨ_b/Ψ_b` is not constant on the segment `π/4 < t < π/2` of any ray. -/
theorem latPowSumD_ray_not_prop {b : ℝ} (hb : (d : ℝ) < 2 * b) {e : Freq d} (he : ‖e‖ = 1) (c : ℝ) :
    ¬ ∀ t : ℝ, π / 4 < t → t < π / 2 → latPowSumD b (t • e) = c * latPowSum b (t • e) := by
  intro h
  have hall : ∀ t : ℝ, 0 < t → t < π → latPowSumD b (t • e) = c * latPowSum b (t • e) := by
    have := raySector_eqOn (f := rayExt (cpowNegLog b) e) (g := fun z => (c : ℂ) * rayExt (cpowNeg b) e z)
      (differentiableOn_rayExt_cpowNegLog hb he)
      ((differentiableOn_rayExt_cpowNeg hb he).const_mul _) (fun t h1 h2 => by
        have ht0 : 0 < t := by linarith [Real.pi_pos]
        have htπ : t ≤ π := by linarith [Real.pi_pos]
        rw [rayExt_cpowNegLog_ofReal, rayExt_cpowNeg_ofReal hb he ht0 htπ, h t h1 h2]
        push_cast; ring)
    intro t ht0 htπ
    have h' := this t ht0 htπ
    rw [rayExt_cpowNegLog_ofReal, rayExt_cpowNeg_ofReal hb he ht0 htπ.le] at h'
    exact_mod_cast h'
  have h1 := tendsto_rpow_mul_latPowSumD hb he
  have h2 := (tendsto_rpow_mul_latPowSum hb he).const_mul c
  refine not_tendsto_nhds_of_tendsto_atTop h1 (c * 1) (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  rw [hall t ht.1 ht.2]; ring

end GaussianLean
