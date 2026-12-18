import AsymptoticStats.SupBound
import AsymptoticStats.UniformLANJoint
import AsymptoticStats.ChaosMoments
import AsymptoticStats.UniformScore
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Morrey's inequality on convex sets and suprema of random fields (first derivatives only)

The paper's `lem:lk-sup` (MLE-jets, `source/tool_lik.tex`; Gilbarg–Trudinger §7.8): for `g` with continuous
derivative on a convex set `K ⊆ E` (`E` finite-dimensional, `k = dim E`, Haar measure `μ`) of diameter `≤ d` and
`s > max 1 k`, the oscillation of `g` on `K` is controlled by `‖∇g‖_{L^s(K)}`. Replaces the mixed-partial route of
`AsymptoticStats.SupBound` (which needs all `∂_S`, `S ⊆ ι`) by one needing only first derivatives.

**Route** (no polar coordinates): FTC on the segment `[x,y]`, Tonelli in `(y,t)`, and at fixed `t ∈ (0,1]` Hölder on
`K` followed by the homothety `y ↦ x + t(y-x)` (Jacobian `t^k`, maps `K` into `K` by convexity), so
`∫_K |g(y) - g(x)| dy ≤ d |K|^{1-1/s} ‖∇g‖_s ∫_0^1 t^{-k/s} dt = d · s/(s-k) · |K|^{1-1/s} ‖∇g‖_s`. Dividing by `|K|`
this is `|g(x) - ⨍_K g| ≤ d · s/(s-k) · |K|^{-1/s} ‖∇g‖_{L^s(K)}` (G–T Lemma 7.16 + Hölder; for a cube of side `δ`,
`C δ^{1-k/s} ‖∇g‖_s`). All bounds are in `ℝ≥0∞`; no integrability hypotheses.

## Main results

* `enorm_sub_le_lintegral_segment`: `|g(y) - g(x)| ≤ ∫_{(0,1]} ‖g'(x + t(y-x))‖ ‖y - x‖ dt`.
* `setLIntegral_comp_homothety_le`, `lintegral_le_measure_rpow_mul` (Hölder against `1`), `lintegral_Ioc_rpow`.
* `setLIntegral_enorm_sub_le_morrey` (**potential estimate + Hölder**, items (1)–(2)):
  `∫_K |g(y) - g(x)| dy ≤ d · s/(s-k) · |K|^{1-1/s} (∫_K ‖g'‖^s)^{1/s}`.
* `enorm_rpow_le_morrey` (**Morrey, pointwise**): `|g(x)|^s ≤ 2^{s-1}|K|⁻¹ (∫_K |g|^s + (d s/(s-k))^s ∫_K ‖g'‖^s)`.
* Random fields (item (3)): `lintegral_iSup_rpow_le_morrey`
  (`E sup_K |X|^s ≤ 2^{s-1}|K|⁻¹ (∫_K E|X|^s + (d s/(s-k))^s ∫_K E‖∇X‖^s)`, lower integral of the supremum),
  `lintegral_iSup_rpow_le_morrey_iSup` (the paper's form `E sup_K |X|^s ≤ C sup_K E|X|^s + C d^s sup_K E‖∇X‖^s`),
  `measure_exists_le_morrey` (Markov), and the `o_P(1)` corollaries `tendsto_measure_exists_morrey`,
  `convP_sSup_morrey`.
* Boxes in `ι → ℝ` (sup norm): `box`, `cube_eq_box`, `volume_box`, `norm_sub_le_of_mem_box`; first partials
  `HasFirstPartials f f'` (`Df(w)v = ∑ᵢ f'ᵢ(w)vᵢ`, `‖Df‖ ≤ ∑ᵢ|f'ᵢ|`) with closure lemmas and
  `hasFirstPartials_whitenedQuad`; `tendsto_measure_exists_box_partials` (`o_P(1)` on a box for `s > |ι|`).
* Gaussian chaos fields `½((By)ᵀM(w)(By) - tr M(w)) + c(w)` under `y ~ N(0,Σ)`, `BΣBᵀ = I`:
  `lintegral_enorm_whitenedQuad_rpow_le` (`s`-th moment, `chaosConst`), `measure_exists_box_whitenedQuad_le`,
  `tendsto_measure_exists_box_whitenedQuad`, and the first-derivative replacements of the mixed-partial consumers:
  `unifQuadApproxOn_of_jointCube_gaussian_morrey` (for `unifQuadApproxOn_of_jointCube_gaussian`) and
  `unifScoreApprox_of_cube_gaussian_morrey` (for `unifScoreApprox_of_cube_gaussian`).
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace AsymptoticStats

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **FTC along a segment**: if `g` has continuous derivative `g'`, then
`|g(y) - g(x)| ≤ ∫_{(0,1]} ‖g'(x + t(y - x))‖ ‖y - x‖ dt`. -/
lemma enorm_sub_le_lintegral_segment {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    (hg : ∀ y, HasFDerivAt g (g' y) y) (hg' : Continuous g') (x y : E) :
    ‖g y - g x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖g' (x + t • (y - x))‖ₑ * ‖y - x‖ₑ := by
  set h : ℝ → ℝ := fun t => g (x + t • (y - x))
  set h' : ℝ → ℝ := fun t => g' (x + t • (y - x)) (y - x)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd : ∀ t, HasDerivAt h (h' t) t := fun t => (hg _).comp_hasDerivAt t (hline t)
  have hc : Continuous h' := by
    have : Continuous fun t : ℝ => x + t • (y - x) := by fun_prop
    exact (hg'.comp this).clm_apply continuous_const
  have hftc : ∫ t in (0:ℝ)..1, h' t = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)
  have h1 : h 1 - h 0 = g y - g x := by simp [h]
  rw [← h1, ← hftc, ← eNorm_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, eNorm_norm,
    uIoc_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  exact ContinuousLinearMap.le_opENorm _ _

/-- **Hölder against the constant `1`**: `∫ f ≤ ν(univ)^{1-1/s} (∫ f^s)^{1/s}` for `s > 1`. -/
lemma lintegral_le_measure_rpow_mul {α : Type*} [MeasurableSpace α] (ν : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) {s : ℝ} (hs : 1 < s) :
    ∫⁻ a, f a ∂ν ≤ ν univ ^ (1 - 1 / s) * (∫⁻ a, f a ^ s ∂ν) ^ (1 / s) := by
  have hpq : s.HolderConjugate (Real.conjExponent s) := .conjExponent hs
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hq : 1 / Real.conjExponent s = 1 - 1 / s := by rw [one_div, one_div, hpq.one_sub_inv]
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, hq] at h
  rw [mul_comm]; exact h

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Change of variables on a homothety into a convex set**: for `K` convex, `x ∈ K`, `0 < t ≤ 1`,
`∫_K F(x + t(y - x)) dy ≤ t^{-k} ∫_K F` (`k = dim E`), since `y ↦ x + t(y-x)` maps `K` into `K` with Jacobian `t^k`. -/
lemma setLIntegral_comp_homothety_le {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) {x : E} (hx : x ∈ K)
    {F : E → ℝ≥0∞} (hF : Measurable F) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∫⁻ y in K, F (x + t • (y - x)) ∂μ ≤
      ENNReal.ofReal |(t ^ Module.finrank ℝ E)⁻¹| * ∫⁻ y in K, F y ∂μ := by
  set G : E → ℝ≥0∞ := K.indicator F with hG
  have hGm : Measurable G := hF.indicator hKm
  have hGc : Measurable fun z => G (z + (x - t • x)) := hGm.comp (measurable_add_const _)
  calc ∫⁻ y in K, F (x + t • (y - x)) ∂μ = ∫⁻ y, K.indicator (fun y => F (x + t • (y - x))) y ∂μ :=
        (lintegral_indicator hKm _).symm
    _ ≤ ∫⁻ y, G (t • y + (x - t • x)) ∂μ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ K
        · have hmem : x + t • (y - x) ∈ K := hK.add_smul_sub_mem hx hy ⟨ht.le, ht1⟩
          have he : t • y + (x - t • x) = x + t • (y - x) := by rw [smul_sub]; abel
          rw [indicator_of_mem hy, he, hG, indicator_of_mem hmem]
        · rw [indicator_of_notMem hy]; exact zero_le
    _ = ∫⁻ z, G (z + (x - t • x)) ∂(Measure.map (t • ·) μ) := by
        rw [lintegral_map hGc (measurable_const_smul t)]
    _ = ENNReal.ofReal |(t ^ Module.finrank ℝ E)⁻¹| * ∫⁻ z, G (z + (x - t • x)) ∂μ := by
        rw [Measure.map_addHaar_smul μ ht.ne', lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
        rw [lintegral_add_right_eq_self G (x - t • x), hG, lintegral_indicator hKm]

/-- `∫_{(0,1]} t^r dt = 1/(r+1)` for `r > -1`, in `ℝ≥0∞`. -/
lemma lintegral_Ioc_rpow {r : ℝ} (hr : -1 < r) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (1 / (r + 1)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ r) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hr)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr),
    Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

/-- `((t^k)⁻¹)^{1/s} = t^{-k/s}` for `t > 0`. -/
lemma rpow_inv_pow_eq {t : ℝ} (ht : 0 < t) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal |(t ^ k)⁻¹| ^ (1 / s) = ENNReal.ofReal (t ^ (-(k : ℝ) / s)) := by
  rw [abs_of_pos (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity : 0 ≤ 1 / s)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
  ring_nf

/-- **Morrey's potential estimate, integrated form** (Gilbarg–Trudinger Lemma 7.16 followed by Hölder, on a convex
set). Let `K ⊆ E` be convex and measurable, `x ∈ K`, `‖y - x‖ ≤ d` on `K`, `g` with continuous derivative `g'`, and
`s > max 1 (dim E)`. Then
`∫_K |g(y) - g(x)| dy ≤ d · s/(s - k) · |K|^{1-1/s} (∫_K ‖g'‖^s)^{1/s}`.
Proof: FTC on the segment `[x,y]`, Tonelli in `(y,t)`, Hölder on `K` at fixed `t`, and the homothety
`y ↦ x + t(y-x)` (Jacobian `t^k`, maps `K` into `K`), giving `∫_0^1 t^{-k/s} dt = s/(s-k)`. -/
theorem setLIntegral_enorm_sub_le_morrey {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    (hg : ∀ y, HasFDerivAt g (g' y) y) (hg' : Continuous g') {K : Set E} (hK : Convex ℝ K)
    (hKm : MeasurableSet K) {x : E} (hx : x ∈ K) {d : ℝ} (hd : ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ∫⁻ y in K, ‖g y - g x‖ₑ ∂μ ≤ ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) *
      μ K ^ (1 - 1 / s) * (∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ) ^ (1 / s) := by
  set k : ℕ := Module.finrank ℝ E
  set A : ℝ≥0∞ := ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ
  have hfm : Measurable fun p : E × ℝ => ‖g' (x + p.2 • (p.1 - x))‖ₑ := by
    have : Continuous fun p : E × ℝ => g' (x + p.2 • (p.1 - x)) := hg'.comp (by fun_prop)
    exact this.measurable.eNorm
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd x hx)
  have hs0 : 0 < s := by linarith
  have hr : -1 < -(k : ℝ) / s := by
    rw [neg_div, neg_lt_neg_iff, div_lt_one hs0]; exact hsk
  -- inner bound at fixed `t`
  have hin : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ y in K, ‖g' (x + t • (y - x))‖ₑ ∂μ ≤
      μ K ^ (1 - 1 / s) * A ^ (1 / s) * ENNReal.ofReal (t ^ (-(k : ℝ) / s)) := by
    intro t ht
    have hft : Measurable fun y => ‖g' (x + t • (y - x))‖ₑ :=
      (hg'.comp (by fun_prop : Continuous fun y : E => x + t • (y - x))).measurable.eNorm
    calc ∫⁻ y in K, ‖g' (x + t • (y - x))‖ₑ ∂μ ≤ (μ.restrict K) univ ^ (1 - 1 / s) * (∫⁻ y in K, ‖g' (x + t • (y - x))‖ₑ ^ s ∂μ) ^ (1 / s) :=
          lintegral_le_measure_rpow_mul _ hft.aemeasurable hs1
      _ ≤ μ K ^ (1 - 1 / s) * (ENNReal.ofReal |(t ^ k)⁻¹| * A) ^ (1 / s) := by
          rw [Measure.restrict_apply_univ]
          gcongr
          exact setLIntegral_comp_homothety_le μ hK hKm hx (F := fun z => ‖g' z‖ₑ ^ s)
            (hg'.measurable.eNorm.pow_const s) ht.1 ht.2
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), rpow_inv_pow_eq ht.1 k hs0]
          ring
  have hcd : ∀ y ∈ K, ‖g y - g x‖ₑ ≤
      ENNReal.ofReal d * ∫⁻ t in Ioc (0 : ℝ) 1, ‖g' (x + t • (y - x))‖ₑ := by
    intro y hy
    refine (enorm_sub_le_lintegral_segment hg hg' x y).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    rw [mul_comm]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hd y hy)
  have hswap : ∫⁻ y in K, (∫⁻ t in Ioc (0 : ℝ) 1, ‖g' (x + t • (y - x))‖ₑ) ∂μ =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in K, ‖g' (x + t • (y - x))‖ₑ ∂μ :=
    lintegral_lintegral_swap (hfm.aemeasurable)
  calc ∫⁻ y in K, ‖g y - g x‖ₑ ∂μ
      ≤ ∫⁻ y in K, ENNReal.ofReal d * (∫⁻ t in Ioc (0 : ℝ) 1, ‖g' (x + t • (y - x))‖ₑ) ∂μ :=
        setLIntegral_mono' hKm hcd
    _ = ENNReal.ofReal d * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in K, ‖g' (x + t • (y - x))‖ₑ ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal d * ∫⁻ t in Ioc (0 : ℝ) 1,
          μ K ^ (1 - 1 / s) * A ^ (1 / s) * ENNReal.ofReal (t ^ (-(k : ℝ) / s)) := by
        gcongr 1
        exact setLIntegral_mono' measurableSet_Ioc hin
    _ = _ := by
        have hsk' : 0 < s - k := by linarith
        have he : 1 / (-(k : ℝ) / s + 1) = s / (s - k) := by
          rw [show -(k : ℝ) / s + 1 = (s - k) / s by field_simp; ring, one_div_div]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow hr, he,
          ENNReal.ofReal_mul hd0]
        ring

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `(m⁻¹ · m^{1-1/s} z)^s = m⁻¹ z^s` for `0 < m < ∞`, `s > 0`. -/
lemma rpow_inv_mul_rpow_mul {m z : ℝ≥0∞} (hm0 : m ≠ 0) (hmt : m ≠ ⊤) {s : ℝ} (hs : 0 < s) :
    (m⁻¹ * (m ^ (1 - 1 / s) * z)) ^ s = m⁻¹ * z ^ s := by
  have h1 : m⁻¹ * m ^ (1 - 1 / s) = m ^ (-(1 / s)) := by
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hm0 hmt]; ring_nf
  rw [← mul_assoc, h1, ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul,
    show -(1 / s) * s = -1 by field_simp, ENNReal.rpow_neg_one]

/-- **Morrey's inequality, pointwise `s`-th power form**: for `K` convex and measurable with `0 < |K| < ∞`,
`x ∈ K`, `‖y - x‖ ≤ d` on `K`, `g` with continuous derivative `g'`, and `s > max 1 (dim E)`,
`|g(x)|^s ≤ 2^{s-1} |K|⁻¹ (∫_K |g|^s + (d · s/(s-k))^s ∫_K ‖g'‖^s)`.
For a cube of side `δ` (sup norm, `d = δ`, `|K| = δ^k`) this is
`sup_K |g|^s ≤ C (δ^{-k} ∫_K |g|^s + δ^{s-k} ∫_K ‖∇g‖^s)`. -/
theorem enorm_rpow_le_morrey {g : E → ℝ} {g' : E → E →L[ℝ] ℝ}
    (hg : ∀ y, HasFDerivAt g (g' y) y) (hg' : Continuous g') {K : Set E} (hK : Convex ℝ K)
    (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {x : E} (hx : x ∈ K) {d : ℝ}
    (hd : ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ‖g x‖ₑ ^ s ≤ 2 ^ (s - 1) * (μ K)⁻¹ * (∫⁻ y in K, ‖g y‖ₑ ^ s ∂μ +
      ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ) := by
  set m := μ K
  set c := ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E)))
  set A := ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ
  set B := ∫⁻ y in K, ‖g y‖ₑ ^ s ∂μ
  have hs0 : 0 < s := by linarith
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have hgm : Measurable fun y => ‖g y‖ₑ := hgc.measurable.eNorm
  have h1 : m * ‖g x‖ₑ ≤ m ^ (1 - 1 / s) * (B ^ (1 / s) + c * A ^ (1 / s)) := by
    calc m * ‖g x‖ₑ = ∫⁻ y in K, ‖g x‖ₑ ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in K, (‖g y‖ₑ + ‖g y - g x‖ₑ) ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [eNorm_sub_rev]
          calc ‖g x‖ₑ = ‖g y + (g x - g y)‖ₑ := by rw [add_sub_cancel]
            _ ≤ _ := eNorm_add_le _ _
      _ = ∫⁻ y in K, ‖g y‖ₑ ∂μ + ∫⁻ y in K, ‖g y - g x‖ₑ ∂μ := lintegral_add_left hgm _
      _ ≤ m ^ (1 - 1 / s) * B ^ (1 / s) + c * m ^ (1 - 1 / s) * A ^ (1 / s) := by
          gcongr
          · have := lintegral_le_measure_rpow_mul (μ.restrict K) hgm.aemeasurable hs1
            rwa [Measure.restrict_apply_univ] at this
          · exact setLIntegral_enorm_sub_le_morrey μ hg hg' hK hKm hx hd hs1 hsk
      _ = _ := by ring
  have h2 : ‖g x‖ₑ ≤ m⁻¹ * (m ^ (1 - 1 / s) * (B ^ (1 / s) + c * A ^ (1 / s))) := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), mul_comm]
    exact h1
  calc ‖g x‖ₑ ^ s ≤ (m⁻¹ * (m ^ (1 - 1 / s) * (B ^ (1 / s) + c * A ^ (1 / s)))) ^ s :=
        ENNReal.rpow_le_rpow h2 hs0.le
    _ = m⁻¹ * (B ^ (1 / s) + c * A ^ (1 / s)) ^ s := rpow_inv_mul_rpow_mul hK0 hKt hs0
    _ ≤ m⁻¹ * (2 ^ (s - 1) * ((B ^ (1 / s)) ^ s + (c * A ^ (1 / s)) ^ s)) := by
        gcongr
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1.le
    _ = 2 ^ (s - 1) * m⁻¹ * (B + c ^ s * A) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs0.ne', ENNReal.rpow_one, ENNReal.rpow_one]
        ring

end Deterministic

/-- `|K|⁻¹ ∫_K f ≤ sup_K f` for `0 < |K| < ∞`. -/
lemma inv_mul_setLIntegral_le_iSup {α : Type*} [MeasurableSpace α] (μ : Measure α) {K : Set α} (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤)
    (f : α → ℝ≥0∞) : (μ K)⁻¹ * ∫⁻ y in K, f y ∂μ ≤ ⨆ y ∈ K, f y := by
  calc (μ K)⁻¹ * ∫⁻ y in K, f y ∂μ ≤ (μ K)⁻¹ * ∫⁻ _ in K, (⨆ y ∈ K, f y) ∂μ := by
        gcongr 1
        exact setLIntegral_mono' hKm fun y hy => le_iSup₂ (f := fun y _ => f y) y hy
    _ = ⨆ y ∈ K, f y := by
        rw [setLIntegral_const, ← mul_assoc, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hK0 hKt, one_mul]


section Random

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The random Morrey bound `2^{s-1}|K|⁻¹ (∫_K |X|^s + c^s ∫_K D^s)` of `enorm_rpow_le_morrey`. -/
noncomputable def morreyBound (K : Set E) (c s : ℝ) (X : Ω → E → ℝ) (Db : Ω → E → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  2 ^ (s - 1) * (μ K)⁻¹ * (∫⁻ y in K, ‖X ω y‖ₑ ^ s ∂μ + ENNReal.ofReal c ^ s * ∫⁻ y in K, Db ω y ^ s ∂μ)

omit [BorelSpace E] in
/-- The random Morrey bound is measurable. -/
lemma measurable_morreyBound (K : Set E) (c s : ℝ) {X : Ω → E → ℝ} {Db : Ω → E → ℝ≥0∞}
    (hXm : Measurable (uncurry X)) (hDbm : Measurable (uncurry Db)) :
    Measurable (morreyBound μ K c s X Db) := by
  unfold morreyBound
  refine measurable_const.mul (Measurable.add ?_ (measurable_const.mul ?_))
  · exact Measurable.lintegral_prod_right' (f := fun p : Ω × E => ‖X p.1 p.2‖ₑ ^ s) (hXm.eNorm.pow_const s)
  · exact Measurable.lintegral_prod_right' (f := fun p : Ω × E => Db p.1 p.2 ^ s) (hDbm.pow_const s)

omit [BorelSpace E] in
/-- Expectation of the random Morrey bound (Tonelli). -/
lemma lintegral_morreyBound (P : Measure Ω) [SFinite P] (K : Set E) (c s : ℝ) {X : Ω → E → ℝ}
    {Db : Ω → E → ℝ≥0∞} (hXm : Measurable (uncurry X)) (hDbm : Measurable (uncurry Db)) :
    ∫⁻ ω, morreyBound μ K c s X Db ω ∂P = 2 ^ (s - 1) * (μ K)⁻¹ *
      (∫⁻ y in K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂P ∂μ + ENNReal.ofReal c ^ s * ∫⁻ y in K, ∫⁻ ω, Db ω y ^ s ∂P ∂μ) := by
  have h1 : Measurable fun ω => ∫⁻ y in K, ‖X ω y‖ₑ ^ s ∂μ :=
    Measurable.lintegral_prod_right' (f := fun p : Ω × E => ‖X p.1 p.2‖ₑ ^ s) (hXm.eNorm.pow_const s)
  have h2 : Measurable fun ω => ∫⁻ y in K, Db ω y ^ s ∂μ :=
    Measurable.lintegral_prod_right' (f := fun p : Ω × E => Db p.1 p.2 ^ s) (hDbm.pow_const s)
  have h3 : Measurable fun ω => ∫⁻ y in K, ‖X ω y‖ₑ ^ s ∂μ + ENNReal.ofReal c ^ s * ∫⁻ y in K, Db ω y ^ s ∂μ :=
    h1.add (h2.const_mul _)
  unfold morreyBound
  rw [lintegral_const_mul _ h3, lintegral_add_left h1,
    lintegral_const_mul _ h2,
    lintegral_lintegral_swap (f := fun ω y => ‖X ω y‖ₑ ^ s) (hXm.eNorm.pow_const s).aemeasurable,
    lintegral_lintegral_swap (f := fun ω y => Db ω y ^ s) (hDbm.pow_const s).aemeasurable]

/-- **Morrey's inequality for a random field** (`lem:lk-sup`, first derivatives only). Let `X ω` be `C¹` on `E` with
derivative `D ω` (continuous), `‖D ω y‖ ≤ Db ω y`, `X` and `Db` jointly measurable, `K` convex and measurable with
`0 < |K| < ∞` and diameter `≤ d`, and `s > max 1 (dim E)`. Then
`E sup_{x ∈ K} |X(x)|^s ≤ 2^{s-1}|K|⁻¹ (∫_K E|X|^s + (d s/(s-k))^s ∫_K E Db^s)` (lower integral of the supremum). -/
theorem lintegral_iSup_rpow_le_morrey (P : Measure Ω) [SFinite P] {X : Ω → E → ℝ} {D : Ω → E → E →L[ℝ] ℝ}
    {Db : Ω → E → ℝ≥0∞} (hX : ∀ ω y, HasFDerivAt (X ω) (D ω y) y) (hD : ∀ ω, Continuous (D ω))
    (hDb : ∀ ω y, ‖D ω y‖ₑ ≤ Db ω y) (hXm : Measurable (uncurry X)) (hDbm : Measurable (uncurry Db))
    {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {d : ℝ}
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ∫⁻ ω, (⨆ x ∈ K, ‖X ω x‖ₑ ^ s) ∂P ≤ 2 ^ (s - 1) * (μ K)⁻¹ *
      (∫⁻ y in K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂P ∂μ +
        ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ∫⁻ y in K, ∫⁻ ω, Db ω y ^ s ∂P ∂μ) := by
  rw [← lintegral_morreyBound μ P K _ s hXm hDbm]
  refine lintegral_mono fun ω => iSup₂_le fun x hx => ?_
  refine (enorm_rpow_le_morrey μ (hX ω) (hD ω) hK hKm hK0 hKt hx (hd x hx) hs1 hsk).trans ?_
  unfold morreyBound
  gcongr with y
  exact hDb ω y

/-- **Morrey's inequality for a random field, supremum form** (the paper's `lem:lk-sup`):
`E sup_K |X|^s ≤ 2^{s-1} (sup_K E|X|^s + (d s/(s-k))^s sup_K E Db^s)`. For a cube of side `δ` (`d = δ`) this is
`E sup_K |X|^s ≤ C sup_K E|X|^s + C δ^s sup_K E|∇X|^s`. -/
theorem lintegral_iSup_rpow_le_morrey_iSup (P : Measure Ω) [SFinite P] {X : Ω → E → ℝ}
    {D : Ω → E → E →L[ℝ] ℝ} {Db : Ω → E → ℝ≥0∞} (hX : ∀ ω y, HasFDerivAt (X ω) (D ω y) y)
    (hD : ∀ ω, Continuous (D ω)) (hDb : ∀ ω y, ‖D ω y‖ₑ ≤ Db ω y) (hXm : Measurable (uncurry X))
    (hDbm : Measurable (uncurry Db)) {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0)
    (hKt : μ K ≠ ⊤) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ∫⁻ ω, (⨆ x ∈ K, ‖X ω x‖ₑ ^ s) ∂P ≤ 2 ^ (s - 1) *
      ((⨆ y ∈ K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂P) +
        ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ⨆ y ∈ K, ∫⁻ ω, Db ω y ^ s ∂P) := by
  refine (lintegral_iSup_rpow_le_morrey μ P hX hD hDb hXm hDbm hK hKm hK0 hKt hd hs1 hsk).trans ?_
  rw [mul_assoc, mul_add, ← mul_assoc (μ K)⁻¹, mul_comm (μ K)⁻¹ (ENNReal.ofReal _ ^ s), mul_assoc]
  gcongr
  · exact inv_mul_setLIntegral_le_iSup μ hKm hK0 hKt _
  · exact inv_mul_setLIntegral_le_iSup μ hKm hK0 hKt _

/-- **Markov form**: `P(∃ x ∈ K, t ≤ |X(x)|) ≤ E(morreyBound)/t^s` (outer measure). -/
theorem measure_exists_le_morrey (P : Measure Ω) [SFinite P] {X : Ω → E → ℝ} {D : Ω → E → E →L[ℝ] ℝ}
    {Db : Ω → E → ℝ≥0∞} (hX : ∀ ω y, HasFDerivAt (X ω) (D ω y) y) (hD : ∀ ω, Continuous (D ω))
    (hDb : ∀ ω y, ‖D ω y‖ₑ ≤ Db ω y) (hXm : Measurable (uncurry X)) (hDbm : Measurable (uncurry Db))
    {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {d : ℝ}
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s)
    {t : ℝ} (ht : 0 < t) :
    P {ω | ∃ x ∈ K, t ≤ |X ω x|} ≤ 2 ^ (s - 1) * (μ K)⁻¹ *
      (∫⁻ y in K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂P ∂μ +
        ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ∫⁻ y in K, ∫⁻ ω, Db ω y ^ s ∂P ∂μ) /
        ENNReal.ofReal t ^ s := by
  have hs0 : 0 < s := by linarith
  have ht' : ENNReal.ofReal t ^ s ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, ht, hs0, not_lt.2 hs0.le]
  have ht'' : ENNReal.ofReal t ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  rw [← lintegral_morreyBound μ P K _ s hXm hDbm]
  calc P {ω | ∃ x ∈ K, t ≤ |X ω x|}
      ≤ P {ω | ENNReal.ofReal t ^ s ≤ morreyBound μ K (d * (s / (s - Module.finrank ℝ E))) s X Db ω} := by
        refine measure_mono fun ω ⟨x, hx, htx⟩ => ?_
        refine le_trans ?_ ((enorm_rpow_le_morrey μ (hX ω) (hD ω) hK hKm hK0 hKt hx (hd x hx) hs1 hsk).trans ?_)
        · rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htx) hs0.le
        · unfold morreyBound
          gcongr with y
          exact hDb ω y
    _ ≤ _ := meas_ge_le_lintegral_div (measurable_morreyBound μ K _ s hXm hDbm).aemeasurable ht' ht''

end Random

section Seq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **`o_P(1)` for suprema via Morrey, event form.** For random fields `Xₙ` that are `C¹` in the parameter, with
derivative bounds `Dbₙ`, on a fixed convex `K` (`0 < |K| < ∞`, diameter `≤ d`) and `s > max 1 (dim E)`: if
`∫_K E|Xₙ|^s → 0` and `∫_K E Dbₙ^s → 0`, then `Pₙ(∃ x ∈ K, ε ≤ |Xₙ(x)|) → 0` for every `ε > 0`. -/
theorem tendsto_measure_exists_morrey {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)] {X : ∀ n, Ω n → E → ℝ}
    {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {Db : ∀ n, Ω n → E → ℝ≥0∞}
    (hX : ∀ n ω y, HasFDerivAt (X n ω) (D n ω y) y) (hD : ∀ n ω, Continuous (D n ω))
    (hDb : ∀ n ω y, ‖D n ω y‖ₑ ≤ Db n ω y) (hXm : ∀ n, Measurable (uncurry (X n)))
    (hDbm : ∀ n, Measurable (uncurry (Db n))) {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, ‖X n ω y‖ₑ ^ s ∂P n ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, Db n ω y ^ s ∂P n ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ∃ x ∈ K, ε ≤ |X n ω x|}) atTop (𝓝 0) := by
  have hs0 : 0 < s := by linarith
  set c := ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hA : (2 : ℝ≥0∞) ^ (s - 1) * (μ K)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (ENNReal.inv_ne_top.2 hK0)
  have hε' : ENNReal.ofReal ε ^ s ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hε, hs0, not_lt.2 hs0.le]
  have hlim := ENNReal.Tendsto.div_const
    (ENNReal.Tendsto.const_mul (h0.add (ENNReal.Tendsto.const_mul h1 (Or.inr hc))) (Or.inr hA)) (Or.inr hε')
  simp only [mul_zero, add_zero, ENNReal.zero_div] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n =>
    measure_exists_le_morrey μ (P n) (hX n) (hD n) (hDb n) (hXm n) (hDbm n) hK hKm hK0 hKt hd hs1 hsk hε

/-- Under the hypotheses of `tendsto_measure_exists_morrey`, `sup_K |Xₙ| = o_P(1)` (`ConvP`, the supremum as the real
`sSup` of the image; `K` need not be compact: an unbounded image has `sSup = 0` by convention but then the event
`ε ≤ sSup` still produces a point with `ε/2 ≤ |Xₙ(x)|`). -/
theorem convP_sSup_morrey {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)] {X : ∀ n, Ω n → E → ℝ}
    {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {Db : ∀ n, Ω n → E → ℝ≥0∞}
    (hX : ∀ n ω y, HasFDerivAt (X n ω) (D n ω y) y) (hD : ∀ n ω, Continuous (D n ω))
    (hDb : ∀ n ω y, ‖D n ω y‖ₑ ≤ Db n ω y) (hXm : ∀ n, Measurable (uncurry (X n)))
    (hDbm : ∀ n, Measurable (uncurry (Db n))) {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, ‖X n ω y‖ₑ ^ s ∂P n ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, Db n ω y ^ s ∂P n ∂μ) atTop (𝓝 0)) :
    ConvP P (fun n ω => sSup ((fun x => |X n ω x|) '' K)) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measure_exists_morrey μ hX hD hDb hXm hDbm hK hKm hK0 hKt hd hs1 hsk h0 h1 (half_pos hε))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set S := (fun x => |X n ω x|) '' K
  have hs0 : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  rw [abs_of_nonneg hs0] at hω
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hω; linarith
  have hbdd : BddAbove S := by
    by_contra h
    rw [Real.sSup_of_not_bddAbove h] at hω; linarith
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show ε / 2 < sSup S by linarith)
  exact ⟨x, hx, hlt.le⟩

end Seq

section Cube

variable {ι : Type*} [Fintype ι]

/-- The box `[a, a + δ] = ∏ᵢ [aᵢ, aᵢ + δ]` in `ι → ℝ`. -/
abbrev box (a : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) := Set.univ.pi fun i => Icc (a i) (a i + δ)

omit [Fintype ι] in
/-- The box is convex. -/
lemma convex_box (a : ι → ℝ) (δ : ℝ) : Convex ℝ (box a δ) :=
  convex_pi fun _ _ => convex_Icc _ _

/-- The box is measurable. -/
lemma measurableSet_box (a : ι → ℝ) (δ : ℝ) : MeasurableSet (box a δ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- `|[a, a+δ]| = δ^{|ι|}`. -/
lemma volume_box (a : ι → ℝ) (δ : ℝ) : volume (box a δ) = ENNReal.ofReal δ ^ Fintype.card ι := by
  rw [box, Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp

/-- The box has positive volume for `δ > 0`. -/
lemma volume_box_ne_zero (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) : volume (box a δ) ≠ 0 := by
  rw [volume_box a δ]; exact pow_ne_zero _ (by simpa using hδ)

/-- The box has finite volume. -/
lemma volume_box_ne_top (a : ι → ℝ) (δ : ℝ) : volume (box a δ) ≠ ⊤ := by
  rw [volume_box a δ]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- The box has sup-norm diameter `≤ δ`. -/
lemma norm_sub_le_of_mem_box {a : ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {x y : ι → ℝ} (hx : x ∈ box a δ)
    (hy : y ∈ box a δ) : ‖y - x‖ ≤ δ := by
  refine (pi_norm_le_iff_of_nonneg hδ).2 fun i => ?_
  have h1 := hx i (Set.mem_univ i); have h2 := hy i (Set.mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [Fintype ι] in
/-- The centred cube `[-T,T]^ι` is the box `[-T, -T + 2T]`. -/
lemma cube_eq_box (T : ℝ) :
    (Set.univ.pi fun _ : ι => Icc (-T) T) = box (fun _ => -T) (2 * T) := by
  simp only [box, show -T + 2 * T = T by ring]

/-- `dim (ι → ℝ) = |ι|`. -/
lemma finrank_fun : (Module.finrank ℝ (ι → ℝ) : ℝ) = Fintype.card ι := by
  rw [Module.finrank_fintype_fun_eq_card]

/-- **First partial derivatives.** `HasFirstPartials f f'`: every `f' i` is continuous and `f` is differentiable
with `Df(w) v = ∑ᵢ f'ᵢ(w) vᵢ` (so `f'ᵢ = ∂ᵢ f` and `f` is `C¹`). -/
def HasFirstPartials (f : (ι → ℝ) → ℝ) (f' : ι → (ι → ℝ) → ℝ) : Prop :=
  (∀ i, Continuous (f' i)) ∧
    ∀ w, HasFDerivAt f (∑ i, f' i w • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) w

/-- The derivative `∑ᵢ aᵢ projᵢ` has operator norm (sup norm on `ι → ℝ`) at most `∑ᵢ |aᵢ|`. -/
lemma norm_sum_smul_proj_le (a : ι → ℝ) :
    ‖∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i‖ ≤ ∑ i, |a i| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun v => ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  gcongr
  exact (norm_le_pi_norm v i).trans_eq' (Real.norm_eq_abs _).symm

/-- `‖∑ᵢ aᵢ projᵢ‖ₑ ≤ ∑ᵢ ‖aᵢ‖ₑ`. -/
lemma enorm_sum_smul_proj_le (a : ι → ℝ) :
    ‖∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i‖ₑ ≤ ∑ i, ‖a i‖ₑ := by
  rw [← ofReal_norm]
  calc ENNReal.ofReal ‖∑ i, a i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i‖
      ≤ ENNReal.ofReal (∑ i, |a i|) := ENNReal.ofReal_le_ofReal (norm_sum_smul_proj_le a)
    _ = ∑ i, ‖a i‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
        simp [Real.eNorm_eq_ofReal_abs]

/-- `w ↦ ∑ᵢ aᵢ(w) projᵢ` is continuous when the `aᵢ` are. -/
lemma continuous_sum_smul_proj {a : ι → (ι → ℝ) → ℝ} (ha : ∀ i, Continuous (a i)) :
    Continuous fun w => ∑ i, a i w • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i :=
  continuous_finsetSum _ fun i _ => (ha i).smul continuous_const

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **`o_P(1)` on a cube from first partial derivatives** (`lem:lk-sup` with `s > |ι|`). Let `Xₙ(ω,·)` have
continuous first partials `∂ᵢXₙ(ω,·)` on `ℝ^ι` (`HasFirstPartials`), jointly measurable. If, on the box
`K = [a, a + δ]` (`δ > 0`), `∫_K E|Xₙ|^s → 0` and `∫_K E(∑ᵢ|∂ᵢXₙ|)^s → 0` with `s > max 1 |ι|`, then
`Pₙ(∃ x ∈ K, ε ≤ |Xₙ(x)|) → 0` for every `ε > 0`. -/
theorem tendsto_measure_exists_box_partials {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {X : ∀ n, Ω n → (ι → ℝ) → ℝ} {X' : ∀ n, Ω n → ι → (ι → ℝ) → ℝ}
    (hX : ∀ n ω, HasFirstPartials (X n ω) (X' n ω)) (hXm : ∀ n, Measurable (uncurry (X n)))
    (hX'm : ∀ n i, Measurable fun p : Ω n × (ι → ℝ) => X' n p.1 i p.2) (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs1 : 1 < s) (hsk : (Fintype.card ι : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ y in box a δ, ∫⁻ ω, ‖X n ω y‖ₑ ^ s ∂P n) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in box a δ, ∫⁻ ω, (∑ i, ‖X' n ω i y‖ₑ) ^ s ∂P n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ∃ x ∈ box a δ, ε ≤ |X n ω x|}) atTop (𝓝 0) := by
  refine tendsto_measure_exists_morrey volume (fun n ω y => (hX n ω).2 y)
    (fun n ω => continuous_sum_smul_proj (hX n ω).1)
    (Db := fun n ω y => ∑ i, ‖X' n ω i y‖ₑ) (fun n ω y => enorm_sum_smul_proj_le _) hXm
    (fun n => Finset.measurable_sum _ fun i _ => (hX'm n i).eNorm) (convex_box a δ) (measurableSet_box a δ)
    (volume_box_ne_zero a hδ) (volume_box_ne_top a δ)
    (fun x hx y hy => norm_sub_le_of_mem_box hδ.le hx hy) hs1 (by rwa [finrank_fun]) h0 h1 hε

end Cube

section PartialsClosure

open Matrix

variable {ι : Type*} [Fintype ι]


/-- Constants have zero first partials. -/
lemma hasFirstPartials_const (c : ℝ) : HasFirstPartials (fun _ : ι → ℝ => c) (fun _ _ => 0) :=
  ⟨fun _ => continuous_const, fun w => by simpa using hasFDerivAt_const c w⟩

/-- A function with first partials is continuous. -/
lemma HasFirstPartials.continuous {f : (ι → ℝ) → ℝ} {f' : ι → (ι → ℝ) → ℝ} (hf : HasFirstPartials f f') :
    Continuous f :=
  continuous_iff_continuousAt.2 fun w => (hf.2 w).continuousAt

/-- First partials of a sum. -/
lemma HasFirstPartials.add {f g : (ι → ℝ) → ℝ} {f' g' : ι → (ι → ℝ) → ℝ} (hf : HasFirstPartials f f')
    (hg : HasFirstPartials g g') : HasFirstPartials (fun w => f w + g w) (fun i w => f' i w + g' i w) := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), fun w => ?_⟩
  convert (hf.2 w).add (hg.2 w) using 1
  simp only [add_smul, Finset.sum_add_distrib]

/-- First partials of a constant multiple. -/
lemma HasFirstPartials.const_mul {f : (ι → ℝ) → ℝ} {f' : ι → (ι → ℝ) → ℝ} (hf : HasFirstPartials f f')
    (c : ℝ) : HasFirstPartials (fun w => c * f w) (fun i w => c * f' i w) := by
  refine ⟨fun i => continuous_const.mul (hf.1 i), fun w => ?_⟩
  convert (hf.2 w).const_mul c using 1
  simp only [Finset.smul_sum, smul_smul]

/-- First partials of a finite sum. -/
lemma HasFirstPartials.sum {α : Type*} (t : Finset α) {f : α → (ι → ℝ) → ℝ} {f' : α → ι → (ι → ℝ) → ℝ}
    (hf : ∀ a ∈ t, HasFirstPartials (f a) (f' a)) :
    HasFirstPartials (fun w => ∑ a ∈ t, f a w) (fun i w => ∑ a ∈ t, f' a i w) := by
  refine ⟨fun i => continuous_finsetSum _ fun a ha => (hf a ha).1 i, fun w => ?_⟩
  convert HasFDerivAt.fun_sum (u := t) fun a ha => (hf a ha).2 w using 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul]

variable {m : ℕ}

/-- **Whitened Gaussian chaos fields have first partials**: if the entries of `M` and `c` have first partials
`M'ᵢ`, `c'ᵢ`, then for fixed `y`, `w ↦ ½((By)ᵀM(w)(By) - tr M(w)) + c(w)` has first partials
`½((By)ᵀM'ᵢ(w)(By) - tr M'ᵢ(w)) + c'ᵢ(w)`. -/
lemma hasFirstPartials_whitenedQuad {M : (ι → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {M' : ι → (ι → ℝ) → Matrix (Fin m) (Fin m) ℝ} {c : (ι → ℝ) → ℝ} {c' : ι → (ι → ℝ) → ℝ}
    (hM : ∀ a b, HasFirstPartials (fun w => M w a b) (fun i w => M' i w a b)) (hc : HasFirstPartials c c')
    (B : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    HasFirstPartials (fun w => (1 / 2) * (GaussianLean.quadForm (Bᵀ * M w * B) y - (M w).trace) + c w)
      (fun i w => (1 / 2) * (GaussianLean.quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w) := by
  simp_rw [half_quadForm_sub_trace_eq]
  exact (HasFirstPartials.sum _ fun a _ => HasFirstPartials.sum _ fun b _ => (hM a b).const_mul _).add hc

end PartialsClosure

section GaussianMorrey

open GaussianLean ProbabilityTheory Matrix

variable {m : ℕ}

/-- `1 ≤ chaosConst p` for `p ≥ 0`. -/
lemma one_le_chaosConst {p : ℝ} (hp : 0 ≤ p) : 1 ≤ chaosConst p := by
  unfold chaosConst
  have h4 : 1 ≤ (4 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hp
  have hf : (1 : ℝ) ≤ 1 + ((⌈p⌉₊).factorial : ℝ) := by
    have : (0 : ℝ) ≤ ((⌈p⌉₊).factorial : ℝ) := by positivity
    linarith
  nlinarith

/-- **`s`-th moment of a whitened Gaussian chaos plus a constant**: under `y ~ N(0,Σ)` with `BΣBᵀ = I`, `M`
symmetric and `s ≥ 1`, `E|½((By)ᵀM(By) - tr M) + c|^s ≤ 2^{s-1} K(s) ((2 tr M²)^{s/2} + |c|^s)`,
`K(s) = chaosConst s`. -/
lemma lintegral_enorm_whitenedQuad_rpow_le {Sg B M : Matrix (Fin m) (Fin m) ℝ} (hSg : Sg.PosSemidef)
    (hB : B * Sg * Bᵀ = 1) (hM : Mᵀ = M) (c : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    ∫⁻ y, ‖(1 / 2) * (quadForm (Bᵀ * M * B) y - M.trace) + c‖ₑ ^ s ∂multivariateGaussian 0 Sg ≤
      2 ^ (s - 1) * ENNReal.ofReal (chaosConst s) *
        (ENNReal.ofReal (Real.sqrt (2 * (M * M).trace)) ^ s + ‖c‖ₑ ^ s) := by
  have hs0 : 0 < s := by linarith
  have hA : (Bᵀ * M * B)ᵀ = Bᵀ * M * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hq := lintegral_enorm_quadForm_sub_rpow_le Sg (Bᵀ * M * B) hSg hA hs0
  have htr : (Bᵀ * M * B * Sg).trace = M.trace := by
    rw [trace_transpose_mul_mul_mul, hB, Matrix.mul_one]
  have htr2 : (Bᵀ * M * B * Sg * (Bᵀ * M * B) * Sg).trace = (M * M).trace := by
    rw [show Bᵀ * M * B * Sg * (Bᵀ * M * B) * Sg = Bᵀ * (M * B * Sg * Bᵀ * M) * B * Sg by
        simp only [Matrix.mul_assoc], trace_transpose_mul_mul_mul, hB, Matrix.mul_one,
      show M * B * Sg * Bᵀ * M = M * (B * Sg * Bᵀ) * M by simp only [Matrix.mul_assoc], hB, Matrix.mul_one]
  rw [htr, htr2] at hq
  have hK1 : 1 ≤ ENNReal.ofReal (chaosConst s) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_chaosConst hs0.le)
  calc ∫⁻ y, ‖(1 / 2) * (quadForm (Bᵀ * M * B) y - M.trace) + c‖ₑ ^ s ∂multivariateGaussian 0 Sg
      ≤ ∫⁻ y, 2 ^ (s - 1) * (‖quadForm (Bᵀ * M * B) y - M.trace‖ₑ ^ s + ‖c‖ₑ ^ s)
          ∂multivariateGaussian 0 Sg := by
        refine lintegral_mono fun y => ?_
        refine (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hs0.le).trans
          ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs).trans ?_)
        gcongr
        rw [eNorm_mul]
        refine mul_le_of_le_one_left' ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_one.2 (by norm_num [abs_of_pos])
    _ = 2 ^ (s - 1) * (∫⁻ y, ‖quadForm (Bᵀ * M * B) y - M.trace‖ₑ ^ s ∂multivariateGaussian 0 Sg +
          ‖c‖ₑ ^ s) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 2 ^ (s - 1) * (ENNReal.ofReal (chaosConst s) * ENNReal.ofReal (Real.sqrt (2 * (M * M).trace)) ^ s +
          ENNReal.ofReal (chaosConst s) * ‖c‖ₑ ^ s) := by
        gcongr
        exact le_mul_of_one_le_left' hK1
    _ = _ := by ring

/-- Constant `2^{s-1} K(s)` of `lintegral_enorm_whitenedQuad_rpow_le`. -/
noncomputable def whMomConst (s : ℝ) : ℝ≥0∞ := 2 ^ (s - 1) * ENNReal.ofReal (chaosConst s)

/-- `whMomConst s` is finite. -/
lemma whMomConst_ne_top {s : ℝ} (hs : 1 ≤ s) : whMomConst s ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) ENNReal.ofReal_ne_top

/-- The `s`-th moment proxy `(2 tr M²)^{s/2} + |c|^s` of a whitened chaos `½((By)ᵀM(By) - tr M) + c`. -/
noncomputable def chaosMom (s : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (2 * (M * M).trace)) ^ s + ‖c‖ₑ ^ s

section Field

variable {ι : Type*} [Fintype ι] {Sg B : Matrix (Fin m) (Fin m) ℝ}
  {M : (ι → ℝ) → Matrix (Fin m) (Fin m) ℝ} {M' : ι → (ι → ℝ) → Matrix (Fin m) (Fin m) ℝ}
  {c : (ι → ℝ) → ℝ} {c' : ι → (ι → ℝ) → ℝ}

/-- `s`-th moment of the whitened chaos field, integrated over a set `K` of parameters. -/
lemma setLIntegral_lintegral_whitenedQuad_le (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1)
    (hMs : ∀ w, (M w)ᵀ = M w) {s : ℝ} (hs : 1 ≤ s) (K : Set (ι → ℝ)) :
    ∫⁻ w in K, ∫⁻ y, ‖(1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w‖ₑ ^ s
        ∂multivariateGaussian 0 Sg ≤ whMomConst s * ∫⁻ w in K, chaosMom s (M w) (c w) := by
  rw [← lintegral_const_mul' _ _ (whMomConst_ne_top hs)]
  exact lintegral_mono fun w => lintegral_enorm_whitenedQuad_rpow_le hSg hB (hMs w) _ hs

/-- `s`-th moment of the sum of the absolute partials of the whitened chaos field, integrated over `K`. -/
lemma setLIntegral_lintegral_whitenedQuad_partials_le (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1)
    (hM'c : ∀ i a b, Continuous fun w => M' i w a b) (hc'c : ∀ i, Continuous (c' i))
    (hM's : ∀ i w, (M' i w)ᵀ = M' i w) {s : ℝ} (hs : 1 ≤ s) (K : Set (ι → ℝ)) :
    ∫⁻ w in K, ∫⁻ y, (∑ i, ‖(1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w‖ₑ) ^ s
        ∂multivariateGaussian 0 Sg ≤
      (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s * ∫⁻ w in K, ∑ i, chaosMom s (M' i w) (c' i w) := by
  have hkc : (Fintype.card ι : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hkc (whMomConst_ne_top hs))]
  refine lintegral_mono fun w => ?_
  have hm : ∀ i, Measurable fun y : EuclideanSpace ℝ (Fin m) =>
      ‖(1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w‖ₑ ^ s := fun i =>
    ((continuous_whitenedQuad (fun a b => hM'c i a b) (hc'c i) B).comp
      (continuous_id.prodMk continuous_const)).measurable.eNorm.pow_const s
  calc ∫⁻ y, (∑ i, ‖(1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w‖ₑ) ^ s
        ∂multivariateGaussian 0 Sg
      ≤ ∫⁻ y, (Fintype.card ι : ℝ≥0∞) ^ (s - 1) *
          ∑ i, ‖(1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w‖ₑ ^ s
          ∂multivariateGaussian 0 Sg :=
        lintegral_mono fun y => by
          have := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
            (f := fun i => ‖(1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w‖ₑ) hs
          rwa [Finset.card_univ] at this
    _ = (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * ∑ i, ∫⁻ y,
          ‖(1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w‖ₑ ^ s
          ∂multivariateGaussian 0 Sg := by
        rw [lintegral_const_mul' _ _ hkc]
        congr 1
        exact lintegral_finsetSum _ fun i _ => hm i
    _ ≤ (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * ∑ i, whMomConst s * chaosMom s (M' i w) (c' i w) := by
        gcongr with i
        exact lintegral_enorm_whitenedQuad_rpow_le hSg hB (hM's i w) _ hs
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- **Morrey–Markov bound for a whitened Gaussian chaos field on a box** (first derivatives only): for
`y ~ N(0,Σ)`, `BΣBᵀ = I`, `F(y,w) = ½((By)ᵀM(w)(By) - tr M(w)) + c(w)` with continuous first partials (`M`, `M'ᵢ`
symmetric), the box `K = [a, a+δ]` (`δ > 0`), `s > max 1 |ι|` and `t > 0`:
`P(∃ w ∈ K, t ≤ |F(y,w)|) ≤ 2^{s-1}|K|⁻¹ C_s (∫_K ((2trM²)^{s/2} + |c|^s) + (δ s/(s-|ι|))^s |ι|^{s-1}
∫_K ∑ᵢ ((2trM'ᵢ²)^{s/2} + |c'ᵢ|^s)) / t^s`, with `C_s = whMomConst s`. -/
theorem measure_exists_box_whitenedQuad_le (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1)
    (hM : ∀ a b, HasFirstPartials (fun w => M w a b) (fun i w => M' i w a b)) (hc : HasFirstPartials c c')
    (hMs : ∀ w, (M w)ᵀ = M w) (hM's : ∀ i w, (M' i w)ᵀ = M' i w) (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs1 : 1 < s) (hsk : (Fintype.card ι : ℝ) < s) {t : ℝ} (ht : 0 < t) :
    multivariateGaussian 0 Sg {y | ∃ w ∈ box a δ,
        t ≤ |(1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w|} ≤
      2 ^ (s - 1) * (volume (box a δ))⁻¹ * whMomConst s *
        ((∫⁻ w in box a δ, chaosMom s (M w) (c w)) +
          ENNReal.ofReal (δ * (s / (s - Fintype.card ι))) ^ s * (Fintype.card ι : ℝ≥0∞) ^ (s - 1) *
            ∫⁻ w in box a δ, ∑ i, chaosMom s (M' i w) (c' i w)) / ENNReal.ofReal t ^ s := by
  have hF : ∀ y, HasFirstPartials (fun w => (1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w)
      (fun i w => (1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w) := fun y =>
    hasFirstPartials_whitenedQuad hM hc B y
  have hFm : Measurable (uncurry fun (y : EuclideanSpace ℝ (Fin m)) w =>
      (1 / 2) * (quadForm (Bᵀ * M w * B) y - (M w).trace) + c w) :=
    (continuous_whitenedQuad (fun a b => (hM a b).continuous) hc.continuous B).measurable
  have hF'm : Measurable fun p : EuclideanSpace ℝ (Fin m) × (ι → ℝ) => ∑ i,
      ‖(1 / 2) * (quadForm (Bᵀ * M' i p.2 * B) p.1 - (M' i p.2).trace) + c' i p.2‖ₑ :=
    Finset.measurable_sum _ fun i _ =>
      (continuous_whitenedQuad (fun a b => (hM a b).1 i) (hc.1 i) B).measurable.eNorm
  have h := measure_exists_le_morrey volume (multivariateGaussian 0 Sg) (fun y w => (hF y).2 w)
    (fun y => continuous_sum_smul_proj (hF y).1) (fun y w => enorm_sum_smul_proj_le _) hFm
    (Db := fun y w => ∑ i, ‖(1 / 2) * (quadForm (Bᵀ * M' i w * B) y - (M' i w).trace) + c' i w‖ₑ) hF'm
    (convex_box a δ) (measurableSet_box a δ) (volume_box_ne_zero a hδ) (volume_box_ne_top a δ)
    (fun x hx y hy => norm_sub_le_of_mem_box hδ.le hx hy) hs1 (by rwa [finrank_fun]) ht
  rw [finrank_fun] at h
  refine h.trans (ENNReal.div_le_div_right ?_ _)
  rw [mul_assoc (2 ^ (s - 1) * (volume (box a δ))⁻¹) (whMomConst s)]
  gcongr (2 ^ (s - 1) * (volume (box a δ))⁻¹) * ?_
  have e1 := setLIntegral_lintegral_whitenedQuad_le (c := c) hSg hB hMs hs1.le (box a δ)
  have e2 := setLIntegral_lintegral_whitenedQuad_partials_le hSg hB (fun i a b => (hM a b).1 i) hc.1 hM's
    hs1.le (box a δ)
  refine le_trans (add_le_add e1 (mul_le_mul' le_rfl e2)) (le_of_eq ?_)
  ring

end Field

variable {ι : Type*} [Fintype ι]

/-- **`o_P(1)` for a whitened Gaussian chaos field on a box from first derivatives**: with the notation of
`measure_exists_box_whitenedQuad_le` along a sequence, if `∫_K ((2trMₙ²)^{s/2} + |cₙ|^s) → 0` and
`∫_K ∑ᵢ ((2trM'ₙ,ᵢ²)^{s/2} + |c'ₙ,ᵢ|^s) → 0`, then `Pₙ(∃ w ∈ K, ε ≤ |Fₙ(y,w)|) → 0`. -/
theorem tendsto_measure_exists_box_whitenedQuad {m : ℕ → ℕ}
    {Sg B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hSg : ∀ n, (Sg n).PosSemidef)
    (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1)
    {M : ∀ n, (ι → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {M' : ∀ n, ι → (ι → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {c : ℕ → (ι → ℝ) → ℝ} {c' : ℕ → ι → (ι → ℝ) → ℝ}
    (hM : ∀ n a b, HasFirstPartials (fun w => M n w a b) (fun i w => M' n i w a b))
    (hc : ∀ n, HasFirstPartials (c n) (c' n))
    (hMs : ∀ n w, (M n w)ᵀ = M n w) (hM's : ∀ n i w, (M' n i w)ᵀ = M' n i w) (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {s : ℝ} (hs1 : 1 < s) (hsk : (Fintype.card ι : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ w in box a δ, chaosMom s (M n w) (c n w)) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ w in box a δ, ∑ i, chaosMom s (M' n i w) (c' n i w)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => multivariateGaussian 0 (Sg n) {y | ∃ w ∈ box a δ,
      ε ≤ |(1 / 2) * (quadForm ((B n)ᵀ * M n w * B n) y - (M n w).trace) + c n w|}) atTop (𝓝 0) := by
  have hs1' : 1 ≤ s := hs1.le
  set C := whMomConst s
  have hC : C ≠ ⊤ := whMomConst_ne_top hs1'
  set kc : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) ^ (s - 1)
  have hkc : kc ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  refine tendsto_measure_exists_box_partials (P := fun n => multivariateGaussian 0 (Sg n))
    (fun n y => hasFirstPartials_whitenedQuad (hM n) (hc n) (B n) y)
    (fun n => (continuous_whitenedQuad (fun a b => (hM n a b).continuous) (hc n).continuous (B n)).measurable)
    (fun n i => (continuous_whitenedQuad (fun a b => (hM n a b).1 i) ((hc n).1 i) (B n)).measurable)
    a hδ hs1 hsk ?_ ?_ hε
  · have hl := ENNReal.Tendsto.const_mul h0 (Or.inr hC)
    rw [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) fun n =>
      setLIntegral_lintegral_whitenedQuad_le (hSg n) (hB n) (hMs n) hs1' _
  · have hl := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.mul_ne_top hkc hC))
    rw [mul_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) fun n =>
      setLIntegral_lintegral_whitenedQuad_partials_le (hSg n) (hB n) (fun i a b => (hM n a b).1 i)
        ((hc n).1) (hM's n) hs1' _

variable {q : ℕ} {N : Type*} {κ : Type*} [Fintype κ]

/-- **Gaussian uniform LAN on the joint cube from first derivatives (Morrey route).** Under `Pₙ = N(0,Σₙ)` with a
whitening `BₙΣₙBₙᵀ = I`, let the remainder be the whitened chaos
`Gₙ(u,φ(v))(y) - (uᵀZₙ(y) - ½uᵀΓₙu) = ½((Bₙy)ᵀMₙ(u,v)(Bₙy) - tr Mₙ(u,v)) + cₙ(u,v)`, with `Mₙ`, `cₙ` having
continuous first partials `M'ₙ,ᵢ`, `c'ₙ,ᵢ` in `w = (u,v) ∈ ℝ^{Fin q ⊕ κ}` (`HasFirstPartials`, entrywise), `Mₙ`, `M'ₙ,ᵢ`
symmetric. If `H₁ ⊆ φ([-T₀,T₀]^κ)`, `s > max 1 (q + |κ|)`, and for every `T`
`∫_{[-T,T]^{q+|κ|}} ((2 tr Mₙ²)^{s/2} + |cₙ|^s) → 0` and `∫_{[-T,T]^{q+|κ|}} ∑ᵢ ((2 tr M'ₙ,ᵢ²)^{s/2} + |c'ₙ,ᵢ|^s) → 0`,
then `UnifQuadApproxOn`. Only first derivatives are used (Morrey's inequality). -/
theorem unifQuadApproxOn_of_jointCube_gaussian_morrey {m : ℕ → ℕ}
    {Sg B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hSg : ∀ n, (Sg n).PosSemidef)
    (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1)
    {G : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    {Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {H₁ : Set N} {φ : (κ → ℝ) → N} {T₀ : ℝ} (hH : H₁ ⊆ φ '' Set.univ.pi fun _ => Icc (-T₀) T₀)
    {M : ∀ n, (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {M' : ∀ n, Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {c : ℕ → (Fin q ⊕ κ → ℝ) → ℝ} {c' : ℕ → Fin q ⊕ κ → (Fin q ⊕ κ → ℝ) → ℝ}
    (hM : ∀ n a b, HasFirstPartials (fun w => M n w a b) (fun i w => M' n i w a b))
    (hc : ∀ n, HasFirstPartials (c n) (c' n))
    (hMs : ∀ n w, (M n w)ᵀ = M n w) (hM's : ∀ n i w, (M' n i w)ᵀ = M' n i w)
    (hrem : ∀ n y u v, G n u (φ v) y - quadCrit (Γ n) (Z n y) u =
      (1 / 2) * (quadForm ((B n)ᵀ * M n (Sum.elim u v) * B n) y - (M n (Sum.elim u v)).trace) +
        c n (Sum.elim u v))
    {s : ℝ} (hs1 : 1 < s) (hsk : (Fintype.card (Fin q ⊕ κ) : ℝ) < s)
    (hlim0 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-T) T,
      chaosMom s (M n w) (c n w)) atTop (𝓝 0))
    (hlim1 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in Set.univ.pi fun _ : Fin q ⊕ κ => Icc (-T) T,
      ∑ i, chaosMom s (M' n i w) (c' n i w)) atTop (𝓝 0)) :
    UnifQuadApproxOn (fun n => multivariateGaussian 0 (Sg n)) G Z Γ H₁ := by
  intro T ε hε
  set T' : ℝ := max (max T T₀) 1 with hT'
  have hT'0 : 0 < T' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKb := cube_eq_box (ι := Fin q ⊕ κ) T'
  have hmain := tendsto_measure_exists_box_whitenedQuad hSg hB hM hc hMs hM's (fun _ => -T')
    (by positivity : (0 : ℝ) < 2 * T') hs1 hsk (by rw [← hKb]; exact hlim0 T') (by rw [← hKb]; exact hlim1 T') hε
  rw [← hKb] at hmain
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain (fun _ => zero_le) fun n => ?_
  refine measure_mono fun y ⟨u, hu, η, hη, hεu⟩ => ?_
  obtain ⟨v, hv, rfl⟩ := hH hη
  refine ⟨Sum.elim u v, ?_, by rw [hrem] at hεu; exact hεu⟩
  intro i _
  have := sumElim_mem_cube hu hv i (Set.mem_univ i)
  exact Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _) this

/-- **Uniform score expansion from first derivatives (Morrey route)**: under `x ~ N(0,I)`, if every coordinate of the
score remainder is a centred chaos plus a constant,
`sₙ(u,x)ₐ - (Zₙ(x)ₐ - (Γₙu)ₐ) = ½(xᵀMₙ,ₐ(u)x - tr Mₙ,ₐ(u)) + cₙ,ₐ(u)`, with continuous first partials `M'ₙ,ₐ,ᵢ`,
`c'ₙ,ₐ,ᵢ` in `u`, symmetric matrices, `s > max 1 q`, and for every `a`, `T`:
`∫_{[-T,T]^q} ((2trMₙ,ₐ²)^{s/2} + |cₙ,ₐ|^s) → 0` and `∫_{[-T,T]^q} ∑ᵢ ((2trM'ₙ,ₐ,ᵢ²)^{s/2} + |c'ₙ,ₐ,ᵢ|^s) → 0`,
then `UnifScoreApprox`. -/
theorem unifScoreApprox_of_cube_gaussian_morrey {m : ℕ → ℕ}
    {sc : ∀ n, (Fin q → ℝ) → EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)}
    {Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {M : ∀ n, Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {M' : ∀ n, Fin q → Fin q → (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {c : ℕ → Fin q → (Fin q → ℝ) → ℝ} {c' : ℕ → Fin q → Fin q → (Fin q → ℝ) → ℝ}
    (hM : ∀ n a i j, HasFirstPartials (fun u => M n a u i j) (fun k u => M' n a k u i j))
    (hc : ∀ n a, HasFirstPartials (c n a) (c' n a))
    (hMs : ∀ n a u, (M n a u)ᵀ = M n a u) (hM's : ∀ n a k u, (M' n a k u)ᵀ = M' n a k u)
    (hrem : ∀ n a x u, sc n u x a - (Z n x a - (Γ n *ᵥ u) a) =
      (1 / 2) * (quadForm (M n a u) x - (M n a u).trace) + c n a u)
    {s : ℝ} (hs1 : 1 < s) (hsk : (q : ℝ) < s)
    (hlim0 : ∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Icc (-T) T,
      chaosMom s (M n a u) (c n a u)) atTop (𝓝 0))
    (hlim1 : ∀ a (T : ℝ), Tendsto (fun n => ∫⁻ u in Set.univ.pi fun _ : Fin q => Icc (-T) T,
      ∑ k, chaosMom s (M' n a k u) (c' n a k u)) atTop (𝓝 0)) :
    UnifScoreApprox (fun _ => multivariateGaussian 0 1) sc Z Γ := by
  intro T ε hε
  set T' : ℝ := max T 1
  have hT'0 : 0 < T' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKb := cube_eq_box (ι := Fin q) T'
  have hsk' : (Fintype.card (Fin q) : ℝ) < s := by rwa [Fintype.card_fin]
  have hone : ∀ n, (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) * 1 * (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)ᵀ = 1 :=
    fun n => by simp
  have ha : ∀ a, Tendsto (fun n => multivariateGaussian 0 (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)
      {x | ∃ u ∈ box (fun _ => -T') (2 * T'),
        ε ≤ |(1 / 2) * (quadForm ((1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)ᵀ * M n a u * 1) x - (M n a u).trace) +
          c n a u|}) atTop (𝓝 0) := fun a =>
    tendsto_measure_exists_box_whitenedQuad (fun n => PosSemidef.one) hone (fun n => hM n a) (fun n => hc n a)
      (fun n => hMs n a) (fun n => hM's n a) _ (by positivity : (0 : ℝ) < 2 * T') hs1 hsk'
      (by rw [← hKb]; exact hlim0 a T') (by rw [← hKb]; exact hlim1 a T') hε
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ => ha a
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun x hx => ?_).trans (measure_biUnion_finset_le Finset.univ _)
  obtain ⟨u, hu, hεu⟩ := hx
  have hex : ∃ a, ε ≤ |sc n u x a - (Z n x a - (Γ n *ᵥ u) a)| := by
    by_contra hne
    push Not at hne
    have : ‖sc n u x - (Z n x - Γ n *ᵥ u)‖ < ε := (pi_norm_lt_iff hε).2 fun a => by
      simpa [Real.norm_eq_abs] using hne a
    linarith
  obtain ⟨a, ha'⟩ := hex
  refine Set.mem_biUnion (Finset.mem_univ a) ⟨u, ?_, ?_⟩
  · rw [← hKb]
    exact fun i hi => Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _) (mem_cube_of_norm_le hu i hi)
  · rw [hrem] at ha'
    simpa using ha'

end GaussianMorrey

end AsymptoticStats
