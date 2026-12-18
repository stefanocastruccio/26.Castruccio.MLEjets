import AsymptoticStats.UniformLAN
import GaussianLean.Matrices.QuadFormBounds

/-!
# The Bernstein–von Mises theorem in total variation

Le Cam's proof of the Bernstein–von Mises theorem (van der Vaart 1998, Thm 10.1), in the uniform-LAN form used by
the MLE-jets paper (`thm:lk-main`(f), proof in `sec:lk-prooff`), for posteriors on a local parameter `u ∈ ℝ^q`
(`Fin q → ℝ`, sup norm, Lebesgue measure).

**Setting.** A posterior with unnormalized Lebesgue density `wₙ(u, ω) = Rₙ(u, ω) pₙ(u)`: `Rₙ = e^{Lₙ}` a likelihood
ratio in local coordinates (or a marginal likelihood ratio after integrating out a nuisance, `margRatio`), `pₙ` a
prior density (in local coordinates `pₙ(u) = π(ϑ₀ + Δₙu) 1_{Uₙ}(u)`). The posterior law is `normMeasure wₙ(·,ω)`
(Mathlib measure `A ↦ ∫_A w / ∫ w`); the Gaussian limit `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` is the normalization of
`gaussKernel Γₙ Zₙ = exp(uᵀZₙ - ½uᵀΓₙu)`. Distances: `densDist f g = ∫|f/∫f - g/∫g|`, twice the total variation
distance, with `|Π_f(A) - Π_g(A)| ≤ densDist f g` for every measurable `A` (`abs_normMeasure_real_sub_le`).

**Statements.** `BvMTV` / `BvMStatement`: `densDist wₙ(·,ω) (exp Qₙ) = o_P(1)`; `BvMMean`: posterior mean
`= Γₙ⁻¹Zₙ + o_P(1)`.

**Hypotheses.** (i) `UnifQuadApprox P L Z Γ` (or its ratio form `RatioApprox`); (ii) `PostTail`: the unnormalized
posterior mass outside large balls is small in probability (for the mean also with weight `‖u‖`); (iii)
`PriorLocal p p₀`: `pₙ → p₀ > 0` uniformly on balls; (iv) `Γₙ` eventually symmetric with eigenvalues in `[c, C]`,
`Zₙ = O_P(1)`; and properness (integrability of the posterior density).

## Main results

Deterministic core:
* `densDist_le`: `densDist f g ≤ 2∫|cf - g|/∫g` (normalization lemma); `densDist_triangle`, `densDist_comm`,
  `densDist_indicator_le`, `densDist_indicator_indicator_le`, `densDist_le_split` (splitting at a ball);
* `abs_normMeasure_real_sub_le`: `densDist` bounds `sup_A |Π_f(A) - Π_g(A)|` for the Mathlib measures `normMeasure`;
* Gaussian facts: `gaussKernel_le`, `le_gaussKernel`, `integrable_gaussKernel`, `setIntegral_closedBall_gaussKernel_ge`,
  `setIntegral_compl_gaussKernel_le`, `integral_apply_mul_gaussKernel` (the mean of the normalized `exp Q` is `Γ⁻¹z`),
  `setIntegral_compl_norm_mul_gaussKernel_le`; `integrable_exp_neg_mul_dotProduct`,
  `tendsto_setIntegral_compl_closedBall`;
* `densDist_gaussKernel_le`: **deterministic Bernstein–von Mises bound** (tail of `w` + closeness on a ball + Gaussian
  tail); `abs_postMean_sub_le`: the corresponding bound for posterior means.

Probabilistic:
* `bvm_tv_ratio`, `bvm_tv`: **Bernstein–von Mises in total variation**;
* `bvm_mean_ratio`, `bvm_mean`: **posterior mean** `= Γₙ⁻¹Zₙ + o_P(1)`;
* `ratioApprox_of_unifQuadApprox`: (i) for `e^{Lₙ}` from the uniform quadratic approximation;
* `ratioApprox_margRatio`: (i) for the marginal likelihood ratio from the paper's (d3) uniformly in the nuisance and
  `sup_{H₁}|Lₙ(0,η)| = O_P(1)` (any nuisance prior concentrated on `H₁`); `unifQuadApprox_marg`: the log form with
  a tilted nuisance measure;
* sufficient conditions: `priorLocal_of_continuousAt` ((iii) from continuity of `π` at `ϑ₀`, `Δₙ → 0`),
  `QuadTailBound` (the paper's (d2)) with `postTail_of_quadBound` and `QuadTailBound.norm_mul`,
  `farMass_tendsto` and `tendsto_exp_neg_mul_of_le` (far region: `sup_far Lₙ < -tₙ`, `tₙ + log det Δₙ → ∞`),
  `postTail_of_near_far` (combining near and far regions); `densDist_const_mul_left`, `postMean_const_mul_left`
  (scale invariance).

## Conventions and choices

* The Gaussian limit is given by its density (`gaussKernel`), not as Mathlib's `multivariateGaussian` (which lives on
  `EuclideanSpace`); `gaussKernel` normalizes to the `N(Γ⁻¹z, Γ⁻¹)` density.
* Probabilities are outer (measures of arbitrary sets); integrals in `u` are Bochner integrals, so the posterior
  density must be integrable for each `n, ω` (properness): this is an explicit hypothesis.
* The tail hypothesis `PostTail` is in unnormalized form (the normalizing constant is bounded below in probability
  by the local expansion); it is the cleanest condition that the paper's two sources, the quadratic bound (d2) on the
  intermediate region and `sup_far Lₙ ≤ -tₙ` on the far region, both provide.
-/

open MeasureTheory Set Filter Matrix
open scoped Topology ENNReal

namespace AsymptoticStats

variable {q : ℕ}

/-- The `L¹` distance between the normalizations of two functions `f, g ≥ 0` on `ℝ^q` (Lebesgue measure):
`∫ |f/∫f - g/∫g|`. For probability densities this is **twice the total variation distance** of the two laws
(`abs_normMeasure_real_sub_le`). -/
noncomputable def densDist (f g : (Fin q → ℝ) → ℝ) : ℝ :=
  ∫ u, |f u / (∫ v, f v) - g u / (∫ v, g v)|

/-- The probability measure with (unnormalized) Lebesgue density `f ≥ 0`: `A ↦ ∫_A f / ∫ f`. For an unnormalized
posterior density `f = e^{Lₙ} πₙ` this is the posterior `Πₙ(· | ω)`. -/
noncomputable def normMeasure (f : (Fin q → ℝ) → ℝ) : Measure (Fin q → ℝ) :=
  volume.withDensity fun u => ENNReal.ofReal (f u / ∫ v, f v)

section Deterministic

variable {f g h : (Fin q → ℝ) → ℝ}

/-- `densDist` is nonnegative. -/
lemma densDist_nonneg (f g : (Fin q → ℝ) → ℝ) : 0 ≤ densDist f g :=
  integral_nonneg fun _ => abs_nonneg _

/-- `densDist` is symmetric. -/
lemma densDist_comm (f g : (Fin q → ℝ) → ℝ) : densDist f g = densDist g f := by
  unfold densDist; congr 1; ext u; rw [abs_sub_comm]

/-- Triangle inequality for `densDist` (integrable functions). -/
lemma densDist_triangle (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    densDist f h ≤ densDist f g + densDist g h := by
  unfold densDist
  have i1 : Integrable fun u => |f u / (∫ v, f v) - g u / (∫ v, g v)| :=
    ((hf.div_const (∫ v, f v)).sub (hg.div_const (∫ v, g v))).abs
  have i2 : Integrable fun u => |g u / (∫ v, g v) - h u / (∫ v, h v)| :=
    ((hg.div_const (∫ v, g v)).sub (hh.div_const (∫ v, h v))).abs
  rw [← integral_add i1 i2]
  exact integral_mono (((hf.div_const _).sub (hh.div_const _)).abs) (i1.add i2) fun u => abs_sub_le _ _ _

/-- **Normalization lemma.** For `f, g ≥ 0` integrable with `∫ g > 0` and any `c ≥ 0`,
`∫ |f/∫f - g/∫g| ≤ 2 ∫|c f - g| / ∫ g` (the normalized densities do not see the constant `c`). -/
theorem densDist_le (hf0 : ∀ u, 0 ≤ f u) (hf : Integrable f) (hg : Integrable g) (hG : 0 < ∫ u, g u)
    {c : ℝ} : densDist f g ≤ 2 * (∫ u, |c * f u - g u|) / ∫ u, g u := by
  unfold densDist
  set F := ∫ u, f u
  set G := ∫ u, g u
  set D := ∫ u, |c * f u - g u|
  have hF0 : 0 ≤ F := integral_nonneg hf0
  have hD0 : 0 ≤ D := integral_nonneg fun u => abs_nonneg _
  have hcg : Integrable fun u => |c * f u - g u| := ((hf.const_mul c).sub hg).abs
  have hpt : ∀ u, |f u / F - g u / G| ≤ |1 / F - c / G| * f u + |c * f u - g u| / G := by
    intro u
    have : f u / F - g u / G = (1 / F - c / G) * f u + (c * f u - g u) / G := by ring
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (hf0 u), abs_div, abs_of_pos hG]
  have hint : Integrable fun u => |1 / F - c / G| * f u + |c * f u - g u| / G :=
    (hf.const_mul _).add (hcg.div_const _)
  have h1 : ∫ u, |f u / F - g u / G| ≤ |1 / F - c / G| * F + D / G := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _) hint
      (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_add (hf.const_mul _) (hcg.div_const _), integral_const_mul, integral_div]
  have h2 : |1 / F - c / G| * F ≤ D / G := by
    rcases hF0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have he : |1 / F - c / G| * F = |G - c * F| / G := by
        rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, ← abs_of_pos hG, ← abs_div, abs_of_pos hG]
        congr 1; field_simp
      rw [he]
      refine div_le_div_of_nonneg_right ?_ hG.le
      have : G - c * F = ∫ u, (g u - c * f u) := by
        rw [integral_sub hg (hf.const_mul c), integral_const_mul]
      rw [this]
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      congr 1; ext u; rw [abs_sub_comm]
  calc _ ≤ |1 / F - c / G| * F + D / G := h1
    _ ≤ D / G + D / G := add_le_add h2 le_rfl
    _ = 2 * D / G := by ring

/-- **Restriction to a set.** For `f ≥ 0` integrable and measurable `B` with `∫_B f > 0`,
`densDist f (1_B f) ≤ 2 ∫_{Bᶜ} f / ∫_B f` (twice the normalized mass outside `B`, up to normalization). -/
theorem densDist_indicator_le {B : Set (Fin q → ℝ)} (hB : MeasurableSet B) (hf0 : ∀ u, 0 ≤ f u)
    (hf : Integrable f) (hpos : 0 < ∫ u in B, f u) :
    densDist f (B.indicator f) ≤ 2 * (∫ u in Bᶜ, f u) / ∫ u in B, f u := by
  have hI : ∫ u, B.indicator f u = ∫ u in B, f u := integral_indicator hB
  have h := densDist_le (c := 1) hf0 hf (hf.indicator hB) (by rwa [hI])
  have hpt : (fun u => |1 * f u - B.indicator f u|) = Bᶜ.indicator f := by
    ext u
    by_cases hu : u ∈ B
    · simp [hu]
    · simp [hu, abs_of_nonneg (hf0 u)]
  rw [hpt, integral_indicator hB.compl, hI] at h
  exact h

/-- **Close densities on a set.** If `|c w - φ| ≤ δ φ` on `B` (`c ≥ 0`) and `∫_B φ > 0`, then
`densDist (1_B w) (1_B φ) ≤ 2δ`. -/
theorem densDist_indicator_indicator_le {w φ : (Fin q → ℝ) → ℝ} {B : Set (Fin q → ℝ)} (hB : MeasurableSet B)
    (hw0 : ∀ u, 0 ≤ w u) (hw : Integrable w) (hφ : Integrable φ) (hΦ : 0 < ∫ u in B, φ u) {c δ : ℝ}
    (hclose : ∀ u ∈ B, |c * w u - φ u| ≤ δ * φ u) :
    densDist (B.indicator w) (B.indicator φ) ≤ 2 * δ := by
  have hI : ∫ u, B.indicator φ u = ∫ u in B, φ u := integral_indicator hB
  have h := densDist_le (c := c) (fun u => Set.indicator_nonneg (fun u _ => hw0 u) u) (hw.indicator hB)
    (hφ.indicator hB) (by rwa [hI])
  have hpt : (fun u => |c * B.indicator w u - B.indicator φ u|) = B.indicator fun u => |c * w u - φ u| := by
    ext u
    by_cases hu : u ∈ B <;> simp [hu]
  rw [hpt, integral_indicator hB, hI] at h
  have hle : ∫ u in B, |c * w u - φ u| ≤ δ * ∫ u in B, φ u := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (((hw.const_mul c).sub hφ).abs.integrableOn) ((hφ.const_mul δ).integrableOn) hB
      hclose
  refine h.trans ?_
  rw [div_le_iff₀ hΦ]
  linarith

/-- **Splitting bound** (the deterministic core of Bernstein–von Mises). For `w, φ ≥ 0` integrable, a measurable
`B` with `∫_B w > 0`, `∫_B φ > 0`, and `|c w - φ| ≤ δ φ` on `B` (`c ≥ 0`):
`densDist w φ ≤ 2 ∫_{Bᶜ}w/∫_B w + 2δ + 2 ∫_{Bᶜ}φ/∫_B φ`. -/
theorem densDist_le_split {w φ : (Fin q → ℝ) → ℝ} {B : Set (Fin q → ℝ)} (hB : MeasurableSet B)
    (hw0 : ∀ u, 0 ≤ w u) (hφ0 : ∀ u, 0 ≤ φ u) (hw : Integrable w) (hφ : Integrable φ)
    (hW : 0 < ∫ u in B, w u) (hΦ : 0 < ∫ u in B, φ u) {c δ : ℝ}
    (hclose : ∀ u ∈ B, |c * w u - φ u| ≤ δ * φ u) :
    densDist w φ ≤ 2 * (∫ u in Bᶜ, w u) / (∫ u in B, w u) + 2 * δ + 2 * (∫ u in Bᶜ, φ u) / ∫ u in B, φ u := by
  have h1 := densDist_indicator_le hB hw0 hw hW
  have h2 := densDist_indicator_indicator_le hB hw0 hw hφ hΦ hclose
  have h3 := densDist_indicator_le hB hφ0 hφ hΦ
  rw [densDist_comm] at h3
  calc densDist w φ ≤ densDist w (B.indicator w) + densDist (B.indicator w) φ :=
        densDist_triangle hw (hw.indicator hB) hφ
    _ ≤ densDist w (B.indicator w) + (densDist (B.indicator w) (B.indicator φ) + densDist (B.indicator φ) φ) :=
        add_le_add le_rfl (densDist_triangle (hw.indicator hB) (hφ.indicator hB) hφ)
    _ ≤ _ := by linarith

/-- **`densDist` controls the total variation distance** of the normalized laws: for measurable `A`,
`|Π_f(A) - Π_g(A)| ≤ densDist f g` (`f, g ≥ 0` integrable). Hence `sup_A |Π_f(A) - Π_g(A)| ≤ densDist f g`. -/
theorem abs_normMeasure_real_sub_le (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ u, 0 ≤ g u) (hf : Integrable f)
    (hg : Integrable g) {A : Set (Fin q → ℝ)} (hA : MeasurableSet A) :
    |(normMeasure f).real A - (normMeasure g).real A| ≤ densDist f g := by
  have key : ∀ {f : (Fin q → ℝ) → ℝ}, (∀ u, 0 ≤ f u) → Integrable f →
      (normMeasure f).real A = ∫ u in A, f u / ∫ v, f v := by
    intro f hf0 hf
    have hnn : ∀ u, 0 ≤ f u / ∫ v, f v := fun u => div_nonneg (hf0 u) (integral_nonneg hf0)
    rw [Measure.real, normMeasure, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal (hf.div_const _).integrableOn (Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA fun u _ => hnn u)]
  rw [key hf0 hf, key hg0 hg, ← integral_sub (hf.div_const _).integrableOn (hg.div_const _).integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral (((hf.div_const _).sub (hg.div_const _)).abs)
    (Eventually.of_forall fun u => abs_nonneg _)

end Deterministic

/-- The unnormalized Gaussian density `u ↦ exp(uᵀz - ½uᵀΓu)`; for symmetric positive definite `Γ` its normalization
is the density of `N(Γ⁻¹z, Γ⁻¹)` (`exp(quadCrit Γ z u) = exp(quadCrit Γ z (Γ⁻¹z)) · exp(-½(u - Γ⁻¹z)ᵀΓ(u - Γ⁻¹z))`, by
`quadCrit_sub_eq`). -/
noncomputable def gaussKernel (Γ : Matrix (Fin q) (Fin q) ℝ) (z u : Fin q → ℝ) : ℝ := Real.exp (quadCrit Γ z u)

section Gaussian

/-- `xᵀx ≤ q ‖x‖²` (sup norm). -/
lemma dotProduct_self_le_card_mul_sq_norm (x : Fin q → ℝ) : x ⬝ᵥ x ≤ q * ‖x‖ ^ 2 := by
  calc x ⬝ᵥ x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : Fin q, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        calc x i * x i = |x i| ^ 2 := by rw [sq_abs, sq]
          _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = q * ‖x‖ ^ 2 := by simp

/-- `(x+y)ᵀ(x+y) ≤ 2xᵀx + 2yᵀy`. -/
lemma dotProduct_add_self_le (x y : Fin q → ℝ) : (x + y) ⬝ᵥ (x + y) ≤ 2 * (x ⬝ᵥ x) + 2 * (y ⬝ᵥ y) := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]

/-- `u ↦ exp(-a uᵀu)` is Lebesgue integrable on `ℝ^q` for `a > 0`. -/
lemma integrable_exp_neg_mul_dotProduct {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : Fin q → ℝ => Real.exp (-a * (u ⬝ᵥ u))) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin q => (volume : Measure ℝ))
    (f := fun _ (x : ℝ) => Real.exp (-a * x ^ 2)) fun _ => integrable_exp_neg_mul_sq ha
  rw [← volume_pi] at h
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [dotProduct, Finset.mul_sum, ← Real.exp_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => by ring

/-- Tails of an integrable function on `ℝ^q` vanish: `∫_{‖u‖ > T} g → 0` as `T → ∞`. -/
lemma tendsto_setIntegral_compl_closedBall {g : (Fin q → ℝ) → ℝ} (hg : Integrable g) :
    Tendsto (fun T : ℝ => ∫ u in (Metric.closedBall 0 T)ᶜ, g u) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun T : ℝ => (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ.indicator g) (f := fun _ => 0) (fun u => ‖g u‖)
    (Eventually.of_forall fun T => hg.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet.compl)
    (Eventually.of_forall fun T => Eventually.of_forall fun u => by
      rw [norm_indicator_eq_indicator_norm]; exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) u)
    hg.norm (Eventually.of_forall fun u => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖u‖] with T hT
      rw [Set.indicator_of_notMem (by simpa using hT)])
  simp only [integral_zero] at h
  refine h.congr fun T => ?_
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet.compl]

/-- `u ↦ quadCrit Γ z u` is continuous. -/
lemma continuous_quadCrit (Γ : Matrix (Fin q) (Fin q) ℝ) (z : Fin q → ℝ) : Continuous (quadCrit Γ z) := by
  unfold quadCrit
  exact (continuous_id.dotProduct continuous_const).sub
    (continuous_const.mul (continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id)))

variable {Γ : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ}

/-- The maximum `Q(Γ⁻¹z) = ½ (Γ⁻¹z)ᵀΓ(Γ⁻¹z)` of the quadratic criterion is `≥ 0` for coercive `Γ`. -/
lemma quadCrit_inv_nonneg (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) (z : Fin q → ℝ) :
    0 ≤ quadCrit Γ z (Γ⁻¹ *ᵥ z) := by
  have h := mulVec_inv_mulVec_of_coercive hc hcoer z
  have h1 := hcoer (Γ⁻¹ *ᵥ z)
  have h2 := GaussianLean.dotProduct_self_nonneg' (Γ⁻¹ *ᵥ z)
  unfold quadCrit
  rw [h] at h1 ⊢
  nlinarith

/-- **Gaussian upper bound**: `exp Q(u) ≤ exp Q(û) · exp(c q K²/2) · exp(-(c/4) uᵀu)` when `‖û‖ ≤ K`, `û = Γ⁻¹z`. -/
lemma gaussKernel_le (hsymm : Γ.IsSymm) (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) {z : Fin q → ℝ}
    {K : ℝ} (hK : ‖Γ⁻¹ *ᵥ z‖ ≤ K) (u : Fin q → ℝ) :
    gaussKernel Γ z u ≤ Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * K ^ 2 / 2) *
      Real.exp (-(c / 4) * (u ⬝ᵥ u)) := by
  rw [gaussKernel, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hq := quadCrit_sub_eq hsymm (mulVec_inv_mulVec_of_coercive hc hcoer z) u
  set û := Γ⁻¹ *ᵥ z
  have h1 := hcoer (u - û)
  have h2 := dotProduct_add_self_le (u - û) û
  rw [sub_add_cancel] at h2
  have h3 := dotProduct_self_le_card_mul_sq_norm û
  have h4 : ‖û‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hK 2
  have h5 : (q : ℝ) * ‖û‖ ^ 2 ≤ q * K ^ 2 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
  nlinarith

/-- **Gaussian lower bound** near the center: `exp Q(u) ≥ exp Q(û) · exp(-|C| q/2)` for `‖u - û‖ ≤ 1`. -/
lemma le_gaussKernel (hsymm : Γ.IsSymm) (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x)
    (hC : ∀ x, x ⬝ᵥ Γ *ᵥ x ≤ C * (x ⬝ᵥ x)) {z u : Fin q → ℝ} (hu : ‖u - Γ⁻¹ *ᵥ z‖ ≤ 1) :
    Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (-(|C| * q / 2)) ≤ gaussKernel Γ z u := by
  rw [gaussKernel, ← Real.exp_add, Real.exp_le_exp]
  have hq := quadCrit_sub_eq hsymm (mulVec_inv_mulVec_of_coercive hc hcoer z) u
  set û := Γ⁻¹ *ᵥ z
  have h1 := hC (u - û)
  have h3 := dotProduct_self_le_card_mul_sq_norm (u - û)
  have h0 := GaussianLean.dotProduct_self_nonneg' (u - û)
  have h4 : ‖u - û‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u - û)]
  have h5 : (u - û) ⬝ᵥ (u - û) ≤ q := by nlinarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have h6 : C * ((u - û) ⬝ᵥ (u - û)) ≤ |C| * q :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) h0).trans (mul_le_mul_of_nonneg_left h5 (abs_nonneg C))
  nlinarith

/-- The Gaussian density is integrable. -/
lemma integrable_gaussKernel (hsymm : Γ.IsSymm) (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x)
    (z : Fin q → ℝ) : Integrable (gaussKernel Γ z) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_dotProduct (by positivity : 0 < c / 4)).const_mul
    (Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * ‖Γ⁻¹ *ᵥ z‖ ^ 2 / 2)))
    (continuous_quadCrit Γ z).rexp.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < gaussKernel Γ z u from Real.exp_pos _)]
  exact gaussKernel_le hsymm hc hcoer le_rfl u

/-- **Gaussian mass of a ball**: `∫_{‖u‖≤T} exp Q ≥ exp Q(û) · 2^q exp(-|C|q/2)` when `‖û‖ + 1 ≤ T`. -/
lemma setIntegral_closedBall_gaussKernel_ge (hsymm : Γ.IsSymm) (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) (hC : ∀ x, x ⬝ᵥ Γ *ᵥ x ≤ C * (x ⬝ᵥ x)) {z : Fin q → ℝ} {T : ℝ}
    (hT : ‖Γ⁻¹ *ᵥ z‖ + 1 ≤ T) :
    Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * (2 ^ q * Real.exp (-(|C| * q / 2))) ≤
      ∫ u in Metric.closedBall 0 T, gaussKernel Γ z u := by
  have hint := integrable_gaussKernel hsymm hc hcoer z
  have hsub : Metric.closedBall (Γ⁻¹ *ᵥ z) 1 ⊆ Metric.closedBall 0 T := by
    intro u hu
    rw [mem_closedBall_zero_iff]
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    calc ‖u‖ = ‖(u - Γ⁻¹ *ᵥ z) + Γ⁻¹ *ᵥ z‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - Γ⁻¹ *ᵥ z‖ + ‖Γ⁻¹ *ᵥ z‖ := norm_add_le _ _
      _ ≤ T := by linarith
  have hvol : volume.real (Metric.closedBall (Γ⁻¹ *ᵥ z) 1) = 2 ^ q := by
    rw [Measure.real, Real.volume_pi_closedBall _ zero_le_one, ENNReal.toReal_ofReal (by positivity)]
    simp
  have h1 := setIntegral_ge_of_const_le (μ := volume) (s := Metric.closedBall (Γ⁻¹ *ᵥ z) 1)
    (f := gaussKernel Γ z) (c := Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (-(|C| * q / 2)))
    Metric.isClosed_closedBall.measurableSet (by rw [Real.volume_pi_closedBall _ zero_le_one]; simp)
    (fun u hu => le_gaussKernel hsymm hc hcoer hC (by rwa [Metric.mem_closedBall, dist_eq_norm] at hu))
    hint.integrableOn
  rw [hvol, smul_eq_mul] at h1
  refine le_trans (le_of_eq (by ring)) (h1.trans ?_)
  exact setIntegral_mono_set hint.integrableOn
    (Eventually.of_forall fun u => (Real.exp_pos _).le) (Eventually.of_forall hsub)

/-- **Gaussian tail**: `∫_{‖u‖>T} exp Q ≤ exp Q(û) · exp(cqK²/2) · ∫_{‖u‖>T} exp(-(c/4)uᵀu)` when `‖û‖ ≤ K`. -/
lemma setIntegral_compl_gaussKernel_le (hsymm : Γ.IsSymm) (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) {z : Fin q → ℝ} {K : ℝ} (hK : ‖Γ⁻¹ *ᵥ z‖ ≤ K) (T : ℝ) :
    ∫ u in (Metric.closedBall 0 T)ᶜ, gaussKernel Γ z u ≤ Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) *
      Real.exp (c * q * K ^ 2 / 2) * ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, Real.exp (-(c / 4) * (u ⬝ᵥ u)) := by
  rw [← integral_const_mul]
  exact setIntegral_mono (integrable_gaussKernel hsymm hc hcoer z).integrableOn
    ((integrable_exp_neg_mul_dotProduct (q := q) (by positivity : 0 < c / 4)).const_mul _).integrableOn
    fun u => gaussKernel_le hsymm hc hcoer hK u

end Gaussian

section Core

variable {Γ : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ}

/-- **Deterministic Bernstein–von Mises bound.** Let `w ≥ 0` be integrable, `Γ` symmetric with
`c xᵀx ≤ xᵀΓx ≤ C xᵀx` (`c > 0`), `‖Γ⁻¹z‖ ≤ K`, `K + 1 ≤ T`, `p₀ > 0`, `δ ≤ ½`, and
`|w/p₀ - exp Q| ≤ δ exp Q` on `{‖u‖ ≤ T}` (`Q = quadCrit Γ z`). Then, with `m₀ = 2^q exp(-|C|q/2)`,
`densDist w (exp Q) ≤ 4 ∫_{‖u‖>T} w / (p₀ m₀) + 2δ + 2 exp(cqK²/2) ∫_{‖u‖>T} exp(-(c/4)uᵀu) / m₀`. -/
theorem densDist_gaussKernel_le {w : (Fin q → ℝ) → ℝ} (hw0 : ∀ u, 0 ≤ w u) (hw : Integrable w)
    (hsymm : Γ.IsSymm) (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x)
    (hC : ∀ x, x ⬝ᵥ Γ *ᵥ x ≤ C * (x ⬝ᵥ x)) {z : Fin q → ℝ} {K T : ℝ} (hK : ‖Γ⁻¹ *ᵥ z‖ ≤ K)
    (hT : K + 1 ≤ T) {p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ : δ ≤ 1 / 2)
    (hclose : ∀ u, ‖u‖ ≤ T → |w u / p₀ - gaussKernel Γ z u| ≤ δ * gaussKernel Γ z u) :
    densDist w (gaussKernel Γ z) ≤
      4 * (∫ u in (Metric.closedBall 0 T)ᶜ, w u) / (p₀ * (2 ^ q * Real.exp (-(|C| * q / 2)))) + 2 * δ +
      2 * (Real.exp (c * q * K ^ 2 / 2) *
        ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, Real.exp (-(c / 4) * (u ⬝ᵥ u))) /
        (2 ^ q * Real.exp (-(|C| * q / 2))) := by
  set B := Metric.closedBall (0 : Fin q → ℝ) T
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set m₀ := 2 ^ q * Real.exp (-(|C| * q / 2)) with hm₀_def
  have hm₀ : 0 < m₀ := by positivity
  set E := Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z))
  have hE1 : 1 ≤ E := Real.one_le_exp (quadCrit_inv_nonneg hc hcoer z)
  have hφ := integrable_gaussKernel hsymm hc hcoer z
  have hφ0 : ∀ u, 0 ≤ gaussKernel Γ z u := fun u => (Real.exp_pos _).le
  have hΦB : E * m₀ ≤ ∫ u in B, gaussKernel Γ z u :=
    setIntegral_closedBall_gaussKernel_ge hsymm hc hcoer hC (by linarith)
  have hΦpos : 0 < ∫ u in B, gaussKernel Γ z u := lt_of_lt_of_le (by positivity) hΦB
  -- lower bound for the posterior mass of the ball
  have hWB : p₀ * m₀ / 2 ≤ ∫ u in B, w u := by
    have hpt : ∀ u ∈ B, p₀ / 2 * gaussKernel Γ z u ≤ w u := by
      intro u hu
      have h := hclose u (mem_closedBall_zero_iff.1 hu)
      have h1 : gaussKernel Γ z u / 2 ≤ w u / p₀ := by
        have := (abs_le.1 h).1; nlinarith [hφ0 u]
      rw [le_div_iff₀ hp₀] at h1
      linarith
    have h2 := setIntegral_mono_on (hφ.const_mul (p₀ / 2)).integrableOn hw.integrableOn hB hpt
    rw [integral_const_mul] at h2
    have h3 : p₀ / 2 * (E * m₀) ≤ p₀ / 2 * ∫ u in B, gaussKernel Γ z u :=
      mul_le_mul_of_nonneg_left hΦB (by positivity)
    have h4 : p₀ * m₀ / 2 ≤ p₀ / 2 * (E * m₀) := by nlinarith [mul_pos hp₀ hm₀]
    linarith
  have hWpos : 0 < ∫ u in B, w u := lt_of_lt_of_le (by positivity) hWB
  have hsplit := densDist_le_split hB hw0 hφ0 hw hφ hWpos hΦpos (c := p₀⁻¹) (δ := δ)
    fun u hu => by rw [inv_mul_eq_div]; exact hclose u (mem_closedBall_zero_iff.1 hu)
  have hWc : 0 ≤ ∫ u in Bᶜ, w u := setIntegral_nonneg hB.compl fun u _ => hw0 u
  have hgt : 0 ≤ ∫ u in Bᶜ, Real.exp (-(c / 4) * (u ⬝ᵥ u)) :=
    setIntegral_nonneg hB.compl fun u _ => (Real.exp_pos _).le
  have t1 : 2 * (∫ u in Bᶜ, w u) / (∫ u in B, w u) ≤ 4 * (∫ u in Bᶜ, w u) / (p₀ * m₀) := by
    calc 2 * (∫ u in Bᶜ, w u) / (∫ u in B, w u) ≤ 2 * (∫ u in Bᶜ, w u) / (p₀ * m₀ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hWB
      _ = 4 * (∫ u in Bᶜ, w u) / (p₀ * m₀) := by field_simp; ring
  have t3 : 2 * (∫ u in Bᶜ, gaussKernel Γ z u) / (∫ u in B, gaussKernel Γ z u) ≤
      2 * (Real.exp (c * q * K ^ 2 / 2) * ∫ u in Bᶜ, Real.exp (-(c / 4) * (u ⬝ᵥ u))) / m₀ := by
    have hnum := setIntegral_compl_gaussKernel_le hsymm hc hcoer hK T
    calc 2 * (∫ u in Bᶜ, gaussKernel Γ z u) / (∫ u in B, gaussKernel Γ z u)
        ≤ 2 * (E * Real.exp (c * q * K ^ 2 / 2) * ∫ u in Bᶜ, Real.exp (-(c / 4) * (u ⬝ᵥ u))) / (E * m₀) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hΦB
      _ = _ := by field_simp
  linarith

/-- Pointwise closeness: if `|x - Q| ≤ δ ≤ 1` and `|r - p₀| ≤ δ p₀` (`p₀ > 0`), then
`|eˣ r / p₀ - e^Q| ≤ 5δ e^Q`. -/
lemma abs_exp_mul_div_sub_le {x Q r p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ1 : δ ≤ 1) (hx : |x - Q| ≤ δ)
    (hr : |r - p₀| ≤ δ * p₀) : |Real.exp x * r / p₀ - Real.exp Q| ≤ 5 * δ * Real.exp Q := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hx
  have ha : |Real.exp (x - Q) - 1| ≤ 2 * δ :=
    (Real.abs_exp_sub_one_le (hx.trans hδ1)).trans (by linarith)
  have hb : |r / p₀ - 1| ≤ δ := by
    rw [show r / p₀ - 1 = (r - p₀) / p₀ by field_simp, abs_div, abs_of_pos hp₀, div_le_iff₀ hp₀]
    exact hr
  have hid : Real.exp x * r / p₀ - Real.exp Q = Real.exp Q * ((Real.exp (x - Q) - 1) + (r / p₀ - 1) +
      (Real.exp (x - Q) - 1) * (r / p₀ - 1)) := by
    rw [Real.exp_sub]; field_simp; ring
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos Q)]
  have h3 := abs_add_three (Real.exp (x - Q) - 1) (r / p₀ - 1) ((Real.exp (x - Q) - 1) * (r / p₀ - 1))
  rw [abs_mul] at h3
  have h4 : |Real.exp (x - Q) - 1| * |r / p₀ - 1| ≤ 2 * δ * δ :=
    mul_le_mul ha hb (abs_nonneg _) (by linarith)
  have h5 : |(Real.exp (x - Q) - 1) + (r / p₀ - 1) + (Real.exp (x - Q) - 1) * (r / p₀ - 1)| ≤ 5 * δ := by
    nlinarith
  nlinarith [Real.exp_pos Q]

/-- Pointwise closeness, ratio form: if `|R - φ| ≤ δ φ`, `|r - p₀| ≤ δ p₀` (`p₀ > 0`, `φ ≥ 0`, `δ ≤ 1`), then
`|R r / p₀ - φ| ≤ 3δ φ`. -/
lemma abs_mul_div_sub_le {R φ r p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ1 : δ ≤ 1) (hφ : 0 ≤ φ) (hR : |R - φ| ≤ δ * φ)
    (hr : |r - p₀| ≤ δ * p₀) : |R * r / p₀ - φ| ≤ 3 * δ * φ := by
  have hb : |r / p₀ - 1| ≤ δ := by
    rw [show r / p₀ - 1 = (r - p₀) / p₀ by field_simp, abs_div, abs_of_pos hp₀, div_le_iff₀ hp₀]
    exact hr
  have hb2 : |r / p₀| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (r / p₀) 1
    rw [abs_one] at this; linarith
  have hid : R * r / p₀ - φ = (R - φ) * (r / p₀) + φ * (r / p₀ - 1) := by ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hφ]
  have h1 : |R - φ| * |r / p₀| ≤ δ * φ * 2 :=
    mul_le_mul hR hb2 (abs_nonneg _) (by nlinarith [abs_nonneg (R - φ)])
  have h2 : φ * |r / p₀ - 1| ≤ φ * δ := mul_le_mul_of_nonneg_left hb hφ
  nlinarith

end Core
/-! ### The probabilistic statement -/

section Prob

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

/-- **Total-variation Bernstein–von Mises.** For unnormalized posterior densities `wₙ(·, ω) ≥ 0` on the local
parameter space `ℝ^q`, `‖Πₙ(·|ω) - N(Γₙ⁻¹Zₙ(ω), Γₙ⁻¹)‖_TV → 0` in `Pₙ`-probability, in the form
`densDist wₙ(·,ω) (exp Qₙ) = o_P(1)` (`densDist` is twice the total variation distance and dominates
`sup_A |Πₙ(A|ω) - N(A)|`, `abs_normMeasure_real_sub_le`; `exp Qₙ`, `Qₙ = quadCrit Γₙ Zₙ`, normalizes to
`N(Γₙ⁻¹Zₙ, Γₙ⁻¹)`). -/
def BvMTV (P : ∀ n, Measure (Ω n)) (w : ∀ n, (Fin q → ℝ) → Ω n → ℝ) (Z : ∀ n, Ω n → (Fin q → ℝ))
    (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ConvP P fun n ω => densDist (fun u => w n u ω) (gaussKernel (Γ n) (Z n ω))

/-- **The Bernstein–von Mises statement** for a log-likelihood ratio `Lₙ(u, ω)` in local coordinates and a prior with
(unnormalized) density `pₙ(u)` on `ℝ^q` (e.g. `pₙ(u) = π(ϑ₀ + Δₙu) 1_{Uₙ}(u)`): the posterior
`Πₙ(A|ω) = ∫_A e^{Lₙ(u,ω)} pₙ(u) du / ∫ e^{Lₙ} pₙ` (`normMeasure`) is `o_P(1)`-close in total variation to
`N(Γₙ⁻¹Zₙ, Γₙ⁻¹)`. -/
def BvMStatement (P : ∀ n, Measure (Ω n)) (L : ∀ n, (Fin q → ℝ) → Ω n → ℝ) (p : ℕ → (Fin q → ℝ) → ℝ)
    (Z : ∀ n, Ω n → (Fin q → ℝ)) (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  BvMTV P (fun n u ω => Real.exp (L n u ω) * p n u) Z Γ

/-- Hypothesis (iii), **prior positive and continuous at the truth**, in local coordinates: `pₙ(u) → p₀ > 0` uniformly
on balls (`priorLocal_of_continuousAt` for `pₙ(u) = π(ϑ₀ + Δₙu)` on `Uₙ`). -/
def PriorLocal (p : ℕ → (Fin q → ℝ) → ℝ) (p₀ : ℝ) : Prop :=
  0 < p₀ ∧ ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → |p n u - p₀| ≤ δ

/-- Hypothesis (ii), **negligible posterior tails**: the unnormalized posterior mass `∫_{‖u‖>T} wₙ(u,ω) du` outside
large balls is small in probability, `∀ ε, η > 0, ∃ T, limsupₙ Pₙ(∫_{‖u‖>T} wₙ ≥ ε) ≤ η`. (The normalizing constant
is bounded below in probability by the local expansion, so this is posterior tightness; it is what the far-region
bound `sup_{far} Lₙ ≤ -tₙ` and a quadratic bound on the intermediate region provide: `postTail_of_le`,
`postTail_add`.) -/
def PostTail (P : ∀ n, Measure (Ω n)) (w : ∀ n, (Fin q → ℝ) → Ω n → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
    P n {ω | ε ≤ ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, w n u ω} ≤ η

/-- Hypothesis (i), **ratio form**: the likelihood ratio factor `Rₙ(u, ω)` of the posterior density
(`Rₙ = e^{Lₙ}`, or a normalized marginal likelihood after integrating out a nuisance) is uniformly
relatively close to `exp Qₙ` on balls: `Pₙ(∃ ‖u‖ ≤ T, |Rₙ(u) - e^{Qₙ(u)}| > δ e^{Qₙ(u)}) → 0` for all `T`, `δ > 0`. -/
def RatioApprox (P : ∀ n, Measure (Ω n)) (R : ∀ n, (Fin q → ℝ) → Ω n → ℝ) (Z : ∀ n, Ω n → (Fin q → ℝ))
    (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ T δ : ℝ, 0 < δ → Tendsto (fun n => P n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧
    δ * gaussKernel (Γ n) (Z n ω) u < |R n u ω - gaussKernel (Γ n) (Z n ω) u|}) atTop (𝓝 0)

/-- The uniform quadratic approximation of `Lₙ` gives the ratio form for `Rₙ = e^{Lₙ}`. -/
theorem ratioApprox_of_unifQuadApprox {L : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hA : UnifQuadApprox P L Z Γ) :
    RatioApprox P (fun n u ω => Real.exp (L n u ω)) Z Γ := by
  intro T δ hδ
  have hδ' : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hA T _ hδ') (fun _ => bot_le)
    fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  obtain ⟨u, hu, hlt⟩ := hω
  refine ⟨u, hu, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := Real.abs_exp_sub_one_le (hcon.le.trans (min_le_right _ _))
  have hid : Real.exp (L n u ω) - gaussKernel (Γ n) (Z n ω) u =
      gaussKernel (Γ n) (Z n ω) u * (Real.exp (L n u ω - quadCrit (Γ n) (Z n ω) u) - 1) := by
    unfold gaussKernel; rw [Real.exp_sub]; field_simp
  rw [hid, abs_mul, abs_of_pos (show 0 < gaussKernel (Γ n) (Z n ω) u from Real.exp_pos _)] at hlt
  have h2 : 2 * |L n u ω - quadCrit (Γ n) (Z n ω) u| ≤ δ := by
    have := hcon.le.trans (min_le_left _ _); linarith
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (quadCrit (Γ n) (Z n ω) u)).le
  unfold gaussKernel at hlt
  linarith

/-- **Bernstein–von Mises theorem in total variation**, ratio form (van der Vaart 1998, Thm 10.1, Le Cam's proof, in the
uniform-LAN form). Let `Lₙ(u, ω)` be a log-likelihood in local coordinates with
* (i) `UnifQuadApprox P L Z Γ`: `sup_{‖u‖≤T} |Lₙ(u) - (uᵀZₙ - ½uᵀΓₙu)| = o_P(1)` for every `T`;
* (ii) negligible posterior tails (`PostTail`);
* (iii) a prior density `pₙ ≥ 0` with `pₙ → p₀ > 0` uniformly on balls (`PriorLocal`), and a proper posterior
  (`u ↦ e^{Lₙ(u,ω)} pₙ(u)` integrable);
* (iv) `Γₙ` eventually symmetric with eigenvalues in `[c, C]`, `c > 0`, and `Zₙ = O_P(1)`.
Then `‖Πₙ(·|ω) - N(Γₙ⁻¹Zₙ, Γₙ⁻¹)‖_TV → 0` in probability (`BvMStatement`). -/
theorem bvm_tv_ratio {R : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {p : ℕ → (Fin q → ℝ) → ℝ} {p₀ : ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hR0 : ∀ n u ω, 0 ≤ R n u ω) (hp0 : ∀ n u, 0 ≤ p n u) (hint : ∀ n ω, Integrable fun u => R n u ω * p n u)
    (hA : RatioApprox P R Z Γ) (hprior : PriorLocal p p₀)
    (htail : PostTail P fun n u ω => R n u ω * p n u)
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : BddP P fun n ω => ‖Z n ω‖) :
    BvMTV P (fun n u ω => R n u ω * p n u) Z Γ := by
  obtain ⟨hp₀, hpr⟩ := hprior
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : (0 : ℝ≥0∞) < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨M, hM⟩ := hZ _ hη3
  set K := (q : ℝ) / c * max M 0 with hK_def
  have hK0 : 0 ≤ K := by positivity
  set m₀ := (2 : ℝ) ^ q * Real.exp (-(|C| * q / 2)) with hm₀_def
  have hm₀ : 0 < m₀ := by positivity
  set A := Real.exp (c * q * K ^ 2 / 2) with hA_def
  have hApos : 0 < A := Real.exp_pos _
  have htg := tendsto_setIntegral_compl_closedBall
    (integrable_exp_neg_mul_dotProduct (q := q) (by positivity : 0 < c / 4))
  have hbnd : 0 < ε * m₀ / (8 * A) := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (htg.eventually (gt_mem_nhds hbnd))
  set δ := min (ε / 24) (1 / 6) with hδ_def
  have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 6 := min_le_right _ _
  have hδε : δ ≤ ε / 24 := min_le_left _ _
  set ε₁ := ε * (p₀ * m₀) / 16 with hε₁_def
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨T₁, hT₁⟩ := htail ε₁ hε₁ (η / 3) hη3
  set T := max (max T₀ (K + 1)) T₁ with hT_def
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTK : K + 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTT₁ : T₁ ≤ T := le_max_right _ _
  have hAev := ENNReal.tendsto_nhds_zero.1 (hA T δ hδpos) (η / 3) hη3
  filter_upwards [hM, hT₁, hAev, hpr T (δ * p₀) (by positivity), hsymm, hΓ] with n hMn hT₁n hAn hprn hsn hΓn
  have key : ∀ ω, |‖Z n ω‖| ≤ M →
      ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T₁)ᶜ, R n u ω * p n u < ε₁ →
      (∀ u : Fin q → ℝ, ‖u‖ ≤ T → |R n u ω - gaussKernel (Γ n) (Z n ω) u| ≤ δ * gaussKernel (Γ n) (Z n ω) u) →
      |densDist (fun u => R n u ω * p n u) (gaussKernel (Γ n) (Z n ω))| < ε := by
    intro ω hZω htω hLω
    have hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x := fun x => (hΓn x).1
    have hC : ∀ x, x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x) := fun x => (hΓn x).2
    rw [abs_norm] at hZω
    have hK : ‖(Γ n)⁻¹ *ᵥ Z n ω‖ ≤ K :=
      (norm_inv_mulVec_le_of_coercive hc hcoer _).trans
        (mul_le_mul_of_nonneg_left (hZω.trans (le_max_left _ _)) (by positivity))
    have hclose : ∀ u : Fin q → ℝ, ‖u‖ ≤ T → |R n u ω * p n u / p₀ - gaussKernel (Γ n) (Z n ω) u| ≤
        (3 * δ) * gaussKernel (Γ n) (Z n ω) u :=
      fun u hu => abs_mul_div_sub_le hp₀ (by linarith) (Real.exp_pos _).le (hLω u hu) (hprn u hu)
    have hd := densDist_gaussKernel_le (fun u => mul_nonneg (hR0 n u ω) (hp0 n u)) (hint n ω) hsn hc
      hcoer hC hK hTK hp₀ (by linarith : 3 * δ ≤ 1 / 2) hclose
    have hmono : ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, R n u ω * p n u ≤
        ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T₁)ᶜ, R n u ω * p n u :=
      setIntegral_mono_set (hint n ω).integrableOn
        (Eventually.of_forall fun u => mul_nonneg (hR0 n u ω) (hp0 n u))
        (ae_of_all _ (compl_subset_compl.2 (Metric.closedBall_subset_closedBall hTT₁)))
    have htT := hT₀ T hTT₀
    have hW0 : 0 ≤ ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, R n u ω * p n u :=
      setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
        fun u _ => mul_nonneg (hR0 n u ω) (hp0 n u)
    have e1 : 4 * (∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, R n u ω * p n u) / (p₀ * m₀)
        ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : ε₁ * 16 = ε * (p₀ * m₀) := by rw [hε₁_def]; ring
      nlinarith
    have e3 : 2 * (A * ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, Real.exp (-(c / 4) * (u ⬝ᵥ u))) / m₀
        < ε / 4 := by
      rw [div_lt_iff₀ hm₀]
      have h1 : A * ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, Real.exp (-(c / 4) * (u ⬝ᵥ u)) <
          A * (ε * m₀ / (8 * A)) := mul_lt_mul_of_pos_left htT hApos
      have h2 : A * (ε * m₀ / (8 * A)) = ε * m₀ / 8 := by field_simp
      linarith
    rw [abs_of_nonneg (densDist_nonneg _ _)]
    linarith
  calc P n {ω | ε ≤ |densDist (fun u => R n u ω * p n u) (gaussKernel (Γ n) (Z n ω))|}
      ≤ P n ({ω | M < |‖Z n ω‖|} ∪
          {ω | ε₁ ≤ ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T₁)ᶜ, R n u ω * p n u} ∪
          {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ δ * gaussKernel (Γ n) (Z n ω) u < |R n u ω - gaussKernel (Γ n) (Z n ω) u|}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le, not_lt] at hcon
        obtain ⟨⟨hZω, htω⟩, hLω⟩ := hcon
        exact absurd hω (not_le.2 (key ω hZω htω hLω))
    _ ≤ η / 3 + η / 3 + η / 3 :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hMn hT₁n)) hAn)
    _ = η := ENNReal.add_thirds η

/-- **Bernstein–von Mises theorem in total variation** (van der Vaart 1998, Thm 10.1, Le Cam's proof, in the
uniform-LAN form). Let `Lₙ(u, ω)` be a log-likelihood in local coordinates with
* (i) `UnifQuadApprox P L Z Γ`: `sup_{‖u‖≤T} |Lₙ(u) - (uᵀZₙ - ½uᵀΓₙu)| = o_P(1)` for every `T`;
* (ii) negligible posterior tails (`PostTail`);
* (iii) a prior density `pₙ ≥ 0` with `pₙ → p₀ > 0` uniformly on balls (`PriorLocal`), and a proper posterior
  (`u ↦ e^{Lₙ(u,ω)} pₙ(u)` integrable);
* (iv) `Γₙ` eventually symmetric with eigenvalues in `[c, C]`, `c > 0`, and `Zₙ = O_P(1)`.
Then `‖Πₙ(·|ω) - N(Γₙ⁻¹Zₙ, Γₙ⁻¹)‖_TV → 0` in probability (`BvMStatement`). -/
theorem bvm_tv {L : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {p : ℕ → (Fin q → ℝ) → ℝ} {p₀ : ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hp0 : ∀ n u, 0 ≤ p n u) (hint : ∀ n ω, Integrable fun u => Real.exp (L n u ω) * p n u)
    (hA : UnifQuadApprox P L Z Γ) (hprior : PriorLocal p p₀)
    (htail : PostTail P fun n u ω => Real.exp (L n u ω) * p n u)
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : BddP P fun n ω => ‖Z n ω‖) :
    BvMStatement P L p Z Γ :=
  bvm_tv_ratio (R := fun n u ω => Real.exp (L n u ω)) (fun _ _ _ => (Real.exp_pos _).le) hp0 hint
    (ratioApprox_of_unifQuadApprox hA) hprior htail hc hsymm hΓ hZ

end Prob

/-! ### The posterior mean -/

section Mean

/-- The mean of the `i`-th coordinate under the normalization of `f ≥ 0`: `∫ uᵢ f(u) du / ∫ f`. -/
noncomputable def postMean (f : (Fin q → ℝ) → ℝ) (i : Fin q) : ℝ := (∫ u, u i * f u) / ∫ u, f u

lemma abs_apply_le_pi_norm (u : Fin q → ℝ) (i : Fin q) : |u i| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm u i

/-- `uᵢ f` is integrable if `‖u‖ f` is (`f ≥ 0`). -/
lemma integrable_apply_mul {f : (Fin q → ℝ) → ℝ} (hf0 : ∀ u, 0 ≤ f u) (hf : Integrable f)
    (hf1 : Integrable fun u => ‖u‖ * f u) (i : Fin q) : Integrable fun u => u i * f u :=
  hf1.mono' ((continuous_apply i).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun u => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf0 u)]
      exact mul_le_mul_of_nonneg_right (abs_apply_le_pi_norm u i) (hf0 u))

/-- **Mean bound.** For `f, g ≥ 0` with `f, g, ‖u‖f, ‖u‖g` integrable and positive integrals, and `T ≥ 0`,
`|mean_f(uᵢ) - mean_g(uᵢ)| ≤ T densDist f g + ∫_{‖u‖>T}‖u‖f/∫f + ∫_{‖u‖>T}‖u‖g/∫g`. -/
theorem abs_postMean_sub_le {f g : (Fin q → ℝ) → ℝ} (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ u, 0 ≤ g u)
    (hf : Integrable f) (hg : Integrable g) (hf1 : Integrable fun u => ‖u‖ * f u)
    (hg1 : Integrable fun u => ‖u‖ * g u) (hF : 0 < ∫ u, f u) (hG : 0 < ∫ u, g u) {T : ℝ} (hT : 0 ≤ T)
    (i : Fin q) :
    |postMean f i - postMean g i| ≤ T * densDist f g +
      (∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, ‖u‖ * f u) / (∫ u, f u) +
      (∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, ‖u‖ * g u) / ∫ u, g u := by
  set F := ∫ u, f u
  set G := ∫ u, g u
  set B := Metric.closedBall (0 : Fin q → ℝ) T
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set D : (Fin q → ℝ) → ℝ := fun u => |f u / F - g u / G|
  have hD0 : ∀ u, 0 ≤ D u := fun u => abs_nonneg _
  have hDi : Integrable D := ((hf.div_const F).sub (hg.div_const G)).abs
  have hDle : ∀ u, D u ≤ f u / F + g u / G := fun u => by
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (div_nonneg (hf0 u) hF.le), abs_of_nonneg (div_nonneg (hg0 u) hG.le)]
  have hbd : Integrable fun u => ‖u‖ * f u / F + ‖u‖ * g u / G := (hf1.div_const F).add (hg1.div_const G)
  have hnD : Integrable fun u => ‖u‖ * D u :=
    hbd.mono' (continuous_norm.aestronglyMeasurable.mul hDi.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_nonneg (hD0 u), mul_div_assoc, mul_div_assoc,
          ← mul_add]
        exact mul_le_mul_of_nonneg_left (hDle u) (norm_nonneg u))
  have hmean : postMean f i - postMean g i = ∫ u, u i * (f u / F - g u / G) := by
    unfold postMean
    rw [← integral_div, ← integral_div, ← integral_sub ((integrable_apply_mul hf0 hf hf1 i).div_const _)
      ((integrable_apply_mul hg0 hg hg1 i).div_const _)]
    congr 1; ext u; ring
  have h1 : |∫ u, u i * (f u / F - g u / G)| ≤ ∫ u, ‖u‖ * D u := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun u => abs_nonneg _) hnD (Eventually.of_forall fun u => ?_))
    show |u i * (f u / F - g u / G)| ≤ ‖u‖ * D u
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_apply_le_pi_norm u i) (hD0 u)
  have h2 : ∫ u in B, ‖u‖ * D u ≤ T * densDist f g := by
    calc ∫ u in B, ‖u‖ * D u ≤ ∫ u in B, T * D u :=
          setIntegral_mono_on hnD.integrableOn (hDi.const_mul T).integrableOn hB fun u hu =>
            mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hu) (hD0 u)
      _ = T * ∫ u in B, D u := integral_const_mul _ _
      _ ≤ T * densDist f g := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hDi (Eventually.of_forall hD0)) hT
  have h3 : ∫ u in Bᶜ, ‖u‖ * D u ≤ (∫ u in Bᶜ, ‖u‖ * f u) / F + (∫ u in Bᶜ, ‖u‖ * g u) / G := by
    calc ∫ u in Bᶜ, ‖u‖ * D u ≤ ∫ u in Bᶜ, (‖u‖ * f u / F + ‖u‖ * g u / G) :=
          setIntegral_mono_on hnD.integrableOn hbd.integrableOn hB.compl fun u _ => by
            rw [mul_div_assoc, mul_div_assoc, ← mul_add]
            exact mul_le_mul_of_nonneg_left (hDle u) (norm_nonneg u)
      _ = _ := by
          rw [integral_add (hf1.div_const F).integrableOn (hg1.div_const G).integrableOn, integral_div,
            integral_div]
  rw [hmean, ← integral_add_compl hB hnD] at *
  linarith [h1]

/-- `‖u‖ e^{-a uᵀu} ≤ (1 + 2/a) e^{-(a/2) uᵀu}` (`a > 0`). -/
lemma norm_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (u : Fin q → ℝ) :
    ‖u‖ * Real.exp (-a * (u ⬝ᵥ u)) ≤ (1 + 2 / a) * Real.exp (-(a / 2) * (u ⬝ᵥ u)) := by
  set x := u ⬝ᵥ u
  have hx0 : 0 ≤ x := GaussianLean.dotProduct_self_nonneg' u
  have hnx : ‖u‖ ≤ 1 + x := by
    have := sq_norm_le_dotProduct_self u; nlinarith [norm_nonneg u]
  set y := Real.exp (-(a / 2) * x)
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hyy : Real.exp (-a * x) = y * y := by rw [← Real.exp_add]; ring_nf
  have hY : Real.exp (a / 2 * x) * y = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hxY : x ≤ 2 / a * Real.exp (a / 2 * x) := by
    have := Real.add_one_le_exp (a / 2 * x)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith
  rw [hyy]
  calc ‖u‖ * (y * y) ≤ (1 + x) * (y * y) := mul_le_mul_of_nonneg_right hnx (by positivity)
    _ = y * y + x * y * y := by ring
    _ ≤ y + 2 / a * (Real.exp (a / 2 * x) * y) * y := by
        have h1 : y * y ≤ y := by nlinarith
        have h2 : x * y * y ≤ 2 / a * Real.exp (a / 2 * x) * y * y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxY hy0.le) hy0.le
        nlinarith
    _ = (1 + 2 / a) * y := by rw [hY]; ring

variable {Γ : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ}

/-- `‖u‖ exp Q(u)` is integrable. -/
lemma integrable_norm_mul_gaussKernel (hsymm : Γ.IsSymm) (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x)
    (z : Fin q → ℝ) : Integrable fun u => ‖u‖ * gaussKernel Γ z u := by
  have hc4 : 0 < c / 4 := by positivity
  refine Integrable.mono' ((integrable_exp_neg_mul_dotProduct (q := q) (by positivity : 0 < c / 4 / 2)).const_mul
    (Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * ‖Γ⁻¹ *ᵥ z‖ ^ 2 / 2) * (1 + 2 / (c / 4))))
    (continuous_norm.mul (continuous_quadCrit Γ z).rexp).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le : 0 ≤ ‖u‖ * gaussKernel Γ z u)]
  calc ‖u‖ * gaussKernel Γ z u ≤ ‖u‖ * (Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) *
        Real.exp (c * q * ‖Γ⁻¹ *ᵥ z‖ ^ 2 / 2) * Real.exp (-(c / 4) * (u ⬝ᵥ u))) :=
        mul_le_mul_of_nonneg_left (gaussKernel_le hsymm hc hcoer le_rfl u) (norm_nonneg u)
    _ = Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * ‖Γ⁻¹ *ᵥ z‖ ^ 2 / 2) *
        (‖u‖ * Real.exp (-(c / 4) * (u ⬝ᵥ u))) := by ring
    _ ≤ _ := by
        rw [mul_assoc _ (1 + 2 / (c / 4))]
        exact mul_le_mul_of_nonneg_left (norm_mul_exp_neg_le hc4 u) (by positivity)

/-- **First-moment Gaussian tail**: `∫_{‖u‖>T} ‖u‖ exp Q ≤ exp Q(û) exp(cqK²/2) (1 + 8/c) ∫_{‖u‖>T} e^{-(c/8)uᵀu}`
when `‖û‖ ≤ K`. -/
lemma setIntegral_compl_norm_mul_gaussKernel_le (hsymm : Γ.IsSymm) (hc : 0 < c)
    (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x) {z : Fin q → ℝ} {K : ℝ} (hK : ‖Γ⁻¹ *ᵥ z‖ ≤ K) (T : ℝ) :
    ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, ‖u‖ * gaussKernel Γ z u ≤
      Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * K ^ 2 / 2) * (1 + 8 / c) *
        ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, Real.exp (-(c / 8) * (u ⬝ᵥ u)) := by
  have hc4 : 0 < c / 4 := by positivity
  rw [← integral_const_mul]
  refine setIntegral_mono (integrable_norm_mul_gaussKernel hsymm hc hcoer z).integrableOn
    ((integrable_exp_neg_mul_dotProduct (q := q) (by positivity : 0 < c / 8)).const_mul _).integrableOn
    fun u => ?_
  have h1 := mul_le_mul_of_nonneg_left (gaussKernel_le hsymm hc hcoer hK u) (norm_nonneg u)
  have h2 := norm_mul_exp_neg_le hc4 u
  have e1 : (2 : ℝ) / (c / 4) = 8 / c := by field_simp; norm_num
  have e2 : c / 4 / 2 = c / 8 := by ring
  rw [e1, e2] at h2
  calc ‖u‖ * gaussKernel Γ z u ≤ ‖u‖ * (Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * K ^ 2 / 2) *
        Real.exp (-(c / 4) * (u ⬝ᵥ u))) := h1
    _ = Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * K ^ 2 / 2) *
        (‖u‖ * Real.exp (-(c / 4) * (u ⬝ᵥ u))) := by ring
    _ ≤ Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z)) * Real.exp (c * q * K ^ 2 / 2) *
        ((1 + 8 / c) * Real.exp (-(c / 8) * (u ⬝ᵥ u))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **The Gaussian mean**: `∫ uᵢ exp Q(u) du = (Γ⁻¹z)ᵢ ∫ exp Q` (symmetry of `exp Q` about `Γ⁻¹z`). -/
lemma integral_apply_mul_gaussKernel (hsymm : Γ.IsSymm) (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x)
    (z : Fin q → ℝ) (i : Fin q) :
    ∫ u, u i * gaussKernel Γ z u = (Γ⁻¹ *ᵥ z) i * ∫ u, gaussKernel Γ z u := by
  set û := Γ⁻¹ *ᵥ z
  have hφ := integrable_gaussKernel hsymm hc hcoer z
  have hφ1 := integrable_apply_mul (fun u => (Real.exp_pos _).le) hφ
    (integrable_norm_mul_gaussKernel hsymm hc hcoer z) i
  have hrefl : ∀ u, gaussKernel Γ z ((û + û) - u) = gaussKernel Γ z u := by
    intro u
    have h1 := quadCrit_sub_eq hsymm (mulVec_inv_mulVec_of_coercive hc hcoer z) u
    have h2 := quadCrit_sub_eq hsymm (mulVec_inv_mulVec_of_coercive hc hcoer z) ((û + û) - u)
    have h3 : (û + û) - u - û = -(u - û) := by abel
    rw [h3, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] at h2
    unfold gaussKernel; congr 1; linarith
  set h : (Fin q → ℝ) → ℝ := fun u => (u i - û i) * gaussKernel Γ z u
  have hh : Integrable h := by
    simp only [h, sub_mul]; exact hφ1.sub (hφ.const_mul _)
  have hI : ∫ u, h u = 0 := by
    have hs := integral_sub_left_eq_self h volume (û + û)
    have hneg : (fun u => h ((û + û) - u)) = fun u => -h u := by
      ext u; simp only [h, hrefl]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hneg, integral_neg] at hs
    linarith
  have : (fun u => u i * gaussKernel Γ z u) = fun u => h u + û i * gaussKernel Γ z u := by
    ext u; simp only [h]; ring
  rw [this, integral_add hh (hφ.const_mul _), hI, zero_add, integral_const_mul]

end Mean
/-! ### Sufficient conditions for the hypotheses -/

section Sufficient

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}

/-- The posterior mean does not see positive constant factors. -/
lemma postMean_const_mul_left (f : (Fin q → ℝ) → ℝ) {a : ℝ} (ha : 0 < a) (i : Fin q) :
    postMean (fun u => a * f u) i = postMean f i := by
  unfold postMean
  simp_rw [mul_left_comm (_ : ℝ) a]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ ha.ne']

/-- `densDist` does not see positive constant factors. -/
lemma densDist_const_mul_left (f g : (Fin q → ℝ) → ℝ) {a : ℝ} (ha : 0 < a) :
    densDist (fun u => a * f u) g = densDist f g := by
  unfold densDist
  congr 1; ext u
  rw [integral_const_mul, mul_div_mul_left _ _ ha.ne']

/-- **Prior in local coordinates** (hypothesis (iii)): if `π` is continuous at `ϑ₀` with `π(ϑ₀) > 0`, the local maps
`Dₙ` (e.g. `Dₙu = Δₙu`) satisfy `sup_{‖u‖≤T} ‖Dₙu‖ → 0`, and the local parameter sets `Uₙ` eventually contain every
ball, then `pₙ(u) = 1_{Uₙ}(u) π(ϑ₀ + Dₙu)` satisfies `PriorLocal p (π ϑ₀)`. -/
theorem priorLocal_of_continuousAt {π : (Fin q → ℝ) → ℝ} {θ₀ : Fin q → ℝ} (hπ : ContinuousAt π θ₀)
    (hπ₀ : 0 < π θ₀) {D : ℕ → (Fin q → ℝ) → (Fin q → ℝ)}
    (hD : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : Fin q → ℝ, ‖u‖ ≤ T → ‖D n u‖ ≤ ε)
    {U : ℕ → Set (Fin q → ℝ)} (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n) :
    PriorLocal (fun n u => (U n).indicator (fun u => π (θ₀ + D n u)) u) (π θ₀) := by
  refine ⟨hπ₀, fun T δ hδ => ?_⟩
  obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1 hπ δ hδ
  filter_upwards [hD T (r / 2) (half_pos hr), hU T] with n hn hUn u hu
  rw [Set.indicator_of_mem (hUn (mem_closedBall_zero_iff.2 hu))]
  have h := hr' (x := θ₀ + D n u) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith [hn u hu])
  rw [Real.dist_eq] at h
  exact h.le

/-- **Tails from a near region and a far region.** If the posterior restricted to measurable near regions `Uₙ^near`
has negligible tails, and the unnormalized posterior mass of the far region `(Uₙ^near)ᶜ` is `o_P(1)`, then
`PostTail P w`. -/
theorem postTail_of_near_far {w : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {Unear : ℕ → Set (Fin q → ℝ)}
    (hmeas : ∀ n, MeasurableSet (Unear n)) (hw0 : ∀ n u ω, 0 ≤ w n u ω)
    (hint : ∀ n ω, Integrable fun u => w n u ω)
    (hnear : PostTail P fun n u ω => (Unear n).indicator (fun u => w n u ω) u)
    (hfar : ∀ ε > (0 : ℝ), Tendsto (fun n => P n {ω | ε ≤ ∫ u in (Unear n)ᶜ, w n u ω}) atTop (𝓝 0)) :
    PostTail P w := by
  intro ε hε η hη
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨T, hT⟩ := hnear (ε / 2) (half_pos hε) (η / 2) hη2
  refine ⟨T, ?_⟩
  filter_upwards [hT, ENNReal.tendsto_nhds_zero.1 (hfar (ε / 2) (half_pos hε)) (η / 2) hη2] with n h1 h2
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq
    (ENNReal.add_halves η)))
  intro ω hω
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  set B := (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ
  have hsplit : ∫ u in B, w n u ω = (∫ u in B, (Unear n).indicator (fun u => w n u ω) u) +
      ∫ u in B, (Unear n)ᶜ.indicator (fun u => w n u ω) u := by
    calc ∫ u in B, w n u ω = ∫ u in B, ((Unear n).indicator (fun u => w n u ω) u +
          (Unear n)ᶜ.indicator (fun u => w n u ω) u) := by
          congr 1; ext u; rw [Set.indicator_self_add_compl_apply]
      _ = _ := integral_add ((hint n ω).indicator (hmeas n)).integrableOn
          ((hint n ω).indicator (hmeas n).compl).integrableOn
  have hle : ∫ u in B, (Unear n)ᶜ.indicator (fun u => w n u ω) u ≤ ∫ u in (Unear n)ᶜ, w n u ω := by
    rw [← integral_indicator (hmeas n).compl]
    exact setIntegral_le_integral ((hint n ω).indicator (hmeas n).compl)
      (Eventually.of_forall fun u => Set.indicator_nonneg (fun u _ => hw0 n u ω) u)
  linarith [hcon.1, hcon.2]

/-- **Quadratic tail bound** on regions `Sₙ` (the paper's (d2)): for every `η > 0` there are `a > 0`, `b`, `T₀` with
`wₙ(u, ω) ≤ e^b e^{-a uᵀu}` for all `u ∈ Sₙ` with `‖u‖ ≥ T₀`, outside an event of probability `≤ η` (eventually).
(For `wₙ = e^{Lₙ}pₙ` with `pₙ ≤ B`, this is `Lₙ(u) ≤ b' - a uᵀu` there.) -/
def QuadTailBound (P : ∀ n, Measure (Ω n)) (w : ∀ n, (Fin q → ℝ) → Ω n → ℝ) (S : ℕ → Set (Fin q → ℝ)) : Prop :=
  ∀ η > (0 : ℝ≥0∞), ∃ a b T₀ : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
    P n {ω | ¬ ∀ u ∈ S n, T₀ ≤ ‖u‖ → w n u ω ≤ Real.exp b * Real.exp (-a * (u ⬝ᵥ u))} ≤ η

/-- A quadratic tail bound for `w` gives one for `‖u‖ w` (first moments). -/
theorem QuadTailBound.norm_mul {w : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {S : ℕ → Set (Fin q → ℝ)}
    (h : QuadTailBound P w S) : QuadTailBound P (fun n u ω => ‖u‖ * w n u ω) S := by
  intro η hη
  obtain ⟨a, b, T₀, ha, hev⟩ := h η hη
  refine ⟨a / 2, b + Real.log (1 + 2 / a), T₀, half_pos ha, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [mem_ofPred_eq] at hω ⊢
  intro hall
  apply hω
  intro u hu hT
  have h1 := mul_le_mul_of_nonneg_left (hall u hu hT) (norm_nonneg u)
  have h2 := norm_mul_exp_neg_le ha u
  rw [Real.exp_add, Real.exp_log (by positivity)]
  calc ‖u‖ * w n u ω ≤ ‖u‖ * (Real.exp b * Real.exp (-a * (u ⬝ᵥ u))) := h1
    _ = Real.exp b * (‖u‖ * Real.exp (-a * (u ⬝ᵥ u))) := by ring
    _ ≤ Real.exp b * ((1 + 2 / a) * Real.exp (-(a / 2) * (u ⬝ᵥ u))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by ring

/-- **Intermediate region from a quadratic bound** (the paper's (d2) step): a quadratic tail bound on `Sₙ` gives
negligible tails for the posterior restricted to `Sₙ`. -/
theorem postTail_of_quadBound {w : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {S : ℕ → Set (Fin q → ℝ)}
    (hS : ∀ n, MeasurableSet (S n)) (hint : ∀ n ω, Integrable fun u => w n u ω) (hq : QuadTailBound P w S) :
    PostTail P fun n u ω => (S n).indicator (fun u => w n u ω) u := by
  intro ε hε η hη
  obtain ⟨a, b, T₀, ha, hev⟩ := hq η hη
  have hg := (integrable_exp_neg_mul_dotProduct (q := q) ha).const_mul (Real.exp b)
  obtain ⟨T', hT'⟩ := eventually_atTop.1 ((tendsto_setIntegral_compl_closedBall hg).eventually (gt_mem_nhds hε))
  refine ⟨max T' T₀, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [mem_ofPred_eq] at hω ⊢
  intro hall
  have hle : ∫ u in (Metric.closedBall (0 : Fin q → ℝ) (max T' T₀))ᶜ, (S n).indicator (fun u => w n u ω) u ≤
      ∫ u in (Metric.closedBall (0 : Fin q → ℝ) (max T' T₀))ᶜ, Real.exp b * Real.exp (-a * (u ⬝ᵥ u)) := by
    refine setIntegral_mono_on ((hint n ω).indicator (hS n)).integrableOn hg.integrableOn
      Metric.isClosed_closedBall.measurableSet.compl fun u hu => ?_
    have hu' : T₀ ≤ ‖u‖ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hu
      exact ((le_max_right _ _).trans hu.le)
    by_cases huS : u ∈ S n
    · rw [Set.indicator_of_mem huS]; exact hall u huS hu'
    · rw [Set.indicator_of_notMem huS]; positivity
  linarith [hT' (max T' T₀) (le_max_left _ _)]

/-- **Far region** (the paper's last statement of (f)): if, outside events of vanishing probability,
`wₙ(u, ω) ≤ e^{-tₙ} pₙ(u) Yₙ(ω)` on the far sets `Fₙ` with `Yₙ = O_P(1)` (e.g. `wₙ = e^{Lₙ}pₙ` and
`sup_{Fₙ} Lₙ < -tₙ`, `Yₙ = 1`), and `e^{-tₙ} ∫_{Fₙ} pₙ → 0`, then the far mass `∫_{Fₙ} wₙ` is `o_P(1)`. -/
theorem farMass_tendsto {w : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {p : ℕ → (Fin q → ℝ) → ℝ} {F : ℕ → Set (Fin q → ℝ)}
    {t : ℕ → ℝ} {Y : ∀ n, Ω n → ℝ} (hF : ∀ n, MeasurableSet (F n))
    (hint : ∀ n ω, IntegrableOn (fun u => w n u ω) (F n)) (hpi : ∀ n, IntegrableOn (p n) (F n))
    (hY : BddP P Y) (hrate : Tendsto (fun n => Real.exp (-t n) * ∫ u in F n, p n u) atTop (𝓝 0))
    (hev : Tendsto (fun n => P n {ω | ¬ ∀ u ∈ F n, w n u ω ≤ Real.exp (-t n) * p n u * Y n ω}) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), Tendsto (fun n => P n {ω | ε ≤ ∫ u in F n, w n u ω}) atTop (𝓝 0) := by
  intro ε hε
  have hc : ConvP P fun n ω => (Real.exp (-t n) * ∫ u in F n, p n u) * Y n ω :=
    (ConvP.of_tendsto hrate).mul_bddP hY
  have hs : Tendsto (fun n => P n {ω | ε ≤ |(Real.exp (-t n) * ∫ u in F n, p n u) * Y n ω|} +
      P n {ω | ¬ ∀ u ∈ F n, w n u ω ≤ Real.exp (-t n) * p n u * Y n ω}) atTop (𝓝 0) := by
    simpa using (hc ε hε).add hev
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hle : ∫ u in F n, w n u ω ≤ ∫ u in F n, Real.exp (-t n) * p n u * Y n ω :=
    setIntegral_mono_on (hint n ω) (((hpi n).const_mul _).mul_const _) (hF n) h2
  rw [integral_mul_const, integral_const_mul] at hle
  linarith [le_abs_self ((Real.exp (-t n) * ∫ u in F n, p n u) * Y n ω)]

/-- The rate condition of `farMass_tendsto` from `∫_{Fₙ} pₙ ≤ C e^{-log det Δₙ}` (a bounded prior density on a compact
`Θ`, in local coordinates) and `tₙ + log det Δₙ → ∞`. -/
lemma tendsto_exp_neg_mul_of_le {t logdet V : ℕ → ℝ} {C : ℝ} (hV0 : ∀ n, 0 ≤ V n)
    (hV : ∀ᶠ n in atTop, V n ≤ C * Real.exp (-logdet n)) (ht : Tendsto (fun n => t n + logdet n) atTop atTop) :
    Tendsto (fun n => Real.exp (-t n) * V n) atTop (𝓝 0) := by
  have h : Tendsto (fun n => C * Real.exp (-(t n + logdet n))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => mul_nonneg (Real.exp_pos _).le (hV0 n)) ?_
  filter_upwards [hV] with n hn
  calc Real.exp (-t n) * V n ≤ Real.exp (-t n) * (C * Real.exp (-logdet n)) :=
        mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = C * Real.exp (-(t n + logdet n)) := by rw [neg_add, Real.exp_add]; ring

/-- **Integrating out a nuisance parameter.** Let `νₙ(ω)` be probability measures on `N` concentrated on `H₁` (e.g.
the nuisance prior tilted by `e^{Lₙ(0,η)}`, normalized), and `Gₙ(u, η)` satisfy the uniform quadratic approximation
uniformly in `η ∈ H₁` (`UnifQuadApproxOn`, the paper's (d3) with `Gₙ = Lₙ(u,η) - Lₙ(0,η)`). Then the integrated
log-likelihood `log ∫ e^{Gₙ(u,η)} νₙ(dη)` satisfies `UnifQuadApprox`. No measurability in `η` is needed (lower
integral). -/
theorem unifQuadApprox_marg {N : Type*} [MeasurableSpace N] {G : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {H₁ : Set N}
    {ν : ∀ n, Ω n → Measure N} (hν : ∀ n ω, IsProbabilityMeasure (ν n ω)) (hνH : ∀ n ω, ν n ω H₁ᶜ = 0)
    (hG : UnifQuadApproxOn P G Z Γ H₁) :
    UnifQuadApprox P (fun n u ω => Real.log (∫⁻ η, ENNReal.ofReal (Real.exp (G n u η ω)) ∂ν n ω).toReal) Z Γ := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hG T (ε / 2) (half_pos hε))
    (fun _ => bot_le) fun n => measure_mono fun ω hω => ?_
  simp only [mem_ofPred_eq] at hω ⊢
  obtain ⟨u, hu, hεu⟩ := hω
  refine ⟨u, hu, ?_⟩
  by_contra hcon
  push Not at hcon
  set Q := quadCrit (Γ n) (Z n ω) u
  have hae : ∀ᵐ η ∂ν n ω, η ∈ H₁ := measure_eq_zero_iff_ae_notMem.1 (hνH n ω) |>.mono fun η h => by
    simpa using h
  have hup : ∫⁻ η, ENNReal.ofReal (Real.exp (G n u η ω)) ∂ν n ω ≤ ENNReal.ofReal (Real.exp (Q + ε / 2)) := by
    calc ∫⁻ η, ENNReal.ofReal (Real.exp (G n u η ω)) ∂ν n ω
        ≤ ∫⁻ _η, ENNReal.ofReal (Real.exp (Q + ε / 2)) ∂ν n ω := by
          refine lintegral_mono_ae (hae.mono fun η hη => ENNReal.ofReal_le_ofReal ?_)
          rw [Real.exp_le_exp]
          linarith [(abs_lt.1 (hcon η hη)).2]
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have hlo : ENNReal.ofReal (Real.exp (Q - ε / 2)) ≤ ∫⁻ η, ENNReal.ofReal (Real.exp (G n u η ω)) ∂ν n ω := by
    calc ENNReal.ofReal (Real.exp (Q - ε / 2)) = ∫⁻ _η, ENNReal.ofReal (Real.exp (Q - ε / 2)) ∂ν n ω := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := by
          refine lintegral_mono_ae (hae.mono fun η hη => ENNReal.ofReal_le_ofReal ?_)
          rw [Real.exp_le_exp]
          linarith [(abs_lt.1 (hcon η hη)).1]
  have hne : ∫⁻ η, ENNReal.ofReal (Real.exp (G n u η ω)) ∂ν n ω ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hup' := (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 hup
  have hlo' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hne).2 hlo
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hup' hlo'
  have hpos : 0 < (∫⁻ η, ENNReal.ofReal (Real.exp (G n u η ω)) ∂ν n ω).toReal :=
    lt_of_lt_of_le (Real.exp_pos _) hlo'
  have h1 := Real.log_le_log hpos hup'
  have h2 := Real.log_le_log (Real.exp_pos _) hlo'
  rw [Real.log_exp] at h1 h2
  have : |Real.log (∫⁻ η, ENNReal.ofReal (Real.exp (G n u η ω)) ∂ν n ω).toReal - Q| ≤ ε / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

end Sufficient
section MeanProb

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
variable {Γ : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ}

/-- **Mass of a ball under a density close to Gaussian.** If `|w/p₀ - exp Q| ≤ δ exp Q` on `{‖u‖ ≤ T}`, `δ ≤ ½`,
`‖Γ⁻¹z‖ + 1 ≤ T`, then `∫_{‖u‖≤T} w ≥ p₀ m₀ / 2`, `m₀ = 2^q exp(-|C|q/2)`. -/
lemma setIntegral_closedBall_ge_of_close {w : (Fin q → ℝ) → ℝ} (hw : Integrable w)
    (hsymm : Γ.IsSymm) (hc : 0 < c) (hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ *ᵥ x)
    (hC : ∀ x, x ⬝ᵥ Γ *ᵥ x ≤ C * (x ⬝ᵥ x)) {z : Fin q → ℝ} {T : ℝ} (hT : ‖Γ⁻¹ *ᵥ z‖ + 1 ≤ T)
    {p₀ δ : ℝ} (hp₀ : 0 < p₀) (hδ : δ ≤ 1 / 2)
    (hclose : ∀ u, ‖u‖ ≤ T → |w u / p₀ - gaussKernel Γ z u| ≤ δ * gaussKernel Γ z u) :
    p₀ * (2 ^ q * Real.exp (-(|C| * q / 2))) / 2 ≤ ∫ u in Metric.closedBall (0 : Fin q → ℝ) T, w u := by
  set B := Metric.closedBall (0 : Fin q → ℝ) T
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set m₀ := 2 ^ q * Real.exp (-(|C| * q / 2))
  have hm₀ : 0 < m₀ := by positivity
  set E := Real.exp (quadCrit Γ z (Γ⁻¹ *ᵥ z))
  have hE1 : 1 ≤ E := Real.one_le_exp (quadCrit_inv_nonneg hc hcoer z)
  have hφ := integrable_gaussKernel hsymm hc hcoer z
  have hφ0 : ∀ u, 0 ≤ gaussKernel Γ z u := fun u => (Real.exp_pos _).le
  have hΦB : E * m₀ ≤ ∫ u in B, gaussKernel Γ z u := setIntegral_closedBall_gaussKernel_ge hsymm hc hcoer hC hT
  have hpt : ∀ u ∈ B, p₀ / 2 * gaussKernel Γ z u ≤ w u := by
    intro u hu
    have h := hclose u (mem_closedBall_zero_iff.1 hu)
    have h1 : gaussKernel Γ z u / 2 ≤ w u / p₀ := by
      have := (abs_le.1 h).1; nlinarith [hφ0 u]
    rw [le_div_iff₀ hp₀] at h1
    linarith
  have h2 := setIntegral_mono_on (hφ.const_mul (p₀ / 2)).integrableOn hw.integrableOn hB hpt
  rw [integral_const_mul] at h2
  have h3 : p₀ / 2 * (E * m₀) ≤ p₀ / 2 * ∫ u in B, gaussKernel Γ z u :=
    mul_le_mul_of_nonneg_left hΦB (by positivity)
  have h4 : p₀ * m₀ / 2 ≤ p₀ / 2 * (E * m₀) := by nlinarith [mul_pos hp₀ hm₀]
  linarith

/-- **Posterior mean in the Bernstein–von Mises theorem**: the posterior mean of each coordinate is
`(Γₙ⁻¹Zₙ)ᵢ + o_P(1)`. -/
def BvMMean (P : ∀ n, Measure (Ω n)) (w : ∀ n, (Fin q → ℝ) → Ω n → ℝ) (Z : ∀ n, Ω n → (Fin q → ℝ))
    (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ i : Fin q, ConvP P fun n ω => postMean (fun u => w n u ω) i - ((Γ n)⁻¹ *ᵥ Z n ω) i

/-- **Bernstein–von Mises, posterior mean.** Under the hypotheses of `bvm_tv`, if moreover the posterior has a
first moment (`u ↦ ‖u‖ e^{Lₙ}pₙ` integrable) with negligible first-moment tails
(`PostTail P (‖u‖ e^{Lₙ}pₙ)`; uniform integrability of `‖u‖` under the posterior, which the paper's quadratic tail
bound gives), then the posterior mean is `Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem bvm_mean_ratio {R : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {p : ℕ → (Fin q → ℝ) → ℝ} {p₀ : ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hR0 : ∀ n u ω, 0 ≤ R n u ω) (hp0 : ∀ n u, 0 ≤ p n u) (hint : ∀ n ω, Integrable fun u => R n u ω * p n u)
    (hint1 : ∀ n ω, Integrable fun u => ‖u‖ * (R n u ω * p n u))
    (hA : RatioApprox P R Z Γ) (hprior : PriorLocal p p₀)
    (htail : PostTail P fun n u ω => R n u ω * p n u)
    (htail1 : PostTail P fun n u ω => ‖u‖ * (R n u ω * p n u))
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : BddP P fun n ω => ‖Z n ω‖) :
    BvMMean P (fun n u ω => R n u ω * p n u) Z Γ := by
  have hTV := bvm_tv_ratio hR0 hp0 hint hA hprior htail hc hsymm hΓ hZ
  obtain ⟨hp₀, hpr⟩ := hprior
  intro i ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  set η4 := η / 2 / 2 with hη4_def
  have hη4 : (0 : ℝ≥0∞) < η4 := ENNReal.div_pos (ENNReal.div_pos hη.ne' (by norm_num)).ne' (by norm_num)
  obtain ⟨M, hM⟩ := hZ _ hη4
  set K := (q : ℝ) / c * max M 0 with hK_def
  have hK0 : 0 ≤ K := by positivity
  set m₀ := (2 : ℝ) ^ q * Real.exp (-(|C| * q / 2)) with hm₀_def
  have hm₀ : 0 < m₀ := by positivity
  set A := Real.exp (c * q * K ^ 2 / 2) * (1 + 8 / c) with hA_def
  have hApos : 0 < A := by positivity
  have htg := tendsto_setIntegral_compl_closedBall
    (integrable_exp_neg_mul_dotProduct (q := q) (by positivity : 0 < c / 8))
  have hbnd : 0 < ε * m₀ / (4 * A) := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (htg.eventually (gt_mem_nhds hbnd))
  set κ := p₀ * m₀ / 2 with hκ_def
  have hκ : 0 < κ := by positivity
  set ε₁ := ε * κ / 4 with hε₁_def
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨T₁, hT₁⟩ := htail1 ε₁ hε₁ η4 hη4
  set T := max (max T₀ T₁) 0 with hT_def
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₁ : T₁ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT0 : 0 ≤ T := le_max_right _ _
  have hεT : 0 < ε / (4 * (T + 1)) := by positivity
  have hTVev := ENNReal.tendsto_nhds_zero.1 (hTV _ hεT) η4 hη4
  have hAev := ENNReal.tendsto_nhds_zero.1 (hA (K + 1) (1 / 6) (by norm_num)) η4 hη4
  filter_upwards [hM, hT₁, hTVev, hAev, hpr (K + 1) (1 / 6 * p₀) (by positivity), hsymm, hΓ] with
    n hMn hT₁n hTVn hAn hprn hsn hΓn
  have key : ∀ ω, |‖Z n ω‖| ≤ M →
      ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T₁)ᶜ, ‖u‖ * (R n u ω * p n u) < ε₁ →
      |densDist (fun u => R n u ω * p n u) (gaussKernel (Γ n) (Z n ω))| < ε / (4 * (T + 1)) →
      (∀ u : Fin q → ℝ, ‖u‖ ≤ K + 1 → |R n u ω - gaussKernel (Γ n) (Z n ω) u| ≤ 1 / 6 * gaussKernel (Γ n) (Z n ω) u) →
      |postMean (fun u => R n u ω * p n u) i - ((Γ n)⁻¹ *ᵥ Z n ω) i| < ε := by
    intro ω hZω htω hdω hLω
    have hcoer : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x := fun x => (hΓn x).1
    have hC : ∀ x, x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x) := fun x => (hΓn x).2
    rw [abs_norm] at hZω
    rw [abs_of_nonneg (densDist_nonneg _ _)] at hdω
    have hK : ‖(Γ n)⁻¹ *ᵥ Z n ω‖ ≤ K :=
      (norm_inv_mulVec_le_of_coercive hc hcoer _).trans
        (mul_le_mul_of_nonneg_left (hZω.trans (le_max_left _ _)) (by positivity))
    set w : (Fin q → ℝ) → ℝ := fun u => R n u ω * p n u with hw_def
    set φ := gaussKernel (Γ n) (Z n ω)
    have hw0 : ∀ u, 0 ≤ w u := fun u => mul_nonneg (hR0 n u ω) (hp0 n u)
    have hφ0 : ∀ u, 0 ≤ φ u := fun u => (Real.exp_pos _).le
    have hφ := integrable_gaussKernel hsn hc hcoer (Z n ω)
    have hφ1 := integrable_norm_mul_gaussKernel hsn hc hcoer (Z n ω)
    have hclose : ∀ u : Fin q → ℝ, ‖u‖ ≤ K + 1 → |w u / p₀ - φ u| ≤ (3 * (1 / 6)) * φ u :=
      fun u hu => abs_mul_div_sub_le hp₀ (by norm_num) (Real.exp_pos _).le (hLω u hu) (hprn u hu)
    have hWB := setIntegral_closedBall_ge_of_close (hint n ω) hsn hc hcoer hC (by linarith) hp₀
      (by norm_num) hclose
    have hW : κ ≤ ∫ u, w u :=
      hWB.trans (setIntegral_le_integral (hint n ω) (Eventually.of_forall hw0))
    have hWpos : 0 < ∫ u, w u := lt_of_lt_of_le hκ hW
    set E := Real.exp (quadCrit (Γ n) (Z n ω) ((Γ n)⁻¹ *ᵥ Z n ω))
    have hE : 0 < E := Real.exp_pos _
    have hΦ : E * m₀ ≤ ∫ u, φ u :=
      (setIntegral_closedBall_gaussKernel_ge hsn hc hcoer hC (by linarith : ‖(Γ n)⁻¹ *ᵥ Z n ω‖ + 1 ≤ K + 1)).trans
        (setIntegral_le_integral hφ (Eventually.of_forall hφ0))
    have hΦpos : 0 < ∫ u, φ u := lt_of_lt_of_le (by positivity) hΦ
    have hmb := abs_postMean_sub_le hw0 hφ0 (hint n ω) hφ (hint1 n ω) hφ1 hWpos hΦpos hT0 i
    have hgm : postMean φ i = ((Γ n)⁻¹ *ᵥ Z n ω) i := by
      unfold postMean
      rw [integral_apply_mul_gaussKernel hsn hc hcoer, mul_div_assoc, div_self hΦpos.ne', mul_one]
    rw [hgm] at hmb
    -- the three terms
    have t1 : T * densDist w φ ≤ ε / 4 := by
      have h1 : T * densDist w φ ≤ T * (ε / (4 * (T + 1))) := mul_le_mul_of_nonneg_left hdω.le hT0
      have h2 : T * (ε / (4 * (T + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have t2 : (∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, ‖u‖ * w u) / (∫ u, w u) ≤ ε / 4 := by
      have hmono : ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, ‖u‖ * w u ≤
          ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T₁)ᶜ, ‖u‖ * w u :=
        setIntegral_mono_set (hint1 n ω).integrableOn
          (Eventually.of_forall fun u => mul_nonneg (norm_nonneg u) (hw0 u))
          (ae_of_all _ (compl_subset_compl.2 (Metric.closedBall_subset_closedBall hTT₁)))
      have h0 : 0 ≤ ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, ‖u‖ * w u :=
        setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
          fun u _ => mul_nonneg (norm_nonneg u) (hw0 u)
      rw [div_le_iff₀ hWpos]
      have : ε₁ * 4 = ε * κ := by rw [hε₁_def]; ring
      nlinarith
    have t3 : (∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, ‖u‖ * φ u) / (∫ u, φ u) < ε / 4 := by
      have hnum := setIntegral_compl_norm_mul_gaussKernel_le hsn hc hcoer hK T
      have htT := hT₀ T hTT₀
      have hg0 : 0 ≤ ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, Real.exp (-(c / 8) * (u ⬝ᵥ u)) :=
        setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun u _ => (Real.exp_pos _).le
      rw [div_lt_iff₀ hΦpos]
      have e1 : E * Real.exp (c * q * K ^ 2 / 2) * (1 + 8 / c) = E * A := by rw [hA_def]; ring
      rw [e1] at hnum
      have h1 : E * A * ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T)ᶜ, Real.exp (-(c / 8) * (u ⬝ᵥ u)) <
          E * A * (ε * m₀ / (4 * A)) := mul_lt_mul_of_pos_left htT (by positivity)
      have h2 : E * A * (ε * m₀ / (4 * A)) = ε / 4 * (E * m₀) := by field_simp
      have h3 : ε / 4 * (E * m₀) ≤ ε / 4 * ∫ u, φ u := mul_le_mul_of_nonneg_left hΦ (by positivity)
      linarith
    linarith
  calc P n {ω | ε ≤ |postMean (fun u => R n u ω * p n u) i - ((Γ n)⁻¹ *ᵥ Z n ω) i|}
      ≤ P n (({ω | M < |‖Z n ω‖|} ∪
          {ω | ε₁ ≤ ∫ u in (Metric.closedBall (0 : Fin q → ℝ) T₁)ᶜ, ‖u‖ * (R n u ω * p n u)}) ∪
          ({ω | ε / (4 * (T + 1)) ≤
            |densDist (fun u => R n u ω * p n u) (gaussKernel (Γ n) (Z n ω))|} ∪
          {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ K + 1 ∧ 1 / 6 * gaussKernel (Γ n) (Z n ω) u < |R n u ω - gaussKernel (Γ n) (Z n ω) u|})) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le, not_lt] at hcon
        obtain ⟨⟨hZω, htω⟩, hdω, hLω⟩ := hcon
        exact absurd hω (not_le.2 (key ω hZω htω hdω hLω))
    _ ≤ (η4 + η4) + (η4 + η4) :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hMn hT₁n))
          ((measure_union_le _ _).trans (add_le_add hTVn hAn)))
    _ = η := by rw [hη4_def, ENNReal.add_halves, ENNReal.add_halves]

/-- **Bernstein–von Mises, posterior mean** (log-likelihood form of `bvm_mean_ratio`): under the hypotheses of
`bvm_tv`, with a posterior first moment and negligible first-moment tails, the posterior mean is
`Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem bvm_mean {L : ∀ n, (Fin q → ℝ) → Ω n → ℝ} {p : ℕ → (Fin q → ℝ) → ℝ} {p₀ : ℝ}
    {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hp0 : ∀ n u, 0 ≤ p n u) (hint : ∀ n ω, Integrable fun u => Real.exp (L n u ω) * p n u)
    (hint1 : ∀ n ω, Integrable fun u => ‖u‖ * (Real.exp (L n u ω) * p n u))
    (hA : UnifQuadApprox P L Z Γ) (hprior : PriorLocal p p₀)
    (htail : PostTail P fun n u ω => Real.exp (L n u ω) * p n u)
    (htail1 : PostTail P fun n u ω => ‖u‖ * (Real.exp (L n u ω) * p n u))
    {c C : ℝ} (hc : 0 < c) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm)
    (hΓ : ∀ᶠ n in atTop, ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ n *ᵥ x ∧ x ⬝ᵥ Γ n *ᵥ x ≤ C * (x ⬝ᵥ x))
    (hZ : BddP P fun n ω => ‖Z n ω‖) :
    BvMMean P (fun n u ω => Real.exp (L n u ω) * p n u) Z Γ :=
  bvm_mean_ratio (R := fun n u ω => Real.exp (L n u ω)) (fun _ _ _ => (Real.exp_pos _).le) hp0 hint hint1
    (ratioApprox_of_unifQuadApprox hA) hprior htail htail1 hc hsymm hΓ hZ

end MeanProb

/-! ### Integrating out a nuisance parameter (ratio form) -/

section Nuisance

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
variable {N : Type*} [MeasurableSpace N]

/-- The **marginal likelihood ratio** `Rₙ(u, ω) = ∫ e^{Lₙ(u,η)} π_H(dη) / ∫ e^{Lₙ(0,η)} π_H(dη)` (lower integrals,
real parts) of a log-likelihood `Lₙ(u, η, ω)` with nuisance prior `π_H`. The marginal posterior density of `u` is
proportional to `Rₙ(u) pₙ(u)`. -/
noncomputable def margRatio (L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (πH : Measure N) :
    ∀ n, (Fin q → ℝ) → Ω n → ℝ :=
  fun n u ω => (∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH).toReal /
    (∫⁻ η, ENNReal.ofReal (Real.exp (L n 0 η ω)) ∂πH).toReal

omit [∀ n, MeasurableSpace (Ω n)] in
lemma margRatio_nonneg (L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ) (πH : Measure N) (n : ℕ) (u : Fin q → ℝ)
    (ω : Ω n) : 0 ≤ margRatio L πH n u ω := by
  unfold margRatio; positivity

/-- Comparison of exponential lower integrals: if `f ≤ a + g` on `H₁` and `πH(H₁ᶜ) = 0`, then
`∫ e^f dπH ≤ e^a ∫ e^g dπH`. -/
lemma lintegral_exp_le_of_le {πH : Measure N} {H₁ : Set N} (hH : πH H₁ᶜ = 0) {f g : N → ℝ} {a : ℝ}
    (h : ∀ η ∈ H₁, f η ≤ a + g η) :
    ∫⁻ η, ENNReal.ofReal (Real.exp (f η)) ∂πH ≤ ENNReal.ofReal (Real.exp a) * ∫⁻ η, ENNReal.ofReal (Real.exp (g η)) ∂πH := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hae : ∀ᵐ η ∂πH, η ∈ H₁ := measure_eq_zero_iff_ae_notMem.1 hH |>.mono fun η h => by simpa using h
  refine lintegral_mono_ae (hae.mono fun η hη => ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h η hη))

/-- **Integrating out a nuisance parameter**: if `Gₙ(u,η) = Lₙ(u,η) - Lₙ(0,η)` satisfies the uniform quadratic
approximation uniformly in `η ∈ H₁` (the paper's (d3), `UnifQuadApproxOn`) and `sup_{η∈H₁} |Lₙ(0,η)| = O_P(1)`
(also part of (d3)), then for every probability measure `π_H` concentrated on `H₁` the marginal likelihood ratio
satisfies `RatioApprox`. No measurability in `η` is needed (lower integrals). -/
theorem ratioApprox_margRatio {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {H₁ : Set N} {πH : Measure N} [IsProbabilityMeasure πH]
    (hH : πH H₁ᶜ = 0) (hG : UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε) :
    RatioApprox P (margRatio L πH) Z Γ := by
  intro T δ hδ
  set δ' := min (δ / 2) 1 with hδ'_def
  have hδ' : 0 < δ' := lt_min (half_pos hδ) one_pos
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨M, hM⟩ := hnuis _ hε2
  filter_upwards [hM, ENNReal.tendsto_nhds_zero.1 (hG T δ' hδ') _ hε2] with n h1 h2
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq
    (ENNReal.add_halves ε)))
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨hL0, hGω⟩ := hcon
  obtain ⟨u, hu, hlt⟩ := hω
  set Q := quadCrit (Γ n) (Z n ω) u
  set I₀ := ∫⁻ η, ENNReal.ofReal (Real.exp (L n 0 η ω)) ∂πH
  set Iu := ∫⁻ η, ENNReal.ofReal (Real.exp (L n u η ω)) ∂πH
  have hI₀up : I₀ ≤ ENNReal.ofReal (Real.exp M) := by
    have := lintegral_exp_le_of_le (f := fun η => L n 0 η ω) (g := fun _ => 0) (a := M) hH
      (fun η hη => by have := (abs_le.1 (hL0 η hη)).2; linarith)
    simpa using this
  have hI₀lo : ENNReal.ofReal (Real.exp (-M)) ≤ I₀ := by
    have := lintegral_exp_le_of_le (f := fun _ => 0) (g := fun η => L n 0 η ω) (a := M) hH
      (fun η hη => by have := (abs_le.1 (hL0 η hη)).1; linarith)
    simp only [Real.exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one] at this
    rw [show Real.exp (-M) = (Real.exp M)⁻¹ from Real.exp_neg M, ENNReal.ofReal_inv_of_pos (Real.exp_pos M)]
    rw [ENNReal.inv_le_iff_le_mul (fun _ => (ENNReal.ofReal_pos.2 (Real.exp_pos M)).ne')
      (fun h => absurd h ENNReal.ofReal_ne_top)]
    exact this
  have hI₀ne : I₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI₀up
  have hIuup : Iu ≤ ENNReal.ofReal (Real.exp (Q + δ')) * I₀ :=
    lintegral_exp_le_of_le hH fun η hη => by have := (abs_lt.1 (hGω u hu η hη)).2; linarith
  have hIulo : ENNReal.ofReal (Real.exp (Q - δ')) * I₀ ≤ Iu := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae : ∀ᵐ η ∂πH, η ∈ H₁ := measure_eq_zero_iff_ae_notMem.1 hH |>.mono fun η h => by simpa using h
    refine lintegral_mono_ae (hae.mono fun η hη => ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := (abs_lt.1 (hGω u hu η hη)).1; linarith
  have hIune : Iu ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₀ne) hIuup
  have hr0 : 0 < I₀.toReal := by
    have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hI₀ne).2 hI₀lo
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  have hup := (ENNReal.toReal_le_toReal hIune (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₀ne)).2 hIuup
  have hlo := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₀ne) hIune).2 hIulo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hup hlo
  have hR : margRatio L πH n u ω = Iu.toReal / I₀.toReal := rfl
  have hRup : margRatio L πH n u ω ≤ Real.exp (Q + δ') := by rw [hR, div_le_iff₀ hr0]; exact hup
  have hRlo : Real.exp (Q - δ') ≤ margRatio L πH n u ω := by rw [hR, le_div_iff₀ hr0]; exact hlo
  -- `|R - e^Q| ≤ 2δ' e^Q ≤ δ e^Q`
  have e1 := Real.abs_exp_sub_one_le (x := δ') (by rw [abs_of_pos hδ']; exact min_le_right _ _)
  have e2 := Real.abs_exp_sub_one_le (x := -δ') (by rw [abs_neg, abs_of_pos hδ']; exact min_le_right _ _)
  rw [abs_of_pos hδ'] at e1
  rw [abs_neg, abs_of_pos hδ'] at e2
  have hEQ : 0 < Real.exp Q := Real.exp_pos Q
  have hup2 : Real.exp (Q + δ') = Real.exp Q * Real.exp δ' := Real.exp_add _ _
  have hlo2 : Real.exp (Q - δ') = Real.exp Q * Real.exp (-δ') := by rw [sub_eq_add_neg, Real.exp_add]
  have h2δ : 2 * δ' ≤ δ := by have := min_le_left (δ / 2) 1; linarith
  have hfin : |margRatio L πH n u ω - gaussKernel (Γ n) (Z n ω) u| ≤ δ * gaussKernel (Γ n) (Z n ω) u := by
    unfold gaussKernel
    rw [abs_le]
    constructor
    · have := (abs_le.1 e2).1
      nlinarith
    · have := (abs_le.1 e1).2
      nlinarith
  linarith

end Nuisance

end AsymptoticStats
