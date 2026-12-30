import AsymptoticStats.Basic
import AsymptoticStats.Rates.Bridge
import AsymptoticStats.Rates.Slutsky

/-!
# Weak convergence on varying probability spaces

Convergence in distribution `TendstoInDistribution X atTop Z P P'` for random variables
`X n : Ω n → E` defined on a **sequence** of probability spaces `(Ω n, P n)`, as in asymptotic
statistics. Most proofs go through Lévy's continuity theorem
(`MeasureTheory.tendstoInDistribution_iff_tendsto_charFun`).

## Main results

* `norm_charFun_map_sub_charFun_map_le`: `‖φ_X(t) - φ_Y(t)‖ ≤ ‖t‖ε + 2P(‖X - Y‖ ≥ ε)`;
* `norm_charFun_sub_charFun_le`: `‖φ_μ(s) - φ_μ(t)‖ ≤ ‖s - t‖R + 2μ(‖x‖ > R)`;
* `tendstoInDistribution_of_convP_norm_sub`, `tendstoInDistribution_of_convP_sub`:
  **Slutsky's lemma on varying spaces**: `Yₙ ⇒ Z` and `Xₙ - Yₙ = o_P(1)` give `Xₙ ⇒ Z`
  (finite-dimensional inner product space / real line); `ConvP` forms of the general Slutsky lemma
  `tendstoInDistribution_of_tendstoInProb_sub` (`AsymptoticStats.Rates.Slutsky`, any filter, any seminormed space);
* `bddP_norm_of_tendstoInDistribution`, `bddP_of_tendstoInDistribution`: `Yₙ ⇒ Z` implies
  `Yₙ = O_P(1)` (`BddP` forms of `TendstoInDistribution.isBigOP_one`);
* `convP_mul_add_of_bddP`: `O_P(1)·o(1) + o(1) = o_P(1)`;
* `tendstoInDistribution_affine`: `Yₙ ⇒ Z`, `aₙ → a`, `bₙ → b` give `aₙYₙ + bₙ ⇒ aZ + b`;
* `tendsto_charFun_of_tendstoInDistribution`: `Zₙ ⇒ W` and `tₙ → t` give `φ_{Zₙ}(tₙ) → φ_W(t)`;
* `tendstoInDistribution_gaussianReal_of_charFun`,
  `tendstoInDistribution_multivariateGaussian_of_charFun`: Gaussian limits from
  `φ_{Zₙ}(t) - exp(-½ tᵀΓₙt) → 0` and `Γₙ → Γ`;
* `tendsto_charFun_sub_gaussian_of_bounded`,
  `tendsto_charFun_sub_gaussian_of_bounded_of_forall`: the same convergence along bounded
  sequences `tₙ` (the characteristic-function form of `ScoreCLT` in the MLE-jets skeleton).

## Relation to Mathlib

Mathlib's Slutsky lemmas (`tendstoInDistribution_of_tendstoInMeasure_sub`,
`TendstoInDistribution.prodMk_of_tendstoInMeasure_const`) are stated for random variables on one
fixed probability space with `TendstoInMeasure`; here the spaces vary with `n` and `o_P(1)` is the
outer-probability `ConvP` of `AsymptoticStats.Basic` (no measurability of `Xₙ - Yₙ` required beyond
a.e.-measurability of `Xₙ`). Tightness from convergence in distribution, equicontinuity of
characteristic functions, affine maps with varying coefficients and the Gaussian-limit criteria
with varying covariances are not in Mathlib.
-/

open MeasureTheory Filter ProbabilityTheory Complex Matrix
open scoped Topology RealInnerProductSpace

namespace AsymptoticStats

section CharFunBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

/-- Pointwise bound `‖e^{ia} - e^{ib}‖ ≤ |a - b|` for real `a, b`. -/
lemma norm_cexp_mul_I_sub_cexp_mul_I_le (a b : ℝ) :
    ‖cexp (a * I) - cexp (b * I)‖ ≤ |a - b| := by
  have h : cexp (a * I) - cexp (b * I) = cexp (b * I) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- Pointwise bound `‖e^{ia} - e^{ib}‖ ≤ 2` for real `a, b`. -/
lemma norm_cexp_mul_I_sub_cexp_mul_I_le_two (a b : ℝ) :
    ‖cexp (a * I) - cexp (b * I)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- **Coupling bound for characteristic functions.** For random vectors `X, Y` on one probability
space, `‖φ_X(t) - φ_Y(t)‖ ≤ ‖t‖ ε + 2 P(‖X - Y‖ ≥ ε)` for every `ε ≥ 0`. -/
lemma norm_charFun_map_sub_charFun_map_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (t : E) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖charFun (P.map X) t - charFun (P.map Y) t‖
      ≤ ‖t‖ * ε + 2 * P.real {ω | ε ≤ ‖X ω - Y ω‖} := by
  have hc : Continuous fun x : E => cexp (⟪x, t⟫ * I) := by fun_prop
  have hint : ∀ Z : Ω → E, AEMeasurable Z P → Integrable (fun ω => cexp (⟪Z ω, t⟫ * I)) P := by
    intro Z hZ
    refine Integrable.of_bound (hc.comp_aestronglyMeasurable hZ.aestronglyMeasurable) 1
      (ae_of_all _ fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  set A := {ω | ε ≤ ‖X ω - Y ω‖}
  have hA : NullMeasurableSet A P := nullMeasurableSet_le aemeasurable_const (hX.sub hY).norm
  rw [charFun_apply, charFun_apply, integral_map hX hc.aestronglyMeasurable,
    integral_map hY hc.aestronglyMeasurable, ← integral_sub (hint X hX) (hint Y hY)]
  have hind : Integrable (fun ω => 2 * A.indicator (1 : Ω → ℝ) ω) P :=
    ((integrable_indicator_iff₀ hA).2 (integrable_const (1 : ℝ)).integrableOn).const_mul 2
  have hg : Integrable (fun ω => ‖t‖ * ε + 2 * A.indicator (1 : Ω → ℝ) ω) P :=
    (integrable_const _).add hind
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun ω => ?_)).trans_eq ?_
  · by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      refine (norm_cexp_mul_I_sub_cexp_mul_I_le_two _ _).trans ?_
      have : 0 ≤ ‖t‖ * ε := by positivity
      simp; linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      refine (norm_cexp_mul_I_sub_cexp_mul_I_le _ _).trans ?_
      simp only [A, Set.mem_ofPred_eq, not_le] at hω
      rw [← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]; gcongr
  · rw [integral_add (integrable_const _) hind, integral_const_mul (2 : ℝ),
      integral_indicator₀ hA]
    simp

omit [SecondCountableTopology E] in
/-- **Modulus of continuity of a characteristic function**: for a probability measure `μ` and
`R ≥ 0`, `‖φ_μ(s) - φ_μ(t)‖ ≤ ‖s - t‖ R + 2 μ(‖x‖ > R)`. Uniform over tight families, this gives
their equicontinuity. -/
lemma norm_charFun_sub_charFun_le (μ : Measure E) [IsProbabilityMeasure μ] (s t : E) {R : ℝ}
    (hR : 0 ≤ R) :
    ‖charFun μ s - charFun μ t‖ ≤ ‖s - t‖ * R + 2 * μ.real {x | R < ‖x‖} := by
  have hint : ∀ u : E, Integrable (fun x : E => cexp (⟪x, u⟫ * I)) μ := by
    intro u
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  set A := {x : E | R < ‖x‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_norm
  rw [charFun_apply, charFun_apply, ← integral_sub (hint s) (hint t)]
  have hind : Integrable (fun x => 2 * A.indicator (1 : E → ℝ) x) μ :=
    ((integrable_indicator_iff hA).2 (integrable_const (1 : ℝ)).integrableOn).const_mul 2
  have hg : Integrable (fun x => ‖s - t‖ * R + 2 * A.indicator (1 : E → ℝ) x) μ :=
    (integrable_const _).add hind
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ fun x => ?_)).trans_eq ?_
  · by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      refine (norm_cexp_mul_I_sub_cexp_mul_I_le_two _ _).trans ?_
      have : 0 ≤ ‖s - t‖ * R := by positivity
      simp; linarith
    · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
      refine (norm_cexp_mul_I_sub_cexp_mul_I_le _ _).trans ?_
      simp only [A, Set.mem_ofPred_eq, not_lt] at hx
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]; gcongr
  · rw [integral_add (integrable_const _) hind, integral_const_mul (2 : ℝ),
      integral_indicator hA]
    simp

end CharFunBound

section Slutsky

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Slutsky's lemma on varying probability spaces** (finite-dimensional inner product space):
if `Yₙ ⇒ Z` and `‖Xₙ - Yₙ‖ = o_P(1)` (with `Xₙ` a.e.-measurable), then `Xₙ ⇒ Z`. -/
theorem tendstoInDistribution_of_convP_norm_sub {X Y : ∀ n, Ω n → E} {Z : Ω' → E}
    (hY : TendstoInDistribution Y atTop Z P P') (hX : ∀ n, AEMeasurable (X n) (P n))
    (hXY : ConvP P (fun n ω => ‖X n ω - Y n ω‖)) :
    TendstoInDistribution X atTop Z P P' :=
  tendstoInDistribution_of_tendstoInProb_sub hY (convP_norm_iff_tendstoInProb.mp hXY) hX

/-- **Slutsky's lemma on varying probability spaces** (real-valued): if `Yₙ ⇒ Z` and
`Xₙ - Yₙ = o_P(1)` (with `Xₙ` a.e.-measurable), then `Xₙ ⇒ Z`. -/
theorem tendstoInDistribution_of_convP_sub {X Y : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hY : TendstoInDistribution Y atTop Z P P') (hX : ∀ n, AEMeasurable (X n) (P n))
    (hXY : ConvP P (fun n ω => X n ω - Y n ω)) :
    TendstoInDistribution X atTop Z P P' :=
  tendstoInDistribution_of_convP_norm_sub hY hX (by simpa [ConvP, Real.norm_eq_abs] using hXY)

/-- **Convergence in distribution implies tightness** (varying spaces, finite-dimensional inner
product space): if `Yₙ ⇒ Z` then `‖Yₙ‖ = O_P(1)`. (Via Lévy's tightness criterion.) -/
theorem bddP_norm_of_tendstoInDistribution {Y : ∀ n, Ω n → E} {Z : Ω' → E}
    (hY : TendstoInDistribution Y atTop Z P P') : BddP P (fun n ω => ‖Y n ω‖) :=
  bddP_norm_iff_isBigOP.mpr (TendstoInDistribution.isBigOP_one hY)

/-- Real case of `bddP_norm_of_tendstoInDistribution`: if `Yₙ ⇒ Z` then `Yₙ = O_P(1)`. -/
theorem bddP_of_tendstoInDistribution {Y : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hY : TendstoInDistribution Y atTop Z P P') : BddP P Y := by
  simpa [BddP, Real.norm_eq_abs] using bddP_norm_of_tendstoInDistribution hY

omit [∀ n, IsProbabilityMeasure (P n)] in
/-- `O_P(1) · o(1) = o_P(1)`: if `Xₙ = O_P(1)` and `aₙ → 0` (deterministic), then
`aₙ Xₙ + bₙ = o_P(1)` for every deterministic `bₙ → 0`. -/
theorem convP_mul_add_of_bddP {X : ∀ n, Ω n → ℝ} (hX : BddP P X) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ConvP P (fun n ω => a n * X n ω + b n) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨M, hM⟩ := hX η hη
  have hM1 : 0 < |M| + 1 := by positivity
  have ha' : ∀ᶠ n in atTop, |a n| < ε / 2 / (|M| + 1) := by
    have := (ha.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < ε / 2 / (|M| + 1) by
      rw [abs_zero]; positivity))
    exact this
  have hb' : ∀ᶠ n in atTop, |b n| < ε / 2 := by
    have := (hb.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < ε / 2 by rw [abs_zero]; positivity))
    exact this
  filter_upwards [hM, ha', hb'] with n hn han hbn
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  push Not at hle
  have h1 : |a n * X n ω| < ε / 2 := by
    rw [abs_mul]
    calc |a n| * |X n ω| ≤ |a n| * (|M| + 1) := by
          gcongr; linarith [le_abs_self M]
      _ < ε / 2 / (|M| + 1) * (|M| + 1) := by gcongr
      _ = ε / 2 := by field_simp
  have := abs_add_le (a n * X n ω) (b n)
  linarith

/-- **Deterministic affine maps** (varying spaces): if `Yₙ ⇒ Z` (real) and `aₙ → a`, `bₙ → b`,
then `aₙ Yₙ + bₙ ⇒ a Z + b`. -/
theorem tendstoInDistribution_affine {Y : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hY : TendstoInDistribution Y atTop Z P P') {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoInDistribution (fun n ω => a n * Y n ω + b n) atTop (fun ω => a₀ * Z ω + b₀) P P' := by
  have h1 : TendstoInDistribution (fun n ω => a₀ * Y n ω + b₀) atTop (fun ω => a₀ * Z ω + b₀)
      P P' := hY.continuous_comp (g := fun y => a₀ * y + b₀) (by fun_prop)
  refine tendstoInDistribution_of_convP_sub h1
    (fun n => ((hY.forall_aemeasurable n).const_mul (a n)).add_const (b n)) ?_
  have hc := convP_mul_add_of_bddP (bddP_of_tendstoInDistribution hY)
    (a := fun n => a n - a₀) (b := fun n => b n - b₀)
    (by simpa using ha.sub_const a₀) (by simpa using hb.sub_const b₀)
  convert hc using 3 with n ω
  ring

/-- **Characteristic functions converge along convergent arguments** (varying spaces): if
`Zₙ ⇒ W` and `tₙ → t`, then `φ_{Zₙ}(tₙ) → φ_W(t)` (equicontinuity of the characteristic functions
of the tight sequence `(Zₙ)`). -/
theorem tendsto_charFun_of_tendstoInDistribution {Z : ∀ n, Ω n → E} {W : Ω' → E}
    (hZ : TendstoInDistribution Z atTop W P P') {t : ℕ → E} {t₀ : E}
    (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => charFun ((P n).map (Z n)) (t n)) atTop (𝓝 (charFun (P'.map W) t₀)) := by
  refine (hZ.tendsto_charFun t₀).congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨R, hR⟩ := bddP_norm_of_tendstoInDistribution hZ (ENNReal.ofReal (δ / 4))
    (by simp [hδ])
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have ht' : ∀ᶠ n in atTop, ‖t n - t₀‖ < δ / 2 / (R' + 1) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 ht).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hR, ht'] with n hn htn
  have hmeas : MeasurableSet {x : E | R' < ‖x‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hPR : ((P n).map (Z n)).real {x : E | R' < ‖x‖} ≤ δ / 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hn)
    rw [Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable n) hmeas]
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_norm] at hω ⊢
    exact lt_of_le_of_lt (le_max_left _ _) hω
  have hnorm : ‖t₀ - t n‖ * R' < δ / 2 := by
    rw [norm_sub_rev]
    calc ‖t n - t₀‖ * R' ≤ ‖t n - t₀‖ * (R' + 1) := by gcongr; linarith
      _ < δ / 2 / (R' + 1) * (R' + 1) := by gcongr
      _ = δ / 2 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm]
  calc _ ≤ ‖t₀ - t n‖ * R' + 2 * ((P n).map (Z n)).real {x : E | R' < ‖x‖} :=
        norm_charFun_sub_charFun_le _ _ _ hR'
    _ < δ := by linarith

end Slutsky

section GaussianLimits

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Gaussian limit from characteristic functions** (real case, varying spaces): if
`φ_{Yₙ}(t) - exp(-t² vₙ / 2) → 0` for every `t` and `vₙ → v ≥ 0`, then `Yₙ ⇒ N(0, v)`. -/
theorem tendstoInDistribution_gaussianReal_of_charFun {Y : ∀ n, Ω n → ℝ}
    (hY : ∀ n, AEMeasurable (Y n) (P n)) {v : ℕ → ℝ} {v₀ : NNReal}
    (hv : Tendsto v atTop (𝓝 (v₀ : ℝ))) {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 v₀) P')
    (h : ∀ t : ℝ, Tendsto (fun n => charFun ((P n).map (Y n)) t
      - cexp (-((t ^ 2 * v n / 2 : ℝ) : ℂ))) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop W P P' := by
  refine TendstoInDistribution.of_tendsto_charFun hY hW.aemeasurable fun t => ?_
  rw [hW.map_eq, charFun_gaussianReal]
  have hc : Tendsto (fun n => cexp (-((t ^ 2 * v n / 2 : ℝ) : ℂ))) atTop
      (𝓝 (cexp (-((t ^ 2 * (v₀ : ℝ) / 2 : ℝ) : ℂ)))) := by
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    exact (Complex.continuous_ofReal.tendsto _).comp ((hv.const_mul (t ^ 2)).div_const 2)
  have := (h t).add hc
  simp only [sub_add_cancel, zero_add] at this
  convert this using 2
  congr 1
  push_cast
  ring

/-- **Gaussian limit from characteristic functions** (multivariate case, varying spaces): for
`Zₙ` with values in `EuclideanSpace ℝ ι`, if `φ_{Zₙ}(t) - exp(-½ tᵀ Γₙ t) → 0` for every `t` and
`Γₙ → Γ` with `Γ` positive semidefinite, then `Zₙ ⇒ N(0, Γ)` (`multivariateGaussian 0 Γ`). -/
theorem tendstoInDistribution_multivariateGaussian_of_charFun {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Z : ∀ n, Ω n → EuclideanSpace ℝ ι} (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {Γ : ℕ → Matrix ι ι ℝ} {Γ₀ : Matrix ι ι ℝ} (hΓ : Tendsto Γ atTop (𝓝 Γ₀))
    (hΓ₀ : Γ₀.PosSemidef) {W : Ω' → EuclideanSpace ℝ ι}
    (hW : HasLaw W (multivariateGaussian 0 Γ₀) P')
    (h : ∀ t : EuclideanSpace ℝ ι, Tendsto (fun n => charFun ((P n).map (Z n)) t
      - cexp (-((t.ofLp ⬝ᵥ Γ n *ᵥ t.ofLp / 2 : ℝ) : ℂ))) atTop (𝓝 0)) :
    TendstoInDistribution Z atTop W P P' := by
  refine TendstoInDistribution.of_tendsto_charFun hZ hW.aemeasurable fun t => ?_
  rw [hW.map_eq, charFun_multivariateGaussian hΓ₀]
  have hq : Continuous fun M : Matrix ι ι ℝ => t.ofLp ⬝ᵥ M *ᵥ t.ofLp := by fun_prop
  have hc : Tendsto (fun n => cexp (-((t.ofLp ⬝ᵥ Γ n *ᵥ t.ofLp / 2 : ℝ) : ℂ))) atTop
      (𝓝 (cexp (-((t.ofLp ⬝ᵥ Γ₀ *ᵥ t.ofLp / 2 : ℝ) : ℂ)))) := by
    refine (Complex.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    exact (Complex.continuous_ofReal.tendsto _).comp (((hq.tendsto _).comp hΓ).div_const 2)
  have := (h t).add hc
  simp only [sub_add_cancel, zero_add] at this
  convert this using 2
  simp

/-- **Bounded-sequence form of a Gaussian limit** (the form of `ScoreCLT` in the MLE-jets
skeleton): if `Zₙ ⇒ N(0, Γ)`, `Γₙ → Γ` (`Γ` positive semidefinite) and `(tₙ)` is bounded, then
`φ_{Zₙ}(tₙ) - exp(-½ tₙᵀ Γₙ tₙ) → 0`. -/
theorem tendsto_charFun_sub_gaussian_of_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : ∀ n, Ω n → EuclideanSpace ℝ ι} {Γ : ℕ → Matrix ι ι ℝ} {Γ₀ : Matrix ι ι ℝ}
    (hΓ : Tendsto Γ atTop (𝓝 Γ₀)) (hΓ₀ : Γ₀.PosSemidef) {W : Ω' → EuclideanSpace ℝ ι}
    (hW : HasLaw W (multivariateGaussian 0 Γ₀) P') (hZ : TendstoInDistribution Z atTop W P P')
    {t : ℕ → EuclideanSpace ℝ ι} (ht : ∃ T, ∀ n, ‖t n‖ ≤ T) :
    Tendsto (fun n => charFun ((P n).map (Z n)) (t n)
      - cexp (-(((t n).ofLp ⬝ᵥ Γ n *ᵥ (t n).ofLp / 2 : ℝ) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := ht
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨t₀, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ ι)) (r := T))
    (x := fun k => t (ns k)) (fun k => by simpa using hT (ns k))
  refine ⟨φ, ?_⟩
  have hm : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ.tendsto_atTop
  have hZ' : TendstoInDistribution (fun k => Z (ns (φ k))) atTop W (fun k => P (ns (φ k))) P' :=
    ⟨fun k => hZ.forall_aemeasurable _, hZ.aemeasurable_limit, hZ.tendsto.comp hm⟩
  have h1 := tendsto_charFun_of_tendstoInDistribution hZ' hlim
  rw [hW.map_eq, charFun_multivariateGaussian hΓ₀] at h1
  have hq : Continuous fun p : EuclideanSpace ℝ ι × Matrix ι ι ℝ =>
      cexp (-((p.1.ofLp ⬝ᵥ p.2 *ᵥ p.1.ofLp / 2 : ℝ) : ℂ)) := by fun_prop
  have h2 := (hq.tendsto (t₀, Γ₀)).comp (hlim.prodMk_nhds (hΓ.comp hm))
  have h3 := h1.sub h2
  have h0 : cexp (⟪t₀, 0⟫ * I - ((t₀.ofLp ⬝ᵥ Γ₀ *ᵥ t₀.ofLp : ℝ) : ℂ) / 2)
      - cexp (-(((t₀, Γ₀).1.ofLp ⬝ᵥ (t₀, Γ₀).2 *ᵥ (t₀, Γ₀).1.ofLp / 2 : ℝ) : ℂ)) = 0 := by
    rw [sub_eq_zero]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    push_cast; ring
  rw [h0] at h3
  exact h3

/-- **Pointwise ⇒ bounded-sequence characteristic-function convergence**: if
`φ_{Zₙ}(t) - exp(-½ tᵀ Γₙ t) → 0` for every fixed `t` and `Γₙ → Γ` (positive semidefinite), then the
same holds along every bounded sequence `tₙ`. -/
theorem tendsto_charFun_sub_gaussian_of_bounded_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : ∀ n, Ω n → EuclideanSpace ℝ ι} (hZ : ∀ n, AEMeasurable (Z n) (P n))
    {Γ : ℕ → Matrix ι ι ℝ} {Γ₀ : Matrix ι ι ℝ} (hΓ : Tendsto Γ atTop (𝓝 Γ₀))
    (hΓ₀ : Γ₀.PosSemidef)
    (h : ∀ t : EuclideanSpace ℝ ι, Tendsto (fun n => charFun ((P n).map (Z n)) t
      - cexp (-((t.ofLp ⬝ᵥ Γ n *ᵥ t.ofLp / 2 : ℝ) : ℂ))) atTop (𝓝 0))
    {t : ℕ → EuclideanSpace ℝ ι} (ht : ∃ T, ∀ n, ‖t n‖ ≤ T) :
    Tendsto (fun n => charFun ((P n).map (Z n)) (t n)
      - cexp (-(((t n).ofLp ⬝ᵥ Γ n *ᵥ (t n).ofLp / 2 : ℝ) : ℂ))) atTop (𝓝 0) := by
  have hW : HasLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (multivariateGaussian 0 Γ₀)
      (multivariateGaussian 0 Γ₀) := ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_charFun_sub_gaussian_of_bounded hΓ hΓ₀ hW
    (tendstoInDistribution_multivariateGaussian_of_charFun hZ hΓ hΓ₀ hW h) ht

end GaussianLimits

end AsymptoticStats
