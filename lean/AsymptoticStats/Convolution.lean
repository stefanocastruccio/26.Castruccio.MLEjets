import AsymptoticStats.LeCamThird
import AsymptoticStats.LeCamFirst

/-!
# Hájek's convolution theorem (one-dimensional parameter)

van der Vaart (1998), Theorem 8.8, via the characteristic-function proof, on a sequence of
probability spaces `(Ω n, Pₙ)`.

## Setting (hypotheses of all main results)

* local experiments `Q h n ≪ P n` for `h : ℝ` (probability measures), with log-likelihood ratios
  `Λ h n : Ω n → ℝ` such that `(dQₙʰ/dPₙ).toReal = exp Λₙ(h)` `Pₙ`-a.e. (`hΛ`);
* **LAN**: `Λₙ(h) - (hΔₙ - h²γ/2) = o_{Pₙ}(1)` (`ConvP`) for every `h`, with `γ : ℝ≥0` (`hLAN`);
* **joint convergence** (replaces Prokhorov): `(Tₙ, Δₙ) ⇒ (T, Δ)` under `Pₙ` in `ℝ × ℝ`, for
  random variables `T, Δ` on a probability space `(Ω', P')` (`hJ`), with `Δ ~ N(0, γ)` (`hΔ'`);
* **regularity**: `Tₙ - h ⇒ L` under `Qₙʰ` for every `h`, the same probability measure `L` on `ℝ`
  (`hreg`).

## Main results

* `convolution_identity`: for all real `h, t`, `E[e^{hΔ - h²γ/2} e^{itT}] = e^{ith} φ_L(t)`
  (general Le Cam third lemma `tendsto_charFun_leCamThird` under `Qₙʰ` + regularity);
* `integral_cexp_mul_cexp_eq`: its analytic continuation: for real `s` and **complex** `z`,
  `E[e^{isT} e^{zΔ}] = exp(z²γ/2 + isz) φ_L(s)`;
* `integral_cexp_joint_eq`: the joint characteristic function of `(T, Δ)`:
  `E e^{i(aT + bΔ)} = exp(-γb²/2 - ab) φ_L(a)`;
* `charFun_map_sub_div_eq` (`γ > 0`): `φ_{T - Δ/γ}(s) = exp(s²/(2γ)) φ_L(s)`;
* `hajek_convolution` (`γ > 0`): **`L = N(0, γ⁻¹) ∗ law(T - Δ/γ)`**;
* `exists_eq_gaussianReal_conv` (`γ > 0`): `∃ M` probability measure with `L = N(0, γ⁻¹) ∗ M` and
  `φ_L(t) = exp(-t²/(2γ)) φ_M(t)`;
* `indepFun_sub_div` (`γ > 0`): `T - Δ/γ` is independent of `Δ`.

Auxiliary: `differentiable_integral_mul_cexp` (`z ↦ E[c e^{zX}]` is entire when `X` has all
exponential moments and `‖c‖ ≤ 1`), `eq_of_forall_ofReal_eq` (identity theorem: entire functions
agreeing on `ℝ` are equal), `tendstoInDistribution_prod_of_convP` (Slutsky for the pair
`(Tₙ, Λₙ)`), `charFun_map_eq_cexp_mul_charFun_map_sub`, `aemeasurable_of_ae_rnDeriv_eq_exp`,
`integral_exp_mul_sub_gaussianReal`, `integrable_exp_mul_of_hasLaw_gaussianReal`.

## Notes

The analytic continuation step is done directly (holomorphy of `z ↦ E[e^{isT} e^{zΔ}]` by
differentiation under the integral, dominated using the Gaussian exponential moments of `Δ`, and
the identity theorem `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`), so no extra
integrability hypothesis on `T` is needed. Tightness/Prokhorov is avoided by assuming the joint
convergence `(Tₙ, Δₙ) ⇒ (T, Δ)` (in the textbook it holds along subsequences).
-/

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology NNReal

namespace AsymptoticStats

/-- `exp(a|x|) ≤ exp(ax) + exp(-ax)`. -/
lemma exp_mul_abs_le (a x : ℝ) : Real.exp (a * |x|) ≤ Real.exp (a * x) + Real.exp (-a * x) := by
  rcases abs_choice x with h | h <;> rw [h]
  · linarith [Real.exp_pos (-a * x)]
  · rw [show a * -x = -a * x by ring]; linarith [Real.exp_pos (a * x)]

/-- **Holomorphy of weighted exponential moments**: if `X` has all exponential moments
(`exp(xX)` integrable for every real `x`) and `‖c‖ ≤ 1`, then `z ↦ E[c e^{zX}]` is entire. -/
lemma differentiable_integral_mul_cexp {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {X : Ω' → ℝ} (hX : AEMeasurable X μ)
    (hint : ∀ x : ℝ, Integrable (fun ω => Real.exp (x * X ω)) μ)
    {c : Ω' → ℂ} (hc : AEStronglyMeasurable c μ) (hc1 : ∀ ω, ‖c ω‖ ≤ 1) :
    Differentiable ℂ (fun z : ℂ => ∫ ω, c ω * cexp (z * X ω) ∂μ) := by
  intro z₀
  set a := |z₀.re| + 2
  have hb : Integrable (fun ω => Real.exp (a * X ω) + Real.exp (-a * X ω)) μ :=
    (hint a).add (hint (-a))
  have hXs := hX.aestronglyMeasurable
  have hXc : AEStronglyMeasurable (fun ω => (X ω : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hXs
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun ω => c ω * cexp (z * X ω)) μ := fun z =>
    hc.mul ((by fun_prop : Continuous fun x : ℝ => cexp (z * x)).comp_aestronglyMeasurable hXs)
  -- the pointwise bound `‖e^{zx}‖ ≤ e^{(|re z₀| + 1)|x|}` on the unit ball around `z₀`
  have hexp : ∀ z ∈ Metric.ball z₀ 1, ∀ x : ℝ, ‖cexp (z * x)‖ ≤ Real.exp ((|z₀.re| + 1) * |x|) := by
    intro z hz x
    rw [Complex.norm_exp]
    gcongr
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have h1 : |z.re - z₀.re| ≤ 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact ((abs_re_le_norm (z - z₀)).trans hz.le).trans_eq' (by simp)
    calc z.re * x ≤ |z.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (|z₀.re| + 1) * |x| := by
          gcongr
          have := abs_sub_abs_le_abs_sub z.re z₀.re
          linarith
  have hbound : ∀ x : ℝ, Real.exp ((|z₀.re| + 1) * |x|) ≤ Real.exp (a * |x|) := fun x => by
    gcongr; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := z₀)
    (F := fun z ω => c ω * cexp (z * X ω)) (F' := fun z ω => c ω * X ω * cexp (z * X ω))
    (s := Metric.ball z₀ 1) (bound := fun ω => Real.exp (a * X ω) + Real.exp (-a * X ω))
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall hmeas) ?_
    ((hc.mul hXc).mul ((by fun_prop : Continuous fun x : ℝ => cexp (z₀ * x)).comp_aestronglyMeasurable hXs))
    (ae_of_all _ fun ω z hz => ?_) hb (ae_of_all _ fun ω z _ => ?_)
  · exact key.2.differentiableAt
  · refine Integrable.mono' hb (hmeas z₀) (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    calc ‖c ω‖ * ‖cexp (z₀ * X ω)‖ ≤ 1 * Real.exp ((|z₀.re| + 1) * |X ω|) :=
          mul_le_mul (hc1 ω) (hexp z₀ (Metric.mem_ball_self one_pos) _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact (hbound _).trans (exp_mul_abs_le _ _)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖c ω‖ * |X ω| * ‖cexp (z * X ω)‖ ≤ 1 * Real.exp |X ω| * Real.exp ((|z₀.re| + 1) * |X ω|) := by
          gcongr
          · exact hc1 ω
          · linarith [Real.add_one_le_exp |X ω|]
          · exact hexp z hz _
      _ = Real.exp (a * |X ω|) := by rw [one_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := exp_mul_abs_le _ _
  · have := ((hasDerivAt_id z).mul_const (X ω : ℂ)).cexp.const_mul (c ω)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

/-- **Identity theorem on the real line**: two entire functions that agree on `ℝ` are equal. -/
lemma eq_of_forall_ofReal_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ x : ℝ, f x = g x) : f = g := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
    exact ht.frequently (Frequently.of_forall fun x => h x)
  funext z
  exact (analyticOnNhd_univ_iff_differentiable.2 hf).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_univ_iff_differentiable.2 hg) isPreconnected_univ (Set.mem_univ 0) hfreq
    (Set.mem_univ z)

section Limits

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Joint convergence under a LAN expansion** (Slutsky): if `(Tₙ, Δₙ) ⇒ (T, Δ)` under `Pₙ` and
`Λₙ - (aΔₙ + b) = o_P(1)`, then `(Tₙ, Λₙ) ⇒ (T, aΔ + b)`. -/
theorem tendstoInDistribution_prod_of_convP {T Δ Λ : ∀ n, Ω n → ℝ} {T' Δ' : Ω' → ℝ}
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΛm : ∀ n, AEMeasurable (Λ n) (P n)) {a b : ℝ}
    (hLAN : ConvP P (fun n ω => Λ n ω - (a * Δ n ω + b))) :
    TendstoInDistribution (fun n ω => (T n ω, Λ n ω)) atTop (fun ω => (T' ω, a * Δ' ω + b))
      P P' := by
  have hg : Continuous fun p : ℝ × ℝ => WithLp.toLp 2 (p.1, a * p.2 + b) := by fun_prop
  have hY : TendstoInDistribution (fun n ω => WithLp.toLp 2 (T n ω, a * Δ n ω + b)) atTop
      (fun ω => WithLp.toLp 2 (T' ω, a * Δ' ω + b)) P P' := by
    simpa [Function.comp_def] using hJ.continuous_comp hg
  have hX : TendstoInDistribution (fun n ω => WithLp.toLp 2 (T n ω, Λ n ω)) atTop
      (fun ω => WithLp.toLp 2 (T' ω, a * Δ' ω + b)) P P' := by
    refine tendstoInDistribution_of_convP_norm_sub hY (fun n => ?_) ?_
    · have h1 := (hJ.forall_aemeasurable n).fst
      exact (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable.comp_aemeasurable (h1.prodMk (hΛm n))
    · have hn : ∀ n ω, ‖WithLp.toLp 2 (T n ω, Λ n ω) - WithLp.toLp 2 (T n ω, a * Δ n ω + b)‖
          = |Λ n ω - (a * Δ n ω + b)| := fun n ω => by
        rw [← WithLp.toLp_sub, WithLp.prod_norm_eq_of_L2]
        simp [Real.sqrt_sq_eq_abs]
      intro ε hε
      simpa [ConvP, hn] using hLAN ε hε
  have hc : Continuous fun x : WithLp 2 (ℝ × ℝ) => (x.ofLp.1, x.ofLp.2) := by fun_prop
  simpa [Function.comp_def] using hX.continuous_comp hc

/-- Characteristic function of a shifted variable: `φ_{X}(t) = e^{ith} φ_{X - h}(t)`. -/
lemma charFun_map_eq_cexp_mul_charFun_map_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : α → ℝ} {h : ℝ} (hX : AEMeasurable (fun ω => X ω - h) μ) (t : ℝ) :
    charFun (μ.map X) t = cexp (t * h * I) * charFun (μ.map (fun ω => X ω - h)) t := by
  have hX' : AEMeasurable X μ := by simpa using hX.add_const h
  rw [charFun_apply_real, charFun_apply_real, integral_map hX' (by fun_prop),
    integral_map hX (by fun_prop), ← integral_const_mul]
  congr 1 with ω
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Log-likelihood ratios with `dQₙ/dPₙ = exp Λₙ` a.e. are a.e.-measurable. -/
lemma aemeasurable_of_ae_rnDeriv_eq_exp {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {Λ : α → ℝ} (hΛ : ∀ᵐ ω ∂ν, (μ.rnDeriv ν ω).toReal = Real.exp (Λ ω)) : AEMeasurable Λ ν := by
  refine ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.log).aemeasurable.congr ?_
  filter_upwards [hΛ] with ω hω
  simp [hω]

omit [IsProbabilityMeasure P'] in
/-- `E exp(hΔ - h²γ/2) = 1` for `Δ ~ N(0, γ)`. -/
lemma integral_exp_mul_sub_gaussianReal {Δ' : Ω' → ℝ} {γ : ℝ≥0}
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P') (h : ℝ) :
    ∫ ω, Real.exp (h * Δ' ω - h ^ 2 * γ / 2) ∂P' = 1 := by
  have hm := mgf_gaussianReal hΔ' h
  simp only [mgf] at hm
  simp_rw [sub_eq_add_neg, Real.exp_add, integral_mul_const, hm, ← Real.exp_add]
  ring_nf; simp

/-- A Gaussian `Δ ~ N(m, γ)` has all exponential moments. -/
lemma integrable_exp_mul_of_hasLaw_gaussianReal {Δ' : Ω' → ℝ} {m : ℝ} {γ : ℝ≥0}
    (hΔ' : HasLaw Δ' (gaussianReal m γ) P') (x : ℝ) :
    Integrable (fun ω => Real.exp (x * Δ' ω)) P' :=
  mgf_pos_iff.1 (by rw [mgf_gaussianReal hΔ']; positivity)

end Limits

section Convolution

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Q : ℝ → ∀ n, Measure (Ω n)}
  [∀ h n, IsProbabilityMeasure (Q h n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {T Δ : ∀ n, Ω n → ℝ} {Λ : ℝ → ∀ n, Ω n → ℝ} {γ : ℝ≥0} {T' Δ' : Ω' → ℝ}
  {L : Measure ℝ} [IsProbabilityMeasure L]

/-- **The convolution identity** (van der Vaart 1998, proof of Thm 8.8). Setting: local
experiments `Q h n ≪ P n` (`h ∈ ℝ`) with log-likelihood ratios `Λ h n`
(`dQₙʰ/dPₙ = exp Λₙ(h)` `Pₙ`-a.e.), LAN expansion `Λₙ(h) = hΔₙ - h²γ/2 + o_{Pₙ}(1)`,
joint convergence `(Tₙ, Δₙ) ⇒ (T, Δ)` under `Pₙ` with `Δ ~ N(0, γ)`, and regularity:
`Tₙ - h ⇒ L` under `Qₙʰ` for every `h`. Then for all real `h, t`,
`E[e^{hΔ - h²γ/2} e^{itT}] = e^{ith} φ_L(t)`. -/
theorem convolution_identity (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (h * Δ n ω - h ^ 2 * γ / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) (h t : ℝ) :
    ∫ ω, (Real.exp (h * Δ' ω - h ^ 2 * γ / 2) : ℂ) * cexp (t * T' ω * I) ∂P'
      = cexp (t * h * I) * charFun L t := by
  have hconv := tendstoInDistribution_prod_of_convP hJ
    (fun n => aemeasurable_of_ae_rnDeriv_eq_exp (hΛ h n)) (a := h) (b := -(h ^ 2 * γ / 2))
    (by simpa [sub_eq_add_neg] using hLAN h)
  have hzero : Tendsto (fun n => P n {ω | ((Q h n).rnDeriv (P n) ω).toReal
      ≠ Real.exp (Λ h n ω)}) atTop (𝓝 0) := by
    simp [ae_iff.1 (hΛ h _)]
  have hmean : ∫ ω, Real.exp ((T' ω, h * Δ' ω + -(h ^ 2 * γ / 2)).2) ∂P' = 1 := by
    simpa [sub_eq_add_neg] using integral_exp_mul_sub_gaussianReal hΔ' h
  have h1 := tendsto_charFun_leCamThird (hQP h) hconv hzero hmean t
  have h2 : Tendsto (fun n => charFun ((Q h n).map (T n)) t) atTop
      (𝓝 (cexp (t * h * I) * charFun L t)) := by
    have := ((hreg h).tendsto_charFun t).const_mul (cexp (t * h * I))
    rw [Measure.map_id] at this
    refine this.congr fun n => ?_
    rw [charFun_map_eq_cexp_mul_charFun_map_sub ((hreg h).forall_aemeasurable n)]
  have := tendsto_nhds_unique h1 h2
  simpa [sub_eq_add_neg] using this

/-- **Analytic continuation of the convolution identity**: under the hypotheses of
`convolution_identity`, for every real `s` and every complex `z`,
`E[e^{isT} e^{zΔ}] = exp(z²γ/2 + isz) φ_L(s)`. (Both sides are entire in `z` and agree on `ℝ`.) -/
theorem integral_cexp_mul_cexp_eq (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (h * Δ n ω - h ^ 2 * γ / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) (s : ℝ) (z : ℂ) :
    ∫ ω, cexp (s * T' ω * I) * cexp (z * Δ' ω) ∂P'
      = cexp (z ^ 2 * γ / 2 + s * z * I) * charFun L s := by
  have hT' : AEMeasurable T' P' := hJ.aemeasurable_limit.fst
  have hF : Differentiable ℂ (fun z : ℂ => ∫ ω, cexp (s * T' ω * I) * cexp (z * Δ' ω) ∂P') :=
    differentiable_integral_mul_cexp hΔ'.aemeasurable
      (integrable_exp_mul_of_hasLaw_gaussianReal hΔ')
      ((by fun_prop : Continuous fun x : ℝ => cexp (s * x * I)).comp_aestronglyMeasurable
        hT'.aestronglyMeasurable)
      (fun ω => by
        rw [show (s : ℂ) * T' ω * I = ((s * T' ω : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
  have hG : Differentiable ℂ (fun z : ℂ => cexp (z ^ 2 * γ / 2 + s * z * I) * charFun L s) := by
    fun_prop
  refine congrFun (eq_of_forall_ofReal_eq hF hG fun x => ?_) z
  have hid := convolution_identity hQP hΛ hLAN hJ hΔ' hreg x s
  have hpt : ∀ ω, cexp (s * T' ω * I) * cexp (x * Δ' ω)
      = (Real.exp (x * Δ' ω - x ^ 2 * γ / 2) : ℂ) * cexp (s * T' ω * I)
        * cexp ((x : ℂ) ^ 2 * γ / 2) := fun ω => by
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hpt]
  rw [integral_mul_const, hid, mul_comm (cexp _) (charFun L s), mul_comm (cexp _) (charFun L s),
    mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- **Joint characteristic function of the limit** `(T, Δ)`: under the hypotheses of
`convolution_identity`, `E e^{i(aT + bΔ)} = exp(-γb²/2 - ab) φ_L(a)`. -/
theorem integral_cexp_joint_eq (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (h * Δ n ω - h ^ 2 * γ / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) (a b : ℝ) :
    ∫ ω, cexp ((a * T' ω + b * Δ' ω) * I) ∂P'
      = cexp (-(γ * b ^ 2 / 2 : ℝ) - a * b) * charFun L a := by
  have h := integral_cexp_mul_cexp_eq hQP hΛ hLAN hJ hΔ' hreg a (b * I)
  have hpt : ∀ ω, cexp ((a * T' ω + b * Δ' ω) * I) = cexp (a * T' ω * I) * cexp (b * I * Δ' ω) :=
    fun ω => by rw [← Complex.exp_add]; congr 1; ring
  simp only [hpt, h]
  congr 2
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **Characteristic function of `T - Δ/γ`**: under the hypotheses of `convolution_identity` and
`γ > 0`, `φ_{T - Δ/γ}(s) = exp(s²/(2γ)) φ_L(s)`. -/
theorem charFun_map_sub_div_eq (hγ : 0 < γ) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (h * Δ n ω - h ^ 2 * γ / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) (s : ℝ) :
    charFun (P'.map (fun ω => T' ω - Δ' ω / γ)) s = cexp ((s ^ 2 / (2 * γ) : ℝ)) * charFun L s := by
  have hT' : AEMeasurable T' P' := hJ.aemeasurable_limit.fst
  have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hm : AEMeasurable (fun ω => T' ω - Δ' ω / γ) P' :=
    hT'.sub (hΔ'.aemeasurable.div_const _)
  rw [charFun_apply_real, integral_map hm (by fun_prop)]
  have hpt : ∀ ω, cexp (s * ((T' ω - Δ' ω / γ : ℝ) : ℂ) * I)
      = cexp ((s * T' ω + (-s / γ : ℝ) * Δ' ω) * I) := fun ω => by
    congr 1; push_cast; ring
  simp only [hpt]
  rw [integral_cexp_joint_eq hQP hΛ hLAN hJ hΔ' hreg]
  congr 2
  push_cast
  field_simp
  ring

/-- **Hájek's convolution theorem** (van der Vaart 1998, Thm 8.8, one-dimensional parameter).
Let `Q h n ≪ P n` (`h ∈ ℝ`) be local experiments with log-likelihood ratios `Λ h n`
(`dQₙʰ/dPₙ = exp Λₙ(h)` `Pₙ`-a.e.) satisfying the LAN expansion
`Λₙ(h) = hΔₙ - h²γ/2 + o_{Pₙ}(1)` with `γ > 0`. Let `Tₙ` be an estimator sequence such that
`(Tₙ, Δₙ) ⇒ (T, Δ)` under `Pₙ` with `Δ ~ N(0, γ)`, and which is regular: `Tₙ - h ⇒ L` under `Qₙʰ`
for every `h`. Then `L = N(0, γ⁻¹) ∗ M` with `M` the law of `T - Δ/γ`. -/
theorem hajek_convolution (hγ : 0 < γ) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (h * Δ n ω - h ^ 2 * γ / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) :
    L = gaussianReal 0 γ⁻¹ ∗ P'.map (fun ω => T' ω - Δ' ω / γ) := by
  have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_conv, charFun_gaussianReal, charFun_map_sub_div_eq hγ hQP hΛ hLAN hJ hΔ' hreg,
    ← mul_assoc, ← Complex.exp_add]
  have : (s : ℂ) * ((0 : ℝ) : ℂ) * I - ((γ⁻¹ : ℝ≥0) : ℝ) * (s : ℂ) ^ 2 / 2
      + ((s ^ 2 / (2 * γ) : ℝ) : ℂ) = 0 := by
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_zero, one_mul]

/-- **Hájek's convolution theorem, existence form**: under the hypotheses of `hajek_convolution`,
the limit law of a regular estimator sequence is `N(0, γ⁻¹) ∗ M` for some probability measure `M`
on `ℝ`; equivalently `φ_L(t) = exp(-t²/(2γ)) φ_M(t)`. -/
theorem exists_eq_gaussianReal_conv (hγ : 0 < γ) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (h * Δ n ω - h ^ 2 * γ / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) :
    ∃ M : Measure ℝ, IsProbabilityMeasure M ∧ L = gaussianReal 0 γ⁻¹ ∗ M ∧
      ∀ t : ℝ, charFun L t = cexp (-(t ^ 2 / (2 * γ) : ℝ)) * charFun M t := by
  have hm : AEMeasurable (fun ω => T' ω - Δ' ω / γ) P' :=
    hJ.aemeasurable_limit.fst.sub (hΔ'.aemeasurable.div_const _)
  refine ⟨P'.map (fun ω => T' ω - Δ' ω / γ), (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance,
    hajek_convolution hγ hQP hΛ hLAN hJ hΔ' hreg, fun t => ?_⟩
  rw [charFun_map_sub_div_eq hγ hQP hΛ hLAN hJ hΔ' hreg, ← mul_assoc, ← Complex.exp_add]
  simp

/-- **Independence in the convolution theorem**: under the hypotheses of `hajek_convolution`,
`T - Δ/γ` is independent of `Δ` (so `T = (T - Δ/γ) + Δ/γ` with `Δ/γ ~ N(0, γ⁻¹)` independent). -/
theorem indepFun_sub_div (hγ : 0 < γ) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (h * Δ n ω - h ^ 2 * γ / 2)))
    (hJ : TendstoInDistribution (fun n ω => (T n ω, Δ n ω)) atTop (fun ω => (T' ω, Δ' ω)) P P')
    (hΔ' : HasLaw Δ' (gaussianReal 0 γ) P')
    (hreg : ∀ h, TendstoInDistribution (fun n ω => T n ω - h) atTop id (Q h) L) :
    IndepFun (fun ω => T' ω - Δ' ω / γ) Δ' P' := by
  have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
  have hm : AEMeasurable (fun ω => T' ω - Δ' ω / γ) P' :=
    hJ.aemeasurable_limit.fst.sub (hΔ'.aemeasurable.div_const _)
  rw [indepFun_iff_charFun_prod hm hΔ'.aemeasurable]
  intro w
  rw [charFun_map_sub_div_eq hγ hQP hΛ hLAN hJ hΔ' hreg, hΔ'.map_eq, charFun_gaussianReal,
    charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hpt : ∀ ω, cexp (inner ℝ (WithLp.toLp 2 (T' ω - Δ' ω / γ, Δ' ω)) w * I)
      = cexp ((w.ofLp.1 * T' ω + (w.ofLp.2 - w.ofLp.1 / γ : ℝ) * Δ' ω) * I) := fun ω => by
    congr 1
    rw [WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  simp only [hpt]
  rw [integral_cexp_joint_eq hQP hΛ hLAN hJ hΔ' hreg, mul_comm (cexp _ * charFun L _),
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

end Convolution

end AsymptoticStats

