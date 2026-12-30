import MLEJets.Skeleton.Tools
import AsymptoticStats.Rates.Slutsky
import AsymptoticStats.WeakConvergence

/-!
# Asymptotic independence passes from the score to the estimator (, for `thm:jointmle`(a) on designs)

`indep_transfer_55e`: let `Wₙ = Γ⁻¹(ρₙ⁻¹ ⊙ Zₙ) + o_P(1)`, `Zₙ = O_P(1)`, `ρₙ → 1`, `Γₙ → Γ ≻ 0`. If for a bounded `V`
`E[e^{is vᵀZₙ} V] - e^{-s² vᵀΓₙv/2} E V → 0` for all `v`, `s`, then
`E[e^{is uᵀWₙ} V] - e^{-s² uᵀΓ⁻¹u/2} E V → 0` for all `u`, `s`: the limit `N(0,Γ⁻¹)` of `Wₙ` is independent of `V`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.IndepR55e

open MeasureTheory Filter Topology Matrix AsymptoticStats

/-- `E[(e^{iXₙ} - e^{iYₙ})V] → 0` if `Xₙ - Yₙ → 0` in probability and `V` is bounded. -/
theorem tendsto_integral_exp_sub_55e {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω₀ → ℝ} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (h : AsymptoticStats.ConvP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => X n ω - Y n ω))
    {V : Ω₀ → ℂ} (hV : AEStronglyMeasurable V μ) {C : ℝ} (hC : ∀ x, ‖V x‖ ≤ C) :
    Tendsto (fun n => (∫ x, Complex.exp (Complex.I * (X n x : ℂ)) * V x ∂μ) -
      ∫ x, Complex.exp (Complex.I * (Y n x : ℂ)) * V x ∂μ) atTop (𝓝 0) := by
  have hne : Nonempty Ω₀ := μ.nonempty_of_neZero
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (Classical.choice hne))
  have hint : ∀ Z : Ω₀ → ℝ, Measurable Z → Integrable (fun x => Complex.exp (Complex.I * (Z x : ℂ)) * V x) μ := by
    intro Z hZ
    refine (integrable_const C).mono' (AEStronglyMeasurable.mul ?_ hV) (ae_of_all _ fun x => ?_)
    · exact (by fun_prop : Measurable fun x => Complex.exp (Complex.I * (Z x : ℂ))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]; exact hC x
  have key : ∀ ε > (0 : ℝ), ∀ n, ‖(∫ x, Complex.exp (Complex.I * (X n x : ℂ)) * V x ∂μ) -
      ∫ x, Complex.exp (Complex.I * (Y n x : ℂ)) * V x ∂μ‖ ≤
      ε * C + 2 * C * μ.real {x | ε ≤ |X n x - Y n x|} := by
    intro ε hε n
    have hmeas : MeasurableSet {x | ε ≤ |X n x - Y n x|} :=
      measurableSet_le measurable_const ((hX n).sub (hY n)).abs
    rw [← integral_sub (hint _ (hX n)) (hint _ (hY n))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbd : ∀ x, ‖Complex.exp (Complex.I * (X n x : ℂ)) * V x - Complex.exp (Complex.I * (Y n x : ℂ)) * V x‖ ≤
        ε * C + {x | ε ≤ |X n x - Y n x|}.indicator (fun _ => 2 * C) x := by
      intro x
      rw [← sub_mul, norm_mul]
      by_cases hx : ε ≤ |X n x - Y n x|
      · rw [Set.indicator_of_mem (show x ∈ {x | ε ≤ |X n x - Y n x|} from hx)]
        have h2 : ‖Complex.exp (Complex.I * (X n x : ℂ)) - Complex.exp (Complex.I * (Y n x : ℂ))‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num
        have := mul_le_mul h2 (hC x) (norm_nonneg _) (by norm_num)
        have : 0 ≤ ε * C := by positivity
        linarith
      · rw [Set.indicator_of_notMem (show x ∉ {x | ε ≤ |X n x - Y n x|} from hx), add_zero]
        have e : Complex.exp (Complex.I * (X n x : ℂ)) - Complex.exp (Complex.I * (Y n x : ℂ)) =
            Complex.exp (Complex.I * (Y n x : ℂ)) * (Complex.exp (Complex.I * ((X n x - Y n x : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2; push_cast; ring
        have h1 : ‖Complex.exp (Complex.I * (X n x : ℂ)) - Complex.exp (Complex.I * (Y n x : ℂ))‖ ≤ ε := by
          rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
          exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (not_le.1 hx).le
        exact mul_le_mul h1 (hC x) (norm_nonneg _) hε.le
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
      ((integrable_const _).add ((integrable_const _).indicator hmeas)) (ae_of_all _ hbd)).trans (le_of_eq ?_)
    rw [integral_add' (integrable_const _) ((integrable_const _).indicator hmeas), integral_indicator hmeas]
    simp [mul_comm]
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro δ hδ
  set ε := δ / (2 * (C + 1))
  have hε : 0 < ε := by positivity
  have hεC : ε * C < δ := by
    have : ε * (2 * (C + 1)) = δ := by simp only [ε]; field_simp
    nlinarith
  have hlim : Tendsto (fun n => 2 * C * μ.real {x | ε ≤ |X n x - Y n x|}) atTop (𝓝 (2 * C * 0)) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h ε hε)).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (δ - ε * C) (by linarith))
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_zero_right, norm_norm]
  have := key ε hε n
  have := hn₀ n hn
  linarith

/-- **Asymptotic independence passes from the score to the estimator**; see the module docstring. -/
theorem indep_transfer_55e {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ] {q : ℕ}
    {W Z : ℕ → Ω₀ → Fin q → ℝ} (hWm : ∀ n, Measurable (W n)) (hZm : ∀ n, Measurable (Z n))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) {Γn : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hΓn : Tendsto Γn atTop (𝓝 Γ)) {ρ : ℕ → Fin q → ℝ} (hρ : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 1))
    (hZb : ∀ a, AsymptoticStats.BddP (Ω := fun _ => Ω₀) (fun _ => μ) (fun n ω => Z n ω a))
    (hexp : AsymptoticStats.ConvP (Ω := fun _ => Ω₀) (fun _ => μ)
      (fun n ω => ‖W n ω - Γ⁻¹ *ᵥ (fun a => (ρ n a)⁻¹ * Z n ω a)‖))
    {V : Ω₀ → ℂ} (hV : AEStronglyMeasurable V μ) {C : ℝ} (hC : ∀ x, ‖V x‖ ≤ C)
    (hind : ∀ (v : Fin q → ℝ) (s : ℝ),
      Tendsto (fun n => (∫ x, Complex.exp (Complex.I * ((s * ∑ a, v a * Z n x a : ℝ) : ℂ)) * V x ∂μ) -
        Complex.exp (-((s ^ 2 * (v ⬝ᵥ Γn n *ᵥ v) / 2 : ℝ) : ℂ)) * ∫ x, V x ∂μ) atTop (𝓝 0))
    (u : Fin q → ℝ) (s : ℝ) :
    Tendsto (fun n => (∫ x, Complex.exp (Complex.I * ((s * ∑ a, u a * W n x a : ℝ) : ℂ)) * V x ∂μ) -
      Complex.exp (-((s ^ 2 * (u ⬝ᵥ Γ⁻¹ *ᵥ u) / 2 : ℝ) : ℂ)) * ∫ x, V x ∂μ) atTop (𝓝 0) := by
  have hΓt : Γᵀ = Γ := by
    have := hΓ.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hdet : IsUnit Γ.det := isUnit_iff_ne_zero.2 hΓ.det_pos.ne'
  have hΓit : (Γ⁻¹)ᵀ = Γ⁻¹ := by rw [transpose_nonsing_inv, hΓt]
  set v : Fin q → ℝ := Γ⁻¹ *ᵥ u
  -- `u·Γ⁻¹z = v·z`
  have hsw : ∀ z : Fin q → ℝ, u ⬝ᵥ (Γ⁻¹ *ᵥ z) = v ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΓit]
  -- the exponents
  have hdiff : AsymptoticStats.ConvP (Ω := fun _ => Ω₀) (fun _ => μ)
      (fun n ω => s * ∑ a, u a * W n ω a - s * ∑ a, v a * Z n ω a) := by
    have h1 := convP_norm_iff.1 hexp
    have hA : AsymptoticStats.ConvP (Ω := fun _ => Ω₀) (fun _ => μ)
        (fun n ω => ∑ a, (s * u a * (W n ω - Γ⁻¹ *ᵥ (fun a => (ρ n a)⁻¹ * Z n ω a)) a)) :=
      ConvP.sum _ fun a _ => by
        have := (h1 a).mul_bddP (BddP.of_bound (X := fun _ _ => s * u a) |s * u a|
          (Eventually.of_forall fun n => ae_of_all _ fun _ => le_rfl))
        exact this.of_abs_le fun n ω => le_of_eq (by rw [mul_comm])
    have hB : AsymptoticStats.ConvP (Ω := fun _ => Ω₀) (fun _ => μ)
        (fun n ω => ∑ a, ((s * v a * ((ρ n a)⁻¹ - 1)) * Z n ω a + 0)) :=
      ConvP.sum _ fun a _ => by
        refine convP_mul_add_of_bddP (hZb a) ?_ tendsto_const_nhds
        have := (((hρ a).inv₀ one_ne_zero).sub_const 1).const_mul (s * v a)
        simpa using this
    refine (hA.add hB).of_abs_le fun n ω => le_of_eq ?_
    congr 1
    have e1 := hsw (fun a => (ρ n a)⁻¹ * Z n ω a)
    simp only [dotProduct] at e1
    have e2 : ∑ a, s * u a * (W n ω - Γ⁻¹ *ᵥ (fun a => (ρ n a)⁻¹ * Z n ω a)) a =
        s * ∑ a, u a * W n ω a - s * ∑ a, v a * ((ρ n a)⁻¹ * Z n ω a) := by
      rw [← e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
    rw [e2]
    simp only [Finset.mul_sum, add_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hXm : ∀ (w : Fin q → ℝ) (Y : ℕ → Ω₀ → Fin q → ℝ), (∀ n, Measurable (Y n)) →
      ∀ n, Measurable fun ω => s * ∑ a, w a * Y n ω a := fun w Y hY n =>
    (Finset.measurable_fun_sum _ fun a _ => (measurable_pi_iff.1 (hY n) a).const_mul _).const_mul _
  have h1 := tendsto_integral_exp_sub_55e (hXm u W hWm) (hXm v Z hZm) hdiff hV hC
  -- the Gaussian factors
  have hq : Tendsto (fun n => v ⬝ᵥ Γn n *ᵥ v) atTop (𝓝 (u ⬝ᵥ Γ⁻¹ *ᵥ u)) := by
    have hlim : v ⬝ᵥ Γ *ᵥ v = u ⬝ᵥ Γ⁻¹ *ᵥ u := by
      rw [← hsw, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    rw [← hlim]
    have hcts : Continuous fun A : Matrix (Fin q) (Fin q) ℝ => v ⬝ᵥ A *ᵥ v := by fun_prop
    exact (hcts.tendsto Γ).comp hΓn
  have hE : Tendsto (fun n => Complex.exp (-((s ^ 2 * (v ⬝ᵥ Γn n *ᵥ v) / 2 : ℝ) : ℂ)) * ∫ x, V x ∂μ) atTop
      (𝓝 (Complex.exp (-((s ^ 2 * (u ⬝ᵥ Γ⁻¹ *ᵥ u) / 2 : ℝ) : ℂ)) * ∫ x, V x ∂μ)) := by
    have hcts : Continuous fun r : ℝ => Complex.exp (-((s ^ 2 * r / 2 : ℝ) : ℂ)) * ∫ x, V x ∂μ := by fun_prop
    exact (hcts.tendsto _).comp hq
  have h3 := (h1.add (hind v s)).add (hE.sub_const (Complex.exp (-((s ^ 2 * (u ⬝ᵥ Γ⁻¹ *ᵥ u) / 2 : ℝ) : ℂ)) * ∫ x, V x ∂μ))
  rw [sub_self, add_zero, add_zero] at h3
  exact h3.congr fun n => by ring

end MLEJets.IndepR55e
