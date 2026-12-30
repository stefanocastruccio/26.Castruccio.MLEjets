import GaussianLean.Traces.DesignRates

/-!
# `gd-thm:bound`(c) and `gd-cor:rates`(c), uniformly over a family of spectral densities

The constants of `gd-thm:bound` and `gd-cor:rates`(c) depend on the spectral density `F` only through `C_F`, `M`
(`ass:f`(i)) and the function `δ_R` of `ass:f`(ii) (proof of `gd-cor:minimax`), and on the integrand `G` only through
`A`, `ρ₀` and a bound on `∫_{|ω|<ρ} G`. For a family `F i`, `G i` (`i : ι`) sharing these:

* `christDens_le_far_unif`: `k_T F_i ≤ (1+ε)|D̄|(2π)^{-d}` on `{|ω| ≥ ρ}`, `ρ` the same for all `i`;
* `gdhs_c_christ_eps_unif`, `design_rate_bound_unif`: `gd-thm:bound`(c) with `c_ε`, constants uniform in `i`;
* `design_rate_eq_unif`: the measure form of `gd-cor:rates`(c) with `N` uniform in `i`, for `G_i ≤ G*` with
  `G* ≤ A|ω|^{-d}` on `{|ω| ≥ 1}` and `∫_{|ω|<1}G* < ∞`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Christoffel

open MeasureTheory Set Module Metric Filter
open scoped ENNReal Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `ass:f`(ii) uniformly over a family: one `ρ(R, η)` for every member. -/
def SlowUnif {ι : Type*} (F : ι → V → ℝ) : Prop :=
  ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ i, ∀ ω, ρ ≤ ‖ω‖ → ∀ ζ, ‖ζ‖ ≤ R → F i ω ≤ (1 + η) * F i (ω - ζ)

/-- `gd-lem:christ`(2) uniformly: `k_T F_i ≤ (1+ε)|D̄|(2π)^{-d}` for `|ω| ≥ ρ`, `ρ` not depending on `i`. -/
theorem christDens_le_far_unif {ι : Type*} {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : ι → V → ℝ) (hF : ∀ i x, 0 < F i x)
    (hFm : ∀ i, Measurable (F i)) (hratio : ∀ i ω ζ, F i ω ≤ CF * (1 + ‖ζ‖) ^ M * F i (ω - ζ))
    (hslow : SlowUnif F) :
    ∀ ε > 0, ∃ ρ : ℝ, ∀ i, ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ ω, ρ ≤ ‖ω‖ →
      christDens (F i) T ω ≤ ENNReal.ofReal ((1 + ε) * ((volume (closure D)).toReal / (2 * π) ^ finrank ℝ V)) := by
  intro ε hε
  obtain ⟨R, η, -, hη, h⟩ := christoffel_sharp hD hD0 CF M hCF ε hε
  obtain ⟨ρ, hρ⟩ := hslow R η hη
  exact ⟨ρ, fun i T hT ω hω => christDens_le_of fun a ha =>
    h (F i) (hF i) (hFm i) (hratio i) ω (hρ i ω hω) T hT a 1 zero_le_one ha⟩

/-- `gd-thm:bound`(c) with `c_ε`, constants uniform over the family. -/
theorem gdhs_c_christ_eps_unif {ι : Type*} [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : ι → V → ℝ) (hF : ∀ i x, 0 < F i x)
    (hFm : ∀ i, Measurable (F i)) (hratio : ∀ i ω ζ, F i ω ≤ CF * (1 + ‖ζ‖) ^ M * F i (ω - ζ))
    (hslow : SlowUnif F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C₀ ρ₀ : ℝ), 0 ≤ C₀ ∧ ∀ i, ∀ ρ, ρ₀ ≤ ρ → ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ (G : V → ℝ≥0∞), Measurable G →
      ∀ (n Vol : ℝ≥0∞), n ≠ ∞ → ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens (F i) T x) →
        ∫⁻ x, k x ≤ n → n / ENNReal.ofReal (cEps D ε) ≤ Vol →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤
        ENNReal.ofReal C₀ * (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) +
          ENNReal.ofReal (cEps D ε) * bathtubSup volume {x : V | ρ ≤ ‖x‖} G Vol := by
  obtain ⟨C₀, hC₀, h1⟩ := christDens_le hD CF M hCF
  obtain ⟨ρ₀, hρ₀⟩ := christDens_le_far_unif hD hD0 CF M hCF F hF hFm hratio hslow ε hε
  refine ⟨C₀, ρ₀, hC₀, fun i ρ hρ T hT G hG n Vol hn k hk hkc hmass hV => ?_⟩
  exact GaussianLean.gdhs_c volume _ G hk hG _ _ n Vol
    (ENNReal.ofReal_pos.2 (cEps_pos hD0 hε.le)).ne' ENNReal.ofReal_ne_top hn
    (fun x => (hkc x).trans (h1 (F i) (hF i) (hFm i) (hratio i) T hT x))
    (fun x hx => (hkc x).trans (hρ₀ i T hT x (hρ.trans hx))) hmass hV

/-- `design_rate_bound`, constants uniform over the family. -/
theorem design_rate_bound_unif {ι : Type*} [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : ι → V → ℝ) (hF : ∀ i x, 0 < F i x)
    (hFm : ∀ i, Measurable (F i)) (hratio : ∀ i ω ζ, F i ω ≤ CF * (1 + ‖ζ‖) ^ M * F i (ω - ζ))
    (hslow : SlowUnif F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (C₀ ρ₀ : ℝ), 0 ≤ C₀ ∧ ∀ i, ∀ ρ, ρ₀ ≤ ρ → 0 < ρ → ∀ (A γ : ℝ), 0 ≤ A → 0 ≤ γ → ∀ (G : V → ℝ≥0∞), Measurable G →
      (∀ x : V, ρ ≤ ‖x‖ → G x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ))) →
      ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) → ∀ n : ℝ, 0 ≤ n → ∀ k : V → ℝ≥0∞, Measurable k →
        (∀ x, k x ≤ christDens (F i) T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G x ∂(volume.withDensity k) ≤
        ENNReal.ofReal C₀ * (∫⁻ x in {x : V | ‖x‖ < ρ}, G x) +
          ENNReal.ofReal (cEps D ε * (A * ∫ x in (GaussianLean.annulus ρ (rateRadius (V := V) (cEps D ε) n ρ) : Set V),
            ‖x‖ ^ (-2 * γ))) := by
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := gdhs_c_christ_eps_unif hD hD0 CF M hCF F hF hFm hratio hslow ε hε
  refine ⟨C₀, ρ₀, hC₀, fun i ρ hρ₀ hρ A γ hA hγ G hG hGb T hT n hn k hk hkc hmass => ?_⟩
  have hc := cEps_pos hD0 hε.le
  set c := cEps D ε
  have hB : 0 < volume.real (ball (0 : V) 1) := ball_real_pos
  set R := rateRadius (V := V) c n ρ
  have hρR : ρ ≤ R := le_rateRadius hc hn hρ.le
  have hVol : ENNReal.ofReal n / ENNReal.ofReal c ≤ volume (GaussianLean.annulus ρ R : Set V) := by
    rw [measure_annulus volume hρ.le hρR, rateRadius_pow hc hn hρ.le, add_sub_cancel_right,
      ← ENNReal.ofReal_div_of_pos hc, ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    field_simp
  refine (h i ρ hρ₀ T hT G hG (ENNReal.ofReal n) _ ENNReal.ofReal_ne_top k hk hkc hmass le_rfl).trans ?_
  gcongr
  rw [ENNReal.ofReal_mul hc.le]
  gcongr
  exact bathtubSup_le_annulus volume hρ hρR hA hγ hGb hVol

/-- **`gd-cor:rates`(c), measure form, uniform over a family**: for `F_i` with common `C_F`, `M`, `δ_R`, and
`G_i ≤ G*` with `G* ≤ A|ω|^{-d}` on `{|ω| ≥ 1}`, `∫_{|ω|<1}G* < ∞`: every `K' > |D̄|(2π)^{-d}A|B₁|` has one `N`
with `∫ G_i dμ_T ≤ K' log n` for all `i`, all `n ≥ N` and all designs `T ⊆ D` of mass `≤ n`. -/
theorem design_rate_eq_unif {ι : Type*} [Nontrivial V] {D : Set V} (hD : Bornology.IsBounded D)
    (hD0 : 0 < (volume (closure D)).toReal) (CF M : ℝ) (hCF : 0 ≤ CF) (F : ι → V → ℝ) (hF : ∀ i x, 0 < F i x)
    (hFm : ∀ i, Measurable (F i)) (hratio : ∀ i ω ζ, F i ω ≤ CF * (1 + ‖ζ‖) ^ M * F i (ω - ζ))
    (hslow : SlowUnif F) {A : ℝ} (hA : 0 ≤ A) {Gs : V → ℝ≥0∞}
    (hG : ∀ x : V, 1 ≤ ‖x‖ → Gs x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-(finrank ℝ V : ℝ))))
    (h1 : ∫⁻ x in {x : V | ‖x‖ < 1}, Gs x ≠ ∞) (G : ι → V → ℝ≥0∞) (hGm : ∀ i, Measurable (G i))
    (hGs : ∀ i x, G i x ≤ Gs x) (K' : ℝ)
    (hK' : (volume (closure D)).toReal / (2 * π) ^ finrank ℝ V * A * volume.real (ball (0 : V) 1) < K') :
    ∃ N : ℝ, ∀ i, ∀ n : ℝ, N ≤ n → ∀ (T : Finset V), (∀ t ∈ T, t ∈ D) →
      ∀ k : V → ℝ≥0∞, Measurable k → (∀ x, k x ≤ christDens (F i) T x) → ∫⁻ x, k x ≤ ENNReal.ofReal n →
      ∫⁻ x, G i x ∂(volume.withDensity k) ≤ ENNReal.ofReal (K' * Real.log n) := by
  set d : ℝ := (finrank ℝ V : ℝ)
  have hd0 : 0 < d := Nat.cast_pos.2 finrank_pos
  have hB := ball_real_pos (V := V)
  set B₁ := volume.real (ball (0 : V) 1)
  set γ := d / 2
  have hγ0 : 0 ≤ γ := by positivity
  have hγd : -2 * γ = -d := by simp only [γ]; ring
  have hG' : ∀ x : V, 1 ≤ ‖x‖ → Gs x ≤ ENNReal.ofReal (A * ‖x‖ ^ (-2 * γ)) := by rw [hγd]; exact hG
  set g : ℝ → ℝ := fun t => cEps D t * A * B₁
  have hg : ContinuousAt g 0 := by
    have hc : Continuous fun t : ℝ => cEps D t := by unfold cEps; fun_prop
    exact (hc.mul continuous_const).mul continuous_const |>.continuousAt
  have hg0 : g 0 < K' := by simpa [g, cEps] using hK'
  obtain ⟨t, ht, hgt⟩ := exists_pos_lt_of_continuousAt hg hg0
  obtain ⟨C₀, ρ₀, hC₀, h⟩ := design_rate_bound_unif hD hD0 CF M hCF F hF hFm hratio hslow t ht
  set ρ := max ρ₀ 1
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ : 0 < ρ := by linarith
  set c := cEps D t
  have hc := cEps_pos hD0 ht.le (D := D)
  set L := ∫⁻ x in {x : V | ‖x‖ < ρ}, Gs x
  have hL : L ≠ ∞ := lintegral_lt_norm_ne_top hγ0 hG' h1 ρ
  set Bd : ℝ → ℝ := fun n => C₀ * L.toReal + c * A * (d * B₁) * Real.log ((1 / (c * B₁) * n + ρ ^ finrank ℝ V) ^ (1 / d))
  have hlim : Tendsto (fun n => Bd n / Real.log n) atTop (nhds (g t)) := by
    have h1 := tendsto_const_nhds (x := C₀ * L.toReal) |>.div_atTop Real.tendsto_log_atTop
    have h2 := tendsto_log_root_div_log (c := 1 / (c * B₁)) (b := ρ ^ finrank ℝ V) (by positivity) (by positivity) hd0
    have h3 := h1.add (h2.const_mul (c * A * (d * B₁)))
    rw [zero_add, show c * A * (d * B₁) * (1 / d) = g t by simp only [g, c]; field_simp] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp only [Bd]
    rw [add_div]
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_mul_of_tendsto_div hlim hgt
    ((eventually_gt_atTop 1).mono fun n hn => Real.log_pos hn))
  refine ⟨max N 0, fun i n hn T hT k hk hkc hmass => ?_⟩
  have hn0 : 0 ≤ n := (le_max_right _ _).trans hn
  have hLi : ∫⁻ x in {x : V | ‖x‖ < ρ}, G i x ≤ L := lintegral_mono fun x => hGs i x
  refine (h i ρ (le_max_left _ _) hρ A γ hA hγ0 (G i) (hGm i)
    (fun x hx => (hGs i x).trans (hG' x (hρ1.trans hx))) T hT n hn0 k hk hkc hmass).trans ?_
  refine le_trans (add_le_add_left (mul_le_mul' le_rfl hLi) _) ?_
  rw [ofReal_bound_aux hC₀ hL (mul_nonneg hc.le (mul_nonneg hA (setIntegral_nonneg
    (GaussianLean.measurableSet_annulus _ _) fun x _ => by positivity)))]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hN n ((le_max_left _ _).trans hn)))
  simp only [Bd]
  refine add_le_add le_rfl ?_
  have hR := le_rateRadius (V := V) hc hn0 hρ.le
  rw [hγd, GaussianLean.integral_annulus_inv_dim volume hρ hR]
  have hR0 : 0 < rateRadius (V := V) c n ρ := hρ.trans_le hR
  have hlog : Real.log (rateRadius (V := V) c n ρ / ρ) ≤ Real.log ((1 / (c * B₁) * n + ρ ^ finrank ℝ V) ^ (1 / d)) := by
    rw [Real.log_div hR0.ne' hρ.ne']
    have : Real.log (rateRadius (V := V) c n ρ) = Real.log ((1 / (c * B₁) * n + ρ ^ finrank ℝ V) ^ (1 / d)) := by
      unfold rateRadius; congr 2 <;> [ring; ring]
    have := Real.log_nonneg hρ1
    linarith
  have : 0 ≤ c * A * (d * B₁) := by positivity
  calc c * (A * (d * B₁ * Real.log (rateRadius (V := V) c n ρ / ρ)))
      = c * A * (d * B₁) * Real.log (rateRadius (V := V) c n ρ / ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog this

end GaussianLean.Christoffel
