import MLEJets.RatesUnif
import GaussianLean.Traces.DesignRatesUnif_56b

/-!
# `gd-cor:rates`(a), (b), uniformly over a family of densities

"If these bounds hold uniformly on a neighbourhood" (`gd-cor:rates`(a)) and the second sentence of `gd-cor:minimax`: for a
family `(f_i, s_i)` satisfying `ass:tr-density` with the same `C_f`, `M_f`, `δ_R`, a common bound on `∫_{|ω|<ρ₀}s_i²` and
`s_i² ≤ A|ω|^{-2γ}` on `{|ω| ≥ ρ₀}`, one constant `C` bounds `vᵀI_T(f_i)v` (`γ > d/2`), `vᵀI_T(f_i)v/n^{1-2γ/d}` (`γ < d/2`).
-/

namespace MLEJets.Partials19c

open MeasureTheory Set Module Metric Filter GaussianLean GaussianLean.Christoffel
open scoped ENNReal Real Classical

variable {d : ℕ} [Nontrivial (Freq d)]

/-- The common dominating function `1_{|ω|≥ρ₀} A|ω|^{-2γ}`. -/
lemma sqAbove_dom_56b {A γ ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀) :
    ∃ G : Freq d → ℝ≥0∞, Measurable G ∧ (∀ ω : Freq d, 1 ≤ ‖ω‖ → G ω ≤ ENNReal.ofReal (A * ‖ω‖ ^ (-2 * γ))) ∧
      ∫⁻ ω in {ω : Freq d | ‖ω‖ < 1}, G ω ≠ ∞ ∧
      ∀ s : Freq d → ℝ, (∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ)) → ∀ ω, sqAbove ρ₀ s ω ≤ G ω := by
  set g : Freq d → ℝ := fun ω => √(A * ‖ω‖ ^ (-2 * γ))
  have hg2 : ∀ ω : Freq d, g ω ^ 2 = A * ‖ω‖ ^ (-2 * γ) := fun ω => Real.sq_sqrt (by positivity)
  have hgm : Measurable g := by fun_prop
  refine ⟨sqAbove ρ₀ g, measurable_sqAbove hgm ρ₀, sqAbove_le hA fun ω _ => (hg2 ω).le, sqAbove_low hρ₀,
    fun s hs ω => ?_⟩
  by_cases h : ρ₀ ≤ ‖ω‖
  · simp only [sqAbove, Set.indicator_of_mem (show ω ∈ {ω : Freq d | ρ₀ ≤ ‖ω‖} from h)]
    exact ENNReal.ofReal_le_ofReal (by rw [hg2]; exact hs ω h)
  · simp only [sqAbove, Set.indicator_of_notMem (show ω ∉ {ω : Freq d | ρ₀ ≤ ‖ω‖} from h)]
    exact le_rfl

variable {ι : Type*} {D : Set (Freq d)} {f s : ι → Freq d → ℝ} {CF M : ℝ}

/-- **`gd-cor:rates`(a), uniformly over a family.** -/
theorem gd_cor_rates_a_unif_56b (H : ∀ i, RatesPaper D (f i) (s i) CF M) (hD : Bornology.IsBounded D)
    (hvol : 0 < (volume (closure D)).toReal) (hCF : 0 ≤ CF) (hslow : SlowUnif f)
    {A γ ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀) (hγ : (finrank ℝ (Freq d) : ℝ) < 2 * γ)
    (hs : ∀ i, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s i ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ))
    {Lb : ℝ} (hLb : ∀ i, (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal ≤ Lb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ {n : ℕ} (x : Fin n → Freq d), Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x (f i) (s i) ≤ C := by
  obtain ⟨G, hGm, hG, hG1, hdom⟩ := sqAbove_dom_56b (d := d) (γ := γ) hA hρ₀
  obtain ⟨C, hC⟩ := design_rate_gt_unif_56b hD hvol CF M hCF f (fun i => (H i).pos) (fun i => (H i).fm)
    (fun i => (H i).ratio) hslow hA hγ hGm hG hG1
  obtain ⟨C₀, hC₀, hsp⟩ := design_split_unif (M := M) hD hCF
  refine ⟨|C| / 2 + C₀ * max Lb 0 / 2, by positivity, fun i {n} x hx hxD => ?_⟩
  have HR := (H i).toRatesHyp
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design x hx hxD
  have hLi : (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal ≤ max Lb 0 :=
    (hLb i).trans (le_max_left _ _)
  have hsp' := (hsp (H i) ρ₀ x hx hxD).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (show C₀ * (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal / 2 ≤ C₀ * max Lb 0 / 2 by gcongr)))
  exact le_of_ofReal_split (abs_nonneg C) (by positivity) hsp'
    ((lintegral_mono (hdom _ (hs i))).trans ((hC i _ hT _ (Nat.cast_nonneg _) _ hkm (HR.christ x hx hxD) hmass).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self C))))

/-- **`gd-cor:rates`(b), uniformly over a family.** -/
theorem gd_cor_rates_b_unif_56b (H : ∀ i, RatesPaper D (f i) (s i) CF M) (hD : Bornology.IsBounded D)
    (hvol : 0 < (volume (closure D)).toReal) (hCF : 0 ≤ CF) (hslow : SlowUnif f)
    {A γ ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀) (hγ0 : 0 ≤ γ) (hγ : 2 * γ < finrank ℝ (Freq d))
    (hs : ∀ i, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s i ω ^ 2 ≤ A * ‖ω‖ ^ (-2 * γ))
    {Lb : ℝ} (hLb : ∀ i, (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal ≤ Lb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ {n : ℕ} (x : Fin n → Freq d), 1 ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x (f i) (s i) ≤ C * (n : ℝ) ^ (1 - 2 * γ / finrank ℝ (Freq d)) := by
  obtain ⟨G, hGm, hG, hG1, hdom⟩ := sqAbove_dom_56b (d := d) (γ := γ) hA hρ₀
  obtain ⟨C, hC⟩ := design_rate_lt_unif_56b hD hvol CF M hCF f (fun i => (H i).pos) (fun i => (H i).fm)
    (fun i => (H i).ratio) hslow hA hγ0 hγ hGm hG hG1
  obtain ⟨C₀, hC₀, hsp⟩ := design_split_unif (M := M) hD hCF
  set C₁ := C₀ * max Lb 0 / 2
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨|C| / 2 + C₁, by positivity, fun i {n} x hn hx hxD => ?_⟩
  have HR := (H i).toRatesHyp
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design x hx hxD
  have hLi : (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal ≤ max Lb 0 :=
    (hLb i).trans (le_max_left _ _)
  have hsp' := (hsp (H i) ρ₀ x hx hxD).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (show C₀ * (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal / 2 ≤ C₁ by
      simp only [C₁]; gcongr)))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (finrank ℝ (Freq d) : ℝ) := Nat.cast_pos.2 finrank_pos
  have hp0 : 0 ≤ 1 - 2 * γ / finrank ℝ (Freq d) := by
    rw [sub_nonneg, div_le_one hd]; linarith
  have hp : 1 ≤ (n : ℝ) ^ (1 - 2 * γ / finrank ℝ (Freq d)) := Real.one_le_rpow hn1 hp0
  have := le_of_ofReal_split (mul_nonneg (abs_nonneg C) (by positivity)) hC₁ hsp'
    ((lintegral_mono (hdom _ (hs i))).trans ((hC i _ hT _ hn1 _ hkm (HR.christ x hx hxD) hmass).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))))
  nlinarith [abs_nonneg C]

end MLEJets.Partials19c
