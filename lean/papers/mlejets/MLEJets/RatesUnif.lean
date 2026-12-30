import MLEJets.RatesPaper
import GaussianLean.Traces.DesignRatesUnif

/-!
# `gd-cor:rates`(c) uniformly over a family of densities (the step of the proof of `gd-cor:minimax`)

"The constants in `gd-thm:bound` and `gd-cor:rates`(c) depend on `f` only through `C_f`, `M_f`, `δ_R`,
`∫_{|ω|<ρ₀}s²` and `A`" (proof of `gd-cor:minimax`). For a family `(f_i, s_i)` satisfying `ass:tr-density` with the
same `C_f`, `M_f`, the same `δ_R` (`SlowUnif`), a common bound on `∫_{|ω|<ρ₀}s_i²` and `s_i² ≤ A|ω|^{-d}` on
`{|ω| ≥ ρ₀}`:

* `design_split_unif`: the split bound of `design_split` with `C₀` depending only on `D`, `C_f`, `M_f`;
* `gd_cor_rates_c_unif`: every `K' > |D̄|A|S^{d-1}|/{2d(2π)^d}` has one `N` with `v^⊤I_T(f_i)v ≤ K' log n` for all
  `i`, `n ≥ N` and designs of `n` distinct points of `D`.
-/

namespace MLEJets.Partials19c

open MeasureTheory Set Module Metric Filter GaussianLean GaussianLean.Christoffel
open scoped ENNReal Real Classical

variable {d : ℕ} [Nontrivial (Freq d)]

/-- `design_split` with the constant `C₀` of `k_T f ≤ C₀` uniform over all densities with the same `C_f`, `M_f`. -/
theorem design_split_unif {D : Set (Freq d)} (hD : Bornology.IsBounded D) {CF M : ℝ} (hCF : 0 ≤ CF) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {f s : Freq d → ℝ}, RatesPaper D f s CF M → ∀ (ρ₀ : ℝ) {n : ℕ} (x : Fin n → Freq d),
      Function.Injective x → (∀ j, x j ∈ D) →
      ENNReal.ofReal (designInfo x f s) ≤ 2⁻¹ * ∫⁻ ω, sqAbove ρ₀ s ω
          ∂(volume.withDensity fun ω => ENNReal.ofReal (gramDens volume x f ω)) +
        ENNReal.ofReal (C₀ * (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s ω ^ 2)).toReal / 2) := by
  obtain ⟨C₀, hC₀, hch⟩ := christDens_le hD CF M hCF
  refine ⟨C₀, hC₀, fun {f s} H ρ₀ n x hx hxD => ?_⟩
  have HR := H.toRatesHyp
  set S := {ω : Freq d | ‖ω‖ < ρ₀}
  have hS : MeasurableSet S := measurableSet_lt measurable_norm measurable_const
  set L := ∫⁻ ω in S, ENNReal.ofReal (s ω ^ 2)
  have hL : L ≠ ∞ := H.low_ball ρ₀
  obtain ⟨hT, hkm, hmass, hI⟩ := HR.design x hx hxD
  set k := fun ω => ENNReal.ofReal (gramDens volume x f ω)
  set G := fun ω => ENNReal.ofReal (s ω ^ 2)
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp (H.sm.pow_const 2)
  have hcompl : Sᶜ = {ω : Freq d | ρ₀ ≤ ‖ω‖} := by ext ω; simp [S]
  have hsplit : G = S.indicator G + sqAbove ρ₀ s := by
    funext ω; simp only [Pi.add_apply, sqAbove, ← hcompl]; exact (Set.indicator_self_add_compl_apply S G ω).symm
  have hk : ∀ ω, k ω ≤ ENNReal.ofReal C₀ := fun ω => (HR.christ x hx hxD ω).trans (hch f H.pos H.fm H.ratio _
    hT ω)
  have hlow : ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) ≤ ENNReal.ofReal C₀ * L := by
    refine (lintegral_withDensity_le_lintegral_mul volume hkm _).trans ?_
    calc ∫⁻ ω, (k * S.indicator G) ω ≤ ∫⁻ ω, ENNReal.ofReal C₀ * S.indicator G ω :=
          lintegral_mono fun ω => by simp only [Pi.mul_apply]; gcongr; exact hk ω
      _ = ENNReal.ofReal C₀ * L := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hS]
  have hsum : ∫⁻ ω, G ω ∂(volume.withDensity k) =
      ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) + ∫⁻ ω, sqAbove ρ₀ s ω ∂(volume.withDensity k) := by
    conv_lhs => rw [hsplit]
    exact lintegral_add_left (hGm.indicator hS) _
  refine hI.trans ?_
  rw [hsum, mul_add]
  have e : 2⁻¹ * (ENNReal.ofReal C₀ * L) = ENNReal.ofReal (C₀ * L.toReal / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_mul hC₀, ENNReal.ofReal_toReal hL, ENNReal.ofReal_ofNat,
      ENNReal.div_eq_inv_mul]
  calc 2⁻¹ * ∫⁻ ω, S.indicator G ω ∂(volume.withDensity k) + 2⁻¹ * ∫⁻ ω, sqAbove ρ₀ s ω ∂(volume.withDensity k)
      ≤ 2⁻¹ * (ENNReal.ofReal C₀ * L) + 2⁻¹ * ∫⁻ ω, sqAbove ρ₀ s ω ∂(volume.withDensity k) := by gcongr
    _ = _ := by rw [e, add_comm]

/-- **`gd-cor:rates`(c), uniformly over a family** (the bound used in the proof of `gd-cor:minimax`): for
`(f_i, s_i)` with `RatesPaper D f_i s_i C_F M`, a common `δ_R` (`SlowUnif f`), `s_i² ≤ A|ω|^{-d}` on `{|ω| ≥ ρ₀}`
(`ρ₀ ≥ 1`) and `∫_{|ω|<ρ₀}s_i² ≤ L_b`, every `K' > |D̄|A|S^{d-1}|/{2d(2π)^d}` has one `N` with
`designInfo x f_i s_i ≤ K' log n` for all `i`, all `n ≥ N` and all designs of `n` distinct points of `D`. -/
theorem gd_cor_rates_c_unif {ι : Type*} {D : Set (Freq d)} {f s : ι → Freq d → ℝ} {CF M : ℝ}
    (H : ∀ i, RatesPaper D (f i) (s i) CF M) (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (hCF : 0 ≤ CF) (hslow : SlowUnif f)
    {A ρ₀ : ℝ} (hA : 0 ≤ A) (hρ₀ : 1 ≤ ρ₀)
    (hs : ∀ i, ∀ ω : Freq d, ρ₀ ≤ ‖ω‖ → s i ω ^ 2 ≤ A * ‖ω‖ ^ (-(finrank ℝ (Freq d) : ℝ)))
    {Lb : ℝ} (hLb : ∀ i, (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal ≤ Lb) (K' : ℝ)
    (hK' : (volume (closure D)).toReal * A * (finrank ℝ (Freq d) * volume.real (ball (0 : Freq d) 1)) /
        (2 * finrank ℝ (Freq d) * (2 * π) ^ finrank ℝ (Freq d)) < K') :
    ∃ N : ℕ, ∀ i, ∀ {n : ℕ} (x : Fin n → Freq d), N ≤ n → Function.Injective x → (∀ j, x j ∈ D) →
      designInfo x (f i) (s i) ≤ K' * Real.log n := by
  set dd := finrank ℝ (Freq d)
  set K0 := (volume (closure D)).toReal * A * (dd * volume.real (ball (0 : Freq d) 1)) /
        (2 * dd * (2 * π) ^ dd)
  set Km := (K0 + K') / 2
  have hKm1 : K0 < Km := by simp only [Km]; linarith
  have hKm2 : Km < K' := by simp only [Km]; linarith
  have hP : 0 < (2 * π) ^ dd := by positivity
  have hd : 0 < (dd : ℝ) := Nat.cast_pos.2 finrank_pos
  have hK2 : (volume (closure D)).toReal / (2 * π) ^ dd * A * volume.real (ball (0 : Freq d) 1) < 2 * Km := by
    have e : (volume (closure D)).toReal / (2 * π) ^ dd * A * volume.real (ball (0 : Freq d) 1) = 2 * K0 := by
      simp only [K0]; field_simp
    rw [e]; linarith
  -- the common dominating function `1_{|ω|≥ρ₀} A|ω|^{-d}`
  set g : Freq d → ℝ := fun ω => √(A * ‖ω‖ ^ (-(dd : ℝ)))
  have hg2 : ∀ ω : Freq d, g ω ^ 2 = A * ‖ω‖ ^ (-(dd : ℝ)) := fun ω => Real.sq_sqrt (by positivity)
  have hGs : ∀ ω : Freq d, 1 ≤ ‖ω‖ → sqAbove ρ₀ g ω ≤ ENNReal.ofReal (A * ‖ω‖ ^ (-(dd : ℝ))) := by
    have := sqAbove_le (s := g) (ρ₀ := ρ₀) (γ := (dd : ℝ) / 2) hA (fun ω _ => by
      rw [hg2, show -2 * ((dd : ℝ) / 2) = -(dd : ℝ) by ring])
    intro ω hω; have h := this ω hω; rwa [show -2 * ((dd : ℝ) / 2) = -(dd : ℝ) by ring] at h
  have hdom : ∀ i ω, sqAbove ρ₀ (s i) ω ≤ sqAbove ρ₀ g ω := by
    intro i ω
    by_cases h : ρ₀ ≤ ‖ω‖
    · simp only [sqAbove, Set.indicator_of_mem (show ω ∈ {ω : Freq d | ρ₀ ≤ ‖ω‖} from h)]
      exact ENNReal.ofReal_le_ofReal (by rw [hg2]; exact hs i ω h)
    · simp only [sqAbove, Set.indicator_of_notMem (show ω ∉ {ω : Freq d | ρ₀ ≤ ‖ω‖} from h)]
      exact le_rfl
  obtain ⟨N, hN⟩ := design_rate_eq_unif hD hvol CF M hCF f (fun i => (H i).pos) (fun i => (H i).fm)
    (fun i => (H i).ratio) hslow hA hGs (sqAbove_low hρ₀) (fun i => sqAbove ρ₀ (s i))
    (fun i => measurable_sqAbove (H i).sm ρ₀) hdom (2 * Km) hK2
  obtain ⟨C₀, hC₀, hsp⟩ := design_split_unif (M := M) hD hCF
  set C₁ := C₀ * max Lb 0 / 2
  have hC₁ : 0 ≤ C₁ := by positivity
  have hK0 : 0 ≤ K0 := by have := ball_real_pos (V := Freq d); positivity
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually_ge_atTop (C₁ / (K' - Km)))
  refine ⟨max ⌈N⌉₊ (max ⌈N2⌉₊ 1), fun i {n} x hn hx hxD => ?_⟩
  have HR := (H i).toRatesHyp
  obtain ⟨hT, hkm, hmass, -⟩ := HR.design x hx hxD
  have hNn : N ≤ (n : ℝ) := (Nat.le_ceil N).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hN2n : N2 ≤ (n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hLi : (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal ≤ max Lb 0 :=
    (hLb i).trans (le_max_left _ _)
  have hsp' := (hsp (H i) ρ₀ x hx hxD).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
    (show C₀ * (∫⁻ ω in {ω : Freq d | ‖ω‖ < ρ₀}, ENNReal.ofReal (s i ω ^ 2)).toReal / 2 ≤ C₁ by
      simp only [C₁]; gcongr)))
  have h1 := le_of_ofReal_split (mul_nonneg (by linarith) hl) hC₁ hsp'
    (hN i n hNn _ hT _ hkm (HR.christ x hx hxD) hmass)
  have h2 := hN2 n hN2n
  rw [div_le_iff₀ (by linarith)] at h2
  nlinarith

end MLEJets.Partials19c
