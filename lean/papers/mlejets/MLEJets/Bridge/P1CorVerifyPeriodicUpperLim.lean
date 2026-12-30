import MLEJets.Bridge.P1CorVerifyPeriodicUpperInfo

/-!
# `cor:verify`(b), periodic designs, part 12: `limsup Δ_h(I_h - Ĩ^per_h)Δ_h ≤ 0`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, end of the *upper bound* (l.464-466): "with `v = Δ_hu`,
`limsup Δ_h(I_h - Ĩ^per_h)Δ_h ≤ 0` as quadratic forms", the frequencies `|ω| < ρ` contributing
`≤ Cρ^d max_aΔ_{h,aa}²|u|² → 0`.

Paper-specific (`P1ScoreFamily`):
* `isBounded_ballR`, `mbar_le`: `m̄_v ≤ Σ_a|v_a|` (`w_γ ≤ 1`);
* `excl_ball_le`: `∫_{B(0,ρ)∩C_{h,Λ}}(C_ℓm̄_v)² ≤ (C_ℓΣ_a|v_a|)²|B(0,ρ)|`;
* **`upper_limsup`**: for periodic designs `T_{h_n}` (distinct points in a bounded `D`) with `h_n → 0` and any
  norming `Δ_n → 0`, for every `u` and `ε > 0`, eventually
  `(Δ_nu)ᵀI_n(Δ_nu) ≤ (1+ε)(Δ_nu)ᵀĨ^per_{h_n}(Δ_nu) + ε`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic Module
open scoped ENNReal ComplexOrder

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NormedSpace ℝ N] in
lemma isBounded_ballR (ρ : ℝ) :
    Bornology.IsBounded {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := ρ)).subset fun ω hω => ?_
  have hω : ‖(WithLp.toLp 2 ω : E)‖ < ρ := hω
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (le_of_lt hω))).2 fun i => ?_
  have := PiLp.norm_apply_le (WithLp.toLp 2 ω : E) i
  exact this.trans (le_of_lt hω)

lemma mbar_le (v : Fin q → ℝ) (ω : Fin d → ℝ) : P.mbar v ω ≤ ∑ a, |v a| := by
  unfold mbar
  exact Finset.sum_le_sum fun a _ =>
    mul_le_of_le_one_right (abs_nonneg _) (wN_le_one (P.γ_nonneg a) _)

lemma mbar_nonneg (v : Fin q → ℝ) (ω : Fin d → ℝ) : 0 ≤ P.mbar v ω := by
  unfold mbar
  exact Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (by unfold wN; positivity)

/-- `∫_{B(0,ρ)∩C}(C_ℓm̄_v)² ≤ (C_ℓΣ_a|v_a|)²|B(0,ρ)|`. -/
lemma excl_ball_le (C : Set (Fin d → ℝ)) (v : Fin q → ℝ) (ρ : ℝ) :
    ∫ ω in {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} ∩ C, (P.Cℓ * P.mbar v ω) ^ 2 ≤
      (P.Cℓ * ∑ a, |v a|) ^ 2 * volume.real {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ} := by
  set A := {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ}
  have hAf : volume A < ∞ := (isBounded_ballR ρ).measure_lt_top
  have hb : ∀ ω ∈ A ∩ C, ‖(P.Cℓ * P.mbar v ω) ^ 2‖ ≤ (P.Cℓ * ∑ a, |v a|) ^ 2 := fun ω _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg P.Cℓ_nonneg (P.mbar_nonneg v ω))
      (mul_le_mul_of_nonneg_left (P.mbar_le v ω) P.Cℓ_nonneg) 2
  refine (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((norm_setIntegral_le_of_norm_le_const ((measure_mono inter_subset_left).trans_lt hAf) hb).trans ?_))
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hAf.ne) (sq_nonneg _)

/-- **`limsup Δ_n(I_n - Ĩ^per_{h_n})Δ_n ≤ 0`** (the upper half of the information part of `thm:gdperiodic`): for
designs `x_n` made of distinct points `h_n(x_{r_j} + Bλ_j) ∈ D` of the periodic design, `h_n → 0`, and any norming
`Δ_n → 0`, for every `u` and `ε > 0`, eventually `(Δ_nu)ᵀI_n(Δ_nu) ≤ (1+ε)(Δ_nu)ᵀĨ^per_{h_n}(Δ_nu) + ε`. -/
theorem upper_limsup (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E} (hDb : Bornology.IsBounded Dd)
    (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd) (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (u : Fin q → ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∑ a, ∑ b, (Δ n a * u a) * (Δ n b * u b) * P.Iθ K x hx n a b ≤
      (1 + ε) * ∑ a, ∑ b, (Δ n a * u a) * (Δ n b * u b) *
        Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b + ε := by
  intro ε hε
  obtain ⟨C₀, hC₀, H⟩ := P.upper_half_Iθ Pat hD hDb hD0 hslow
  obtain ⟨ρ, R, hR, H'⟩ := H ε hε
  set V := volume.real {ω : Fin d → ℝ | ‖(WithLp.toLp 2 ω : E)‖ < ρ}
  have hF := frob_pos Pat.Bᵀ
  have e1 : ∀ᶠ n in atTop, h n ≤ 1 := hh0.eventually (Iic_mem_nhds one_pos)
  have e2 : ∀ᶠ n in atTop, h n * √(frob Pat.Bᵀ) < π / (R + 1) := by
    have := hh0.mul_const (√(frob Pat.Bᵀ))
    rw [zero_mul] at this
    exact this.eventually (Iio_mem_nhds (by positivity))
  have hlim : Tendsto (fun n => C₀ * p / 2 * ((P.Cℓ * ∑ a, |Δ n a * u a|) ^ 2 * V)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ∑ a, |Δ n a * u a|) atTop (𝓝 (∑ a : Fin q, |(0 : ℝ) * u a|)) :=
      tendsto_finsetSum _ fun a _ => ((hΔ a).mul_const (u a)).abs
    simp only [zero_mul, abs_zero, Finset.sum_const_zero] at hs
    have := ((hs.const_mul P.Cℓ).pow 2).mul_const V |>.const_mul (C₀ * p / 2)
    simpa using this
  have e3 := hlim.eventually (Iio_mem_nhds hε)
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  have hRh : R < π / (h n * √(frob Pat.Bᵀ)) := by
    have ht : 0 < h n * √(frob Pat.Bᵀ) := by have := hh n; positivity
    rw [lt_div_iff₀ ht]
    rw [lt_div_iff₀ (by linarith)] at h2
    nlinarith
  have hmain := H' (h n) (hh n) h1 hRh K x hx n (r n) (lam n) (hxe n) (hxD n) (fun a => Δ n a * u a)
  have hex := P.excl_ball_le (Pat.cell (h n)) (fun a => Δ n a * u a) ρ
  have hc : 0 ≤ C₀ * p / 2 := by positivity
  have h3' : C₀ * p / 2 * ((P.Cℓ * ∑ a, |Δ n a * u a|) ^ 2 * V) < ε := h3
  nlinarith [mul_le_mul_of_nonneg_left hex hc]

/-- **The `p = 2` witness of the upper half**: for the pattern `ex2` (`Λ = 2ℤ`, offsets `0, 1`, `d = 1`), the
conclusion of `upper_limsup` holds (offsets distinct modulo `Λ`, `ex2_distinct`). -/
theorem ex2_upper_limsup (P : P1ScoreFamily q N 1) {Dd : Set (EuclideanSpace ℝ (Fin 1))}
    (hDb : Bornology.IsBounded Dd) (hD0 : 0 < (volume (closure Dd)).toReal)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin 1), ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin 1)) (hx : ∀ n, Function.Injective (x n))
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin 2)
    (lam : ∀ n, Fin (K n) → Fin 1 → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (ex2.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd) (Δ : ℕ → Fin q → ℝ) (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (u : Fin q → ℝ) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∑ a, ∑ b, (Δ n a * u a) * (Δ n b * u b) * P.Iθ K x hx n a b ≤
      (1 + ε) * ∑ a, ∑ b, (Δ n a * u a) * (Δ n b * u b) *
        ex2.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b + ε :=
  P.upper_limsup ex2 ex2_distinct hDb hD0 hslow K x hx h hh hh0 r lam hxe hxD Δ hΔ u

end MLEJets.Bridge.P1ScoreFamily
