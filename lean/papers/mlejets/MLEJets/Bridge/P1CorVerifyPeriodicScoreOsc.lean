import MLEJets.Bridge.P1CorVerifyPeriodicIntegralDiag

/-!
# `cor:verify`(b), periodic designs, part 57: the score oscillation `osc_R` from `ass:B`(B2)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.474): "`⟨S ũ_{k,j}, ũ_{k,j'}⟩ = 𝓑'(k)_{jj'} +
O(osc_R) + O(τ'_R)`, `osc_R` the supremum of the oscillation of `s` over all aliases `k_q`". The paper's own
assumption controlling `osc_R` is `ass:B`(B2) (`supp/part3.tex` l.40):
"`f_θ` and `∂_jf_θ` are `C¹` in `ω`, with `|∇_ωf_θ| ≤ C(1+|ω|)^{-1}f_θ` and `|∇_ω∂_jf_θ| ≤ Cw_j(1+|ω|)^{-1}f_θ`",
i.e. (in the log-parametrisation of `P1ScoreFamily`, `f = e^ℓ`, `∂_jf = s_jf`) `|∇ℓ| ≤ C/(1+|ω|)` and
`|∇s_j| ≤ C'/(1+|ω|)`. Only the consequence "oscillation over `B(ξ,R)` tends to `0` as `|ξ| → ∞`" is used, so the
main results take that (weaker, more general) oscillation hypothesis, and `osc_small_of_fderiv_le` derives it from
the gradient bounds.

General (`MLEJets.Periodic`):
* `abs_sub_le_of_fderiv_le`: `‖∇u(x)‖ ≤ C/(1+‖x‖)` ⇒ `|u(ξ+ζ) − u(ξ)| ≤ C‖ζ‖/(1+‖ξ‖−‖ζ‖)` (`‖ζ‖ ≤ ‖ξ‖`);
* **`osc_small_of_fderiv_le`**: hence `sup_{‖ζ‖≤R}|u(ξ+ζ) − u(ξ)| → 0` as `‖ξ‖ → ∞`.

Paper-specific (`P1ScoreFamily`):
* **`hslow_of_fderiv_le`**: the slow variation `hslow` of `f₀` (hypothesis of `gdPeriodicInfoConcl_of_lower`) from
  `|∇ℓ(θ₀,η₀,·)| ≤ C/(1+|ω|)` (B2 for `f`);
* **`hsosc_of_fderiv_le`**: the score oscillation from `|∇s_a| ≤ C/(1+|ω|)` (B2 for `∂_af`);
* `abs_gv_sub_le`, **`gv_slow`**: `|g_v(ζ+k) − g_v(k)| ≤ εf₀(k)` for `‖k‖ ≥ ρ`, `‖ζ‖ ≤ R` (the hypothesis `hslow` on
  `g` of `taperCols_info_ge_integral_diag` for `g = g_v`);
* **`quad_Gp_gv_osc_fam`**: `|Re(y^*G'_h[g_v](ω)y) − Re(y^*G'_h[g_v](k)y)| ≤ εRe(y^*G'_h[f₀](k)y)` for `k` in the
  cell, `|k| ≥ ρ + R`, `|ω − k| ≤ R` (the hypothesis `hMs` of `taperCols_info_ge_integral_diag`, i.e. `O(osc_R)`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Mean value with a decaying gradient**: `‖∇u(x)‖ ≤ C/(1+‖x‖)` gives
`|u(ξ+ζ) − u(ξ)| ≤ C‖ζ‖/(1+‖ξ‖−‖ζ‖)` for `‖ζ‖ ≤ ‖ξ‖`. -/
lemma abs_sub_le_of_fderiv_le {u : F → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, DifferentiableAt ℝ u x)
    (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ C / (1 + ‖x‖)) (ξ ζ : F) (hζ : ‖ζ‖ ≤ ‖ξ‖) :
    |u (ξ + ζ) - u ξ| ≤ C * ‖ζ‖ / (1 + ‖ξ‖ - ‖ζ‖) := by
  have hpos : 0 < 1 + ‖ξ‖ - ‖ζ‖ := by linarith
  have hseg : ∀ x ∈ segment ℝ ξ (ξ + ζ), ‖fderiv ℝ u x‖ ≤ C / (1 + ‖ξ‖ - ‖ζ‖) := by
    intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    refine (hb _).trans (div_le_div_of_nonneg_left hC hpos ?_)
    have h1 : ‖ξ‖ - ‖ζ‖ ≤ ‖ξ + t • (ξ + ζ - ξ)‖ := by
      have e : ξ + ζ - ξ = ζ := by abel
      rw [e]
      have := norm_sub_norm_le ξ (-(t • ζ))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at this
      nlinarith [norm_nonneg ζ]
    linarith
  have H := (convex_segment ξ (ξ + ζ)).norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) hseg
    (left_mem_segment ℝ ξ (ξ + ζ)) (right_mem_segment ℝ ξ (ξ + ζ))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at H
  calc |u (ξ + ζ) - u ξ| ≤ C / (1 + ‖ξ‖ - ‖ζ‖) * ‖ζ‖ := H
    _ = C * ‖ζ‖ / (1 + ‖ξ‖ - ‖ζ‖) := by ring

/-- **The oscillation tends to `0` at infinity** under a gradient bound `‖∇u(x)‖ ≤ C/(1+‖x‖)`: for every `R` and
`ε > 0` there is `ρ` with `|u(ξ+ζ) − u(ξ)| ≤ ε` for `‖ξ‖ ≥ ρ`, `‖ζ‖ ≤ R`. -/
theorem osc_small_of_fderiv_le {u : F → ℝ} {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, DifferentiableAt ℝ u x)
    (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ C / (1 + ‖x‖)) (R ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ ξ : F, ρ ≤ ‖ξ‖ → ∀ ζ : F, ‖ζ‖ ≤ R → |u (ξ + ζ) - u ξ| ≤ ε := by
  refine ⟨|R| + C * |R| / ε, fun ξ hξ ζ hζ => ?_⟩
  have hR : ‖ζ‖ ≤ |R| := hζ.trans (le_abs_self R)
  have hCR : 0 ≤ C * |R| / ε := by positivity
  have hζξ : ‖ζ‖ ≤ ‖ξ‖ := by linarith
  refine (abs_sub_le_of_fderiv_le hC hd hb ξ ζ hζξ).trans ?_
  have hpos : 0 < 1 + ‖ξ‖ - ‖ζ‖ := by linarith
  rw [div_le_iff₀ hpos]
  have h1 : C * ‖ζ‖ ≤ C * |R| := mul_le_mul_of_nonneg_left hR hC
  have h2 : C * |R| / ε * ε = C * |R| := div_mul_cancel₀ _ hε.ne'
  nlinarith

end MLEJets.Periodic

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Matrix MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`hslow` from (B2) for `f`**: if `ω ↦ ℓ(θ₀,η₀,ω)` is differentiable with `|∇ℓ| ≤ C/(1+|ω|)`
(`|∇f| ≤ C(1+|ω|)^{-1}f`), then `f₀(ξ) ≤ (1+η)f₀(ξ−ζ)` for `|ξ| ≥ ρ(R,η)`, `|ζ| ≤ R`. -/
theorem hslow_of_fderiv_le {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) x)
    (hb : ∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ C / (1 + ‖x‖)) :
    ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)) := by
  intro R η hη
  obtain ⟨ρ, hρ⟩ := osc_small_of_fderiv_le hC hd hb R (Real.log (1 + η)) (Real.log_pos (by linarith))
  refine ⟨ρ, fun ξ hξ ζ hζ => ?_⟩
  have H := hρ ξ hξ (-ζ) (by rwa [norm_neg])
  rw [← sub_eq_add_neg] at H
  rw [P.f0R_ofLp_eq, P.f0R_ofLp_eq]
  have h1 : P.ℓ P.θ0 P.η0 ξ ≤ Real.log (1 + η) + P.ℓ P.θ0 P.η0 (ξ - ζ) := by
    linarith [neg_abs_le (P.ℓ P.θ0 P.η0 (ξ - ζ) - P.ℓ P.θ0 P.η0 ξ)]
  calc Real.exp (P.ℓ P.θ0 P.η0 ξ) ≤ Real.exp (Real.log (1 + η) + P.ℓ P.θ0 P.η0 (ξ - ζ)) := Real.exp_le_exp.2 h1
    _ = (1 + η) * Real.exp (P.ℓ P.θ0 P.η0 (ξ - ζ)) := by rw [Real.exp_add, Real.exp_log (by linarith)]

/-- **The score oscillation from (B2) for `∂_af`**: if each score `s_a = ∂_aℓ(θ₀,η₀,·)` is differentiable with
`|∇s_a| ≤ C/(1+|ω|)`, its oscillation over `B(ξ,R)` is at most `ε` for `|ξ| ≥ ρ(R,ε)`. -/
theorem hsosc_of_fderiv_le {C : ℝ} (hC : 0 ≤ C) (hd : ∀ a x, DifferentiableAt ℝ (P.sc a) x)
    (hb : ∀ a x, ‖fderiv ℝ (P.sc a) x‖ ≤ C / (1 + ‖x‖)) :
    ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε :=
  fun a R ε hε => osc_small_of_fderiv_le hC (hd a) (hb a) R ε hε

/-- Pointwise oscillation of `g_v = Σ_av_as_af₀`: `|f₀(x) − f₀(y)| ≤ η'f₀(y)`, `f₀(x) ≤ 2f₀(y)` and
`|s_a(x) − s_a(y)| ≤ ε₀` give `|g_v(x) − g_v(y)| ≤ (Σ|v_a|)(2ε₀ + C_ℓη')f₀(y)`. -/
lemma abs_gv_sub_le (v : Fin q → ℝ) (x y : E) {η' ε₀ : ℝ}
    (hf : |P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y)| ≤ η' * P.f0R (WithLp.ofLp y))
    (hf2 : P.f0R (WithLp.ofLp x) ≤ 2 * P.f0R (WithLp.ofLp y))
    (hs : ∀ a, |P.sc a x - P.sc a y| ≤ ε₀) :
    |P.gv v (WithLp.ofLp x) - P.gv v (WithLp.ofLp y)| ≤
      (∑ a, |v a|) * (2 * ε₀ + P.Cℓ * η') * P.f0R (WithLp.ofLp y) := by
  simp only [gv, g0R, WithLp.toLp_ofLp]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hfx := (P.f0R_pos (WithLp.ofLp x)).le
  have hfy := (P.f0R_pos (WithLp.ofLp y)).le
  have e : v a * (P.sc a x * P.f0R (WithLp.ofLp x)) - v a * (P.sc a y * P.f0R (WithLp.ofLp y)) =
      v a * ((P.sc a x - P.sc a y) * P.f0R (WithLp.ofLp x) +
        P.sc a y * (P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y))) := by ring
  rw [e, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |(P.sc a x - P.sc a y) * P.f0R (WithLp.ofLp x)| ≤ ε₀ * (2 * P.f0R (WithLp.ofLp y)) := by
    rw [abs_mul, abs_of_nonneg hfx]
    exact mul_le_mul (hs a) hf2 hfx ((abs_nonneg _).trans (hs a))
  have h2 : |P.sc a y * (P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y))| ≤ P.Cℓ * (η' * P.f0R (WithLp.ofLp y)) := by
    rw [abs_mul]
    exact mul_le_mul (P.sc_le_Cℓ a y) hf (abs_nonneg _) P.Cℓ_nonneg
  calc _ ≤ |(P.sc a x - P.sc a y) * P.f0R (WithLp.ofLp x)| +
        |P.sc a y * (P.f0R (WithLp.ofLp x) - P.f0R (WithLp.ofLp y))| := abs_add_le _ _
    _ ≤ ε₀ * (2 * P.f0R (WithLp.ofLp y)) + P.Cℓ * (η' * P.f0R (WithLp.ofLp y)) := add_le_add h1 h2
    _ = (2 * ε₀ + P.Cℓ * η') * P.f0R (WithLp.ofLp y) := by ring

/-- **Additive slow variation of `g_v` relative to `f₀`** (the hypothesis `hslow` on `g` of
`taperCols_info_ge_integral_diag` for `g = g_v`), from the slow variation `hslow` of `f₀` and the score
oscillation `hsosc` (both consequences of `ass:B`(B2): `hslow_of_fderiv_le`, `hsosc_of_fderiv_le`). -/
theorem gv_slow
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsosc : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε) (v : Fin q → ℝ) :
    ∀ R : ℝ, ∀ ε > 0, ∃ ρ : ℝ, ∀ k ζ : E, ρ ≤ ‖k‖ → ‖ζ‖ ≤ R →
      |P.gv v (WithLp.ofLp (ζ + k)) - P.gv v (WithLp.ofLp k)| ≤ ε * P.f0R (WithLp.ofLp k) := by
  intro R ε hε
  set S := ∑ a, |v a| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => abs_nonneg _
  set ε₀ := ε / (4 * (S + 1)) with hε₀
  set η := min 1 (ε / (4 * (S + 1) * (P.Cℓ + 1))) with hηd
  have hCl := P.Cℓ_nonneg
  have hε₀p : 0 < ε₀ := by positivity
  have hηp : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  obtain ⟨ρ1, hρ1⟩ := hslow R η hηp
  have hsc := fun a => hsosc a R ε₀ hε₀p
  choose ρa hρa using hsc
  refine ⟨|ρ1| + |R| + ∑ a, |ρa a|, fun k ζ hk hζ => ?_⟩
  have hR : ‖ζ‖ ≤ |R| := hζ.trans (le_abs_self R)
  have hsum0 : 0 ≤ ∑ a, |ρa a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hk1 : ρ1 ≤ ‖k‖ := by linarith [le_abs_self ρ1, abs_nonneg R]
  have hx1 : ρ1 ≤ ‖ζ + k‖ := by
    have := norm_sub_norm_le k (-ζ)
    rw [sub_neg_eq_add, norm_neg, add_comm k ζ] at this
    linarith [le_abs_self ρ1]
  -- `f(x) ≤ (1+η)f(k)` and `f(k) ≤ (1+η)f(x)`, `x = ζ + k`
  have hA : P.f0R (WithLp.ofLp (ζ + k)) ≤ (1 + η) * P.f0R (WithLp.ofLp k) := by
    have := hρ1 (ζ + k) hx1 ζ hζ
    rwa [add_sub_cancel_left] at this
  have hB : P.f0R (WithLp.ofLp k) ≤ (1 + η) * P.f0R (WithLp.ofLp (ζ + k)) := by
    have := hρ1 k hk1 (-ζ) (by rwa [norm_neg])
    rwa [sub_neg_eq_add, add_comm k ζ] at this
  have hfx := (P.f0R_pos (WithLp.ofLp (ζ + k))).le
  have hfk := (P.f0R_pos (WithLp.ofLp k)).le
  have hf : |P.f0R (WithLp.ofLp (ζ + k)) - P.f0R (WithLp.ofLp k)| ≤ (2 * η) * P.f0R (WithLp.ofLp k) := by
    rw [abs_le]; constructor <;> nlinarith
  have hf2 : P.f0R (WithLp.ofLp (ζ + k)) ≤ 2 * P.f0R (WithLp.ofLp k) := by nlinarith
  have hs : ∀ a, |P.sc a (ζ + k) - P.sc a k| ≤ ε₀ := by
    intro a
    have hka : ρa a ≤ ‖k‖ := by
      have := Finset.single_le_sum (f := fun a => |ρa a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
      linarith [le_abs_self (ρa a), abs_nonneg ρ1, abs_nonneg R]
    have := hρa a k hka ζ hζ
    rwa [add_comm k ζ] at this
  refine (P.abs_gv_sub_le v (ζ + k) k hf hf2 hs).trans (mul_le_mul_of_nonneg_right ?_ hfk)
  -- `S(2ε₀ + C_ℓ·2η) ≤ ε`
  have hη2 : η * (4 * (S + 1) * (P.Cℓ + 1)) ≤ ε := by
    have := min_le_right 1 (ε / (4 * (S + 1) * (P.Cℓ + 1)))
    rw [← hηd] at this
    rwa [le_div_iff₀ (by positivity)] at this
  have hε2 : ε₀ * (4 * (S + 1)) = ε := by rw [hε₀]; field_simp
  have h3 : P.Cℓ * η ≤ ε / (4 * (S + 1)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h4 : S * (2 * ε₀ + P.Cℓ * (2 * η)) ≤ S * (4 * (ε / (4 * (S + 1)))) := by
    refine mul_le_mul_of_nonneg_left ?_ hS0
    rw [← hε₀]; nlinarith
  have h5 : S * (4 * (ε / (4 * (S + 1)))) ≤ ε := by
    rw [show S * (4 * (ε / (4 * (S + 1)))) = ε * (S / (S + 1)) by field_simp]
    exact mul_le_of_le_one_right hε.le (by rw [div_le_one (by linarith)]; linarith)
  linarith

/-- **`O(osc_R)` in the diagonal Gram blocks** (l.474, the hypothesis `hMs` of `taperCols_info_ge_integral_diag`):
for every `v`, `R` and `ε > 0` there is `ρ` such that for `h > 0`, `k` in the cell with `|k| ≥ ρ + R`, `|ω − k| ≤ R`
and every `y ∈ ℂ^p`, `|Re(y^*G'_h[g_v](ω)y) − Re(y^*G'_h[g_v](k)y)| ≤ ε·Re(y^*G'_h[f₀](k)y)`. -/
theorem quad_Gp_gv_osc_fam (Pat : PerPattern d p)
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ)))
    (hsosc : ∀ a, ∀ R ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ : E, ‖ζ‖ ≤ R →
      |P.sc a (ξ + ζ) - P.sc a ξ| ≤ ε) (v : Fin q → ℝ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, ∀ h, 0 < h → ∀ k ω : Fin d → ℝ, k ∈ Pat.cell h → ρ + R ≤ ‖(WithLp.toLp 2 k : E)‖ →
      ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → ∀ y : Fin p → ℂ,
      |(star y ⬝ᵥ (Pat.Gp h (P.gv v) ω *ᵥ y)).re - (star y ⬝ᵥ (Pat.Gp h (P.gv v) k *ᵥ y)).re| ≤
        ε * (star y ⬝ᵥ (Pat.Gp h P.f0R k *ᵥ y)).re := by
  obtain ⟨ρ, hρ⟩ := P.gv_slow hslow hsosc v R ε hε
  refine ⟨ρ, fun h hh k ω hk hkρ hωk y => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hωk
  refine Pat.abs_quad_Gp_sub_le hh.ne' (Pat.summable_als hh P.s_gt (P.gv_le v) ω)
    (Pat.summable_als hh P.s_gt (P.gv_le v) k) (Pat.summable_als hh P.s_gt P.f0R_le k) (fun l => ?_) y
  have e : (WithLp.toLp 2 (Pat.als h ω l) : E) = WithLp.toLp 2 (ω - k) + WithLp.toLp 2 (Pat.als h k l) := by
    rw [← WithLp.toLp_add]; congr 1; simp only [PerPattern.als]; abel
  have hn : ρ ≤ ‖(WithLp.toLp 2 (Pat.als h k l) : E)‖ := by linarith [Pat.norm_als_ge hk l]
  have := hρ _ _ hn hωk
  rwa [← e, WithLp.ofLp_toLp, WithLp.ofLp_toLp] at this

end MLEJets.Bridge.P1ScoreFamily
