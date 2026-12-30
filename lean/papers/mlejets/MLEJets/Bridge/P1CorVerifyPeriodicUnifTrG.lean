import MLEJets.Bridge.P1CorVerifyPeriodicUnifCellsY

/-!
# `cor:verify`(b), periodic designs: `tr(Eₙ(u)²)` as the spectral-covariance trace for `r_ϑf₀`

Paper: `supp/part1.tex` l.494 (`tr𝓑_ϑ² = tr{(G₀⁻¹G_ϑ − I)²}`), finite-`n` form. The model's `trG n u`
(`l2Mat` of `r_ϑ` in the whitened cos/sin basis, `trG_eq_rTh`) equals `tr(Σ₀⁻¹Σ[r_ϑf₀]Σ₀⁻¹Σ[r_ϑf₀])` on the design,
`Σ₀ = Σ[f₀]`, `ϑ = ϑ₀ + Δₙu` (`l2Mat_csBasis` and `W Wᵀ = Σ₀`): the analogue of `Iθ_diag_eq_trace` for `r_ϑ`, the
quantity bounded below by the taper chain (`taperCols_info_ge_cells_rTh_Y`).

* `trace_whiten_sq` (general): `tr((W⁻¹AW⁻ᵀ)²) = tr(S⁻¹AS⁻¹A)` for `WWᵀ = S`;
* `measurable_rTh`, `integrable_rTh_mul`;
* **`trG_eq_trace_rTh`**;
* `p3Loc_sub_θ0`, **`sum_sq_mul_le_norm`** (Assumption C ⇒ envelope mass `≤ (q/c_A)‖Δ_h⁻¹(ϑ−ϑ₀)‖²`), `W2_le_W`:
  inputs for the additive error of `hOut`;
* `sum_abs_sub_θ0_le`, **`integral_abs_rThR_f0_le`** (`∫|r_ϑf₀|` bounded on `U`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.L2CosSin MLEJets.Part1Lower

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

omit P in
/-- `tr((W⁻¹AW⁻ᵀ)²) = tr(S⁻¹AS⁻¹A)` when `WWᵀ = S`, `W` invertible. -/
lemma trace_whiten_sq {n : ℕ} (W S A : Matrix (Fin n) (Fin n) ℝ) (hW : IsUnit W.det) (hS : W * Wᵀ = S) :
    ((W⁻¹ * A * W⁻¹ᵀ) * (W⁻¹ * A * W⁻¹ᵀ)).trace = (S⁻¹ * A * S⁻¹ * A).trace := by
  have hinv : S⁻¹ = W⁻¹ᵀ * W⁻¹ := by
    rw [← hS, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  rw [hinv]
  calc ((W⁻¹ * A * W⁻¹ᵀ) * (W⁻¹ * A * W⁻¹ᵀ)).trace
      = (W⁻¹ * (A * W⁻¹ᵀ * W⁻¹ * A * W⁻¹ᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A * W⁻¹ᵀ * W⁻¹ * A * W⁻¹ᵀ) * W⁻¹).trace := Matrix.trace_mul_comm _ _
    _ = (A * (W⁻¹ᵀ * W⁻¹ * A * W⁻¹ᵀ * W⁻¹)).trace := by simp only [Matrix.mul_assoc]
    _ = ((W⁻¹ᵀ * W⁻¹ * A * W⁻¹ᵀ * W⁻¹) * A).trace := Matrix.trace_mul_comm _ _
    _ = (W⁻¹ᵀ * W⁻¹ * A * (W⁻¹ᵀ * W⁻¹) * A).trace := by simp only [Matrix.mul_assoc]

lemma measurable_rTh (θ : Fin q → ℝ) : Measurable (P.rTh θ) := by
  show Measurable fun ω => Real.exp (P.ℓ θ P.η0 ω) / Real.exp (P.ℓ P.θ0 P.η0 ω) - 1
  exact (((P.meas θ P.η0).exp).div ((P.meas P.θ0 P.η0).exp)).sub_const 1

lemma integrable_rTh_mul (θ : Fin q → ℝ) :
    Integrable fun ω : E => P.rTh θ ω * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  refine ((P.integrable_exp θ P.η0).sub (P.integrable_exp P.θ0 P.η0)).congr
    (Eventually.of_forall fun ω => ?_)
  have h0 := Real.exp_pos (P.ℓ P.θ0 P.η0 ω)
  simp only [Pi.sub_apply, rTh]
  field_simp

/-- **`trG n u = tr(Σ₀⁻¹Σ[r_ϑf₀]Σ₀⁻¹Σ[r_ϑf₀])`** on the design `x n`, `ϑ = ϑ₀ + Δₙu`. -/
theorem trG_eq_trace_rTh {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} (hx : ∀ n, Function.Injective (x n)) (n : ℕ)
    (u : Fin q → ℝ) :
    P.trG K x hx n u =
      ((specCov volume (x n) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (x n) (fun ω => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) (WithLp.ofLp ω) *
          P.f0R (WithLp.ofLp ω)) *
        (specCov volume (x n) fun ω => P.f0R (WithLp.ofLp ω))⁻¹ *
        specCov volume (x n) (fun ω => P.rThR (p3Loc P.θ0 (P.Δn K x hx n) u) (WithLp.ofLp ω) *
          P.f0R (WithLp.ofLp ω))).trace := by
  rw [P.trG_eq_rTh hx n u]
  set θ := p3Loc P.θ0 (P.Δn K x hx n) u
  set C := P.cov K x (P.Δn K x hx)
  set Wh := C.sqrtWhitening hx
  have hl2 := l2Mat_csBasis (μ := volume) (w := C.f0) (fun ω => (Real.exp_pos _).le) C.f0_meas
    (g := P.rTh θ) (P.measurable_rTh θ).aestronglyMeasurable (P.integrable_rTh_mul θ) (C.x n) (Wh.W n)⁻¹
  rw [hl2, trace_whiten_sq _ _ _ (Wh.unit n) (Wh.eq_f0 n)]
  rfl


lemma p3Loc_sub_θ0 (Δ u : Fin q → ℝ) : p3Loc P.θ0 Δ u - P.θ0 = fun a => Δ a * u a := by
  funext a; simp [p3Loc]

omit P in
/-- **The envelope mass against the normalised parameter** (Assumption C, l.444): if `c_A W_a ≤ I_a` (`I_a > 0`,
`W_a = ∫_C m_a²`), then `Σ_a(Δ_au_a)²W_a ≤ (q/c_A)‖(Δ_aI_a^{1/2}u_a)_a‖²` (sup norm, the form of `hOut`). -/
lemma sum_sq_mul_le_norm {Δ u I Wa : Fin q → ℝ} {cA : ℝ} (hcA : 0 < cA) (hC : ∀ a, cA * Wa a ≤ I a)
    (hI : ∀ a, 0 < I a) (hW : ∀ a, 0 ≤ Wa a) :
    ∑ a, (Δ a * u a) ^ 2 * Wa a ≤ q / cA * ‖fun a => Δ a / I a ^ (-(1 : ℝ) / 2) * u a‖ ^ 2 := by
  set x : Fin q → ℝ := fun a => Δ a / I a ^ (-(1 : ℝ) / 2) * u a
  have hterm : ∀ a, (Δ a * u a) ^ 2 * Wa a ≤ ‖x‖ ^ 2 / cA := by
    intro a
    have hI2 : (I a ^ (-(1 : ℝ) / 2)) ^ 2 = (I a)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hI a).le]
      norm_num
      exact Real.rpow_neg_one _
    have hxa : x a ^ 2 = (Δ a * u a) ^ 2 * I a := by
      simp only [x]
      rw [div_mul_eq_mul_div, div_pow, hI2]
      field_simp
    have h1 : x a ^ 2 ≤ ‖x‖ ^ 2 := by
      have := norm_le_pi_norm x a
      rw [Real.norm_eq_abs] at this
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have h2 : (Δ a * u a) ^ 2 * Wa a ≤ (Δ a * u a) ^ 2 * (I a / cA) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [le_div_iff₀ hcA]; linarith [hC a]
    calc (Δ a * u a) ^ 2 * Wa a ≤ (Δ a * u a) ^ 2 * (I a / cA) := h2
      _ = x a ^ 2 / cA := by rw [hxa]; ring
      _ ≤ ‖x‖ ^ 2 / cA := div_le_div_of_nonneg_right h1 hcA.le
  calc ∑ a, (Δ a * u a) ^ 2 * Wa a ≤ ∑ _a : Fin q, ‖x‖ ^ 2 / cA := Finset.sum_le_sum fun a _ => hterm a
    _ = q / cA * ‖x‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `W₂ ≤ q(2^Γ)²W`: the oscillation mass of `taperCols_info_ge_cells_rTh_Y` against the envelope mass. -/
lemma W2_le_W (δ : Fin q → ℝ) (Wa : Fin q → ℝ) (hW : ∀ a, 0 ≤ Wa a) :
    q * ∑ a, δ a ^ 2 * ((2 ^ P.γ a) ^ 2 * Wa a) ≤ q * (2 ^ P.Γs) ^ 2 * ∑ a, δ a ^ 2 * Wa a := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) q)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : (2 : ℝ) ^ P.γ a ≤ 2 ^ P.Γs := Real.rpow_le_rpow_of_exponent_le (by norm_num) (P.γ_le_Γs a)
  have h2 : ((2 : ℝ) ^ P.γ a) ^ 2 ≤ (2 ^ P.Γs) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h1 2
  have := mul_le_mul_of_nonneg_right h2 (hW a)
  have := mul_le_mul_of_nonneg_left this (sq_nonneg (δ a))
  linarith


lemma sum_abs_sub_θ0_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) : ∑ a, |(θ - P.θ0) a| ≤ q * P.RU := by
  have hb := P.U_bd θ hθ
  calc ∑ a, |(θ - P.θ0) a| ≤ ∑ _a : Fin q, P.RU := Finset.sum_le_sum fun a _ => by
        have := norm_le_pi_norm (θ - P.θ0) a
        rw [Real.norm_eq_abs] at this
        exact this.trans hb
    _ = q * P.RU := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **`∫|r_ϑf₀|` is bounded uniformly on `U`** (the factor `∫|g|` of the alias term of the relative-error condition). -/
lemma integral_abs_rThR_f0_le {θ : Fin q → ℝ} (hθ : θ ∈ P.U) :
    ∫ ω, |P.rThR θ ω * P.f0R ω| ≤
      (P.CeR * (q * P.RU * P.C0)) * ∫ ξ : Fin d → ℝ, (1 + ‖ξ‖) ^ (-P.s) := by
  have hi : Integrable fun ξ : Fin d → ℝ => (1 + ‖ξ‖) ^ (-P.s) :=
    integrable_one_add_norm (by simpa using P.s_gt)
  have hC00 : 0 ≤ P.C0 := by
    have := P.f0R_le 0
    have h1 := abs_nonneg (P.f0R 0)
    have h2 : 0 < (1 + ‖(0 : Fin d → ℝ)‖) ^ (-P.s) := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hi.const_mul _)
    (Eventually.of_forall fun ξ => ?_)
  refine (P.rThR_f0_abs_le_poly hθ ξ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ P.CeR_nonneg
  exact mul_le_mul_of_nonneg_right (P.sum_abs_sub_θ0_le hθ) hC00

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Periodic

/-- **`YlowG` at `η' = δ = ε' = τ`, `c' = 1 − τ`** (the choice of `hlo_diag_fam`): exactly
`(X − C_shτW − Bl)/(ν(1+τ)³) − τp_cW₂/ν`, i.e. the main term `X/(ν(1+τ)³)` minus additive errors. -/
lemma YlowG_tau {X W Bl ν τ Csh pc W2 : ℝ} (hτ : 0 < τ) (hν : 0 < ν) :
    YlowG X W Bl ν τ τ τ Csh (1 - τ) pc W2 =
      (X - Csh * τ * W - Bl) / (ν * (1 + τ) ^ 3) - τ * pc * W2 / ν := by
  unfold YlowG
  have h1 : (1 + τ) ≠ 0 := by positivity
  field_simp
  ring

end MLEJets.Periodic

namespace MLEJets.Periodic

/-- **The final arithmetic of `hOut`** (deterministic, one `n`, one `ϑ`): from the taper bound in the form
`Coef·(Y − ((κ₁+κ₂)/a)²) ≤ T` with `Y = (X − C_shτW − Bl)/(ν(1+τ)³) − τp'W₂/ν` (`taperCols_info_ge_cells_rTh_Y0` +
`YlowG_tau`), the coefficient bounds `c_l ≤ Coef ≤ c_u`, `W₂ ≤ GW`, `Bl ≤ B_max`, `(κ₁/a)² ≤ 1` (alias term) and
`(κ₂/a)² ≤ e₂W` (taper term), and the choices `c' = c_l/(4ν)`, `c_uτ(C_sh + p'G)/ν ≤ c'η/2`, `2c_ue₂ ≤ c'η/2`,
`c_uB_max/ν + 2c_u ≤ c'C'`: `c'(X/2 − ηW − C') ≤ T`. -/
lemma out_assembly {Coef T X W W2 Bl κ1 κ2 a cl cu c' C' η τ ν p' Csh G Bmax e2 : ℝ}
    (hT : Coef * (((X - Csh * τ * W - Bl) / (ν * (1 + τ) ^ 3) - τ * p' * W2 / ν) - ((κ1 + κ2) / a) ^ 2) ≤ T)
    (hcl : cl ≤ Coef) (hcu : Coef ≤ cu) (hcl0 : 0 ≤ cl)
    (hX : 0 ≤ X) (hW : 0 ≤ W) (hW2 : W2 ≤ G * W) (hW20 : 0 ≤ W2) (hBl : Bl ≤ Bmax) (hBl0 : 0 ≤ Bl)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hν : 0 < ν) (hp' : 0 ≤ p') (hCsh : 0 ≤ Csh)
    (hk1 : (κ1 / a) ^ 2 ≤ 1) (hk2 : (κ2 / a) ^ 2 ≤ e2 * W)
    (hc' : c' = cl / (4 * ν)) (hτs : cu * τ * (Csh + p' * G) / ν ≤ c' * η / 2)
    (he2 : 2 * cu * e2 ≤ c' * η / 2) (hC' : cu * Bmax / ν + 2 * cu ≤ c' * C') :
    c' * (X / 2 - η * W - C') ≤ T := by
  have hC0 : 0 ≤ Coef := hcl0.trans hcl
  have hτ3 : 1 ≤ (1 + τ) ^ 3 := one_le_pow₀ (by linarith)
  have hτ8 : (1 + τ) ^ 3 ≤ 8 := by
    have : (1 + τ) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    norm_num at this; linarith
  have hD : 0 < ν * (1 + τ) ^ 3 := by positivity
  -- the main term
  have h1 : c' * X / 2 ≤ Coef * (X / (ν * (1 + τ) ^ 3)) := by
    rw [hc']
    have e : cl / (4 * ν) * X / 2 = cl * X / (8 * ν) := by field_simp; ring
    rw [e, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) hD]
    have k1 : cl * X ≤ Coef * X := mul_le_mul_of_nonneg_right hcl hX
    have k2 : cl * X * (ν * (1 + τ) ^ 3) ≤ cl * X * (8 * ν) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcl0 hX)
      nlinarith
    have k3 : cl * X * (8 * ν) ≤ Coef * X * (8 * ν) := mul_le_mul_of_nonneg_right k1 (by positivity)
    linarith
  -- the shell and oscillation terms
  have hcuW : 0 ≤ cu := hC0.trans hcu
  have h2 : Coef * (Csh * τ * W / (ν * (1 + τ) ^ 3)) + Coef * (τ * p' * W2 / ν) ≤ c' * η / 2 * W := by
    have k1 : Csh * τ * W / (ν * (1 + τ) ^ 3) ≤ Csh * τ * W / ν := by
      apply div_le_div_of_nonneg_left (by positivity) hν
      nlinarith
    have k2 : τ * p' * W2 / ν ≤ τ * p' * (G * W) / ν :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW2 (by positivity)) hν.le
    have k3 : Coef * (Csh * τ * W / (ν * (1 + τ) ^ 3)) ≤ cu * (Csh * τ * W / ν) :=
      mul_le_mul hcu k1 (by positivity) hcuW
    have k4 : Coef * (τ * p' * W2 / ν) ≤ cu * (τ * p' * (G * W) / ν) :=
      mul_le_mul hcu k2 (by positivity) hcuW
    have k5 : cu * (Csh * τ * W / ν) + cu * (τ * p' * (G * W) / ν) = cu * τ * (Csh + p' * G) / ν * W := by
      field_simp
    have k6 : cu * τ * (Csh + p' * G) / ν * W ≤ c' * η / 2 * W := mul_le_mul_of_nonneg_right hτs hW
    linarith
  -- the ball term
  have h3 : Coef * (Bl / (ν * (1 + τ) ^ 3)) ≤ cu * Bmax / ν := by
    have k1 : Bl / (ν * (1 + τ) ^ 3) ≤ Bmax / ν := by
      calc Bl / (ν * (1 + τ) ^ 3) ≤ Bl / ν := div_le_div_of_nonneg_left hBl0 hν (by nlinarith)
        _ ≤ Bmax / ν := div_le_div_of_nonneg_right hBl hν.le
    calc Coef * (Bl / (ν * (1 + τ) ^ 3)) ≤ cu * (Bmax / ν) :=
          mul_le_mul hcu k1 (div_nonneg hBl0 hD.le) hcuW
      _ = cu * Bmax / ν := by ring
  -- the threshold
  have h4 : Coef * ((κ1 + κ2) / a) ^ 2 ≤ 2 * cu + c' * η / 2 * W := by
    have k0 : ((κ1 + κ2) / a) ^ 2 ≤ 2 * (κ1 / a) ^ 2 + 2 * (κ2 / a) ^ 2 := by
      rw [add_div]; nlinarith [sq_nonneg (κ1 / a - κ2 / a)]
    have k1 : ((κ1 + κ2) / a) ^ 2 ≤ 2 + 2 * (e2 * W) := by linarith
    have k2 : Coef * ((κ1 + κ2) / a) ^ 2 ≤ cu * (2 + 2 * (e2 * W)) :=
      mul_le_mul hcu k1 (sq_nonneg _) hcuW
    have k3 : cu * (2 + 2 * (e2 * W)) = 2 * cu + 2 * cu * e2 * W := by ring
    have k4 : 2 * cu * e2 * W ≤ c' * η / 2 * W := mul_le_mul_of_nonneg_right he2 hW
    linarith
  have e : Coef * (((X - Csh * τ * W - Bl) / (ν * (1 + τ) ^ 3) - τ * p' * W2 / ν) - ((κ1 + κ2) / a) ^ 2) =
      Coef * (X / (ν * (1 + τ) ^ 3)) - (Coef * (Csh * τ * W / (ν * (1 + τ) ^ 3)) + Coef * (τ * p' * W2 / ν)) -
        Coef * (Bl / (ν * (1 + τ) ^ 3)) - Coef * ((κ1 + κ2) / a) ^ 2 := by
    field_simp; ring
  rw [e] at hT
  have : c' * (X / 2 - η * W - C') = c' * X / 2 - c' * η * W - c' * C' := by ring
  rw [this]
  nlinarith

end MLEJets.Periodic
