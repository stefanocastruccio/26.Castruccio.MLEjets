import MLEJets.Bridge.P1CorVerifyPeriodicConclB

/-!
# `cor:verify`(b), periodic designs, part 73: `ass:B`(B2) in the paper's form

Paper: `supp/part3.tex` l.40, `ass:B`(B2): "`f_θ` and `∂_jf_θ` are `C¹` in `ω`, with `|∇_ωf_θ| ≤ C(1+|ω|)^{-1}f_θ` and
`|∇_ω∂_jf_θ| ≤ Cw_j(1+|ω|)^{-1}f_θ`" (at `θ₀`). Here `f₀ = e^ℓ`, `∂_jf₀ = s_jf₀` (`s_j = P.sc j`, the `θ`-score).

* **`B2_score_grad`**: from (B2), `|∇ℓ| ≤ C/(1+|ω|)` and `|∇s_a| ≤ (C + C_ℓC)w_a/(1+|ω|)`
  (`∇s_a = ∇(∂_af)/f − s_a∇ℓ`, `|s_a| ≤ C_ℓw_a`), with differentiability of `ℓ` and `s_a`;
* **`cor_verify_b_periodic_B2`**: `cor_verify_b_periodic` with (B2) exactly as in the paper.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory Filter Topology Matrix Set GaussianLean MLEJets.Periodic

variable {d : ℕ} {q p : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **(B2) for `f₀` and `∂_af₀` gives the gradient bounds on `ℓ` and on the score.** -/
theorem B2_score_grad {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x)) :
    (∀ x, DifferentiableAt ℝ (P.ℓ P.θ0 P.η0) x) ∧
    (∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ CB / (1 + ‖x‖)) ∧
    (∀ a x, DifferentiableAt ℝ (P.sc a) x) ∧
    (∀ a x, ‖fderiv ℝ (P.sc a) x‖ ≤ (CB + P.Cℓ * CB) * wN (P.γ a) ‖x‖ / (1 + ‖x‖)) := by
  set ℓ0 := P.ℓ P.θ0 P.η0 with hℓ0
  -- `ℓ = log f₀` is differentiable
  have hdℓ : ∀ x, DifferentiableAt ℝ ℓ0 x := by
    intro x
    have h1 : (fun y => Real.log (Real.exp (ℓ0 y))) = ℓ0 := funext fun y => Real.log_exp _
    rw [← h1]
    exact (hdf x).log (Real.exp_pos _).ne'
  have hfd : ∀ x, fderiv ℝ (fun y => Real.exp (ℓ0 y)) x = Real.exp (ℓ0 x) • fderiv ℝ ℓ0 x := fun x =>
    ((hdℓ x).hasFDerivAt.exp).fderiv
  have hbℓ : ∀ x, ‖fderiv ℝ ℓ0 x‖ ≤ CB / (1 + ‖x‖) := by
    intro x
    have h := hbf x
    rw [hfd x, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
    have hp : 0 < Real.exp (ℓ0 x) := Real.exp_pos _
    rw [div_eq_mul_inv]
    nlinarith
  -- `s_a = (s_af₀)·e^{-ℓ}`
  have hsc : ∀ a, P.sc a = fun y => (P.sc a y * Real.exp (ℓ0 y)) * Real.exp (-ℓ0 y) := fun a => funext fun y => by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hD : ∀ a x, HasFDerivAt (P.sc a)
      ((P.sc a x * Real.exp (ℓ0 x)) • (Real.exp (-ℓ0 x) • (-fderiv ℝ ℓ0 x)) +
        Real.exp (-ℓ0 x) • fderiv ℝ (fun y => P.sc a y * Real.exp (ℓ0 y)) x) x := by
    intro a x
    have H := (hdg a x).hasFDerivAt.mul ((hdℓ x).hasFDerivAt.neg.exp)
    convert H using 1
    exact hsc a
  refine ⟨hdℓ, hbℓ, fun a x => (hD a x).differentiableAt, fun a x => ?_⟩
  rw [(hD a x).fderiv]
  have hp : 0 < Real.exp (ℓ0 x) := Real.exp_pos _
  have hm : 0 < Real.exp (-ℓ0 x) := Real.exp_pos _
  have hem : Real.exp (ℓ0 x) * Real.exp (-ℓ0 x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hx1 : 0 < 1 + ‖x‖ := by have := norm_nonneg x; linarith
  have hw : 0 ≤ wN (P.γ a) ‖x‖ := wN_nonneg _ _
  have hs := P.sc_abs_le a x
  have t1 : ‖(P.sc a x * Real.exp (ℓ0 x)) • (Real.exp (-ℓ0 x) • (-fderiv ℝ ℓ0 x))‖ ≤
      P.Cℓ * wN (P.γ a) ‖x‖ * (CB / (1 + ‖x‖)) := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos hp, abs_of_pos hm]
    have e : |P.sc a x| * Real.exp (ℓ0 x) * (Real.exp (-ℓ0 x) * ‖fderiv ℝ ℓ0 x‖) =
        |P.sc a x| * ‖fderiv ℝ ℓ0 x‖ := by
      rw [show |P.sc a x| * Real.exp (ℓ0 x) * (Real.exp (-ℓ0 x) * ‖fderiv ℝ ℓ0 x‖) =
        |P.sc a x| * (Real.exp (ℓ0 x) * Real.exp (-ℓ0 x)) * ‖fderiv ℝ ℓ0 x‖ by ring, hem, mul_one]
    rw [e]
    exact mul_le_mul hs (hbℓ x) (norm_nonneg _) (mul_nonneg P.Cℓ_nonneg hw)
  have t2 : ‖Real.exp (-ℓ0 x) • fderiv ℝ (fun y => P.sc a y * Real.exp (ℓ0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ / (1 + ‖x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    have h := mul_le_mul_of_nonneg_left (hbg a x) hm.le
    calc Real.exp (-ℓ0 x) * ‖fderiv ℝ (fun y => P.sc a y * Real.exp (ℓ0 y)) x‖
        ≤ Real.exp (-ℓ0 x) * (CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (ℓ0 x)) := h
      _ = CB * wN (P.γ a) ‖x‖ / (1 + ‖x‖) := by
        rw [div_eq_mul_inv]
        linear_combination (CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹) * hem
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ P.Cℓ * wN (P.γ a) ‖x‖ * (CB / (1 + ‖x‖)) + CB * wN (P.γ a) ‖x‖ / (1 + ‖x‖) := add_le_add t1 t2
    _ = (CB + P.Cℓ * CB) * wN (P.γ a) ‖x‖ / (1 + ‖x‖) := by ring

open GaussianLean.Skeleton GaussianLean.Skeleton.LK in
/-- **`cor:verify`(b), information part, with `ass:B`(B2) exactly as in the paper** (`supp/part3.tex` l.40):
`f₀ = e^ℓ` and `∂_af₀ = s_af₀` differentiable in `ω` with `|∇f₀| ≤ C(1+|ω|)^{-1}f₀` and
`|∇∂_af₀| ≤ Cw_a(1+|ω|)^{-1}f₀`. -/
theorem cor_verify_b_periodic_B2 (hd : 0 < d) (Pat : PerPattern d p) (hD : Pat.Distinct) {Dd : Set E}
    (hDb : Bornology.IsBounded Dd) (hfr : volume (frontier Dd) = 0) (hD0 : 0 < (volume (closure Dd)).toReal)
    {CB : ℝ} (hCB : 0 ≤ CB)
    (hdf : ∀ x : E, DifferentiableAt ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbf : ∀ x : E, ‖fderiv ℝ (fun y => Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (hdg : ∀ a, ∀ x : E, DifferentiableAt ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x)
    (hbg : ∀ a, ∀ x : E, ‖fderiv ℝ (fun y => P.sc a y * Real.exp (P.ℓ P.θ0 P.η0 y)) x‖ ≤
      CB * wN (P.γ a) ‖x‖ * (1 + ‖x‖)⁻¹ * Real.exp (P.ℓ P.θ0 P.η0 x))
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (hx : ∀ n, Function.Injective (x n)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hh0 : Tendsto h atTop (𝓝 0)) (r : ∀ n, Fin (K n) → Fin p)
    (lam : ∀ n, Fin (K n) → Fin d → ℤ) (hxe : ∀ n j, x n j = WithLp.toLp 2 (Pat.tpt (h n) (r n j) (lam n j)))
    (hxD : ∀ n j, x n j ∈ Dd)
    (hfull : ∀ n r₀ l, (WithLp.toLp 2 (Pat.tpt (h n) r₀ l) : E) ∈ interior Dd → ∃ j, r n j = r₀ ∧ lam n j = l)
    (hC : ∃ cA, 0 < cA ∧ ∀ n a, cA * ∫ ω in Pat.cell (h n), wN (P.γ a) ‖(WithLp.toLp 2 ω : E)‖ ^ 2 ≤
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a)
    (hΔ : ∀ a, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2))
      atTop (𝓝 0))
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hW : ∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a b *
      Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 (Γ a b)))
    (Θ : Set (Fin q → ℝ)) (Dset : Set E) (O : Opq (fun n => EuclideanSpace ℝ (Fin (K n))) q N)
    (trE2 kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ) :
    (∀ a b, Tendsto (fun n => Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R a a ^ (-(1 : ℝ) / 2) *
      P.Iθ K x hx n a b * Pat.Iper (volume (closure Dd)).toReal (h n) P.f0R P.g0R b b ^ (-(1 : ℝ) / 2))
      atTop (𝓝 (Γ a b))) ∧
    InfoAss (P.model K x hx Θ Dset O trE2 kl₁ kl₂) := by
  obtain ⟨hdℓ, hbℓ, hds, hbs⟩ := P.B2_score_grad hCB hdf hbf hdg hbg
  have hCB' : 0 ≤ CB + P.Cℓ * CB := add_nonneg hCB (mul_nonneg P.Cℓ_nonneg hCB)
  have hbℓ' : ∀ x, ‖fderiv ℝ (P.ℓ P.θ0 P.η0) x‖ ≤ (CB + P.Cℓ * CB) / (1 + ‖x‖) := fun x =>
    (hbℓ x).trans (div_le_div_of_nonneg_right (by linarith [mul_nonneg P.Cℓ_nonneg hCB])
      (by have := norm_nonneg x; linarith))
  exact P.cor_verify_b_periodic hd Pat hD hDb hfr hD0 hCB' hdℓ hbℓ' hds hbs K x hx h hh hh1 hh0 r lam hxe hxD
    hfull hC hΔ hΓ hW Θ Dset O trE2 kl₁ kl₂

end MLEJets.Bridge.P1ScoreFamily
