import MLEJets.Bridge.P1CorVerifyPeriodicTrIOsc

/-!
# `cor:verify`(b), periodic designs, part 55: the density hypotheses of the taper bound for `f₀`

Paper: `supp/part1.tex`, Assumption `ass:f`(i)-(ii) for the base spectral density `f₀ = e^{ℓ(θ₀,η₀,·)}`.

* **`densityRatio_f0R`**: `DensityRatio f₀ (C₀/c₀) s` (Peetre, from the two-sided power bounds `lo`, `hi`);
* **`slowVar_f0R`**: `SlowVar f₀` from the slow-variation hypothesis `hslow` of `gdPeriodicInfoConcl_of_lower`;
* `gv_abs_le_f0R`: `|g_v| ≤ (Σ|v_a|)C_ℓf₀`.

These are the hypotheses `hf`, `hii` of `taperCols_info_ge_rate_diag(_trI)` for `f = f₀`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Real MeasureTheory GaussianLean GaussianLean.Taper

variable {d : ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] (P : P1ScoreFamily q N d)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma f0R_ofLp_eq (x : E) : P.f0R (WithLp.ofLp x) = Real.exp (P.ℓ P.θ0 P.η0 x) := by
  simp [f0R]

/-- **`f₀` satisfies the density ratio bound** with constants `(C₀/c₀, s)`. -/
theorem densityRatio_f0R : DensityRatio (fun x : E => P.f0R (WithLp.ofLp x)) (P.C0 / P.c0) P.s := by
  have hs0 : 0 ≤ P.s := le_trans (Nat.cast_nonneg d) P.s_gt.le
  have e : P.s = 2 * (P.s / 2) := by ring
  have h := densityRatio_of_power (f := fun x : E => P.f0R (WithLp.ofLp x)) P.c0_pos (by linarith : 0 ≤ P.s / 2)
    P.measurable_f0R_ofLp (fun ω => by rw [← e, P.f0R_ofLp_eq]; exact P.lo ω)
    (fun ω => by rw [← e, P.f0R_ofLp_eq]; exact P.hi ω)
  rwa [← e] at h

/-- **`f₀` is slowly varying** (`SlowVar`) under the hypothesis `hslow` of `gdPeriodicInfoConcl_of_lower`. -/
theorem slowVar_f0R
    (hslow : ∀ R η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ ξ : E, ρ ≤ ‖ξ‖ → ∀ ζ, ‖ζ‖ ≤ R →
      P.f0R (WithLp.ofLp ξ) ≤ (1 + η) * P.f0R (WithLp.ofLp (ξ - ζ))) :
    SlowVar (fun x : E => P.f0R (WithLp.ofLp x)) := by
  intro R η hη
  obtain ⟨ρ, hρ⟩ := hslow R η hη
  refine ⟨ρ, fun ω ζ hω hζ => ?_⟩
  have := hρ ω hω (-ζ) (by rwa [norm_neg])
  simpa [sub_neg_eq_add] using this

/-- `|g_v| ≤ (Σ_a|v_a|)C_ℓ f₀` (the hypothesis `hgf` of the taper bound for `g = g_v`). -/
lemma gv_abs_le_f0R (v : Fin q → ℝ) (ξ : Fin d → ℝ) : |P.gv v ξ| ≤ (∑ a, |v a|) * P.Cℓ * P.f0R ξ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [g0R, abs_mul, abs_of_pos (P.f0R_pos ξ)]
  exact mul_le_mul_of_nonneg_right (P.sc_le_Cℓ a _) (P.f0R_pos ξ).le

end MLEJets.Bridge.P1ScoreFamily
