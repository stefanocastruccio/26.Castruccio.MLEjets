import Mathlib

/-!
# Elementary exponential and logarithmic bounds

General scalar and calculus steps (moved from `MLEJets.BracketsPointwise` and `MLEJets.FarBrackets`):
* `bracket_of_abs_log_sub_le`: `|log a - log b| ≤ D` gives `b e^{-D} ≤ a ≤ b e^D`;
* `abs_sub_le_of_partial_bound`: mean-value bound `|F p - F p'| ≤ (q M/2) ρ` on a convex set of `ℝ^q` when every partial
  derivative is bounded by `M` and `‖p - p'‖_∞ ≤ ρ/2`;
* `exp_mul_one_add_log`: `exp{a(1+log(1+r))} = e^a (1+r)^a`;
* `one_add_rpow_sub_one_le`: `(1+J)^u - 1 ≤ u log(1+J) (1+J)^u`;
* `tsum_le_of_weighted`: `∑ b_j ≤ M(1+D) ∑ a_j` from `b_j ≤ M w_j a_j` and `∑ (w_j - 1) a_j ≤ D ∑ a_j`;
* `exp_sub_exp_half_ge`: `e^δ - e^{δ/2} ≥ δ/2` for `δ ≥ 0`;
* `abs_log_le_of_between`: `|log x| ≤ |log r| + log(1+a) + log(1+r)` for `r ≤ x ≤ a + r`;
* `hasFDerivAt_log_one_add_norm`: `ω ↦ log(1+|ω|)` is differentiable off `0` with derivative of norm `≤ (1+|ω|)⁻¹`.
-/

namespace GaussianLean

open Real

/-- Log-bounds give brackets: `|log f_p - log f_{p_Q}| ≤ D` implies `f_{p_Q} e^{-D} ≤ f_p ≤ f_{p_Q} e^{D}`
(`lem:far-brackets`(i), with `D = C₄ρ(1+log(1+|ω|))`). -/
theorem bracket_of_abs_log_sub_le {fp fq D : ℝ} (hp : 0 < fp) (hq : 0 < fq) (h : |log fp - log fq| ≤ D) :
    fq * exp (-D) ≤ fp ∧ fp ≤ fq * exp D := by
  rw [abs_le] at h
  constructor
  · calc fq * exp (-D) ≤ fq * exp (log fp - log fq) := by gcongr; linarith
      _ = fp := by rw [exp_sub, exp_log hp, exp_log hq]; field_simp
  · calc fp = fq * exp (log fp - log fq) := by rw [exp_sub, exp_log hp, exp_log hq]; field_simp
      _ ≤ fq * exp D := by gcongr; linarith

/-- **Integrating the log-score along the segment** (`lem:far-brackets`, set-up): if `F` (here `p ↦ log f_p(ω)`) is
differentiable on a convex set `U ⊆ ℝ^q` with every partial derivative bounded by `M` (the log-score bound), then for
`p, p_Q ∈ U` with `‖p - p_Q‖_∞ ≤ ρ/2` (a cube of side `ρ` and its centre), `|F p - F p_Q| ≤ (q M/2) ρ`, i.e. `C₄ ρ (…)` with
`C₄ = q/2` times the constant of the log-score bound. -/
theorem abs_sub_le_of_partial_bound {q : ℕ} {F : (Fin q → ℝ) → ℝ} {F' : (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ}
    {U : Set (Fin q → ℝ)} (hU : Convex ℝ U) (hF : ∀ x ∈ U, HasFDerivWithinAt F (F' x) U x) {M : ℝ} (hM : 0 ≤ M)
    (hpart : ∀ x ∈ U, ∀ a, |F' x (Pi.single a 1)| ≤ M) {p pQ : Fin q → ℝ} (hp : p ∈ U) (hpQ : pQ ∈ U) {ρ : ℝ}
    (hρ : ‖p - pQ‖ ≤ ρ / 2) : |F p - F pQ| ≤ q * M / 2 * ρ := by
  have hbound : ∀ x ∈ U, ‖F' x‖ ≤ q * M := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ a, v a • (Pi.single a 1 : Fin q → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, ← hv]
    calc ‖∑ a, F' x (v a • Pi.single a 1)‖ ≤ ∑ a, ‖F' x (v a • Pi.single a 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin q, ‖v‖ * M := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (norm_le_pi_norm v a) (hpart x hx a) (abs_nonneg _) (norm_nonneg _)
      _ = q * M * ‖v‖ := by simp; ring
  have := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le hF hbound hpQ hp
  rw [Real.norm_eq_abs] at this
  calc |F p - F pQ| ≤ q * M * ‖p - pQ‖ := this
    _ ≤ q * M * (ρ / 2) := by gcongr
    _ = q * M / 2 * ρ := by ring

/-- `exp{a(1+log(1+r))} = e^a (1+r)^a`. -/
lemma exp_mul_one_add_log (a r : ℝ) (hr : 0 ≤ r) : exp (a * (1 + log (1 + r))) = exp a * (1 + r) ^ a := by
  rw [rpow_def_of_pos (by linarith), ← exp_add]; ring_nf

/-- `(1+J)^u - 1 ≤ u log(1+J) (1+J)^u` for `u, J ≥ 0` (`lem:far-brackets`(ii)), from `e^x - 1 ≤ x e^x`. -/
theorem one_add_rpow_sub_one_le {u J : ℝ} (hu : 0 ≤ u) (hJ : 0 ≤ J) :
    (1 + J) ^ u - 1 ≤ u * log (1 + J) * (1 + J) ^ u := by
  have h1 : 0 < 1 + J := by linarith
  rw [rpow_def_of_pos h1]
  set x := log (1 + J) * u
  have hx : 0 ≤ x := mul_nonneg (log_nonneg (by linarith)) hu
  have key : exp x - 1 ≤ x * exp x := by
    have := add_one_le_exp (-x)
    rw [exp_neg] at this
    have hpos := exp_pos x
    have : 1 - x ≤ (exp x)⁻¹ := by linarith
    have h2 : (1 - x) * exp x ≤ 1 := by
      calc (1 - x) * exp x ≤ (exp x)⁻¹ * exp x := by gcongr
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith
  calc exp x - 1 ≤ x * exp x := key
    _ = u * log (1 + J) * exp x := by simp only [x]; ring

/-- **Abstract folding step** (`lem:far-brackets`(ii)): if `b_j ≤ M w_j a_j` with `w_j ≥ 1`, `a_j ≥ 0` summable and
`∑ (w_j - 1) a_j ≤ D ∑ a_j`, then `∑ b_j ≤ M(1+D) ∑ a_j`. -/
theorem tsum_le_of_weighted {ι : Type*} {a b w : ι → ℝ} {M D : ℝ} (hM : 0 ≤ M)
    (hb : ∀ j, 0 ≤ b j) (hab : ∀ j, b j ≤ M * w j * a j) (hwa : Summable fun j => w j * a j)
    (hD : ∑' j, (w j - 1) * a j ≤ D * ∑' j, a j) (has : Summable a) :
    ∑' j, b j ≤ M * (1 + D) * ∑' j, a j := by
  have hsb : Summable b := Summable.of_nonneg_of_le hb hab (hwa.mul_left M |>.congr fun j => by ring)
  have hsplit : ∑' j, w j * a j = ∑' j, a j + ∑' j, (w j - 1) * a j := by
    have hs2 : Summable fun j => (w j - 1) * a j := (hwa.sub has).congr fun j => by ring
    rw [← has.tsum_add hs2]
    exact tsum_congr fun j => by ring
  calc ∑' j, b j ≤ ∑' j, M * w j * a j := hsb.tsum_le_tsum hab (hwa.mul_left M |>.congr fun j => by ring)
    _ = M * ∑' j, w j * a j := by rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
    _ ≤ M * (∑' j, a j + D * ∑' j, a j) := by rw [hsplit]; gcongr
    _ = M * (1 + D) * ∑' j, a j := by ring

/-- `e^δ - e^{δ/2} ≥ δ/2` for `δ ≥ 0` (`lem:far-brackets`(iii): `(e^δ - e^{δ/2}) Σ[f⁻] ≥ ½ δ λ_min`). -/
theorem exp_sub_exp_half_ge {δ : ℝ} (hδ : 0 ≤ δ) : δ / 2 ≤ exp δ - exp (δ / 2) := by
  have h1 : exp δ = exp (δ / 2) * exp (δ / 2) := by rw [← exp_add]; ring_nf
  have h2 := add_one_le_exp (δ / 2)
  have h3 : 1 ≤ exp (δ / 2) := one_le_exp (by linarith)
  rw [h1]; nlinarith

/-- `ω ↦ log(1+|ω|)` is differentiable off the origin with derivative of norm `≤ (1+|ω|)⁻¹ = w₁(ω)` (any real inner
product space: the norm is differentiable off `0` and `1`-Lipschitz). -/
theorem hasFDerivAt_log_one_add_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ω : E}
    (hω : ω ≠ 0) : ∃ D : E →L[ℝ] ℝ, HasFDerivAt (fun x => Real.log (1 + ‖x‖)) D ω ∧ ‖D‖ ≤ (1 + ‖ω‖)⁻¹ := by
  have hn : DifferentiableAt ℝ (fun x : E => ‖x‖) ω := (contDiffAt_norm ℝ hω (n := 1)).differentiableAt (by simp)
  have hD0 : ‖fderiv ℝ (fun x : E => ‖x‖) ω‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := ω) (lipschitzWith_one_norm (E := E))
    simpa using this
  have hpos : 0 < 1 + ‖ω‖ := by positivity
  refine ⟨(1 + ‖ω‖)⁻¹ • fderiv ℝ (fun x : E => ‖x‖) ω, ?_, ?_⟩
  · exact (hn.hasFDerivAt.const_add 1).log hpos.ne'
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    calc (1 + ‖ω‖)⁻¹ * ‖fderiv ℝ (fun x : E => ‖x‖) ω‖ ≤ (1 + ‖ω‖)⁻¹ * 1 := by gcongr
      _ = (1 + ‖ω‖)⁻¹ := mul_one _


/-- `|log x| ≤ |log ρ| + log(1+a₀) + log(1+ρ)` for `ρ ≤ x ≤ a₀ + ρ`, `ρ > 0`, `a₀ ≥ 0`. -/
lemma abs_log_le_of_between {x r a₀ : ℝ} (hr : 0 < r) (ha : 0 ≤ a₀) (h1 : r ≤ x) (h2 : x ≤ a₀ + r) :
    |Real.log x| ≤ |Real.log r| + Real.log (1 + a₀) + Real.log (1 + r) := by
  have hx : 0 < x := lt_of_lt_of_le hr h1
  have hla := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + a₀)
  have hlr := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + r)
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1)]
    have : Real.log x ≤ Real.log ((1 + a₀) * (1 + r)) := Real.log_le_log hx (by nlinarith)
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [abs_nonneg (Real.log r)]
  · rw [abs_of_neg (Real.log_neg hx hx1)]
    have : Real.log r ≤ Real.log x := Real.log_le_log hr h1
    have : Real.log r < 0 := lt_of_le_of_lt this (Real.log_neg hx hx1)
    rw [abs_of_neg this]
    linarith [Real.log_le_log hr h1]


end GaussianLean
