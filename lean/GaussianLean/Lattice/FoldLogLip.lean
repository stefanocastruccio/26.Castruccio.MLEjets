import GaussianLean.Lattice.FoldingEuclid

/-!
# Log-Lipschitz bound for a folded density, with the density `C¹` only off the origin

`lem:foldgen` applied to `∇g` (the step of `lem:far-sparse` "`|∇ log g_h| ≤ Ch` on `B'_h`"), in multiplicative form and
without differentiating the folded series: if `g > 0` is differentiable off the origin with `‖∇g‖ ≤ A w₁ g` there, and
every alias `y + 2πq/h` of every point `y` of the segment `[ω, ω+ζ]` has norm `≥ ρ > 0`, then
`g_h(ω+ζ) ≤ exp(A(1+ρ)⁻¹|ζ|) g_h(ω)` (`foldSum_le_exp_mul`): termwise mean value theorem for `log g` on the aliased
segments (which avoid the origin), then summation. Also `exp x - 1 ≤ x eˣ` and the per-coordinate alias bound
`|ω|_∞ ≤ |ω + 2πq/h|_∞` for `|ω|_∞ ≤ π/h` (`norm_le_norm_add_alias`).
-/

noncomputable section
namespace GaussianLean
open Real Set

variable {d : ℕ}

/-- `eˣ - 1 ≤ x eˣ`. -/
lemma exp_sub_one_le_mul_exp (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h1 := add_one_le_exp (-x)
  have he := exp_pos x
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  nlinarith

/-- `1 - e^{-x} ≤ x`. -/
lemma one_sub_exp_neg_le (x : ℝ) : 1 - exp (-x) ≤ x := by
  have := add_one_le_exp (-x); linarith

/-- **Termwise log-Lipschitz bound**: if `f > 0`, `f` has derivative `f'` with `‖f'‖ ≤ A w₁ f` at every point of norm
`≥ ρ > 0`, and the segment `[x, x+ζ]` stays at norm `≥ ρ`, then `f(x+ζ) ≤ exp(A(1+ρ)⁻¹|ζ|) f(x)`. -/
lemma le_exp_mul_of_logGrad {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A ρ : ℝ}
    (hA : 0 ≤ A) (hρ : 0 < ρ) (hpos : ∀ y, 0 < f y)
    (hf : ∀ y, ρ ≤ ‖y‖ → HasFDerivAt f (f' y) y) (hf' : ∀ y, ρ ≤ ‖y‖ → ‖f' y‖ ≤ A * wEnv 1 y * f y)
    (x ζ : Fin d → ℝ) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ ‖x + t • ζ‖) :
    f (x + ζ) ≤ exp (A * (1 + ρ)⁻¹ * ‖ζ‖) * f x := by
  have hs : ∀ y ∈ segment ℝ x (x + ζ), ρ ≤ ‖y‖ := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    simpa using hseg t ht
  have hD : ∀ y ∈ segment ℝ x (x + ζ),
      HasFDerivWithinAt (fun z => Real.log (f z)) ((f y)⁻¹ • f' y) (segment ℝ x (x + ζ)) y :=
    fun y hy => ((hf y (hs y hy)).log (hpos y).ne').hasFDerivWithinAt
  have hB : ∀ y ∈ segment ℝ x (x + ζ), ‖(f y)⁻¹ • f' y‖ ≤ A * (1 + ρ)⁻¹ := by
    intro y hy
    have hy' := hs y hy
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos y), inv_mul_le_iff₀ (hpos y)]
    have hw : wEnv 1 y ≤ (1 + ρ)⁻¹ := by
      unfold wEnv
      rw [← Real.rpow_neg_one (1 + ρ)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have := hf' y hy'
    have := hpos y
    calc ‖f' y‖ ≤ A * wEnv 1 y * f y := hf' y hy'
      _ ≤ A * (1 + ρ)⁻¹ * f y := by gcongr
      _ = f y * (A * (1 + ρ)⁻¹) := by ring
  have hmv := (convex_segment x (x + ζ)).norm_image_sub_le_of_norm_hasFDerivWithin_le hD hB
    (left_mem_segment ℝ x (x + ζ)) (right_mem_segment ℝ x (x + ζ))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at hmv
  have hl : Real.log (f (x + ζ)) ≤ Real.log (f x) + A * (1 + ρ)⁻¹ * ‖ζ‖ := by
    have := (abs_le.1 hmv).2; linarith
  calc f (x + ζ) = exp (Real.log (f (x + ζ))) := (exp_log (hpos _)).symm
    _ ≤ exp (Real.log (f x) + A * (1 + ρ)⁻¹ * ‖ζ‖) := exp_le_exp.2 hl
    _ = exp (A * (1 + ρ)⁻¹ * ‖ζ‖) * f x := by rw [exp_add, exp_log (hpos _), mul_comm]

/-- **Folded log-Lipschitz bound** (`lem:foldgen` for `∇g`, multiplicative form): with the two-sided decay
`c(1+|η|)^{-s} ≤ f ≤ C(1+|η|)^{-s}`, `s > d`, `f` differentiable with `‖f'‖ ≤ A w₁ f` at points of norm `≥ ρ`, and
all aliases of the segment `[ω, ω+ζ]` at norm `≥ ρ > 0`: `f_h(ω+ζ) ≤ exp(A(1+ρ)⁻¹|ζ|) f_h(ω)`. -/
theorem foldSum_le_exp_mul {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {A c C s h ρ : ℝ}
    (hc : 0 < c) (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hs : (d : ℝ) < s) (hh : 0 < h) (hA : 0 ≤ A) (hρ : 0 < ρ)
    (hf : ∀ y, ρ ≤ ‖y‖ → HasFDerivAt f (f' y) y) (hf' : ∀ y, ρ ≤ ‖y‖ → ‖f' y‖ ≤ A * wEnv 1 y * f y)
    (ω ζ : Fin d → ℝ) (hseg : ∀ q : Fin d → ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ ‖ω + t • ζ + (2 * π / h) • intVec q‖) :
    foldSum h f (ω + ζ) ≤ exp (A * (1 + ρ)⁻¹ * ‖ζ‖) * foldSum h f ω := by
  have hpos : ∀ y, 0 < f y := fun y => lt_of_lt_of_le (by positivity) (hlo y)
  have hf0 : ∀ y, 0 ≤ f y := fun y => (hpos y).le
  unfold foldSum
  rw [← tsum_mul_left]
  refine (summable_fold_of_le hh hs hf0 hhi (ω + ζ)).tsum_le_tsum (fun q => ?_)
    ((summable_fold_of_le hh hs hf0 hhi ω).mul_left _)
  have e : ω + ζ + (2 * π / h) • intVec q = (ω + (2 * π / h) • intVec q) + ζ := by abel
  rw [e]
  refine le_exp_mul_of_logGrad hA hρ hpos hf hf' _ ζ (fun t ht => ?_)
  have e2 : ω + (2 * π / h) • intVec q + t • ζ = ω + t • ζ + (2 * π / h) • intVec q := by abel
  rw [e2]; exact hseg q t ht

/-- On the cell, aliases do not decrease the sup norm: `|ω_i| ≤ π/h` for all `i` gives `|ω|_∞ ≤ |ω + 2πq/h|_∞`. -/
lemma norm_le_norm_add_alias {h : ℝ} (hh : 0 < h) {ω : Fin d → ℝ} (hω : ∀ i, |ω i| ≤ π / h)
    (q : Fin d → ℤ) : ‖ω‖ ≤ ‖ω + (2 * π / h) • intVec q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine le_trans ?_ (norm_le_pi_norm (ω + (2 * π / h) • intVec q) i)
  simp only [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]
  have hi := hω i
  rcases eq_or_ne (q i) 0 with h0 | h0
  · simp [h0]
  · have hp : (1 : ℝ) ≤ |((q i : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
    have h2 : 2 * π / h ≤ |2 * π / h * (q i : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / h)]
      nlinarith [show (0 : ℝ) < 2 * π / h by positivity]
    have := abs_sub_abs_le_abs_sub (2 * π / h * (q i : ℝ)) (-(ω i))
    rw [abs_neg, sub_neg_eq_add, add_comm] at this
    have e : 2 * π / h = 2 * (π / h) := by ring
    linarith

end GaussianLean
