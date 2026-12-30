import MLEJets.Bridge.NoiseLinChart_53p

/-!
# the one-step estimator in the paper's linear noise coordinate (review 53l, D4, lemma (ii); generic part)

The paper's one-step estimator (`thm:efficiency`(b)) is `ϑ̃ + Iₙ(ϑ̃,η*)⁻¹∇ℓₙ(ϑ̃,η*)` in the raw coordinates
`(ϑ, σ_ε²)`. On the local scale `v = Δₙ⁻¹(ϑ − ϑ₀)`, with the noise variance linear, it reads
`T^lin = ṽ + Î_lin⁻¹ sc_lin(ṽ,η*)`. Here `sc_lin(v) = ∇_v ℓ(noisyLinG v)` is the score in the linear coordinate
and `Î_lin` approximates the information in that coordinate.

The model coordinate is `u = noisyLinG v` (noise coordinate `uₑ = log(1 + cₙvₑ)/cₙ`, `cₙ = Δₙ,ε/σ₀²`). Write
`k(v) = (1,…,1, 1 + cₙvₑ)`, so `∂u/∂v = diag(k)⁻¹`. The chain rule then gives
* `sc_lin(v) = k(v)⁻¹ ⊙ sc_u(noisyLinG v)` (`hasDerivAt_linG_ray_53p` for the noise coordinate,
  `noisyLinG_add_single_castSucc_53p` for the jets);
* `I_lin(v) = diag(k)⁻¹ I_u(noisyLinG v) diag(k)⁻¹`.

This file compares the two estimators. With `ũ = noisyLinG ṽ` and `Î = diag(k) Î_lin diag(k)`, the log-chart
one-step `T = ũ + Î⁻¹sc_u(ũ)` equals `ũ + k⁻¹ ⊙ δv` with `δv = Î_lin⁻¹ sc_lin(ṽ)` (`inv_diag_conj_mulVec_53p`).
Its paper coordinate `noisyLinH T` differs from `T^lin = ṽ + δv` only in the noise coordinate:
* the difference is `(1+cₙṽₑ)(e^x − 1 − x)/cₙ` with `x = cₙ(1+cₙṽₑ)⁻¹δvₑ` (`step_alg_53p`);
* it is bounded by `cₙ(1+cₙṽₑ)⁻¹δvₑ²` (`linH_step_sub_le_53p`);
* it is `o_P(1)` when `ṽ` and `T` are `O_P(1)` (`convP_linH_step_53p`).

Then `convP_onestep_lin_53p`: if the log-chart one-step expands, `T = Vₙ + o_P(1)`, so does the paper's,
`T^lin = Vₙ + o_P(1)`. Also:
* `bddP_noisyLinG_53p`: `ṽ = O_P(1)` gives `noisyLinG ṽ = O_P(1)`, which is the pilot condition in the model
  coordinate;
* `convP_admissible_lin_53p`: admissibility of `Î_lin` for `I_lin(ṽ)` gives admissibility of
  `Î = diag(k)Î_lin diag(k)` for `I_u(ũ)`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- `k(v) = ∂v/∂u`: `1` on the jet coordinates, `1 + cₙvₑ` (`cₙ = Δₙ,ε/σ₀²`) on the noise coordinate. -/
def kLin_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ :=
  Function.update (fun _ => (1 : ℝ)) (Fin.last q) (1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))

lemma kLin_last_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v : Fin (q + 1) → ℝ) :
    kLin_53p Δ σ0sq n v (Fin.last q) = 1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q) := by
  simp [kLin_53p]

lemma kLin_castSucc_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v : Fin (q + 1) → ℝ)
    (j : Fin q) : kLin_53p Δ σ0sq n v (Fin.castSucc j) = 1 := by
  simp [kLin_53p, Fin.castSucc_ne_last]

lemma kLin_ne_zero_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v : Fin (q + 1) → ℝ)
    (hv : 0 < 1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q)) (a : Fin (q + 1)) : kLin_53p Δ σ0sq n v a ≠ 0 := by
  by_cases ha : a = Fin.last q
  · subst ha; rw [kLin_last_53p]; exact hv.ne'
  · simp [kLin_53p, ha]

/-- **The paper's one-step estimator in the linear coordinate**, on the normalised scale: pilot `v`, normalised
information estimate `M` (`Δ Î_lin Δ`), log-chart score `g` at `noisyLinG v`. It returns
`v + M⁻¹(k(v)⁻¹ ⊙ g)`, where `k(v)⁻¹ ⊙ g = sc_lin(v)` is the score in the linear coordinate. -/
def oneStepLin_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v : Fin (q + 1) → ℝ)
    (M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (g : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ :=
  v + M⁻¹ *ᵥ (fun b => (kLin_53p Δ σ0sq n v b)⁻¹ * g b)

/-! ### Chain rule: the score in the linear coordinate -/

/-- Moving a jet coordinate of the paper's parameter moves the model coordinate in the same way. -/
lemma noisyLinG_add_single_castSucc_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ)
    (v : Fin (q + 1) → ℝ) (j : Fin q) (t : ℝ) :
    P1ScoreFamily.noisyLinG Δ σ0sq n (v + t • Pi.single (Fin.castSucc j) 1) =
      P1ScoreFamily.noisyLinG Δ σ0sq n v + t • Pi.single (Fin.castSucc j) 1 := by
  ext i
  by_cases hi : i = Fin.last q
  · subst hi
    have hne : Fin.last q ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
    simp [P1ScoreFamily.noisyLinG, hne]
  · simp [P1ScoreFamily.noisyLinG, Function.update_of_ne hi]

/-- **Chain rule, noise coordinate**: if `s ↦ f(u₀ + s eₑ)` has derivative `c` at `0`, where
`u₀ = noisyLinG v` and `1 + cₙvₑ > 0`, then `t ↦ f(noisyLinG(v + t eₑ))` has derivative `k(v)ₑ⁻¹ c` at `0`. So the
score in the paper's linear coordinate is `k(v)⁻¹ ⊙` the log-chart score at `noisyLinG v`. -/
lemma hasDerivAt_linG_ray_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ)
    (hΔ : 0 < Δ n (Fin.last q)) (v : Fin (q + 1) → ℝ)
    (hv : 0 < 1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q)) (f : (Fin (q + 1) → ℝ) → ℝ) {c : ℝ}
    (hf : HasDerivAt (fun s : ℝ => f (P1ScoreFamily.noisyLinG Δ σ0sq n v + s • Pi.single (Fin.last q) 1)) c 0) :
    HasDerivAt (fun t : ℝ => f (P1ScoreFamily.noisyLinG Δ σ0sq n (v + t • Pi.single (Fin.last q) 1)))
      ((kLin_53p Δ σ0sq n v (Fin.last q))⁻¹ * c) 0 := by
  set s := Δ n (Fin.last q) / σ0sq with hs
  have hs0 : 0 < s := div_pos hΔ hσ
  set y := 1 + s * v (Fin.last q) with hy
  -- the noise coordinate along the ray
  set g : ℝ → ℝ := fun t => Real.log (1 + s * (v (Fin.last q) + t)) / s - Real.log y / s with hg
  have hray : ∀ t, P1ScoreFamily.noisyLinG Δ σ0sq n (v + t • Pi.single (Fin.last q) 1) =
      P1ScoreFamily.noisyLinG Δ σ0sq n v + g t • Pi.single (Fin.last q) 1 := fun t => by
    ext i
    by_cases hi : i = Fin.last q
    · subst hi
      simp only [P1ScoreFamily.noisyLinG, Pi.add_apply, Pi.smul_apply, Function.update_self, Pi.single_eq_same,
        smul_eq_mul, mul_one, hg, hy, hs]
      have hΔ' := hΔ.ne'
      have hσ' := hσ.ne'
      rw [show Δ n (Fin.last q) * (v (Fin.last q) + t) / σ0sq = Δ n (Fin.last q) / σ0sq * (v (Fin.last q) + t)
        by ring, show Δ n (Fin.last q) * v (Fin.last q) / σ0sq = Δ n (Fin.last q) / σ0sq * v (Fin.last q) by ring]
      field_simp
      ring
    · simp [P1ScoreFamily.noisyLinG, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  have hg0 : g 0 = 0 := by simp [hg, hy]
  have hgd : HasDerivAt g (y⁻¹) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + s * (v (Fin.last q) + t)) s 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add (v (Fin.last q))).const_mul s
      simpa using this.const_add 1
    have h2 := (h1.log (by simpa [hy] using hv.ne')).div_const s
    have h3 := h2.sub_const (Real.log y / s)
    convert h3 using 1
    have hy0 : 1 + s * v (Fin.last q) ≠ 0 := hv.ne'
    simp only [add_zero, hy]
    field_simp
  have hf' : HasDerivAt (fun s' : ℝ => f (P1ScoreFamily.noisyLinG Δ σ0sq n v + s' • Pi.single (Fin.last q) 1))
      c (g 0) := by rw [hg0]; exact hf
  have hc := hf'.comp (0 : ℝ) hgd
  rw [kLin_last_53p]
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
  simp only [Function.comp, hray t]

/-! ### The algebra of the two one-step estimators -/

/-- `(diag(k) M diag(k))⁻¹ g = k⁻¹ ⊙ M⁻¹(k⁻¹ ⊙ g)` for `k` without zeros. -/
lemma inv_diag_conj_mulVec_53p {q : ℕ} (k : Fin q → ℝ) (hk : ∀ a, k a ≠ 0) (M : Matrix (Fin q) (Fin q) ℝ)
    (g : Fin q → ℝ) :
    (Matrix.diagonal k * M * Matrix.diagonal k)⁻¹ *ᵥ g = fun a => (k a)⁻¹ * (M⁻¹ *ᵥ fun b => (k b)⁻¹ * g b) a := by
  have hinv : (Matrix.diagonal k)⁻¹ = Matrix.diagonal fun a => (k a)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (hk a)
  have hd : ∀ v w : Fin q → ℝ, Matrix.diagonal v *ᵥ w = fun x => v x * w x := fun v w =>
    funext fun x => Matrix.mulVec_diagonal v w x
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd, hd]

/-- Pure algebra: `((1+sv)E − 1)/s − (v + w) = (1+sv)(E − 1 − X)/s` when `(1+sv)X = sw`. -/
lemma step_alg_53p (s v w X E : ℝ) (hs : s ≠ 0) (hyx : (1 + s * v) * X = s * w) :
    ((1 + s * v) * E - 1) / s - (v + w) = (1 + s * v) * (E - 1 - X) / s := by
  have h : (1 + s * v) * (E - 1 - X) = (1 + s * v) * E - 1 - s * v - s * w := by
    linear_combination (-1 : ℝ) * hyx
  rw [h]
  field_simp
  ring

/-- The scalar bound behind `linH_step_sub_le_53p`. -/
lemma step_real_le_53p (s v w : ℝ) (hs : 0 < s) (hy : 0 < 1 + s * v)
    (hx : |s * ((1 + s * v)⁻¹ * w)| ≤ 1) :
    |((1 + s * v) * Real.exp (s * ((1 + s * v)⁻¹ * w)) - 1) / s - (v + w)| ≤ s * ((1 + s * v)⁻¹ * w ^ 2) := by
  have hyx : (1 + s * v) * (s * ((1 + s * v)⁻¹ * w)) = s * w := by
    field_simp
  rw [step_alg_53p s v w _ _ hs.ne' hyx, abs_div, abs_mul, abs_of_pos hy, abs_of_pos hs]
  have hb := Real.abs_exp_sub_one_sub_id_le hx
  calc (1 + s * v) * |Real.exp (s * ((1 + s * v)⁻¹ * w)) - 1 - s * ((1 + s * v)⁻¹ * w)| / s
      ≤ (1 + s * v) * (s * ((1 + s * v)⁻¹ * w)) ^ 2 / s := by gcongr
    _ = s * ((1 + s * v)⁻¹ * w ^ 2) := by
      field_simp

/-- **The noise term of lemma (ii)** (deterministic): with `ũ = noisyLinG v`, the paper's coordinate of
`ũ + k(v)⁻¹ ⊙ w` differs from `v + w` by at most `cₙ(1+cₙvₑ)⁻¹wₑ²` (sup norm), when `1 + cₙvₑ > 0` and
`|cₙ(1+cₙvₑ)⁻¹wₑ| ≤ 1`. -/
lemma linH_step_sub_le_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ)
    (hΔ : 0 < Δ n (Fin.last q)) (v w : Fin (q + 1) → ℝ)
    (hv : 0 < 1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))
    (hx : |Δ n (Fin.last q) / σ0sq * ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))⁻¹ * w (Fin.last q))| ≤ 1) :
    ‖P1ScoreFamily.noisyLinH Δ σ0sq n
        (P1ScoreFamily.noisyLinG Δ σ0sq n v + fun a => (kLin_53p Δ σ0sq n v a)⁻¹ * w a) - (v + w)‖ ≤
      Δ n (Fin.last q) / σ0sq * ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))⁻¹ * w (Fin.last q) ^ 2) := by
  have hs0 : 0 < Δ n (Fin.last q) / σ0sq := div_pos hΔ hσ
  have hR : 0 ≤ Δ n (Fin.last q) / σ0sq * ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))⁻¹ *
      w (Fin.last q) ^ 2) := by positivity
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  by_cases hi : i = Fin.last q
  · subst hi
    rw [Real.norm_eq_abs, Pi.sub_apply, P1ScoreFamily.noisyLinH_last, Pi.add_apply,
      P1ScoreFamily.noisyLinG_last, kLin_last_53p, Pi.add_apply]
    have harg : Δ n (Fin.last q) * (σ0sq * Real.log (1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq) /
        Δ n (Fin.last q) + (1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))⁻¹ * w (Fin.last q)) / σ0sq =
        Real.log (1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q)) +
          Δ n (Fin.last q) / σ0sq * ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))⁻¹ * w (Fin.last q)) := by
      rw [show Δ n (Fin.last q) * v (Fin.last q) / σ0sq = Δ n (Fin.last q) / σ0sq * v (Fin.last q) by ring]
      have := hΔ.ne'
      have := hσ.ne'
      field_simp
    rw [harg, Real.exp_add, Real.exp_log hv]
    have e : σ0sq * ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q)) *
        Real.exp (Δ n (Fin.last q) / σ0sq * ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))⁻¹ *
          w (Fin.last q))) - 1) / Δ n (Fin.last q) =
        ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q)) *
          Real.exp (Δ n (Fin.last q) / σ0sq * ((1 + Δ n (Fin.last q) / σ0sq * v (Fin.last q))⁻¹ *
            w (Fin.last q))) - 1) / (Δ n (Fin.last q) / σ0sq) := by
      rw [div_div_eq_mul_div]; ring
    rw [e]
    exact step_real_le_53p _ _ _ hs0 hv hx
  · have h0 : (P1ScoreFamily.noisyLinH Δ σ0sq n
        (P1ScoreFamily.noisyLinG Δ σ0sq n v + fun a => (kLin_53p Δ σ0sq n v a)⁻¹ * w a) - (v + w)) i = 0 := by
      simp [P1ScoreFamily.noisyLinH, P1ScoreFamily.noisyLinG, kLin_53p, Function.update_of_ne hi]
    rw [h0, norm_zero]
    exact hR

/-! ### Probabilistic part -/

/-- `|log(1+x)| ≤ 2|x|` for `|x| ≤ 1/2`. -/
lemma abs_log_one_add_le_53p {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx' := abs_le.1 hx
  have hpos : 0 < 1 + x := by linarith
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  rw [abs_le]
  constructor
  · have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [this] at h2
    have h3 : -(2 * |x|) ≤ x / (1 + x) := by
      rcases le_total 0 x with h | h
      · have : 0 ≤ x / (1 + x) := div_nonneg h hpos.le
        linarith [abs_nonneg x]
      · rw [abs_of_nonpos h, le_div_iff₀ hpos]
        nlinarith
    linarith
  · have : x ≤ 2 * |x| := by linarith [le_abs_self x, abs_nonneg x]
    linarith

/-- `‖noisyLinG v‖ ≤ 2‖v‖` when `cₙ‖v‖ ≤ 1/2`. -/
lemma noisyLinG_norm_le_53p {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (n : ℕ)
    (hΔ : 0 < Δ n (Fin.last q)) (v : Fin (q + 1) → ℝ) (hv : Δ n (Fin.last q) / σ0sq * ‖v‖ ≤ 1 / 2) :
    ‖P1ScoreFamily.noisyLinG Δ σ0sq n v‖ ≤ 2 * ‖v‖ := by
  have hs0 : 0 < Δ n (Fin.last q) / σ0sq := div_pos hΔ hσ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hvi : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
  by_cases hi : i = Fin.last q
  · subst hi
    rw [P1ScoreFamily.noisyLinG_last, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at hvi
    have hx : |Δ n (Fin.last q) * v (Fin.last q) / σ0sq| ≤ 1 / 2 := by
      rw [show Δ n (Fin.last q) * v (Fin.last q) / σ0sq = Δ n (Fin.last q) / σ0sq * v (Fin.last q) by ring,
        abs_mul, abs_of_pos hs0]
      exact (mul_le_mul_of_nonneg_left hvi hs0.le).trans hv
    have hl := abs_log_one_add_le_53p hx
    rw [show σ0sq * Real.log (1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq) / Δ n (Fin.last q) =
      Real.log (1 + Δ n (Fin.last q) * v (Fin.last q) / σ0sq) / (Δ n (Fin.last q) / σ0sq) by
        rw [div_div_eq_mul_div]; ring, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    calc _ ≤ 2 * |Δ n (Fin.last q) * v (Fin.last q) / σ0sq| := hl
      _ = 2 * |v (Fin.last q)| * (Δ n (Fin.last q) / σ0sq) := by
        rw [show Δ n (Fin.last q) * v (Fin.last q) / σ0sq = Δ n (Fin.last q) / σ0sq * v (Fin.last q) by ring,
          abs_mul, abs_of_pos hs0]; ring
      _ ≤ 2 * ‖v‖ * (Δ n (Fin.last q) / σ0sq) := by gcongr
  · rw [show P1ScoreFamily.noisyLinG Δ σ0sq n v i = v i by simp [P1ScoreFamily.noisyLinG, Function.update_of_ne hi]]
    linarith [norm_nonneg (v i)]

/-- **The pilot in the model coordinate**: `ṽ = O_P(1)` and `cₙ → 0` give `noisyLinG ṽ = O_P(1)`. -/
theorem bddP_noisyLinG_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {V : ∀ n, Ω n → Fin (q + 1) → ℝ} (hV : AsymptoticStats.BddP P (fun n ω => ‖V n ω‖)) :
    AsymptoticStats.BddP P (fun n ω => ‖P1ScoreFamily.noisyLinG Δ σ0sq n (V n ω)‖) := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hV δ hδ
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs0 : Tendsto (fun n => Δ n (Fin.last q) / σ0sq) atTop (𝓝 0) := by
    simpa using hΔ0.div_const σ0sq
  have ha := hs0.mul_const M'
  rw [zero_mul] at ha
  refine ⟨2 * M', ?_⟩
  filter_upwards [hM, (tendsto_order.1 ha).2 (1 / 2) (by norm_num)] with n hn h1
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  rw [not_lt, abs_norm] at hle
  rw [abs_norm] at hω
  have hsn : 0 < Δ n (Fin.last q) / σ0sq := div_pos (hΔ n) hσ
  have hX' : ‖V n ω‖ ≤ M' := hle.trans (le_max_left _ _)
  have := noisyLinG_norm_le_53p Δ hσ n (hΔ n) (V n ω) ((mul_le_mul_of_nonneg_left hX' hsn.le).trans h1.le)
  linarith

/-- **The noise term is `o_P(1)`** (review D4, lemma (ii)). Suppose `ṽ = O_P(1)`, `Tₙ = O_P(1)`, `cₙ → 0`, and
`Tₙ = noisyLinG ṽ + k(ṽ)⁻¹ ⊙ wₙ` whenever `cₙ‖ṽ‖ ≤ 1/2`. Then `noisyLinH Tₙ − (ṽ + wₙ) = o_P(1)`. -/
theorem convP_linH_step_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {V T w : ∀ n, Ω n → Fin (q + 1) → ℝ} (hV : AsymptoticStats.BddP P (fun n ω => ‖V n ω‖))
    (hT : AsymptoticStats.BddP P (fun n ω => ‖T n ω‖))
    (hTw : ∀ n ω, Δ n (Fin.last q) / σ0sq * ‖V n ω‖ ≤ 1 / 2 →
      T n ω = P1ScoreFamily.noisyLinG Δ σ0sq n (V n ω) + fun a => (kLin_53p Δ σ0sq n (V n ω) a)⁻¹ * w n ω a) :
    AsymptoticStats.ConvP P (fun n ω => ‖P1ScoreFamily.noisyLinH Δ σ0sq n (T n ω) - (V n ω + w n ω)‖) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨M1, hM1⟩ := hV (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨M2, hM2⟩ := hT (δ / 2) (ENNReal.half_pos hδ.ne')
  set M := max (max M1 M2) 1 with hMdef
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs0 : Tendsto (fun n => Δ n (Fin.last q) / σ0sq) atTop (𝓝 0) := by
    simpa using hΔ0.div_const σ0sq
  -- smallness of `cₙ`
  have ha := hs0.mul_const M
  have hb := hs0.mul_const (12 * M)
  have hc := hs0.mul_const (72 * M ^ 2)
  rw [zero_mul] at ha hb hc
  filter_upwards [hM1, hM2, (tendsto_order.1 ha).2 (1 / 2) (by norm_num), (tendsto_order.1 hb).2 1 one_pos,
    (tendsto_order.1 hc).2 ε hε] with n hn1 hn2 h1 h2 h3
  calc P n {ω | ε ≤ |‖P1ScoreFamily.noisyLinH Δ σ0sq n (T n ω) - (V n ω + w n ω)‖|}
      ≤ P n ({ω | M1 < |‖V n ω‖|} ∪ {ω | M2 < |‖T n ω‖|}) := measure_mono fun ω hω => ?_
    _ ≤ P n {ω | M1 < |‖V n ω‖|} + P n {ω | M2 < |‖T n ω‖|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hn1 hn2
    _ = δ := ENNReal.add_halves δ
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hne
  push Not at hne
  obtain ⟨hV1, hT1⟩ := hne
  rw [abs_norm] at hV1 hT1 hω
  have hs := div_pos (hΔ n) hσ
  set s := Δ n (Fin.last q) / σ0sq with hsdef
  have hVM : ‖V n ω‖ ≤ M := hV1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hTM : ‖T n ω‖ ≤ M := hT1.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hsV : s * ‖V n ω‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hVM hs.le).trans h1.le
  have hvl : |V n ω (Fin.last q)| ≤ ‖V n ω‖ := by
    have := norm_le_pi_norm (V n ω) (Fin.last q); rwa [Real.norm_eq_abs] at this
  have hsv : |s * V n ω (Fin.last q)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hs]; exact (mul_le_mul_of_nonneg_left hvl hs.le).trans hsV
  have hy : 1 / 2 ≤ 1 + s * V n ω (Fin.last q) := by linarith [(abs_le.1 hsv).1]
  have hy0 : 0 < 1 + s * V n ω (Fin.last q) := by linarith
  have hyle : 1 + s * V n ω (Fin.last q) ≤ 3 / 2 := by linarith [(abs_le.1 hsv).2]
  have hTe := hTw n ω hsV
  -- `w = k ⊙ (T − ũ)`
  have hwl : w n ω (Fin.last q) =
      (1 + s * V n ω (Fin.last q)) * (T n ω (Fin.last q) - P1ScoreFamily.noisyLinG Δ σ0sq n (V n ω) (Fin.last q)) := by
    rw [hTe, Pi.add_apply, add_sub_cancel_left, kLin_last_53p, ← hsdef]
    field_simp
  have hG := noisyLinG_norm_le_53p Δ hσ n (hΔ n) (V n ω) hsV
  have hGl : |P1ScoreFamily.noisyLinG Δ σ0sq n (V n ω) (Fin.last q)| ≤ 2 * M := by
    have := norm_le_pi_norm (P1ScoreFamily.noisyLinG Δ σ0sq n (V n ω)) (Fin.last q)
    rw [Real.norm_eq_abs] at this
    linarith
  have hTl : |T n ω (Fin.last q)| ≤ M := by
    have := norm_le_pi_norm (T n ω) (Fin.last q); rw [Real.norm_eq_abs] at this; linarith
  have hwM : |w n ω (Fin.last q)| ≤ 6 * M := by
    rw [hwl, abs_mul, abs_of_pos hy0]
    have h4 : |T n ω (Fin.last q) - P1ScoreFamily.noisyLinG Δ σ0sq n (V n ω) (Fin.last q)| ≤ 3 * M :=
      (abs_sub _ _).trans (by linarith)
    calc (1 + s * V n ω (Fin.last q)) * |T n ω (Fin.last q) - _| ≤ 2 * (3 * M) := by
          gcongr; linarith
      _ = 6 * M := by ring
  have hyinv : (1 + s * V n ω (Fin.last q))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hy0 (by norm_num)]; linarith
  have hx : |s * ((1 + s * V n ω (Fin.last q))⁻¹ * w n ω (Fin.last q))| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (inv_pos.2 hy0)]
    calc s * ((1 + s * V n ω (Fin.last q))⁻¹ * |w n ω (Fin.last q)|) ≤ s * (2 * (6 * M)) := by gcongr
      _ = s * (12 * M) := by ring
      _ ≤ 1 := h2.le
  have hbd := linH_step_sub_le_53p Δ hσ n (hΔ n) (V n ω) (w n ω) hy0 hx
  rw [← hTe] at hbd
  have hfin : s * ((1 + s * V n ω (Fin.last q))⁻¹ * w n ω (Fin.last q) ^ 2) < ε := by
    have hw2 : w n ω (Fin.last q) ^ 2 ≤ (6 * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwM 2
    calc s * ((1 + s * V n ω (Fin.last q))⁻¹ * w n ω (Fin.last q) ^ 2) ≤ s * (2 * (6 * M) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hyinv hw2 (sq_nonneg _) (by norm_num)) hs.le
      _ = s * (72 * M ^ 2) := by ring
      _ < ε := h3
  linarith

/-- **The paper's one-step expands as the log-chart one does** (review D4, lemma (ii) + lemma (i)): with the
hypotheses of `convP_linH_step_53p`, if `Tₙ − Vₙ' = o_P(1)` for a sequence `Vₙ'` within `o_P(1)` of an `O_P(1)`
sequence `Wₙ`, then `(ṽ + wₙ) − Vₙ' = o_P(1)`. -/
theorem convP_onestep_lin_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {V T w Vc W : ∀ n, Ω n → Fin (q + 1) → ℝ} (hV : AsymptoticStats.BddP P (fun n ω => ‖V n ω‖))
    (hTw : ∀ n ω, Δ n (Fin.last q) / σ0sq * ‖V n ω‖ ≤ 1 / 2 →
      T n ω = P1ScoreFamily.noisyLinG Δ σ0sq n (V n ω) + fun a => (kLin_53p Δ σ0sq n (V n ω) a)⁻¹ * w n ω a)
    (hTV : AsymptoticStats.ConvP P (fun n ω => ‖T n ω - Vc n ω‖))
    (hVW : AsymptoticStats.ConvP P (fun n ω => ‖Vc n ω - W n ω‖))
    (hW : AsymptoticStats.BddP P (fun n ω => ‖W n ω‖)) :
    AsymptoticStats.ConvP P (fun n ω => ‖(V n ω + w n ω) - Vc n ω‖) := by
  have hT : AsymptoticStats.BddP P (fun n ω => ‖T n ω‖) :=
    ((hTV.bddP.add hVW.bddP).add hW).of_abs_le fun n ω => by
      rw [abs_norm]
      refine le_trans ?_ (le_abs_self _)
      calc ‖T n ω‖ = ‖(T n ω - Vc n ω) + (Vc n ω - W n ω) + W n ω‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
  have h1 := convP_linH_step_53p Δ hσ hΔ hΔ0 hV hT hTw
  have h2 := convP_noisyLinH_53p Δ hσ hΔ hΔ0 hT
  refine ((h1.add h2).add hTV).of_abs_le fun n ω => ?_
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  calc ‖(V n ω + w n ω) - Vc n ω‖ =
      ‖-(P1ScoreFamily.noisyLinH Δ σ0sq n (T n ω) - (V n ω + w n ω)) +
        (P1ScoreFamily.noisyLinH Δ σ0sq n (T n ω) - T n ω) + (T n ω - Vc n ω)‖ := by congr 1; abel
    _ ≤ _ := by
      refine norm_add₃_le.trans ?_
      rw [norm_neg]

/-- The bad event `cₙ‖ṽ‖ > 1/2` has probability tending to `0` when `ṽ = O_P(1)` and `cₙ → 0`. -/
theorem tendsto_bad_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    {s : ℕ → ℝ} (hs0 : Tendsto s atTop (𝓝 0))
    {V : ∀ n, Ω n → Fin (q + 1) → ℝ} (hV : AsymptoticStats.BddP P (fun n ω => ‖V n ω‖)) :
    Tendsto (fun n => P n {ω | 1 / 2 < s n * ‖V n ω‖}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨M, hM⟩ := hV δ hδ
  set M' := max M 1 with hM'
  have ha := hs0.mul_const M'
  rw [zero_mul] at ha
  filter_upwards [hM, (tendsto_order.1 ha).2 (1 / 2) (by norm_num),
    (tendsto_order.1 hs0).1 (-1) (by norm_num)] with n hn h1 h2
  refine le_trans (measure_mono fun ω hω => ?_) hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_norm]
  by_contra hle
  rw [not_lt] at hle
  have hX' : ‖V n ω‖ ≤ M' := hle.trans (le_max_left _ _)
  rcases le_or_gt 0 (s n) with hs | hs
  · have := mul_le_mul_of_nonneg_left hX' hs
    linarith
  · have : s n * ‖V n ω‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.le (norm_nonneg _)
    linarith

/-- `o_P(1)` transfers to a sequence equal to it off the bad event. -/
theorem convP_congr_good_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    {s : ℕ → ℝ} {V : ∀ n, Ω n → Fin (q + 1) → ℝ}
    (hbad : Tendsto (fun n => P n {ω | 1 / 2 < s n * ‖V n ω‖}) atTop (𝓝 0))
    {X Y : ∀ n, Ω n → ℝ} (hX : AsymptoticStats.ConvP P X)
    (hXY : ∀ n ω, s n * ‖V n ω‖ ≤ 1 / 2 → X n ω = Y n ω) : AsymptoticStats.ConvP P Y := by
  intro ε hε
  have hsum := (hX ε hε).add hbad
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => by simp) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_cases hb : 1 / 2 < s n * ‖V n ω‖
  · exact Or.inr hb
  · left; rw [hXY n ω (not_lt.1 hb)]; exact hω

/-- `k(ṽ)ₐ = 1 + o_P(1)`, in particular `O_P(1)`. -/
theorem bddP_kLin_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {V : ∀ n, Ω n → Fin (q + 1) → ℝ} (hV : AsymptoticStats.BddP P (fun n ω => ‖V n ω‖)) (a : Fin (q + 1)) :
    AsymptoticStats.BddP P (fun n ω => kLin_53p Δ σ0sq n (V n ω) a) := by
  have hs0 : Tendsto (fun n => Δ n (Fin.last q) / σ0sq) atTop (𝓝 0) := by
    simpa using hΔ0.div_const σ0sq
  have hVl : AsymptoticStats.BddP P (fun n ω => V n ω (Fin.last q)) :=
    hV.of_abs_le fun n ω => by
      rw [abs_norm]; have := norm_le_pi_norm (V n ω) (Fin.last q); rwa [Real.norm_eq_abs] at this
  have hc : AsymptoticStats.ConvP P (fun n ω => Δ n (Fin.last q) / σ0sq * V n ω (Fin.last q)) :=
    AsymptoticStats.ConvP.mul_bddP (AsymptoticStats.ConvP.of_tendsto hs0) hVl
  by_cases ha : a = Fin.last q
  · subst ha
    exact ((AsymptoticStats.BddP.const (P := P) (c := fun _ => (1 : ℝ)) 1 (fun _ => by norm_num)).add
      hc.bddP).of_abs_le fun n ω => le_of_eq (by rw [kLin_last_53p])
  · exact (AsymptoticStats.BddP.const (P := P) (c := fun _ => (1 : ℝ)) 1 (fun _ => by norm_num)).of_abs_le
      fun n ω => le_of_eq (by rw [show kLin_53p Δ σ0sq n (V n ω) a = 1 by simp [kLin_53p, ha]])

/-- **Admissibility in the two coordinates**: if `Î_lin` is admissible for the information in the linear
coordinate, `I_lin = diag(k)⁻¹ I_u diag(k)⁻¹`, then `Î = diag(k) Î_lin diag(k)` is admissible for `I_u`.
This needs `ṽ = O_P(1)` and `cₙ → 0`, so that `k(ṽ) = O_P(1)` and `k(ṽ) ≥ 1/2` off an event of vanishing
probability. -/
theorem convP_admissible_lin_53p {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {q : ℕ}
    (Δ : ℕ → Fin (q + 1) → ℝ) {σ0sq : ℝ} (hσ : 0 < σ0sq) (hΔ : ∀ n, 0 < Δ n (Fin.last q))
    (hΔ0 : Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    {V : ∀ n, Ω n → Fin (q + 1) → ℝ} (hV : AsymptoticStats.BddP P (fun n ω => ‖V n ω‖))
    {Ilin Iu : ∀ n, Ω n → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP P (fun n ω => Ilin n ω i j -
      (kLin_53p Δ σ0sq n (V n ω) i)⁻¹ * Iu n ω i j * (kLin_53p Δ σ0sq n (V n ω) j)⁻¹)) :
    ∀ i j, AsymptoticStats.ConvP P (fun n ω =>
      (Matrix.diagonal (kLin_53p Δ σ0sq n (V n ω)) * Ilin n ω * Matrix.diagonal (kLin_53p Δ σ0sq n (V n ω))) i j -
        Iu n ω i j) := by
  intro i j
  have hs0 : Tendsto (fun n => Δ n (Fin.last q) / σ0sq) atTop (𝓝 0) := by
    simpa using hΔ0.div_const σ0sq
  have hX := AsymptoticStats.BddP.mul_convP ((bddP_kLin_53p Δ (σ0sq := σ0sq) hΔ0 hV i).mul
    (bddP_kLin_53p Δ (σ0sq := σ0sq) hΔ0 hV j))
    (hadm i j)
  refine convP_congr_good_53p (tendsto_bad_53p hs0 hV) hX fun n ω hgood => ?_
  have hvl : |V n ω (Fin.last q)| ≤ ‖V n ω‖ := by
    have := norm_le_pi_norm (V n ω) (Fin.last q); rwa [Real.norm_eq_abs] at this
  have hs := div_pos (hΔ n) hσ
  have hsv : |Δ n (Fin.last q) / σ0sq * V n ω (Fin.last q)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hs]; exact (mul_le_mul_of_nonneg_left hvl hs.le).trans hgood
  have hk0 : 0 < 1 + Δ n (Fin.last q) / σ0sq * V n ω (Fin.last q) := by linarith [(abs_le.1 hsv).1]
  have hki := kLin_ne_zero_53p Δ σ0sq n (V n ω) hk0 i
  have hkj := kLin_ne_zero_53p Δ σ0sq n (V n ω) hk0 j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  field_simp

end

end MLEJets.Bridge
