import MLEJets.Bridge.NlBetaNoisyV3_52m

/-!
# audit: the (V3) input `hω` of the round-52m theorems cannot hold

The round-52m theorems `nlbeta_c_eta0_paper_nat_52m`, `_tr_52m`, `_d3_52m`, `_main_52m`, `_natΔ_52m`,
`nlbeta_c_eta0_core_52m`, `nlbeta_c_star_52m`, `nlbeta_stab_eta_nat_52m` and `V3_of_orders_52m` take the (V3) orders in
the form

`hω : ∀ C₀ ≥ 0, (∀ n a (k : ℕ), Integrable (envFₐ(n)^k · min(C₀, Kₙf₀/σ₀²))) ∧ …`

with `envF_τ(n)(ω) = (1+|ω|)^{2bₙ}`, `bₙ = max(4/Lₙ, 0)`. As soon as some `Lₙ > 0` (e.g. `Kₙ ≥ 2` with
`Lₙ = log N_n`), `bₙ > 0` and for `k` large `(1+|ω|)^{2kbₙ}min(1, Kₙf₀/σ₀²)` is bounded below by a positive constant
on `ℝ^d`, so it is not integrable: the integrability clause, required for EVERY `k` and EVERY `n`, is false, and those
theorems hold vacuously. (Only `k = 2, 4` are used in the proofs, and only for large `n`; the repaired chain is in
`NlBetaNoisyV3ev_52u.lean` and the files after it.)

* **`envF_pow_not_integrable_52u`**: for `d ≥ 1`, `Lₙ = log N_n` and `Kₙ → ∞`, there are `n` and `k` such that
  `envF_τ(n)^k · min(1, Kₙf₀/σ₀²)` is not integrable.
* **`hω_52m_false_52u`**: hence the hypothesis `hω` of the 52m theorems is false.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- A function bounded below by a positive constant is not integrable on `ℝ^d`, `d ≥ 1`. -/
lemma not_integrable_of_ge_const_52u (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ ω, c ≤ f ω) : ¬ Integrable f := by
  intro hi
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hci : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => c) :=
    hi.mono' (aestronglyMeasurable_const) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos hc]; exact hf ω)
  rcases integrable_const_iff.1 hci with h0 | hfin
  · exact hc.ne' h0
  · have htop := measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin d)))
    exact (measure_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d))) univ).ne htop

/-- **The integrability clause of the 52m input `hω` fails** (see the module doc). -/
theorem envF_pow_not_integrable_52u (hd : 1 ≤ d) (γ : Fin q → ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    ∃ (n : ℕ) (k : ℕ), ¬ Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n (Fin.castSucc P.iτ) ω ^ k * min 1 ((K n : ℝ) * P.f0 ω / σ0sq)) := by
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [P.dim_lt]
  obtain ⟨n, hn⟩ := (hK.eventually_ge_atTop 2).exists
  have hK2 : (2 : ℝ) ≤ K n := by exact_mod_cast hn
  have hL : 0 < L n := by
    rw [hLn n, Lsc_eq]
    exact div_pos (Real.log_pos (by linarith)) (by positivity)
  set b := max (2 * 2 / L n) 0 with hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨k, hk⟩ := exists_nat_ge (P.β0 / b)
  refine ⟨n, k, not_integrable_of_ge_const_52u hd (c := min 1 ((K n : ℝ) * P.c0 / σ0sq))
    (lt_min one_pos (by have := P.c0_pos; positivity)) fun ω => ?_⟩
  have hω1 : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  have hω0 : 0 < 1 + ‖ω‖ := by linarith
  have henv : P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n
      (Fin.castSucc P.iτ) ω = (1 + ‖ω‖) ^ (2 * b) := by
    simp [envF_52m, Fin.castSucc_ne_last, menvC, b]
  rw [henv, ← Real.rpow_natCast, ← Real.rpow_mul hω0.le]
  set X := 1 + ‖ω‖
  -- `X^{2bk} ≥ X^{2β₀}` and `f₀ ≥ c₀X^{-2β₀}`
  have hpow : X ^ (2 * P.β0) ≤ X ^ (2 * b * (k : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le hω1 ?_
    have : P.β0 ≤ b * k := by rwa [div_le_iff₀ hb0, mul_comm] at hk
    linarith
  have hX1 : 1 ≤ X ^ (2 * b * (k : ℝ)) := Real.one_le_rpow hω1 (by positivity)
  have hf0 : P.c0 * X ^ (-(2 * P.β0)) ≤ P.f0 ω := P.lo ω
  have hXX : X ^ (2 * P.β0) * X ^ (-(2 * P.β0)) = 1 := by
    rw [← Real.rpow_add hω0]; simp
  have hKc : 0 ≤ (K n : ℝ) / σ0sq := by positivity
  rcases min_choice 1 ((K n : ℝ) * P.f0 ω / σ0sq) with h | h
  · rw [h, mul_one]; exact (min_le_left _ _).trans hX1
  · rw [h]
    refine (min_le_right _ _).trans ?_
    have h1 : (K n : ℝ) * P.c0 / σ0sq = (K n : ℝ) / σ0sq * (P.c0 * X ^ (-(2 * P.β0))) * X ^ (2 * P.β0) := by
      rw [mul_assoc, mul_assoc, mul_comm (X ^ (-(2 * P.β0))), hXX]; ring
    have h2 : (K n : ℝ) / σ0sq * (P.c0 * X ^ (-(2 * P.β0))) ≤ (K n : ℝ) * P.f0 ω / σ0sq := by
      rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hf0 hKc
    rw [h1, mul_comm (X ^ (2 * b * (k : ℝ)))]
    have h3 : 0 ≤ (K n : ℝ) / σ0sq * (P.c0 * X ^ (-(2 * P.β0))) := by have := P.c0_pos; positivity
    exact mul_le_mul h2 hpow (by positivity)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hσ.le)

/-- **The input `hω` of the round-52m theorems is false** (for `d ≥ 1`, `Lₙ = log N_n`, `Kₙ → ∞`, any `σ₀² > 0` and any
orders `γ`): it requires the integrability of `envFₐ^k·min(C₀, Kₙf₀/σ₀²)` for every `n`, `a`, `k` at `C₀ = 1`. -/
theorem hω_52m_false_52u (hd : 1 ≤ d) (γ : Fin q → ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) {σ0sq : ℝ} (hσ : 0 < σ0sq) :
    ¬ (∀ C₀ : ℝ, 0 ≤ C₀ →
      (∀ n a (k : ℕ), Integrable (fun ω => P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ k * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq))) ∧
      (∃ C' : ℝ, ∀ᶠ n in atTop, ∀ a, Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) ≤ C') ∧
      (∀ a, Tendsto (fun n => Δ n a ^ 4 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) atTop (𝓝 0))) := by
  intro hω
  obtain ⟨n, k, hn⟩ := P.envF_pow_not_integrable_52u hd γ L K hLn hK hσ
  exact hn ((hω 1 zero_le_one).1 n _ k)

end NlBetaFamily

end MLEJets.NlBeta
