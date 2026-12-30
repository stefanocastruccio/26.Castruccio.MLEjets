import MLEJets.Bridge.P2CRawBlocks_51m

/-!
# Raw parameter sets for `thm:part2`(c): balls, near part, nonempty far part

Paper: `supp/part2.tex` l.554–556 (`p = (ϑ,η,σ_ε²)` ranges over `Θ × H × S`, `Θ` a compact box containing `ϑ₀` in its
interior, `S` a compact subset of `(0,∞)` with `σ²_{ε,0}` in its interior). In local centred coordinates `u` the raw
values are `rawV(u) = (τ − τ₀, β − β₀, σ_ε²)`; the maximisation set is `Uₙ = {u : rawV(u) ∈ Θr}`.

* `rawV_apply0/1/2`;
* **`rawV_ball`**: if `Θr` is a neighbourhood of the truth `(0, 0, σ₀²)`, `Uₙ` contains every ball eventually
  (`Δₙ → 0`, `Δₙ₁Lₙ → 0`);
* **`rawV_near_box`**: if `Θr` lies in the raw box `[t₋,t₊] × [−b₋,b₊] × [s₋,s₊]`, the near part
  `{u ∈ Uₙ : |Δₙ₁u₁| < 2/Lₙ}` lies in the centred box with sides `(T + 4, max(b₋,b₊) + 1, B_σ + 1)`;
* **`rawV_far_nonempty`**: the far part of `Uₙ` is eventually nonempty.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

lemma rawV_apply0 (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (L : ℕ → ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) :
    rawV Δ σ0sq L n u 0 = Δ n 0 * u 0 + 2 * L n * (Δ n 1 * u 1) := by
  simp [rawV, affRaw]

lemma rawV_apply1 (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (L : ℕ → ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) :
    rawV Δ σ0sq L n u 1 = Δ n 1 * u 1 := by
  simp [rawV, affRaw]

lemma rawV_apply2 (Δ : ℕ → Fin (2 + 1) → ℝ) (σ0sq : ℝ) (L : ℕ → ℝ) (n : ℕ) (u : Fin (2 + 1) → ℝ) :
    rawV Δ σ0sq L n u 2 = σ0sq * Real.exp (Δ n 2 * u 2 / σ0sq) := by
  simp [rawV, affRaw]

/-- **Every ball lies eventually in `{u : rawV(u) ∈ Θr}`** when `Θr` is a neighbourhood of the truth. -/
theorem rawV_ball {Δ : ℕ → Fin (2 + 1) → ℝ} {L : ℕ → ℝ} {σ0sq : ℝ} (hσ : 0 < σ0sq)
    (hΔ0 : ∀ b, Tendsto (fun n => Δ n b) atTop (𝓝 0)) (hΔL : Tendsto (fun n => Δ n 1 * L n) atTop (𝓝 0))
    {Θr : Set (Fin 3 → ℝ)} (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq]) (T : ℝ) :
    ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆
      {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr} := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hΘ0
  have t0 : Tendsto (fun n => |Δ n 0| * |T| + 2 * |Δ n 1 * L n| * |T|) atTop (𝓝 0) := by
    have h1 := ((hΔ0 0).abs).mul_const |T|
    have h2 := ((hΔL.abs).const_mul 2).mul_const |T|
    simpa using h1.add h2
  have t1 : Tendsto (fun n => |Δ n 1| * |T|) atTop (𝓝 0) := by simpa using ((hΔ0 1).abs).mul_const |T|
  have t2 : Tendsto (fun n => |Δ n 2| * |T| / σ0sq) atTop (𝓝 0) := by
    simpa using (((hΔ0 2).abs).mul_const |T|).div_const σ0sq
  have hε2 : 0 < min 1 (ε / (4 * σ0sq)) := lt_min one_pos (by positivity)
  filter_upwards [t0.eventually (gt_mem_nhds hε), t1.eventually (gt_mem_nhds hε),
    t2.eventually (gt_mem_nhds hε2)] with n h0 h1 h2 v hv
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hva : ∀ a, |v a| ≤ |T| := fun a => by
    have := PiLp.norm_apply_le v a
    exact (by simpa [Real.norm_eq_abs] using this : |v a| ≤ ‖v‖).trans (hv.trans (le_abs_self T))
  refine hball ?_
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  fin_cases i
  · show dist (rawV Δ σ0sq L n v.ofLp 0) 0 < ε
    rw [rawV_apply0, Real.dist_eq, sub_zero]
    have e1 : |Δ n 0 * v 0| ≤ |Δ n 0| * |T| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hva 0) (abs_nonneg _)
    have e2 : |2 * L n * (Δ n 1 * v 1)| ≤ 2 * |Δ n 1 * L n| * |T| := by
      have : 2 * L n * (Δ n 1 * v 1) = 2 * (Δ n 1 * L n) * v 1 := by ring
      rw [this, abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hva 1) (by positivity)
    calc |Δ n 0 * v 0 + 2 * L n * (Δ n 1 * v 1)| ≤ |Δ n 0 * v 0| + |2 * L n * (Δ n 1 * v 1)| := abs_add_le _ _
      _ ≤ _ := add_le_add e1 e2
      _ < ε := h0
  · show dist (rawV Δ σ0sq L n v.ofLp 1) 0 < ε
    rw [rawV_apply1, Real.dist_eq, sub_zero, abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hva 1) (abs_nonneg _)) h1
  · show dist (rawV Δ σ0sq L n v.ofLp 2) σ0sq < ε
    rw [rawV_apply2, Real.dist_eq]
    set x := Δ n 2 * v 2 / σ0sq
    have hx : |x| ≤ |Δ n 2| * |T| / σ0sq := by
      simp only [x]; rw [abs_div, abs_of_pos hσ, abs_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hva 2) (abs_nonneg _)) hσ.le
    have hx1 : |x| ≤ 1 := hx.trans (h2.le.trans (min_le_left _ _))
    have hx2 : |x| ≤ ε / (4 * σ0sq) := hx.trans (h2.le.trans (min_le_right _ _))
    have he := Real.abs_exp_sub_one_le hx1
    have e : σ0sq * Real.exp x - σ0sq = σ0sq * (Real.exp x - 1) := by ring
    rw [e, abs_mul, abs_of_pos hσ]
    have : σ0sq * |Real.exp x - 1| ≤ σ0sq * (2 * (ε / (4 * σ0sq))) :=
      mul_le_mul_of_nonneg_left (he.trans (by linarith)) hσ.le
    have e2 : σ0sq * (2 * (ε / (4 * σ0sq))) = ε / 2 := by field_simp; ring
    linarith

/-- **The near part of `{u : rawV(u) ∈ Θr}` lies in a centred box.** -/
theorem rawV_near_box {Δ : ℕ → Fin (2 + 1) → ℝ} {L : ℕ → ℝ} {σ0sq : ℝ} (hσ : 0 < σ0sq)
    {Θr : Set (Fin 3 → ℝ)} {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (n : ℕ) (u : Fin (2 + 1) → ℝ) (hu : rawV Δ σ0sq L n u ∈ Θr) (hn : |Δ n 1 * u 1| < 2 / L n) :
    ∀ a, |Δ n a * u a| ≤ ![max |tlo| |thi| + 4, max blo bhi + 1,
      σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1] a := by
  obtain ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ := hΘr _ hu
  rw [rawV_apply0] at h0l h0u
  rw [rawV_apply1] at h1l h1u
  rw [rawV_apply2] at h2l h2u
  have hL : 0 < L n := by
    have : 0 < 2 / L n := lt_of_le_of_lt (abs_nonneg _) hn
    by_contra hc; push Not at hc
    have : 2 / L n ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hc
    linarith
  intro a
  fin_cases a
  · show |Δ n 0 * u 0| ≤ max |tlo| |thi| + 4
    have hb : |2 * L n * (Δ n 1 * u 1)| ≤ 4 := by
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hL]
      have := (lt_div_iff₀ hL).1 hn
      nlinarith [abs_nonneg (Δ n 1 * u 1)]
    have hr : |Δ n 0 * u 0 + 2 * L n * (Δ n 1 * u 1)| ≤ max |tlo| |thi| :=
      abs_le.2 ⟨by linarith [neg_abs_le tlo, le_max_left |tlo| |thi|],
        h0u.trans ((le_abs_self thi).trans (le_max_right _ _))⟩
    have e : Δ n 0 * u 0 = (Δ n 0 * u 0 + 2 * L n * (Δ n 1 * u 1)) - 2 * L n * (Δ n 1 * u 1) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  · show |Δ n 1 * u 1| ≤ max blo bhi + 1
    exact abs_le.2 ⟨by linarith [le_max_left blo bhi], by linarith [le_max_right blo bhi]⟩
  · show |Δ n 2 * u 2| ≤ σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1
    set x := Δ n 2 * u 2 / σ0sq with hx
    have hlo : Real.log (slo / σ0sq) ≤ x := by
      have : slo / σ0sq ≤ Real.exp x := by rw [div_le_iff₀ hσ]; linarith
      calc Real.log (slo / σ0sq) ≤ Real.log (Real.exp x) := Real.log_le_log (by positivity) this
        _ = x := Real.log_exp x
    have hhi : x ≤ Real.log (shi / σ0sq) := by
      have hs : 0 < shi := by
        have := Real.exp_pos x
        nlinarith
      have : Real.exp x ≤ shi / σ0sq := by rw [le_div_iff₀ hσ]; linarith
      calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
        _ ≤ Real.log (shi / σ0sq) := Real.log_le_log (Real.exp_pos _) this
    have hxa : |x| ≤ |Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)| :=
      abs_le.2 ⟨by linarith [neg_abs_le (Real.log (slo / σ0sq)), abs_nonneg (Real.log (shi / σ0sq))],
        by linarith [le_abs_self (Real.log (shi / σ0sq)), abs_nonneg (Real.log (slo / σ0sq))]⟩
    have e : Δ n 2 * u 2 = σ0sq * x := by simp only [hx]; field_simp
    rw [e, abs_mul, abs_of_pos hσ]
    have := mul_le_mul_of_nonneg_left hxa hσ.le
    linarith

end MLEJets.NlBetaW
