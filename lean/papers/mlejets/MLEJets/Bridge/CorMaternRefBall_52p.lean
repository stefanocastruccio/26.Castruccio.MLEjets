import MLEJets.Bridge.CorMaternD3B0_52n

/-!
# Review point m1 of `cor_matern_paper_52n`: the reference range of the `d ≤ 3` spectral-moment pilots

In the `d ≤ 3` spectral-moment clauses (`matern_d3_companion5b_U_52p`, `grid_paper_F_unified_matern_companion_paperD_52p`)
the reference range of the basis is the base point `η0` of the nuisance set `H = closedBall c ρ`
(`ρ < ρ' < c`), and the conclusion holds for every true range in `H`. **`exists_ball_superset_52p`**: for any
admissible `H` and any reference value `a_b > 0` there is an admissible `H' ⊇ H` containing `a_b`; so applying the
clauses with `H'` and `η0 = a_b` gives the paper's "any `α_b > 0`" for every true range in `H`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open GaussianLean.Skeleton

lemma dist_p3vec1_52p (x y : P3Vec 1) : dist x y = |x.ofLp 0 - y.ofLp 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **The nuisance ball can be enlarged to contain any reference value `a_b > 0`.** -/
theorem exists_ball_superset_52p (c : P3Vec 1) {ρ ρ' : ℝ} (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
    (ab : P3Vec 1) (hab : 0 < ab.ofLp 0) :
    ∃ (c' : P3Vec 1) (ρ₁ ρ₁' : ℝ), 0 < ρ₁ ∧ ρ₁ < ρ₁' ∧ ρ₁' < c'.ofLp 0 ∧
      Metric.closedBall c ρ ⊆ Metric.closedBall c' ρ₁ ∧ ab ∈ Metric.closedBall c' ρ₁ := by
  have hmk : ∀ v : ℝ, (WithLp.toLp 2 (fun _ : Fin 1 => v) : P3Vec 1).ofLp 0 = v := fun v => rfl
  rcases lt_or_ge ρ 0 with h0 | h0
  · refine ⟨ab, ab.ofLp 0 / 4, ab.ofLp 0 / 2, by linarith, by linarith, by linarith, ?_,
      Metric.mem_closedBall_self (by linarith)⟩
    intro x hx
    rw [Metric.mem_closedBall] at hx
    exact absurd (dist_nonneg.trans hx) (not_le.2 h0)
  set lo := min (c.ofLp 0 - ρ) (ab.ofLp 0)
  set hi := max (c.ofLp 0 + ρ) (ab.ofLp 0)
  have hlo : 0 < lo := lt_min (by linarith) hab
  have hlohi : lo ≤ hi := (min_le_left _ _).trans (by
    have := le_max_left (c.ofLp 0 + ρ) (ab.ofLp 0); linarith)
  refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => (lo + hi) / 2), (hi - lo) / 2 + lo / 4, (hi - lo) / 2 + lo / 4 + lo / 8,
    by linarith, by linarith, by rw [hmk]; linarith, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_p3vec1_52p] at hx ⊢
    rw [hmk]
    have h1 := abs_le.1 hx
    have h2 := min_le_left (c.ofLp 0 - ρ) (ab.ofLp 0)
    have h3 := le_max_left (c.ofLp 0 + ρ) (ab.ofLp 0)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · rw [Metric.mem_closedBall, dist_p3vec1_52p, hmk, abs_le]
    have h2 := min_le_right (c.ofLp 0 - ρ) (ab.ofLp 0)
    have h3 := le_max_right (c.ofLp 0 + ρ) (ab.ofLp 0)
    constructor <;> linarith

end MLEJets.Bridge
