import MLEJets.Bridge.P1PropQumle51oRem

/-!
# The nuisance remainder of (d3) from pointwise convergence and a stochastic Lipschitz bound

The paper proves (d3) uniformly in `η` (supp/tool_lik.tex l.317-321, proof of thm:lk-main(d), Step 3) from
two ingredients: for **fixed** `(u,η)` the remainder tends to `0` in `P₀`-probability (by (c4) at `η`, (c3) and
(c1)–(c2)), and the remainder is **Lipschitz on `B × H` with an `O_P(1)` constant** (lem:lk-sup applied to `∇𝒱`,
`|∇𝒦| ≤ C(1+T)`); a finite `δ`-net of the compact `B × H₁` concludes. This file proves that last step for the
nuisance remainder `LkNuisRem` (generic experiment):

* `LkNuisRemPt`: pointwise convergence of `Rₙ(u,η)` (named; thm:lk-main(c1)–(c4) at `η`);
* `LkNuisRemLip`: the stochastic Lipschitz bound in `(u,η)` on `{‖u‖ ≤ T} × H₁` (named; lem:lk-sup);
* **`lkNuisRem_of_pt_lip`**: `LkNuisRemPt` and `LkNuisRemLip` give `LkNuisRem` (finite `δ`-net).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set MLEJets.Bridge
open scoped ENNReal

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*} [NormedAddCommGroup N]
  [NormedSpace ℝ N] [MeasurableSpace N] {d : ℕ}

/-- The nuisance remainder `Rₙ(u,η) = Lₙ(u,η) − Lₙ(0,η) − (Lₙ(u,η₀) − Lₙ(0,η₀))`. -/
def nuisRem (E : Exper Ω q N) (n : ℕ) (u : Fin q → ℝ) (η : N) (ω : Ω n) : ℝ :=
  E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)

/-- **Pointwise convergence of the nuisance remainder** (named; thm:lk-main(c1)–(c4) at `η`): under `AllHyp`, for
every `u` and `η ∈ H₁`, `Rₙ(u,η) → 0` in `P₀`-probability. -/
def LkNuisRemPt (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ (u : Fin q → ℝ), ∀ η ∈ H₁, ∀ ε : ℝ,
    0 < ε → Tendsto (fun n => Pb E E.η₀ n {ω | ε ≤ |nuisRem E n u η ω|}) atTop (𝓝 0)

/-- **Stochastic Lipschitz bound of the nuisance remainder in `(u,η)`** (named; lem:lk-sup applied to the gradient
of the log-likelihood, supp/tool_lik.tex l.318-320): under `AllHyp`, for every `T` and `ε > 0` there is `M` with,
eventually, `P₀(∃ w, w' ∈ {‖u‖ ≤ T} × H₁, M·dist(w,w') < |Rₙ(w) − Rₙ(w')|) ≤ ε`. -/
def LkNuisRemLip (E : Exper Ω q N) (R : Rep q N d) : Prop :=
  ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ (T : ℝ) (ε : ℝ≥0∞), 0 < ε →
    ∃ M : ℝ, ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
      ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
        M * dist w w' < |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} ≤ ε

/-- **The nuisance remainder from pointwise convergence and the stochastic Lipschitz bound** (finite `δ`-net of the
compact `{‖u‖ ≤ T} × H₁`; supp/tool_lik.tex l.320). -/
theorem lkNuisRem_of_pt_lip {E : Exper Ω q N} {R : Rep q N d} (hpt : LkNuisRemPt E R) (hlip : LkNuisRemLip E R) :
    LkNuisRem E R := by
  intro U 𝒰 H H₁ hA T ε hε
  have hP := hA.1
  have hH₁H : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  have hHk : IsCompact H := hP.2.2.2.2.1
  have hH₁c : IsClosed H₁ := hP.2.2.2.2.2.2.2.2.2.1
  have hKc : IsCompact (Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁) :=
    (isCompact_closedBall _ _).prod (hHk.of_isClosed_subset hH₁c hH₁H)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  have hε2 : (0 : ℝ≥0∞) < ε' / 2 := ENNReal.half_pos hε'.ne'
  obtain ⟨M, hM⟩ := hlip U 𝒰 H H₁ hA T (ε' / 2) hε2
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have he : 0 < ε / 2 / M' := div_pos (half_pos hε) hM'0
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hKc he
  have hsum : Tendsto (fun n => ∑ w ∈ htf.toFinset, Pb E E.η₀ n {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum htf.toFinset (fun w hw =>
      hpt U 𝒰 H H₁ hA w.1 w.2 (htK ((Set.Finite.mem_toFinset htf).1 hw)).2 (ε / 2) (half_pos hε))
    simpa using this
  filter_upwards [hM, hsum.eventually (ge_mem_nhds hε2)] with n h1 h2
  calc Pb E E.η₀ n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
        ε ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|}
      ≤ Pb E E.η₀ n ({ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
            M * dist w w' < |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} ∪
          ⋃ w ∈ htf.toFinset, {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨u, hu, η, hη, hεu⟩ := hω
        have hw0 : (u, η) ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁ :=
          ⟨mem_closedBall_zero_iff.2 hu, hη⟩
        obtain ⟨w, hwt, hwd⟩ := mem_iUnion₂.1 (hcov hw0)
        by_cases hbad : M * dist (u, η) w < |nuisRem E n (u, η).1 (u, η).2 ω - nuisRem E n w.1 w.2 ω|
        · exact Or.inl ⟨(u, η), hw0, w, htK hwt, hbad⟩
        · refine Or.inr (mem_iUnion₂.2 ⟨w, (Set.Finite.mem_toFinset htf).2 hwt, ?_⟩)
          rw [not_lt] at hbad
          have hd : dist (u, η) w < ε / 2 / M' := Metric.mem_ball.1 hwd
          have hd0 : 0 ≤ dist (u, η) w := dist_nonneg
          have h3 : M * dist (u, η) w ≤ M' * dist (u, η) w :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hd0
          have h4 : M' * dist (u, η) w < ε / 2 := by
            rw [lt_div_iff₀ hM'0] at hd; linarith
          have htri := abs_sub_abs_le_abs_sub (nuisRem E n u η ω) (nuisRem E n w.1 w.2 ω)
          show ε / 2 ≤ |nuisRem E n w.1 w.2 ω|
          have : ε ≤ |nuisRem E n u η ω| := hεu
          simp only at hbad
          linarith
    _ ≤ Pb E E.η₀ n {ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
            M * dist w w' < |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} +
          ∑ w ∈ htf.toFinset, Pb E E.η₀ n {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|} :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ε' / 2 + ε' / 2 := add_le_add h1 h2
    _ = ε' := ENNReal.add_halves ε'

end GaussianLean.Skeleton.LK
