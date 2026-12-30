import MLEJets.Bridge.P2CNuisHdiff_52c
import MLEJets.Bridge.P1NuisRemNet51o

/-!
# `thm:part2`(c): the uniform quadratic approximation over the nuisance set, generic reduction

Input (d3H) of `P2IsCovModel.expand_joint_cov_52c` (`thm:lk-main`(d), (d3) on `{‖u‖ ≤ T} × H`; supp/tool_lik.tex
l.317–322). The proof in the paper: (d3) at `η₀` plus the nuisance remainder
`Rₙ(u,η) = Lₙ(u,η) − Lₙ(0,η) − (Lₙ(u,η₀) − Lₙ(0,η₀))`, which is `o_P(1)` uniformly on the compact
`{‖u‖ ≤ T} × H` by pointwise convergence (`thm:lk-main`(c1)–(c4) at each `η`) and a stochastic Lipschitz bound
(`lem:lk-sup` on the gradient), through a finite net. The Part 1 versions (`lkD3_of_base_rem`,
`lkNuisRem_of_pt_lip`) are tied to the Part 1 hypothesis bundle `AllHyp`; here they are stated for any experiment
and any compact nuisance set, without it:

* **`unifQuadApproxOn_of_base_nuisRem`**: (d3) at `{η₀}` and the uniform nuisance remainder on `H₁` give (d3) on
  `H₁`;
* **`nuisRem_unif_of_pt_lip`**: the uniform nuisance remainder on `{‖u‖ ≤ T} × H₁`, `H₁` compact, from pointwise
  convergence at every `(u,η)` and the stochastic Lipschitz bound.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set MLEJets.Bridge
open scoped ENNReal

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}

/-- **(d3) on `H₁` from (d3) at `η₀` and the uniform nuisance remainder** (any experiment, any `H₁`). -/
theorem unifQuadApproxOn_of_base_nuisRem (E : Exper Ω q N) {H₁ : Set N}
    (hbase : AsymptoticStats.UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
        (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) {E.η₀})
    (hrem : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|}) atTop (𝓝 0)) :
    AsymptoticStats.UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
        (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) H₁ := by
  intro T ε hε
  have h1 := hbase T (ε / 2) (half_pos hε)
  have h2 := hrem T (ε / 2) (half_pos hε)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨u, hu, η, hη, hεu⟩
  by_cases hR : ε / 2 ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|
  · exact Or.inr ⟨u, hu, η, hη, hR⟩
  · refine Or.inl ⟨u, hu, E.η₀, mem_singleton _, ?_⟩
    rw [not_le] at hR
    have htri := abs_sub_abs_le_abs_sub
      (E.L n u η ω - E.L n 0 η ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u)
      (E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω))
    have e : E.L n u η ω - E.L n 0 η ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u -
        (E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)) =
        E.L n u E.η₀ ω - E.L n 0 E.η₀ ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u := by ring
    rw [e] at htri
    show ε / 2 ≤ |E.L n u E.η₀ ω - E.L n 0 E.η₀ ω - AsymptoticStats.quadCrit (E.Γ n E.η₀) (E.Z n E.η₀ ω) u|
    linarith

variable [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- **The uniform nuisance remainder from pointwise convergence and the stochastic Lipschitz bound** (finite
`δ`-net of the compact `{‖u‖ ≤ T} × H₁`; supp/tool_lik.tex l.318–320), any experiment, any compact `H₁`. -/
theorem nuisRem_unif_of_pt_lip (E : Exper Ω q N) {H₁ : Set N} (hH₁ : IsCompact H₁)
    (hpt : ∀ (u : Fin q → ℝ), ∀ η ∈ H₁, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => Pb E E.η₀ n {ω | ε ≤ |nuisRem E n u η ω|}) atTop (𝓝 0))
    (hlip : ∀ (T : ℝ) (ε : ℝ≥0∞), 0 < ε →
      ∃ M : ℝ, ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ w ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
        ∃ w' ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁,
          M * dist w w' < |nuisRem E n w.1 w.2 ω - nuisRem E n w'.1 w'.2 ω|} ≤ ε) :
    ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |E.L n u η ω - E.L n 0 η ω - (E.L n u E.η₀ ω - E.L n 0 E.η₀ ω)|}) atTop (𝓝 0) := by
  intro T ε hε
  have hKc : IsCompact (Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H₁) := (isCompact_closedBall _ _).prod hH₁
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  have hε2 : (0 : ℝ≥0∞) < ε' / 2 := ENNReal.half_pos hε'.ne'
  obtain ⟨M, hM⟩ := hlip T (ε' / 2) hε2
  set M' := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have he : 0 < ε / 2 / M' := div_pos (half_pos hε) hM'0
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hKc he
  have hsum : Tendsto (fun n => ∑ w ∈ htf.toFinset, Pb E E.η₀ n {ω | ε / 2 ≤ |nuisRem E n w.1 w.2 ω|})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum htf.toFinset (fun w hw =>
      hpt w.1 w.2 (htK ((Set.Finite.mem_toFinset htf).1 hw)).2 (ε / 2) (half_pos hε))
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
