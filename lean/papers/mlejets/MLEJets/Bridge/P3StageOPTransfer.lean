import MLEJets.Bridge.P3OneStepNuisL2

/-!
# Transfer of `O_P(1)` for stage statistics under contiguity of the grid-data laws

On the concrete model (`P3CovData.toModel`: data sequence with law `infinitePi_n N(0,Σₙ(0,η))`):

* `P3CovData.tendsto_stage_transfer₂`: events determined by the stage-`n` data inherit `P → 0` from `P_{ϑ₀,η₁}` to
  `P_{ϑ₀,η₂}` under contiguity of the `n`-th marginals (any two nuisance values; `tendsto_stage_transfer` is the case
  `η₁ = η₀`);
* `P3CovData.op_stage_transfer`: a stage statistic that is `O_P(1)` under `P_{ϑ₀,η₁}` is `O_P(1)` under `P_{ϑ₀,η₂}`
  (Le Cam's first lemma for tightness: by contradiction, along a subsequence `φ` with `P_{η₂}(|Xφₖ| > k) > ε`, the
  stage events `{|Xφₖ| > k}` have `P_{η₁}`-probability tending to zero).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton AsymptoticStats
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace P3CovData

variable {q r : ℕ} (D : P3CovData q r) (A : P3Atoms q r D.N)

/-- **Transfer of `P → 0` for stage events** from `P_{ϑ₀,η₁}` to `P_{ϑ₀,η₂}` under contiguity of the marginals. -/
theorem tendsto_stage_transfer₂ {η₁ η₂ : P3Vec r}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {Ev : ℕ → Set D.Ω} (hE : D.IsStageSet Ev)
    (h : Tendsto (fun n => (D.toModel A).QM η₁ (Ev n)) atTop (𝓝 0)) :
    Tendsto (fun n => (D.toModel A).QM η₂ (Ev n)) atTop (𝓝 0) := by
  classical
  let ω₀ : D.Ω := fun _ _ => 0
  let S : ∀ n, Set (Fin (D.N n) → ℝ) := fun n => {y | Function.update ω₀ n y ∈ Ev n}
  have hES : ∀ n, Ev n = (fun ω : D.Ω => ω n) ⁻¹' S n := fun n => by
    ext ω
    exact hE n ω _ (by simp)
  simp only [hES] at h ⊢
  exact tendsto_infinitePi_eval_of_contig (X := fun n => Fin (D.N n) → ℝ) (fun n => D.law n 0 η₁)
    (fun n => D.law n 0 η₂) hc S h

/-- **`O_P(1)` transfer for stage statistics** from `P_{ϑ₀,η₁}` to `P_{ϑ₀,η₂}` under contiguity of the marginals. -/
theorem op_stage_transfer {η₁ η₂ : P3Vec r}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 η₁) (fun n => (D.toModel A).Pn n 0 η₂))
    {X : ℕ → D.Ω → P3Vec q} (hX : D.IsStageStat X) (h : P3OP ((D.toModel A).QM η₁) X) :
    P3OP ((D.toModel A).QM η₂) X := by
  by_contra hne
  unfold P3OP at hne
  push Not at hne
  obtain ⟨ε, hε, hK⟩ := hne
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently
    (P := fun k n => ENNReal.ofReal ε < (D.toModel A).QM η₂ {ω | (k : ℝ) < ‖X n ω‖}) (fun k => hK k)
  set Ev : ℕ → Set D.Ω := fun n => {ω | ∃ k, φ k = n ∧ (k : ℝ) < ‖X n ω‖} with hEvdef
  have hEv : D.IsStageSet Ev := fun n ω ω' hω => by simp only [Ev, Set.mem_ofPred_eq, hX n ω ω' hω]
  have h1 : Tendsto (fun n => (D.toModel A).QM η₁ (Ev n)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨ε', -, hε'0, hε'δ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    have hε'pos : 0 < ε' := ENNReal.ofReal_pos.1 hε'0
    obtain ⟨K, hKev⟩ := h ε' hε'pos
    filter_upwards [hKev, eventually_ge_atTop (φ ⌈K⌉₊)] with n hn hn2
    refine le_trans (measure_mono ?_) (hn.trans hε'δ.le)
    rintro ω ⟨k, rfl, hk⟩
    have hk' : ⌈K⌉₊ ≤ k := hφ.le_iff_le.1 hn2
    exact lt_of_le_of_lt ((Nat.le_ceil K).trans (by exact_mod_cast hk')) hk
  have h2 := D.tendsto_stage_transfer₂ A hc hEv h1
  have h3 : ∀ k, ENNReal.ofReal ε < (D.toModel A).QM η₂ (Ev (φ k)) := fun k =>
    (hφP k).trans_le (measure_mono fun ω hω => ⟨k, rfl, hω⟩)
  have h4 := (h2.comp hφ.tendsto_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal ε from ENNReal.ofReal_pos.2 hε))
  obtain ⟨k, hk⟩ := h4.exists
  exact absurd (h3 k) (not_lt.2 hk.le)

end P3CovData

end MLEJets.Bridge
