import MLEJets.Bridge.ComposeFieldP1
import MLEJets.Bridge.P1EtaEquicont

/-!
# Part 1: `thm:lk-field`(iv) with asymptotic equicontinuity in place of `LkNuisLip`

`p1FieldEtaConv_of_inputs_equicont`: the transport block of `p1FieldEtaConv_of_paperHyps` (field links
`P1FieldLink`, path space of the field) with the inputs of `thm:lk-main`(d) taken as `LkD3`, `LkRate` (any route, e.g.
the `L²` route of the concrete model) and the Lipschitz part of (d3) (`LkNuisLip`) replaced by asymptotic
equicontinuity in probability of `η ↦ Lₙ(0,η)` on `H` (`AsymEquicontInProb`, derived on the concrete Part 1 model by
`P1ScoreFamily.asymEquicont_L_model`), for `H` with nonempty interior. Conclusion: `infDist(η̂ₙ, argmax_{H₁} Lc) → 0`
in probability on the path space. Remaining named input: `FieldRegular Lc H`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLLRVec dataLogLik fieldLogLik field_lk_i_convP field_lk_i_sub field_lk_ii_mixing
  field_lk_iii_llr field_lk_iii_mutContig llrLimit measurable_dataLogLik measurable_fieldLogLik measurable_quadScore
  quadScore quadScoreCov)

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Part1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  {M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d}
  {D : Set E} {t : ∀ n, Fin (m n) → E} {Qf : N → Measure (E → ℝ)} {Lc : N → (E → ℝ) → ℝ}

/-- **Concrete (iv) from `LkD3`, `LkRate` and equicontinuity** (see the module docstring). -/
theorem p1FieldEtaConv_of_inputs_equicont
    (hL : P1FieldLink μ M D t Qf Lc) (hd3 : LkD3 M.E M.R) (hrate : LkRate M.E M.R)
    (hEq : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → (interior H).Nonempty →
      AsymptoticStats.AsymEquicontInProb (Pb M.E M.E.η₀) (fun n η ω => M.E.L n 0 η ω) H)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → MLEJets.FieldRegular Lc H) :
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), M.Dense → M.Equiv H → AllHyp M.E M.R U 𝒰 H H₁ →
      (interior H).Nonempty → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) U H₁ S →
        P1FieldEtaConv (q := q) μ t Lc H₁ S := by
  intro U 𝒰 H H₁ hd he hAll hHi S hS
  have hD := hL.dense hd
  have hy : ∀ n, Measurable (fieldData t n) := measurable_fieldData t
  have hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = Pb M.E M.E.η₀ n := hL.law0
  obtain ⟨-, -, -, -, hHc, -, -, -, hH₁H, hH₁c, -⟩ := hAll.1
  have hDA : DAdm (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) U H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  have hS0 : MaxSel (fun n u η ω => M.E.L n u η ω + (fun (_ : ℕ) (_ : Fin q → ℝ) (_ : N) => (0 : ℝ)) n u η)
      (Pb M.E M.E.η₀) U H₁ S := by simpa only [add_zero] using hS
  have htight := hrate U 𝒰 H H₁ hAll _ hDA S hS0
  have hd3' := hd3 U 𝒰 H H₁ hAll
  have hEq' := hEq U 𝒰 H H₁ hAll hHi
  -- (i) on the path space
  have hpt : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => M.E.L n 0 η (fieldData t n x) - Lc η x) := by
    intro η hη
    have := hL.Qf_prob η
    refine convP_congr_ae (fun n => ?_) (AsymptoticStats.field_lk_i_convP μ D (fun n => fieldDesign (t n)) hD.subset
      hD.2 (Qf η) (hL.equiv H he η hη))
    filter_upwards [hL.L_eq n η, hL.version η] with x h1 h2
    rw [h1, h2]
  -- transports
  have htight' : AsymptoticStats.BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => ‖(S n (fieldData t n x)).1‖) := by
    intro γ hγ
    obtain ⟨K, hK⟩ := htight γ hγ
    exact ⟨K, hK.mono fun n hn =>
      (measure_preimage_le_of_map hy hlaw n {ω | K < |‖(S n ω).1‖|}).trans hn⟩
  have hEq'' : AsymptoticStats.AsymEquicontInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n η x => M.E.L n 0 η (fieldData t n x)) H := by
    intro ε hε γ hγ
    obtain ⟨δ, hδ, hK⟩ := hEq' ε hε γ hγ
    exact ⟨δ, hδ, hK.mono fun n hn => (measure_preimage_le_of_map hy hlaw n
      {ω | ∃ η ∈ H, ∃ η' ∈ H, dist η η' < δ ∧ ε ≤ |M.E.L n 0 η ω - M.E.L n 0 η' ω|}).trans hn⟩
  have hd3'' : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => gaussianField μ {x | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |M.E.L n u η (fieldData t n x) - M.E.L n 0 η (fieldData t n x) -
        AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ (fieldData t n x)) u|}) atTop (𝓝 0) :=
    fun T ε hε => tendsto_preimage_of_map hy hlaw (A := fun n => {ω | ∃ u : Fin q → ℝ, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |M.E.L n u η ω - M.E.L n 0 η ω - AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ ω) u|})
      (hd3' T ε hε)
  have hmax' : Tendsto (fun n => gaussianField μ {x | ¬ ((S n (fieldData t n x)).1 ∈ U n ∧
      (S n (fieldData t n x)).2 ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁, M.E.L n u η (fieldData t n x) ≤
        M.E.L n (S n (fieldData t n x)).1 (S n (fieldData t n x)).2 (fieldData t n x))}) atTop (𝓝 0) :=
    tendsto_preimage_of_map hy hlaw (A := fun n => {ω | ¬ ((S n ω).1 ∈ U n ∧ (S n ω).2 ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, M.E.L n u η ω ≤ M.E.L n (S n ω).1 (S n ω).2 ω)}) hS
  obtain ⟨-, h2⟩ := AsymptoticStats.unifConv_and_argmax_of_expansion_equicont (μ := gaussianField μ) (V := Fin q → ℝ)
    (Ln := fun n u η x => M.E.L n u η (fieldData t n x))
    (Q := fun n u x => AsymptoticStats.quadCrit (M.E.Γ n M.E.η₀) (M.E.Z n M.E.η₀ (fieldData t n x)) u)
    (uh := fun n x => (S n (fieldData t n x)).1) (eh := fun n x => (S n (fieldData t n x)).2) (U := U)
    hHc hH₁c hH₁H hpt hEq'' (hreg U 𝒰 H H₁ hAll).1 (hreg U 𝒰 H H₁ hAll).2 hd3'' htight' hmax'
  intro ε hε
  simpa only [abs_of_nonneg Metric.infDist_nonneg] using h2 ε hε


end Part1

end MLEJets.Bridge
