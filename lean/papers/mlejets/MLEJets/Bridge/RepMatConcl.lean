import MLEJets.Bridge.L2ConditionsC

/-!
# The matrix-level conclusions of `conditions_a_of_hyps` / `conditions_c_of_hyps` (FinRep fix, step 3a)

The row theorems of Part 3 use the representation hypotheses only through the conclusions of
`conditions_a_of_hyps` and `conditions_c_of_hyps` (and the whitening equation). `RepMatConcl E D Eη B H` records those
conclusions for abstract symmetric matrix families: `Eₙ(u)` (whitened perturbation at `η₀`), `Dₙₐ` (derivatives),
`E_{0,η}` and `B_a(η)` for `η ∈ H`. It is proved from both representations:

* `FinRep.repMatConcl`: from `FinRep.LocalM` and `FinRep.HypCM` at every `η ∈ H`;
* `L2Rep.repMatConcl`: from `L2Rep.LocalM`, `L2Rep.Reg` and `L2Rep.HypCM` at every `η ∈ H`.

So consumers restated over `RepMatConcl` accept the paper's `L²(C_h)` representation.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix AsymptoticStats
open scoped Matrix.Norms.L2Operator

/-- **Matrix-level conclusions** of (a) (`‖Eₙ(uₙ)‖ → 0`, `tr(Rₙ(uₙ)²) → 0` for bounded `uₙ`, `tr(Dₙₐ²) ≤ C`,
`‖Dₙₐ‖ → 0`) and of (c) at every `η ∈ H` (with `S = I + E_{0,η}`: the three trace limits, the spectrum of `S` in
`[c,C]`, `tr(E_{0,η}²) ≤ C_E`). -/
structure RepMatConcl {q : ℕ} {m : ℕ → ℕ} {N : Type*} (E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (Eη : ∀ n, N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (B : ∀ n, Fin q → N → Matrix (Fin (m n)) (Fin (m n)) ℝ) (H : Set N) : Prop where
  E_symm : ∀ n u, (E n u)ᵀ = E n u
  D_symm : ∀ n a, (D n a)ᵀ = D n a
  Eη_symm : ∀ n η, (Eη n η)ᵀ = Eη n η
  B_symm : ∀ n a η, (B n a η)ᵀ = B n a η
  H1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0)
  H2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
    Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0)
  H3 : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C
  normD : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)
  c1 : ∀ η ∈ H, ∀ a, Tendsto (fun n => (((1 + Eη n η)⁻¹ * B n a η * (1 + Eη n η)⁻¹ - D n a) *
      ((1 + Eη n η)⁻¹ * B n a η * (1 + Eη n η)⁻¹ - D n a)).trace) atTop (𝓝 0)
  c2 : ∀ η ∈ H, ∀ a, Tendsto (fun n => ((1 + Eη n η)⁻¹ * B n a η).trace -
      ((1 + Eη n η)⁻¹ * B n a η * (1 + Eη n η)⁻¹).trace) atTop (𝓝 0)
  c3 : ∀ η ∈ H, ∀ a b, Tendsto (fun n => ((1 + Eη n η)⁻¹ * B n a η * (1 + Eη n η)⁻¹ * B n b η).trace / 2 -
      (D n a * D n b).trace / 2) atTop (𝓝 0)
  spec : ∀ η ∈ H, ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ i,
    c ≤ 1 + (isHermitian_of_transpose_eq (Eη_symm n η)).eigenvalues i ∧
      1 + (isHermitian_of_transpose_eq (Eη_symm n η)).eigenvalues i ≤ C
  trEη : ∀ η ∈ H, ∃ CE, ∀ᶠ n in atTop, (Eη n η * Eη n η).trace ≤ CE

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

/-- `RepMatConcl` from the finite representation. -/
theorem FinRep.repMatConcl (R : FinRep q N m) {lam : ∀ n, Fin (R.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    {H : Set N} (hL : R.LocalM) (hC : ∀ η ∈ H, R.HypCM lam w C₀ d η) :
    RepMatConcl R.E R.D R.Eeta R.Beta H := by
  obtain ⟨h1, h2, h3, h4⟩ := R.conditions_a_of_hyps hL
  refine ⟨R.E_symm, R.D_symm, R.Eeta_symm, R.Beta_symm, h1, h2, h3, h4, fun η hη => ?_, fun η hη => ?_,
    fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
  · exact (R.conditions_c_of_hyps (hC η hη)).1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.2.2

/-- `RepMatConcl` from the paper's `L²(C_h)` representation. -/
theorem L2Rep.repMatConcl {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X) {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ}
    {H : Set N} (hL : R.LocalM) (hR : R.Reg) (hC : ∀ η ∈ H, R.HypCM w C₀ d η) :
    RepMatConcl R.E R.D R.Eeta R.Beta H := by
  obtain ⟨h1, h2, h3, h4⟩ := R.conditions_a_of_hyps hL hR
  refine ⟨R.E_symm, R.D_symm, R.Eeta_symm, R.Beta_symm, h1, h2, h3, h4, fun η hη => ?_, fun η hη => ?_,
    fun η hη => ?_, fun η hη => ?_, fun η hη => ?_⟩
  · exact (R.conditions_c_of_hyps (hC η hη)).1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.2.1
  · exact (R.conditions_c_of_hyps (hC η hη)).2.2.2.2

end MLEJets.Bridge
