import MLEJets.Bridge.P1PropQumle51nGen

/-!
# `thm:lk-main`(d1) for an arbitrary admissible `H₁` (contiguity at a point of `H₁`)

`LikD1Eta0` restricts (d1) to `η₀ ∈ H₁`. The paper's (d1) (supp/tool_lik.tex l.311-313)
holds for every admissible `H₁`: the rate uses `L_n(0,η₁) = O_P(1)` for a fixed `η₁ ∈ H₁`, from contiguity
`P₀ ◁ P_{ϑ₀,η₁}` ((c3)). Here:

* `LikD1At`: (d1) for every admissible `(U,𝒰,H,H₁)` and every `η₁ ∈ H₁` at which `P_{ϑ₀,η₁}` is contiguous to `P₀`;
* `mle_near_far_D1s`: `mle_near_far_D1n` with the feasible point `(0, η₁)` and contiguity at `η₁`;
* **`likD1At_of_cov`**: `LikD1At` for a Gaussian experiment from (d3), Step 1, Step 2 (`bddP_maxSel_of_cov_far_at`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set Matrix

section NearD1s

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Part (d1) of `thm:lk-main` with contiguity at a point of `H₁`** (`O` is a phantom parameter). -/
structure LikD1At [MeasurableSpace N] (E : Exper Ω q N) (R : Rep q N d) (O : Opq Ω q N) : Prop where
  d1 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → ∀ η₁ ∈ H₁,
    Contig (Pb E η₁) (Pb E E.η₀) →
    ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => E.L n u η ω + D n u η) (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)

/-- **`mle_near_far` from `LikD1At`, at the feasible point `(0, η₁)` with contiguity at `η₁`.** -/
theorem mle_near_far_D1s [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N}
    (hLK : LikD1At E R O)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ E.L n u η ω})
      atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hctg : Contig (Pb E η₁) (Pb E E.η₀))
    (hMarkov : ∀ n (M : ℝ), Pb E η₁ n {ω | E.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel E.L (Pb E E.η₀) U H₁ S) :
    ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖) := by
  have hP := hAll.1
  have hfeas : BddBelowP (Pb E E.η₀) (fun n ω => E.L n (0, η₁).1 (0, η₁).2 ω) :=
    bddBelowP_of_contig hctg hMarkov
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hin := localize (0, η₁) hx₀ hη₁ hsub hfar hfeas hS
  have hD : DAdm (fun _ _ _ => (0 : ℝ)) Unear H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  refine hLK.d1 Unear 𝒰 H H₁ hAll η₁ hη₁ hctg (fun _ _ _ => 0) hD S ?_
  simpa using hS.restrict hsub hin

end NearD1s

end GaussianLean.Skeleton.LK

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

section Gen

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`thm:lk-main`(d1) for every admissible `H₁` for a Gaussian experiment, from (d3), Step 1 and Step 2** (the rate
`bddP_maxSel_of_cov_far_at` with the contiguity at `η₁ ∈ H₁`, the expansion `d1_of_unifQuadApproxOn`). -/
theorem likD1At_of_cov [MeasurableSpace N] {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} {R : Rep q N d} {O : Opq (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    (hX : IsCovExper X C) (hd3 : LkD3 X R) (hkl : LkKLMat X R C) (hfar : LkFarChaos X R C) :
    LikD1At X R O := by
  refine ⟨fun U 𝒰 H H₁ hAll η₁ hη₁ hctg D hD S hS => ?_⟩
  have hrate := bddP_maxSel_of_cov_far_at hX hkl hfar hAll hη₁ hctg hD hS
  have hEig : EigBdd (fun n => X.Γ n X.η₀) := hAll.2.2.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (X.Γ n X.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show X.Γ n X.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  exact d1_of_unifQuadApproxOn hAll.1.2.2.2.2.2.2.2.2.1 hAll.1.2.2.1 hD hS (hd3 U 𝒰 H H₁ hAll) hZ hrate hEig hsymm

end Gen

end MLEJets.Bridge
