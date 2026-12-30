import MLEJets.Bridge.P1PropQumle51kD1
import MLEJets.Bridge.P1L2Mle
import MLEJets.DeriveScoreTail
import MLEJets.GaussianF

/-!
# `thm:lk-main`(d1) with `η₀ ∈ H₁` for a Gaussian experiment, from (d3), Step 1 and Step 2 of its proof

`LikD1` asks the expansion of the maximisers for **every** admissible `H₁`; when `η₀ ∉ H₁` its proof
needs contiguity (c3) at a point of `H₁`. In `prop:qumle` with `η₁ = η₀ ∈ H₁` only the case `η₀ ∈ H₁` is used.

* `LikD1Eta0`: part (d1) of `thm:lk-main` for the admissible `(U,𝒰,H,H₁)` with `η₀ ∈ H₁`.
* `LikD1.toEta0`: `LikD1` gives it.
* **`likD1Eta0_of_cov`**: for the Gaussian experiment of covariance data `C` (`IsCovExper X C`), `LikD1Eta0` follows
  from the three analytic statements of the proof of `thm:lk-main`(d) (supp/tool_lik.tex): **(d3)** the uniform
  quadratic approximation on compacts (`LkD3`), **Step 1** the Kullback–Leibler lower bound `𝒦ₙ(u,η) ≥ c|u|² − C₀`
  on `Uₙ × H` (`LkKLMat`), and **Step 2** the far chaos bound (`LkFarChaos`, implied by the Hilbert–Schmidt growth
  form `LkTailHS`, `lkFarChaos_of_lkTailHS`); contiguity is used only at `η₀`, where it is trivial.
* **`mle_near_far_D1n`**: `mle_near_far_D1` with `LikD1Eta0`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton.LK

open MeasureTheory Filter Topology Set Matrix

section NearD1n

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **Part (d1) of `thm:lk-main` when the true nuisance is admissible** (`η₀ ∈ H₁`; `O` is a phantom parameter). -/
structure LikD1Eta0 [MeasurableSpace N] (E : Exper Ω q N) (R : Rep q N d) (O : Opq Ω q N) : Prop where
  d1 : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp E R U 𝒰 H H₁ → E.η₀ ∈ H₁ →
    ∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => E.L n u η ω + D n u η) (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)

/-- `LikD1` gives `LikD1Eta0`. -/
theorem LikD1.toEta0 [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N} (h : LikD1 E R O) :
    LikD1Eta0 E R O := ⟨fun U 𝒰 H H₁ hA _ => h.d1 U 𝒰 H H₁ hA⟩

/-- `LikThm` gives `LikD1Eta0`. -/
theorem LikThm.toD1Eta0 [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N}
    (h : LikThm E R O) : LikD1Eta0 E R O := h.toD1.toEta0

/-- **`mle_near_far` from `LikD1Eta0`, at the feasible point `(0, η₀)`.** -/
theorem mle_near_far_D1n [MeasurableSpace N] {E : Exper Ω q N} {R : Rep q N d} {O : Opq Ω q N}
    (hLK : LikD1Eta0 E R O)
    {U Unear 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (hAll : AllHyp E R Unear 𝒰 H H₁) (hsub : ∀ n, Unear n ⊆ U n)
    (hfar : ∀ M : ℝ, Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ E.L n u η ω})
      atTop (𝓝 0))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hη₁0 : η₁ = E.η₀)
    (hMarkov : ∀ n (M : ℝ), Pb E η₁ n {ω | E.L n 0 η₁ ω < -M} ≤ ENNReal.ofReal (Real.exp (-M)))
    {S : ∀ n, Ω n → (Fin q → ℝ) × N} (hS : MaxSel E.L (Pb E E.η₀) U H₁ S) :
    ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖) := by
  have hP := hAll.1
  have hcontig : Contig (Pb E η₁) (Pb E E.η₀) := by
    rw [hη₁0]; exact fun A h => h
  have hfeas : BddBelowP (Pb E E.η₀) (fun n ω => E.L n (0, η₁).1 (0, η₁).2 ω) :=
    bddBelowP_of_contig hcontig hMarkov
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hP.2.2.1 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hin := localize (0, η₁) hx₀ hη₁ hsub hfar hfeas hS
  have hD : DAdm (fun _ _ _ => (0 : ℝ)) Unear H :=
    ⟨⟨0, fun _ _ _ _ _ => by simp⟩, fun T ε hε => Eventually.of_forall fun n u v _ _ η _ => by
      simp only [sub_self, abs_zero]; positivity⟩
  refine hLK.d1 Unear 𝒰 H H₁ hAll (hη₁0 ▸ hη₁) (fun _ _ _ => 0) hD S ?_
  simpa using hS.restrict hsub hin

end NearD1n

end GaussianLean.Skeleton.LK

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

section Gen

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **`thm:lk-main`(d1) with `η₀ ∈ H₁` for a Gaussian experiment, from (d3), Step 1 and Step 2**: if `X` is the
Gaussian experiment of `C`, then `LkD3` (uniform quadratic approximation on compacts), `LkKLMat` (`𝒦ₙ ≥ c|u|² − C₀`
on `Uₙ × H`) and `LkFarChaos` (far chaos bound) give `LikD1Eta0`. The rate `ûₙ = O_P(1)` is
`bddP_maxSel_of_cov_far_at` with contiguity at `η₀ ∈ H₁` (trivial), the expansion `d1_of_unifQuadApproxOn`. -/
theorem likD1Eta0_of_cov [MeasurableSpace N] {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} {R : Rep q N d} {O : Opq (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    (hX : IsCovExper X C) (hd3 : LkD3 X R) (hkl : LkKLMat X R C) (hfar : LkFarChaos X R C) :
    LikD1Eta0 X R O := by
  refine ⟨fun U 𝒰 H H₁ hAll hη₀ D hD S hS => ?_⟩
  have hcontig : Contig (Pb X X.η₀) (Pb X X.η₀) := fun A h => h
  have hrate := bddP_maxSel_of_cov_far_at hX hkl hfar hAll hη₀ hcontig hD hS
  have hEig : EigBdd (fun n => X.Γ n X.η₀) := hAll.2.2.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (X.Γ n X.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show X.Γ n X.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  exact d1_of_unifQuadApproxOn hAll.1.2.2.2.2.2.2.2.2.1 hAll.1.2.2.1 hD hS (hd3 U 𝒰 H H₁ hAll) hZ hrate hEig hsymm

/-- The same with Step 2 in the Hilbert–Schmidt growth form `LkTailHS`. -/
theorem likD1Eta0_of_cov_tailHS [MeasurableSpace N] {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    {C : CovData m q N} {R : Rep q N d} {O : Opq (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
    (hX : IsCovExper X C) (hd3 : LkD3 X R) (hkl : LkKLMat X R C) (htail : LkTailHS X R C) :
    LikD1Eta0 X R O :=
  likD1Eta0_of_cov hX hd3 hkl (lkFarChaos_of_lkTailHS htail)

end Gen

end MLEJets.Bridge
