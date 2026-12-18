import MLEJets.DeriveScoreWithinCore
import MLEJets.GaussianMorrey

/-!
# The field `b` from the local score hypotheses (`Exper` level)

The local (within-cube) score conditions `LK.Exper.ScoreCubeWithin`, `LK.Exper.ScoreUnifHS` and their Part 2/3
versions are in `MLEJets.DeriveScoreWithinCore`; this file derives the field `b` (`LkB`) of the likelihood theorem
from them for the Gaussian experiment of covariance data.

## Main results

* `MLEJets.Bridge.lkB_of_cov_within`, `lkB_of_paperHyps_within`: `LkB` from `ScoreCubeWithin` (as `lkB_of_cov_D1`).
* `MLEJets.Bridge.lkB_of_paperHyps_unifHS`: `LkB` from the uniform Hilbert–Schmidt form `ScoreUnifHS`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*}
variable {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
variable [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

/-- **The field `b` from the local score hypothesis** (`lkB_of_cov_D1` with `ScoreCubeGaussianD1` replaced by the
weaker `ScoreCubeWithin`). -/
theorem lkB_of_cov_within (hX : IsCovExper X C) {R : Rep q N d} {s : ℝ}
    (hscore : ∀ ηs, HypC X R ηs → (whitened X C).ScoreCubeWithin (fun n a => C.Dw n C.η₀ a) ηs s)
    (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs)
    (htransfer : ∀ η, HypC X R η → ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
      ExpandsUnder X T X.η₀ X.η₀ → ExpandsUnder X T η η) : LkB X R := by
  intro ηs η hs hη T hT Ihat hadm
  have hEig : EigBdd (fun n => X.Γ n X.η₀) := hs.1.2.2.1.1
  have hZ : AsymptoticStats.BddP (Pb X X.η₀) (fun n ω => ‖X.Z n X.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsw := (hscore ηs hs).unifScoreApprox hX.isGaussianExper
  have hsX := unifScoreApprox_whitened_iff.1 hsw
  exact htransfer η hη _ (expandsUnder_oneStepEst_of_unif hEig hZ hsX (hinfo ηs hs) hT hadm)

/-- **The field `b` from the paper's hypotheses and the local score hypothesis** (replaces `lkB_of_paperHyps_D1`). -/
theorem lkB_of_paperHyps_within (hX : IsCovExper X C) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F)
    (hC0 : HypC X R X.η₀) {s : ℝ}
    (hscore : ∀ ηs, HypC X R ηs → (whitened X C).ScoreCubeWithin (fun n a => C.Dw n C.η₀ a) ηs s)
    (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs) : LkB X R :=
  have hcond : ∀ η, HypC X R η → NuisCondEigen C η := fun η hH => nuisCondEigen_of_paperHyps h0
    (hcond_of_repMatches hM (h0.η₀_eq.trans hX.η₀_eq.symm) η hH)
  lkB_of_cov_within hX hscore hinfo fun η hη T hT => c5_of_cov_eigen hX (hcond _ hC0) (hcond η hη) R hC0 hη T hT

/-- **The field `b` from the uniform Hilbert–Schmidt score hypothesis** and the paper's hypotheses. -/
theorem lkB_of_paperHyps_unifHS (hX : IsCovExper X C) {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (h0 : PaperHyp0 C F V) {R : Rep q N d} (hM : RepMatches X R C F)
    (hC0 : HypC X R X.η₀)
    (hscore : ∀ ηs, HypC X R ηs → (whitened X C).ScoreUnifHS (fun n a => C.Dw n C.η₀ a) ηs)
    (hinfo : ∀ ηs, HypC X R ηs → X.InfoUnif ηs) : LkB X R :=
  lkB_of_paperHyps_within hX h0 hM hC0 (fun ηs h => (hscore ηs h).toWithin) hinfo

end MLEJets.Bridge
