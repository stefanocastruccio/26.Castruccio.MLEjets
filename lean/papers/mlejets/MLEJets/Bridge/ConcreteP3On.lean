import MLEJets.Bridge.ConcreteP3

/-!
# The concrete Part 3 Gaussian model on an arbitrary sample space

`P3CovData.toModel` realizes the data sequence on `∏ₙ ℝ^{Nₙ}` with independent stages. Statements in which a limit
object lives on the same space as the data at every stage (the field on `D` of `thm:lk-field`, `thm:jointmle`(b)) need
another realization: any sample space `Ω` with data maps `yₙ : Ω → ℝ^{Nₙ}` and laws `Q η` under which
`yₙ ∼ N(0,Σₙ(0,η))`. `P3CovData.toModelOn` builds the Part 3 model on such a realization, with the same covariances,
norming, information and atoms as `toModel`; so every hypothesis of `sec:lk-hyp` (`AllHyp`, which reads only these)
is the same proposition for both models (`allHyp_toModelOn_iff`).

* `P3CovData.isCovModel_toModelOn`: `P3IsCovModel` for `toModelOn` (as `isCovModel_toModel`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density

namespace P3CovData

variable {q r : ℕ} (D : P3CovData q r)

/-- **A realization of the data sequence**: a sample space `Ω`, measurable data maps `yₙ : Ω → ℝ^{Nₙ}` and laws
`Q η` (`η` the nuisance at `ϑ₀`) with `yₙ ∼ N(0,Σₙ(0,η))` under `Q η`. -/
structure Realization where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  y : ∀ n, Ω → Fin (D.N n) → ℝ
  y_meas : ∀ n, Measurable (y n)
  Q : P3Vec r → ProbabilityMeasure Ω
  law : ∀ n η, (Q η : Measure Ω).map (y n) = D.law n 0 η

attribute [instance] Realization.mΩ

variable {D} (R : D.Realization) (A : P3Atoms q r D.N)

/-- **The concrete Part 3 model on the realization `R`** (same covariances, information and atoms as `toModel`). -/
noncomputable def toModelOn : P3Model q r where
  Ω := R.Ω
  N := D.N
  data := R.y
  η0 := D.η0
  Q := R.Q
  Pn := D.law
  Q_data := R.law
  Δ := D.Δ
  Sig := D.Sig
  Lreml n u η ω := A.Lreml n u η (R.y n ω)
  score n u η ω := WithLp.toLp 2 fun a =>
    deriv (fun t : ℝ => D.logLikY n (u + t • EuclideanSpace.single a 1) η (WithLp.toLp 2 (R.y n ω))) 0
  Info n u η := Matrix.of fun a b => D.infoU n u η a b / (D.Δ n a * D.Δ n b)
  noise := D.noise
  specLo := A.specLo
  specHi := A.specHi
  sigR := A.sigR
  sigD := A.sigD
  bessel := A.bessel
  envL2 := A.envL2
  envL4 := A.envL4
  envSup := A.envSup
  lowFreq := A.lowFreq
  envE := A.envE
  nuis1 := A.nuis1
  nuis2 := A.nuis2
  baseB := A.baseB


/-- The hypotheses of `sec:lk-hyp` are the same for every realization (they read only `Σₙ`, `Δₙ`, the information and
the atoms). -/
lemma allHyp_toModelOn_iff (nobs : ℕ → ℝ) (calU U : ℕ → Set (P3Vec q)) (H H1 : Set (P3Vec r)) :
    (toModelOn R A).AllHyp nobs calU U H H1 ↔ (D.toModel A).AllHyp nobs calU U H H1 := by
  constructor <;> rintro ⟨hP, h⟩ <;>
    exact ⟨⟨hP.calU_convex, hP.calU_ball, hP.U_ball, hP.U_cubes, hP.H_compact, hP.H_convex, hP.η0_mem, hP.H1_sub,
      hP.H1_closed, hP.H1_ne⟩, h⟩

lemma score_zero_on (n : ℕ) (η : P3Vec r) (ω : R.Ω) :
    (toModelOn R A).score n 0 η ω = WithLp.toLp 2 fun a =>
      (quadForm ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a) * (D.Sig n 0 η)⁻¹) (WithLp.toLp 2 (R.y n ω)) -
        ((D.Sig n 0 η)⁻¹ * (D.Δ n a • D.dSig n η a)).trace) / 2 := by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => D.logLikY n (0 + t • EuclideanSpace.single a 1) η
    (WithLp.toLp 2 (R.y n ω))) 0) = _
  simp_rw [D.deriv_logLikY, AsymptoticStats.gaussScore_eq_div]

lemma Γn_toModelOn (n : ℕ) (η : P3Vec r) : (toModelOn R A).Γn n η = (D.toModel A).Γn n η := rfl

/-- **`P3IsCovModel` holds for the model on any realization** (as `isCovModel_toModel`). -/
theorem isCovModel_toModelOn :
    P3IsCovModel (toModelOn R A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) D.Sig
      (fun n η a => D.Δ n a • D.dSig n η a) where
  Sig_pd n u := D.Sig_pd n u D.η0
  dSig_symm n a := D.dSig_symm n D.η0 a
  data_meas n := (R.y_meas n).aemeasurable
  Pn_eq _ _ := rfl
  Sig_eq _ _ := rfl
  score_eq n := Eventually.of_forall fun ω => by
    show (toModelOn R A).score n 0 D.η0 ω = _
    refine (score_zero_on R A n D.η0 ω).trans ?_
    congr 1; funext a
    rw [← AsymptoticStats.gaussScore_eq_div, AsymptoticStats.gaussScore_smul, AsymptoticStats.gaussScore_eq_div]
    rfl
  Info_eq n := by
    ext a b
    show D.infoU n 0 D.η0 a b / (D.Δ n a * D.Δ n b) = _
    have ha := (D.Δ_pos n a).ne'
    have hb := (D.Δ_pos n b).ne'
    rw [D.infoU_zero, Matrix.of_apply]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    field_simp
    rfl
  SigN_pd := D.Sig_pd
  dSigN_symm n η a := D.symm_smul_dSig n η a
  data_measN n _ := (R.y_meas n).aemeasurable
  Pn_eqN _ _ := rfl
  SigN_eq _ _ _ := rfl
  score_eqN _ _ _ _ := rfl
  Info_eqN n u η := by
    ext a b
    rw [P3norm_apply]
    show D.Δ n a * (D.infoU n u η a b / (D.Δ n a * D.Δ n b)) * D.Δ n b = _
    have ha := (D.Δ_pos n a).ne'
    have hb := (D.Δ_pos n b).ne'
    field_simp
    rfl
  scoreN n η := Eventually.of_forall fun ω => (score_zero_on R A n η ω).trans rfl
  scoreN0 n η := Eventually.of_forall fun ω => (score_zero_on R A n η ω).trans rfl
  score0N n η := Eventually.of_forall fun ω => by
    show (toModelOn R A).score n 0 D.η0 ω = _
    refine (score_zero_on R A n D.η0 ω).trans ?_
    congr 1; funext a
    rw [← AsymptoticStats.gaussScore_eq_div, AsymptoticStats.gaussScore_smul, AsymptoticStats.gaussScore_eq_div]
    rfl
  Γn_eqN n η := D.Γn_toModel A n η

end P3CovData

end MLEJets.Bridge
