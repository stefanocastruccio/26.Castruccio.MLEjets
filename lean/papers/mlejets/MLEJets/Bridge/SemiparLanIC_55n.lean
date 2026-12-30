import MLEJets.Bridge.SemiparLanIB_55n

/-! (see `VERIFICATION.md`) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace MLEJets.Bridge
open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
namespace P1ScoreFamily
variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
variable [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreFamily q N d)
  (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (hx : ∀ n, Function.Injective (x n))
/-- the covariance data with norming `Δ` -/
noncomputable def CV_55n (Δ : ℕ → Fin q → ℝ) : CovData K q N :=
  (P.cov K x Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) (P.DrE Δ)
lemma cv_score_55n (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : N) (y) (a : Fin q) :
    (P.CV_55n K x hx Δ).score n η y a = Δ n a * (P.CV_55n K x hx one).score n η y a := by
  have h1 : (P.CV_55n K x hx Δ).Sig n 0 η = (P.CV_55n K x hx one).Sig n 0 η := P.Sig_cov_zero K x Δ one n η
  have h2 : (P.CV_55n K x hx Δ).dSig n η a = Δ n a • (P.CV_55n K x hx one).dSig n η a := P.dSigE_scale K x Δ n η a
  simp only [CovData.score, h1, h2, quadForm, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring
lemma cv_Sig_55n (Δ Δ' : ℕ → Fin q → ℝ) (n : ℕ) (u v : Fin q → ℝ) (η : N) (h : ∀ a, Δ' n a * u a = Δ n a * v a) :
    (P.CV_55n K x hx Δ').Sig n u η = (P.CV_55n K x hx Δ).Sig n v η := by
  have : p3Loc P.θ0 (Δ' n) u = p3Loc P.θ0 (Δ n) v := by unfold p3Loc; congr 1; exact funext h
  show (P.cov K x Δ').Sig n u η = (P.cov K x Δ).Sig n v η
  simp only [P1CovData.Sig, cov, this]
lemma cv_info_55n (Δ : ℕ → Fin q → ℝ) (n : ℕ) (η : N) :
    (P.CV_55n K x hx Δ).info n η = diagonal (Δ n) * (P.CV_55n K x hx one).info n η * diagonal (Δ n) :=
  P.info_scale K x hx Δ n η
/-- `diag(I_n)^{-1/2}` at nuisance `η` -/
noncomputable def Δat (η : N) (n : ℕ) (a : Fin q) : ℝ := 1 / √((P.CV_55n K x hx one).info n η a a)
end P1ScoreFamily
end MLEJets.Bridge
