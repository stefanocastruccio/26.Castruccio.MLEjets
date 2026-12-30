import MLEJets.Bridge.SemiparGridWorking_52e

/-!
# `thm:semipar`, branch (v): the working family's one-step estimator itself

`supp/semipar.tex`, proof of `thm:semipar`(c): "For the one-step estimator, Theorem `lk-main`(b) applies with the
nuisance held at `(η*,0)`." On the slice `t = 0` the augmented model's score, information, Whittle information and
local parameter sets are the working model's, so the working one-step estimator from `η*` is the augmented one-step
estimator from `(η*,0)`:

* `HStar.aug_logLikY_slice`, `aug_score_slice`, `aug_Info_slice`, `aug_JwU_slice`, `aug_calUΘ`;
* `HStar.aug_isOneStep_slice`;
* **`semipar_grid_working_onestep_52e`**: the working one-step estimator `T = ũ + (ΔÎΔ)⁻¹Δ∇ℓₙ(ũ,η*)` (`Î` the working
  information `Iₙ(ũ,η*)` or the working Whittle information `J_h(ũ,η*)`), from a pilot `O_P(1)` under the truth,
  computed from the grid data, satisfies `T = Γₙ⁻¹Zₙ + o_P(1)` and `T ⇒ N(0,Γ⁻¹)` under the truth `f_⋆`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Cs : ℝ}
  (hH : HStar hs hs' γ' ch Cs) (M : P3FoldModelABH q r d)

lemma aug_toAB_dθ_slice (ϑ : P3Vec q) (η : P3Vec r) :
    (hH.aug M).toAB.dθ (ϑ, augJ η 0) = M.toAB.dθ (ϑ, η) := by
  show (hH.aug M).dθ ((hH.aug M).pH (ϑ, augJ η 0)) = M.dθ (M.pH (ϑ, η))
  unfold P3FoldModelABH.pH
  rw [hH.aug_ηH_slice M η]
  exact hH.aug_dθ_slice M ϑ (M.ηH η)

lemma aug_logLikY_slice (cD : ℝ) (n : ℕ) (u : P3Vec q) (η : P3Vec r)
    (y : EuclideanSpace ℝ (Fin (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.N n))) :
    ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.logLikY n u (augJ η 0) y =
      (M.toAB.withJNorm cD).toFoldCov.toCovData.logLikY n u η y := by
  unfold P3CovData.logLikY
  show Real.log (GaussianLean.Density.mvGaussianPDFReal
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n u (augJ η 0)) _) -
    Real.log (GaussianLean.Density.mvGaussianPDFReal
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n 0 (augJ M.η0 0)) _) =
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((M.toAB.withJNorm cD).toFoldCov.Sig n u η) _) -
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((M.toAB.withJNorm cD).toFoldCov.Sig n 0 M.η0) _)
  rw [hH.aug_Sig_slice M, hH.aug_Sig_slice M]
  rfl

lemma aug_score_slice (cD : ℝ) (A : P3Atoms q (r + 1) M.N) (Aw : P3Atoms q r M.N) (n : ℕ) (u : P3Vec q)
    (η : P3Vec r) (ω : ∀ n, Fin (M.N n) → ℝ) :
    (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toModel A).score n u (augJ η 0) ω =
      ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel Aw).score n u η ω := by
  show WithLp.toLp 2 (fun a => _root_.deriv (fun t : ℝ => ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.logLikY n
      (u + t • EuclideanSpace.single a 1) (augJ η 0) (WithLp.toLp 2 (ω n))) 0) =
    WithLp.toLp 2 (fun a => _root_.deriv (fun t : ℝ => (M.toAB.withJNorm cD).toFoldCov.toCovData.logLikY n
      (u + t • EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω n))) 0)
  simp only [hH.aug_logLikY_slice M]
  rfl

lemma aug_infoU_slice (cD : ℝ) (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.infoU n u (augJ η 0) =
      (M.toAB.withJNorm cD).toFoldCov.toCovData.infoU n u η := by
  unfold P3CovData.infoU
  have hS : ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.Sig n u (augJ η 0) =
      (M.toAB.withJNorm cD).toFoldCov.toCovData.Sig n u η := hH.aug_Sig_slice M cD n u η
  simp only [hH.aug_logLikY_slice M, hS]
  rfl

lemma aug_Info_slice (cD : ℝ) (A : P3Atoms q (r + 1) M.N) (Aw : P3Atoms q r M.N) (n : ℕ) (u : P3Vec q)
    (η : P3Vec r) :
    (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toModel A).Info n u (augJ η 0) =
      ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel Aw).Info n u η := by
  show Matrix.of (fun a b => ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.infoU n u (augJ η 0) a b /
      (((hH.aug M).toAB.withJNorm cD).Δ n a * ((hH.aug M).toAB.withJNorm cD).Δ n b)) =
    Matrix.of (fun a b => (M.toAB.withJNorm cD).toFoldCov.toCovData.infoU n u η a b /
      ((M.toAB.withJNorm cD).Δ n a * (M.toAB.withJNorm cD).Δ n b))
  rw [hH.aug_withJNorm_Δ M, hH.aug_infoU_slice M]

omit hH in
lemma wptS_snd (cD : ℝ) (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    ((M.toAB.withJNorm cD).ptS n u η).2 = η := by
  unfold P3FoldModelAB.ptS P3FoldModelAB.ηs
  rw [ite_eq_left (show ((M.toAB.withJNorm cD).ϑ0, η) ∈ (M.toAB.withJNorm cD).Θ' from M.ϑ0_mem)]
  split_ifs <;> rfl

lemma aug_JwU_slice (cD : ℝ) (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    ((hH.aug M).toAB.withJNorm cD).JwU cD n u (augJ η 0) = (M.toAB.withJNorm cD).JwU cD n u η := by
  unfold P3FoldModelAB.JwU p3SymU
  have hf : ∀ v, ((hH.aug M).toAB.withJNorm cD).fuS n v (augJ η 0) = (M.toAB.withJNorm cD).fuS n v η := by
    intro v
    unfold P3FoldModelAB.fuS
    rw [hH.aug_ptS_slice M]
    show (hH.aug M).toAB.fθ (((M.toAB.withJNorm cD).ptS n (WithLp.toLp 2 v) η).1, augJ η 0) = _
    rw [hH.aug_toAB_fθ_slice M]
    conv_rhs => rw [← Prod.mk.eta (p := (M.toAB.withJNorm cD).ptS n (WithLp.toLp 2 v) η), wptS_snd M cD]
    rfl
  have hd : ∀ v a, ((hH.aug M).toAB.withJNorm cD).duS n v (augJ η 0) a = (M.toAB.withJNorm cD).duS n v η a := by
    intro v a
    unfold P3FoldModelAB.duS
    rw [hH.aug_ptS_slice M]
    show (hH.aug M).toAB.dθ (((M.toAB.withJNorm cD).ptS n (WithLp.toLp 2 v) η).1, augJ η 0) a = _
    rw [hH.aug_toAB_dθ_slice M]
    conv_rhs => rw [← Prod.mk.eta (p := (M.toAB.withJNorm cD).ptS n (WithLp.toLp 2 v) η), wptS_snd M cD]
    rfl
  simp only [hf, hd]
  rfl

lemma aug_calUΘ (cD : ℝ) (n : ℕ) :
    ((hH.aug M).toAB.withJNorm cD).calUΘ n = (M.toAB.withJNorm cD).calUΘ n := by
  ext u
  show (((hH.aug M).toAB.withJNorm cD).pt n u _).1 ∈ M.U ↔ ((M.toAB.withJNorm cD).pt n u _).1 ∈ M.U
  rw [hH.aug_pt_fst M cD n u _ M.η0]
  exact Iff.rfl

/-- **The working one-step estimator is the augmented one from `(η*,0)`.** -/
lemma aug_isOneStep_slice (cD : ℝ) (A : P3Atoms q (r + 1) M.N) (Aw : P3Atoms q r M.N) {ηs : P3Vec r}
    {ut : ℕ → (∀ n, Fin (M.N n) → ℝ) → P3Vec q} {Ihat : ℕ → (∀ n, Fin (M.N n) → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {T : ℕ → (∀ n, Fin (M.N n) → ℝ) → P3Vec q}
    (hT : ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel Aw).IsOneStep ηs (M.toAB.withJNorm cD).calUΘ ut Ihat T) :
    (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toModel A).IsOneStep (augJ ηs 0)
      ((hH.aug M).toAB.withJNorm cD).calUΘ ut Ihat T := by
  intro n ω
  have hs := hH.aug_score_slice M cD A Aw n (ut n ω) ηs ω
  have hΔ : (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toModel A).Δ n =
      ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel Aw).Δ n := by
    show ((hH.aug M).toAB.withJNorm cD).Δ n = (M.toAB.withJNorm cD).Δ n
    rw [hH.aug_withJNorm_Δ M]
  rw [hT n ω, hH.aug_calUΘ M, hs, hΔ]

variable {H' : Set (P3Vec r)} {CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:semipar`(c), grid branch (v): the working family's one-step estimator under `f_⋆`.** Hypotheses of
`semipar_grid_onestep_52e`. `Pw`: the working grid model (any atoms); `P`: the augmented one (on the same data space).
For `η* ∈ H`, a pilot `ũ = O_P(1)` under any `(η₁,t₁) ∈ H × [0,1]` (e.g. the truth), computed from the grid data,
`Î` the working information `Iₙ(ũ,η*)` or the working Whittle information `J_h(ũ,η*)`, the working one-step estimator
`T` from `η*` satisfies, under every `(η,t) ∈ H × [0,1]`, in particular the truth, `T = Γₙ⁻¹Zₙ + o_P(1)` and, when
measurable, `T ⇒ N(0,Γ⁻¹)`. -/
theorem semipar_grid_working_onestep_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
    (Aw : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) {ηs : P3Vec r} (hηs : ηs ∈ M.H)
    {e₁ : P3Vec (r + 1)} (he₁ : e₁ ∈ (hH.aug M).H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Mw' := M.toAB.withJNorm cD
    let Pw := Mw'.toFoldCov.toCovData.toModel Aw
    let M' := (hH.aug M).toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM e₁) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => Pw.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => Mw'.JwU cD n (ut n ω) ηs)) →
      Pw.IsOneStep ηs Mw'.calUΘ ut Ihat T →
      ∀ e ∈ (hH.aug M).H, P.Expand T e ∧ ((∀ n, AEMeasurable (T n) (P.QM e)) →
        TendstoInDistribution T atTop id (fun _ => P.QM e) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro cD Mw' Pw M' P ut Ihat T hpilot hstat hIh hT
  have hT' := hH.aug_isOneStep_slice M cD
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) Aw hT
  have hIh' : Ihat = (fun n ω => P.Info n (ut n ω) (augJ ηs 0)) ∨
      Ihat = (fun n ω => M'.JwU cD n (ut n ω) (augJ ηs 0)) := by
    rcases hIh with rfl | rfl
    · left; funext n ω; exact (hH.aug_Info_slice M cD _ Aw n (ut n ω) ηs).symm
    · right; funext n ω; exact (hH.aug_JwU_slice M cD n (ut n ω) ηs).symm
  exact hH.semipar_grid_onestep_52e M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise nobs hC2
    hΓ hJ hηs he₁ ut Ihat T hpilot hstat hIh' hT'

end HStar

end SemiparGrid52e

end MLEJets.Bridge
