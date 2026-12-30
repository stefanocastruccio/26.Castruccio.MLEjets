import MLEJets.Bridge.SemiparGridLan_52e

/-!
# `thm:semipar`, branch (v): the working family's maximum likelihood estimator itself

`supp/semipar.tex`, proof of `thm:semipar`(c): "The maximum likelihood estimator in the working family with the
nuisance fixed at `η*`, or maximised over `H`, is the maximiser of the augmented likelihood over `Θ × H₁` with
`H₁ = {(η*,0)}` or `H × {0}`." Here this identification is proved, so that the conclusion is stated for the working
model's own maximiser:

* `HStar.aug_ηH_slice`, `HStar.aug_F_slice`, `HStar.aug_Sig_slice`: on the slice `t = 0` the augmented model's folded
  densities and grid covariances are the working model's (for every `η`, through the readings `ηH`);
* `HStar.aug_L_slice`: the augmented log-likelihood at `(u,(η,0))` is the working log-likelihood at `(u,η)` (same data
  space, same base point `(η₀,0) ↔ η₀`);
* `HStar.aug_isMax_slice`: a maximiser `(ûₙ, η̂ₙ)` of the working likelihood over `Uₙ × H₁` gives the maximiser
  `(ûₙ, (η̂ₙ,0))` of the augmented likelihood over `Uₙ × (H₁ × {0})`;
* **`semipar_grid_working_ML_52e`**: every maximiser of the **working** likelihood (any atoms) over `Uₙ × {η*}`
  (`η* ∈ H`) or over `Uₙ × H`, computed from the grid data, satisfies `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and `ûₙ ⇒ N(0,Γ⁻¹)` under
  the truth `f_⋆ = f_{ϑ₀,η₀}(1+h_⋆)` (the augmented model's law at `(η₀,1)`; `Zₙ`, `Γₙ` the score and information of
  the model `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)` at the truth).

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

open P3FoldModelAB (InBox)

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Cs : ℝ}
  (hH : HStar hs hs' γ' ch Cs) (M : P3FoldModelABH q r d)

lemma aug_ηH_slice (η : P3Vec r) : (hH.aug M).ηH (augJ η 0) = augJ (M.ηH η) 0 := by
  by_cases h : η ∈ M.H
  · rw [(hH.aug M).ηH_of_mem (hH.aug_slice_mem M h), M.ηH_of_mem h]
  · have h' : augJ η 0 ∉ (hH.aug M).H := fun h' => h (augJ_mem_augSet.1 h').1
    unfold P3FoldModelABH.ηH
    rw [ite_eq_right h', ite_eq_right h]
    rfl

lemma aug_toAB_fθ_slice (ϑ : P3Vec q) (η : P3Vec r) :
    (hH.aug M).toAB.fθ (ϑ, augJ η 0) = M.toAB.fθ (ϑ, η) := by
  show (hH.aug M).fθ ((hH.aug M).pH (ϑ, augJ η 0)) = M.fθ (M.pH (ϑ, η))
  unfold P3FoldModelABH.pH
  rw [hH.aug_ηH_slice M η]
  exact hH.aug_fθ_slice M ϑ (M.ηH η)

lemma aug_ptS_slice (cD : ℝ) (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    ((hH.aug M).toAB.withJNorm cD).ptS n u (augJ η 0) =
      (((M.toAB.withJNorm cD).ptS n u η).1, augJ η 0) := by
  unfold P3FoldModelAB.ptS P3FoldModelAB.ηs
  have h1 : ((hH.aug M).toAB.withJNorm cD).ϑ0 = (M.toAB.withJNorm cD).ϑ0 := rfl
  have hU1 : ∀ e, (((hH.aug M).toAB.withJNorm cD).ϑ0, e) ∈ ((hH.aug M).toAB.withJNorm cD).Θ' :=
    fun e => M.ϑ0_mem
  have hU2 : ∀ e, ((M.toAB.withJNorm cD).ϑ0, e) ∈ (M.toAB.withJNorm cD).Θ' := fun e => M.ϑ0_mem
  rw [ite_eq_left (hU1 _), ite_eq_left (hU2 _)]
  have hpt := hH.aug_pt_fst M cD n u (augJ η 0) η
  have hmem : (((hH.aug M).toAB.withJNorm cD).pt n u (augJ η 0) ∈ ((hH.aug M).toAB.withJNorm cD).Θ') ↔
      ((M.toAB.withJNorm cD).pt n u η ∈ (M.toAB.withJNorm cD).Θ') := by
    show (((hH.aug M).toAB.withJNorm cD).pt n u (augJ η 0)).1 ∈ M.U ↔ ((M.toAB.withJNorm cD).pt n u η).1 ∈ M.U
    rw [hpt]
  by_cases h : (M.toAB.withJNorm cD).pt n u η ∈ (M.toAB.withJNorm cD).Θ'
  · rw [ite_eq_left (hmem.2 h), ite_eq_left h]
    ext1
    · exact hpt
    · rfl
  · rw [ite_eq_right (fun h' => h (hmem.1 h')), ite_eq_right h]
    rfl

lemma aug_F_slice (cD : ℝ) (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    ((hH.aug M).toAB.withJNorm cD).F n u (augJ η 0) = (M.toAB.withJNorm cD).F n u η := by
  unfold P3FoldModelAB.F
  rw [hH.aug_ptS_slice M cD n u η]
  show foldE (M.h n) ((hH.aug M).toAB.fθ (((M.toAB.withJNorm cD).ptS n u η).1, augJ η 0)) =
    foldE (M.h n) (M.toAB.fθ ((M.toAB.withJNorm cD).ptS n u η))
  rw [hH.aug_toAB_fθ_slice M]
  have hsnd : ((M.toAB.withJNorm cD).ptS n u η).2 = η := by
    unfold P3FoldModelAB.ptS P3FoldModelAB.ηs
    rw [ite_eq_left (show ((M.toAB.withJNorm cD).ϑ0, η) ∈ (M.toAB.withJNorm cD).Θ' from M.ϑ0_mem)]
    split_ifs <;> rfl
  conv_rhs => rw [← Prod.mk.eta (p := (M.toAB.withJNorm cD).ptS n u η), hsnd]

lemma aug_Sig_slice (cD : ℝ) (n : ℕ) (u : P3Vec q) (η : P3Vec r) :
    ((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n u (augJ η 0) = (M.toAB.withJNorm cD).toFoldCov.Sig n u η := by
  unfold P3FoldCov.Sig
  show specCov volume _ ((Ch (M.h n) : Set E).indicator (((hH.aug M).toAB.withJNorm cD).F n u (augJ η 0))) =
    specCov volume _ ((Ch (M.h n) : Set E).indicator ((M.toAB.withJNorm cD).F n u η))
  rw [hH.aug_F_slice M cD n u η]
  rfl

/-- **The augmented log-likelihood on the slice `t = 0` is the working log-likelihood** (any atoms on either side). -/
lemma aug_L_slice (cD : ℝ) (A : P3Atoms q (r + 1) M.N) (Aw : P3Atoms q r M.N) (n : ℕ) (u : P3Vec q) (η : P3Vec r)
    (ω : ∀ n, Fin (M.N n) → ℝ) :
    (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toModel A).L n u (augJ η 0) ω =
      ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel Aw).L n u η ω := by
  unfold P3Model.L P3Model.logLikY
  show Real.log (GaussianLean.Density.mvGaussianPDFReal
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n u (augJ η 0)) _) -
    Real.log (GaussianLean.Density.mvGaussianPDFReal
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n 0 (augJ M.η0 0)) _) =
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((M.toAB.withJNorm cD).toFoldCov.Sig n u η) _) -
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((M.toAB.withJNorm cD).toFoldCov.Sig n 0 M.η0) _)
  rw [hH.aug_Sig_slice M, hH.aug_Sig_slice M]
  rfl

lemma aug_boxU (cD : ℝ) (lo hi : Fin q → ℝ) (n : ℕ) :
    ((hH.aug M).toAB.withJNorm cD).boxU lo hi n = (M.toAB.withJNorm cD).boxU lo hi n := by
  ext u
  show InBox lo hi (((hH.aug M).toAB.withJNorm cD).pt n u _).1 ↔ InBox lo hi ((M.toAB.withJNorm cD).pt n u _).1
  rw [hH.aug_pt_fst M cD n u _ M.η0]
  exact Iff.rfl

/-- **A working maximiser is an augmented maximiser on the slice**: if `(ûₙ, η̂ₙ)` maximises the working likelihood
over `Uₙ × H₁`, then `(ûₙ, (η̂ₙ,0))` maximises the augmented likelihood over `Uₙ × (H₁ × {0})`. -/
lemma aug_isMax_slice (cD : ℝ) (A : P3Atoms q (r + 1) M.N) (Aw : P3Atoms q r M.N) (lo hi : Fin q → ℝ)
    {H1 : Set (P3Vec r)} {uh : ℕ → (∀ n, Fin (M.N n) → ℝ) → P3Vec q} {eh : ℕ → (∀ n, Fin (M.N n) → ℝ) → P3Vec r}
    (hmax : ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel Aw).IsMax
      ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel Aw).L ((M.toAB.withJNorm cD).boxU lo hi) H1 uh eh) :
    (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toModel A).IsMax
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toModel A).L
      (((hH.aug M).toAB.withJNorm cD).boxU lo hi) (augSet H1 {0}) uh (fun n ω => augJ (eh n ω) 0) := by
  intro n ω
  obtain ⟨hu, he, hle⟩ := hmax n ω
  refine ⟨by rw [hH.aug_boxU M]; exact hu, augJ_mem_augSet.2 ⟨he, rfl⟩, fun u hu' e he' => ?_⟩
  rw [hH.aug_boxU M] at hu'
  have he0 : augL e = 0 := he'.2
  have hej : e = augJ (augP e) 0 := by rw [← he0, augJ_PL]
  rw [hej]
  exact (hH.aug_L_slice M cD A Aw n u (augP e) ω).trans_le ((hle u hu' (augP e) he'.1).trans_eq
    (hH.aug_L_slice M cD A Aw n (uh n ω) (eh n ω) ω).symm)

variable {H' : Set (P3Vec r)} {CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:semipar`(c), grid branch (v): the working family's maximum likelihood estimator under `f_⋆`.** Hypotheses
of `semipar_grid_ML_52e`. Let `Pw` be the working grid model (any atoms `Aw`) and `P` the augmented one (any atoms
`A`); both are realised on the same data space. For every `η* ∈ H`, every maximiser `(ûₙ, η̂ₙ)` of the working
likelihood over `Uₙ × {η*}`, and every maximiser over `Uₙ × H`, computed from the grid data, satisfies, under the truth
`(η₀,1)` (spectral density `f_{ϑ₀,η₀}(1+h_⋆)`), `ûₙ = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `ûₙ ⇒ N(0,Γ⁻¹)`, `Γ` the
working family's limit. -/
theorem semipar_grid_working_ML_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
    (Aw : P3Atoms q r M.N) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty) :
    let Mw' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let Pw := Mw'.toFoldCov.toCovData.toModel Aw
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel A
    ∀ H1 : Set (P3Vec r), (H1 = M.H ∨ ∃ ηs ∈ M.H, H1 = {ηs}) →
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r),
      Pw.IsMax Pw.L (Mw'.boxU lo hi) H1 uh eh → Mw'.toFoldCov.toCovData.IsStageStat uh →
      P.Expand uh (augJ M.η0 1) ∧ ((∀ n, AEMeasurable (uh n) (P.QM (augJ M.η0 1))) →
        TendstoInDistribution uh atTop id (fun _ => P.QM (augJ M.η0 1))
          (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro Mw' Pw M' P H1 hH1 uh eh hmax hs
  have hmaxa := hH.aug_isMax_slice M _ A Aw lo hi hmax
  have h := hH.semipar_grid_ML_truth_52e M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd
    hC1 hnoise nobs hC2 hΓ hAssD hJ hHv hHi
  rcases hH1 with rfl | ⟨ηs, hηs, rfl⟩
  · exact h.2 uh _ hmaxa hs
  · have e : augSet {ηs} ({0} : Set ℝ) = {augJ ηs 0} := by
      ext e; constructor
      · rintro ⟨h1, h2⟩
        rw [Set.mem_singleton_iff] at h1 h2 ⊢
        rw [← augJ_PL e, h1, h2]
      · rintro rfl; exact augJ_mem_augSet.2 ⟨rfl, rfl⟩
    rw [e] at hmaxa
    exact h.1 ηs hηs uh _ hmaxa hs

end HStar

end SemiparGrid52e

end MLEJets.Bridge
