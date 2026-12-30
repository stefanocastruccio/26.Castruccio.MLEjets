import MLEJets.Bridge.SemiparGridBvm_52e
import MLEJets.Bridge.SemiparGridWorkingOS_52e

/-!
# `thm:semipar`, branch (v) (grids, known smoothness): the posterior of the working family

`thm:semipar`(c): "with the smoothness known and under the conditions of Corollary `bvm`, the posterior distribution of
the working family ... behave[s] as if the working family were correct"; proof: "Theorem `lk-main`(f) applies with
`π_H` the image of the nuisance prior on `H × {0}`." `semipar_grid_bvm_52e` states the Bernstein–von Mises conclusion
for the augmented experiment with a nuisance prior on `H₁ ⊆ H × [0,1]`. Here the nuisance prior is a prior on
`H₁ ⊆ H` of the **working** family, and the likelihood is the working likelihood: its image under `η ↦ (η,0)` is a
prior on `H₁ × {0}` (the paper's "image of the nuisance prior"), the marginal posteriors agree (the map is a measurable
embedding, and the augmented likelihood on the slice `t = 0` is the working one), and the parameter boxes, scores and
informations at the reference are the working ones.

* `bvmLik_comp_embedding`: `BvMLik` with nuisance set `H₁` gives `BvMLik` for `L ∘ g` with nuisance set `H₁'`, for a
  measurable embedding `g` with `g(H₁') ⊆ H₁` (priors are pushed forward by `g`);
* `measurableEmbedding_augJ0`: `η ↦ (η,0)` is a measurable embedding;
* `HStar.aug_exper_L_slice`, `HStar.aug_exper_Z0`, `HStar.aug_exper_Γ0`: the augmented experiment on the slice;
* **`HStar.semipar_grid_working_bvm_52i`**: for every closed nonempty `H₁ ⊆ H` (`H` or `{η*}`), the posterior of the
  **working** experiment (likelihood, nuisance prior on `H₁`, parameter box) satisfies `BvMLik` (total variation and
  posterior mean, centred at the working `Γₙ⁻¹Zₙ` at `(ϑ₀,η₀)`) under every `(η,t) ∈ H × [0,1]`, in particular under
  the truth `f_⋆`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Bernstein–von Mises along a measurable embedding of the nuisance**: priors on `H₁'` are pushed forward by `g`. -/
theorem bvmLik_comp_embedding {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N N' : Type*} [MeasurableSpace N]
    [MeasurableSpace N'] {k : ℕ} {P : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin k → ℝ) → N → Ω n → ℝ}
    {Z : ∀ n, Ω n → (Fin k → ℝ)} {Γ : ℕ → Matrix (Fin k) (Fin k) ℝ} {U : ℕ → Set (Fin k → ℝ)} {H₁ : Set N}
    {H₁' : Set N'} {g : N' → N} (hg : MeasurableEmbedding g) (hH : H₁' ⊆ g ⁻¹' H₁) (h : BvMLik P L Z Γ U H₁) :
    BvMLik P (fun n u η ω => L n u (g η) ω) Z Γ U H₁' := by
  intro p πH hp h1 h2
  have key : margPost (fun n u η ω => L n u (g η) ω) p πH = margPost L p (πH.map g) := by
    funext n u ω
    simp only [margPost]
    rw [hg.lintegral_map]
  rw [key] at h1 h2 ⊢
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hp
  refine h p (πH.map g) ⟨hp1, hp2, hp3, (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).2 hp4, ?_⟩ h1 h2
  rw [hg.map_apply]
  refine le_antisymm ((measure_mono ?_).trans hp5.le) bot_le
  intro x hx hx'
  exact hx (hH hx')

/-- `η ↦ (η,0)` is a measurable embedding of `ℝ^r` into `ℝ^{r+1}`. -/
theorem measurableEmbedding_augJ0 : MeasurableEmbedding (fun η : P3Vec r => augJ η 0) := by
  refine MeasurableEmbedding.of_measurable_inverse
    (continuous_augJ.comp (continuous_id.prodMk continuous_const)).measurable ?_ augP.continuous.measurable
    (fun η => augP_J η 0)
  have : range (fun η : P3Vec r => augJ η 0) = augL ⁻¹' {0} := by
    ext e; constructor
    · rintro ⟨η, rfl⟩; simp
    · intro he
      refine ⟨augP e, ?_⟩
      show augJ (augP e) 0 = e
      rw [← (Set.mem_singleton_iff.1 he : augL e = 0), augJ_PL]
  rw [this]
  exact (isClosed_singleton.preimage augL.continuous).measurableSet

open P3FoldModelAB (InBox)

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Cs : ℝ}
  (hH : HStar hs hs' γ' ch Cs) (M : P3FoldModelABH q r d)

/-- The augmented experiment's log-likelihood on the slice `t = 0` is the working one. -/
lemma aug_exper_L_slice (cD : ℝ) (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r)
    (y : EuclideanSpace ℝ (Fin (M.N n))) :
    ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toCovData.toExper.L n u (augJ η 0) y =
      (M.toAB.withJNorm cD).toFoldCov.toCovData.toCovData.toExper.L n u η y := by
  show Real.log (GaussianLean.Density.mvGaussianPDFReal
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 u) (augJ η 0)) y /
    GaussianLean.Density.mvGaussianPDFReal
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) (augJ M.η0 0)) y) =
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 u) η) y /
      GaussianLean.Density.mvGaussianPDFReal ((M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) M.η0) y)
  rw [hH.aug_Sig_slice M, hH.aug_Sig_slice M]
  rfl

/-- The folded score symbols at the reference `(η₀,0)` are the working ones at `η₀`. -/
lemma aug_dSig_eta0 (cD : ℝ) (n : ℕ) (a : Fin q) :
    ((hH.aug M).toAB.withJNorm cD).toFoldCov.dSig n (augJ M.η0 0) a =
      (M.toAB.withJNorm cD).toFoldCov.dSig n M.η0 a := by
  have h1 : ((hH.aug M).toAB.withJNorm cD).ηs (augJ M.η0 0) = (hH.aug M).η0 := by
    unfold P3FoldModelAB.ηs
    rw [ite_eq_left (show (((hH.aug M).toAB.withJNorm cD).ϑ0, augJ M.η0 0) ∈ ((hH.aug M).toAB.withJNorm cD).Θ'
      from M.ϑ0_mem)]
    rfl
  have h2 : (M.toAB.withJNorm cD).ηs M.η0 = M.η0 := by
    unfold P3FoldModelAB.ηs
    rw [ite_eq_left (show ((M.toAB.withJNorm cD).ϑ0, M.η0) ∈ (M.toAB.withJNorm cD).Θ' from M.ϑ0_mem)]
  have hdF : ((hH.aug M).toAB.withJNorm cD).dF n (augJ M.η0 0) a = (M.toAB.withJNorm cD).dF n M.η0 a := by
    unfold P3FoldModelAB.dF
    rw [h1, h2]
    exact congrArg (fun F => foldE (M.h n) (F a)) (hH.aug_toAB_dθ0 M)
  unfold P3FoldCov.dSig
  exact congrArg (fun F => specCov volume _ ((Ch (M.h n) : Set E).indicator F)) hdF

/-- The augmented experiment's score at the reference `(η₀,0)` is the working one at `η₀`. -/
lemma aug_exper_Z0 (cD : ℝ) (n : ℕ) :
    ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toCovData.toExper.Z n (augJ M.η0 0) =
      (M.toAB.withJNorm cD).toFoldCov.toCovData.toCovData.toExper.Z n M.η0 := by
  funext y a
  show (quadForm ((((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) (augJ M.η0 0))⁻¹ *
      (((hH.aug M).toAB.withJNorm cD).Δ n a • ((hH.aug M).toAB.withJNorm cD).toFoldCov.dSig n (augJ M.η0 0) a) *
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) (augJ M.η0 0))⁻¹) y -
    ((((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) (augJ M.η0 0))⁻¹ *
      (((hH.aug M).toAB.withJNorm cD).Δ n a • ((hH.aug M).toAB.withJNorm cD).toFoldCov.dSig n (augJ M.η0 0) a)).trace)
      / 2 =
    (quadForm (((M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) M.η0)⁻¹ *
      ((M.toAB.withJNorm cD).Δ n a • (M.toAB.withJNorm cD).toFoldCov.dSig n M.η0 a) *
      ((M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) M.η0)⁻¹) y -
    (((M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) M.η0)⁻¹ *
      ((M.toAB.withJNorm cD).Δ n a • (M.toAB.withJNorm cD).toFoldCov.dSig n M.η0 a)).trace) / 2
  rw [hH.aug_Sig_slice M, hH.aug_dSig_eta0 M, hH.aug_withJNorm_Δ M]
  rfl

/-- The augmented experiment's information at the reference `(η₀,0)` is the working one at `η₀`. -/
lemma aug_exper_Γ0 (cD : ℝ) (n : ℕ) :
    ((hH.aug M).toAB.withJNorm cD).toFoldCov.toCovData.toCovData.toExper.Γ n (augJ M.η0 0) =
      (M.toAB.withJNorm cD).toFoldCov.toCovData.toCovData.toExper.Γ n M.η0 := by
  ext a b
  show ((((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) (augJ M.η0 0))⁻¹ *
      (((hH.aug M).toAB.withJNorm cD).Δ n a • ((hH.aug M).toAB.withJNorm cD).toFoldCov.dSig n (augJ M.η0 0) a) *
      (((hH.aug M).toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) (augJ M.η0 0))⁻¹ *
      (((hH.aug M).toAB.withJNorm cD).Δ n b • ((hH.aug M).toAB.withJNorm cD).toFoldCov.dSig n (augJ M.η0 0) b)).trace
      / 2 =
    (((M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) M.η0)⁻¹ *
      ((M.toAB.withJNorm cD).Δ n a • (M.toAB.withJNorm cD).toFoldCov.dSig n M.η0 a) *
      ((M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 0) M.η0)⁻¹ *
      ((M.toAB.withJNorm cD).Δ n b • (M.toAB.withJNorm cD).toFoldCov.dSig n M.η0 b)).trace / 2
  rw [hH.aug_Sig_slice M, hH.aug_dSig_eta0 M, hH.aug_dSig_eta0 M, hH.aug_withJNorm_Δ M]
  rfl

variable {H' : Set (P3Vec r)} {CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:semipar`(c), grid branch (v): the posterior of the working family under `f_⋆`.** Hypotheses of
`semipar_grid_bvm_52e` (those of `thm:bvm` on grids for the working family, `h_⋆`), with a closed nonempty `H₁ ⊆ H`
carrying the working family's nuisance prior (`H₁ = H`, or `{η*}`: nuisance fixed). For the working experiment `Xw`
(working likelihood, parameter box `Uₙ`, nuisance prior on `H₁`) and every `(η,t) ∈ H × [0,1]`, in particular the truth
`(η₀,1)`: the Bernstein–von Mises statement `BvMLik` (total variation and posterior mean, `thm:bvm`) holds under the
law `P_{ϑ₀,(η,t)}` of the data, centred at the working family's `Γₙ⁻¹Zₙ` at `(ϑ₀,η₀)`. -/
theorem semipar_grid_working_bvm_52i (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
    (hB : M.AssBC2H) (hd : 1 ≤ d)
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
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) :
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let X := M'.toFoldCov.toCovData.toCovData.toExper
    let Mw' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let Xw := Mw'.toFoldCov.toCovData.toCovData.toExper
    ∀ e ∈ (hH.aug M).H, BvMLik (Pb X e) Xw.L (fun n => Xw.Z n Xw.η₀) (fun n => Xw.Γ n Xw.η₀)
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ Mw'.boxU lo hi n}) H1 := by
  intro M' X Mw' Xw e he
  have hsub : augSet H1 ({0} : Set ℝ) ⊆ (hH.aug M).H := fun x hx =>
    ⟨hH1 hx.1, by rw [Set.mem_singleton_iff.1 hx.2]; exact ⟨le_rfl, zero_le_one⟩⟩
  have hcl : IsClosed (augSet H1 ({0} : Set ℝ)) :=
    (hH1c.preimage augP.continuous).inter (isClosed_singleton.preimage augL.continuous)
  have hne : (augSet H1 ({0} : Set ℝ)).Nonempty := by
    obtain ⟨η, hη⟩ := hH1n; exact ⟨augJ η 0, augJ_mem_augSet.2 ⟨hη, rfl⟩⟩
  have hb := hH.semipar_grid_bvm_52e M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
    nobs hC2 hΓ hAssD hJ hHv hsub hcl hne e he
  have hb' := bvmLik_comp_embedding (H₁ := augSet H1 ({0} : Set ℝ)) (H₁' := H1) measurableEmbedding_augJ0
    (fun η hη => show augJ η 0 ∈ augSet H1 ({0} : Set ℝ) from augJ_mem_augSet.2 ⟨hη, rfl⟩) hb
  have eL : (fun n u η ω => X.L n u (augJ η 0) ω) = Xw.L := by
    funext n u η ω; exact hH.aug_exper_L_slice M _ n u η ω
  have eZ : (fun n => X.Z n X.η₀) = fun n => Xw.Z n Xw.η₀ := by
    funext n; exact hH.aug_exper_Z0 M _ n
  have eΓ : (fun n => X.Γ n X.η₀) = fun n => Xw.Γ n Xw.η₀ := by
    funext n; exact hH.aug_exper_Γ0 M _ n
  have eU : (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) =
      fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ Mw'.boxU lo hi n} := by
    funext n; rw [hH.aug_boxU M]
  rw [eL, eZ, eΓ, eU] at hb'
  exact hb'

end HStar

end SemiparGrid52e

end MLEJets.Bridge
