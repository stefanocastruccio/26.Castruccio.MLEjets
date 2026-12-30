import MLEJets.Bridge.SemiparGridLam_52e
import MLEJets.Bridge.GridProjEtaBvm50f

/-!
# `thm:semipar`, branch (v) (grids, known smoothness): the posterior under the truth

`supp/semipar.tex`, proof of `thm:semipar`(c): "For the posterior, Theorem `lk-main`(f) applies with `π_H` the image of
the nuisance prior on `H × {0}`." `thm:bvm` on grids (`P3_thm_bvm_H_conv`) gives the Bernstein–von Mises statement
for the augmented model with nuisance prior on a closed `H₁ ⊆ H × [0,1]` (e.g. `{(η*,0)}` or `H × {0}`: the working
family's posterior) under the reference law `(η₀,0)`; it holds under every `(η,t) ∈ H × [0,1]`, in particular under the
truth `f_⋆`, because the grid-data laws are mutually contiguous (`nuis_transfer_H`) and `o_P(1)` statements transfer
along contiguous sequences.

* `contig_of_p3Contig_map`: `P3Contig` (measurable sets, on `ℝ^N` through `ofLp`) gives `AsymptoticStats.Contig`
  (all sets, outer measure; via measurable hulls).
* `bvmLik_of_contig`: `BvMLik` transfers along a contiguous sequence of laws.
* **`semipar_grid_bvm_52e`**: the posterior of the working family (nuisance prior on `H₁ ⊆ H × {0}` or any closed
  `H₁ ⊆ H × [0,1]`) is `o_P(1)`-close in total variation to `N(Γₙ⁻¹Zₙ, Γₙ⁻¹)` and its mean is `Γₙ⁻¹Zₙ + o_P(1)`, under
  every `(η,t) ∈ H × [0,1]` (`Zₙ`, `Γₙ` at the reference `(η₀,0)`: the working family's score and information).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

namespace SemiparGrid52e

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open AsymptoticStats (matCLM UnifQuadApproxOn)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

open P3FoldModelAB (InBox)

/-- **Contiguity on all sets from contiguity on measurable sets** (laws on `ℝ^{mₙ}` read on `Fin mₙ → ℝ`): every set
has a measurable hull of the same `μₙ`-measure. -/
theorem contig_of_p3Contig_map {m : ℕ → ℕ} {μ ν : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n)))}
    (h : P3Contig (fun n => (μ n).map WithLp.ofLp) (fun n => (ν n).map WithLp.ofLp)) :
    AsymptoticStats.Contig μ ν := by
  intro A hA
  set T := fun n => toMeasurable (μ n) (A n)
  have hT : Tendsto (fun n => μ n (T n)) atTop (𝓝 0) := by
    simpa [T, measure_toMeasurable] using hA
  have hS : ∀ n, MeasurableSet (WithLp.toLp 2 ⁻¹' T n : Set (Fin (m n) → ℝ)) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable (measurableSet_toMeasurable _ _)
  have e : ∀ (ρ : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n)))) n,
      ((ρ n).map WithLp.ofLp) (WithLp.toLp 2 ⁻¹' T n) = ρ n (T n) := fun ρ n => by
    rw [Measure.map_apply (PiLp.continuous_ofLp 2 _).measurable (hS n), Set.preimage_preimage]
    simp
  have h1 := h (fun n => WithLp.toLp 2 ⁻¹' T n) hS (by simpa only [e μ] using hT)
  simp only [e ν] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => bot_le)
    (fun n => measure_mono (subset_toMeasurable _ _))

/-- **`BvMLik` transfers along contiguous laws** (its conclusions are `o_P(1)` statements). -/
theorem bvmLik_of_contig {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {N : Type*} [MeasurableSpace N] {q : ℕ}
    {P Q : ∀ n, Measure (Ω n)} {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)}
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} {U : ℕ → Set (Fin q → ℝ)} {H₁ : Set N}
    (h : BvMLik P L Z Γ U H₁) (hc : AsymptoticStats.Contig P Q) : BvMLik Q L Z Γ U H₁ := by
  intro p πH hp h1 h2
  obtain ⟨htv, hmean⟩ := h p πH hp h1 h2
  exact ⟨htv.of_contig hc, fun i => (hmean i).of_contig hc⟩

namespace HStar

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Cs : ℝ}
  (hH : HStar hs hs' γ' ch Cs) (M : P3FoldModelABH q r d)
  {H' : Set (P3Vec r)} {CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`thm:semipar`(c), grid branch (v), the posterior.** Hypotheses of `semipar_grid_ML_52e` (with `H` convex; no
interior point needed), and a closed nonempty `H₁ ⊆ H × [0,1]` carrying the nuisance prior (the working family's
posterior: `H₁ = {(η*,0)}` or `H × {0}`). For the augmented model's Gaussian experiment `X` and every `(η,t) ∈
H × [0,1]`, in particular the truth `(η₀,1)`: the Bernstein–von Mises statement `BvMLik` (total variation and
posterior mean, `thm:bvm`) holds under `P_{ϑ₀,(η,t)}`, centred at the working family's `Zₙ`, `Γₙ` (at `(η₀,0)`). -/
theorem semipar_grid_bvm_52e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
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
    {H1 : Set (P3Vec (r + 1))} (hH1 : H1 ⊆ (hH.aug M).H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) :
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let X := M'.toFoldCov.toCovData.toCovData.toExper
    ∀ e ∈ (hH.aug M).H, BvMLik (Pb X e) X.L (fun n => X.Z n X.η₀) (fun n => X.Γ n X.η₀)
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M'.boxU lo hi n}) H1 := by
  intro M' X e he
  obtain ⟨H'', CN'', hJa⟩ := hH.aug_Hi M hJ
  have hBa := hH.aug_assBC2H M hB
  have hB2a := hH.aug_B2 M hB2
  have hevena := hH.aug_even M heven
  have hC1a := hH.aug_hC1 M hC1
  have hC2a := hH.aug_hC2 M hC2
  have hb := P3FoldModelABH.P3_thm_bvm_H_conv (M := hH.aug M) hq hN A hBa hd hDm hDd hDd0 hDf hgrid hB2a hevena
    hlo hhi hΘ hh0 hγd hC1a hnoise nobs hC2a hΓ (hH.aug_hAssD M hAssD) hJa (hH.aug_H_convex M hHv) hH1 hH1c hH1n
  obtain ⟨-, -, hHt⟩ := P3FoldModelABH.nuis_transfer_H (M := hH.aug M) hq hN A hBa hd hDm hDd hDd0 hDf
    hgrid hB2a hevena hh0 hγd hC1a hnoise nobs hC2a hΓ hJa A
  obtain ⟨hctg, -, -⟩ := hHt e he
  have hc : AsymptoticStats.Contig (Pb X X.η₀) (Pb X e) := by
    refine contig_of_p3Contig_map (m := M'.toFoldCov.toCovData.N) ?_
    have e0 : ∀ η, (fun n => (Pb X η n).map WithLp.ofLp) =
        fun n => (M'.toFoldCov.toCovData.toModel A).Pn n 0 η := fun η => by
      funext n
      show (multivariateGaussian 0 (M'.toFoldCov.toCovData.Sig n (WithLp.toLp 2 0) η)).map WithLp.ofLp =
        (multivariateGaussian 0 (M'.toFoldCov.toCovData.Sig n 0 η)).map WithLp.ofLp
      rfl
    rw [e0, e0]
    exact hctg.2
  exact bvmLik_of_contig hb hc

end HStar

end SemiparGrid52e

end MLEJets.Bridge
