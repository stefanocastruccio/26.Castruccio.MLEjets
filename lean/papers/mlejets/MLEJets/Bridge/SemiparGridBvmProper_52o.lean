import MLEJets.Bridge.SemiparGridBvmWorking_52i
import MLEJets.Bridge.BvmProperModel_52h
import MLEJets.Bridge.P3JointMlePaperH

/-!
# `thm:semipar`, branch (v) (grids, known smoothness): the posterior of the working family, unconditional

`semipar_grid_working_bvm_52i` states the Bernstein–von Mises conclusion for the working family under `f_⋆` in the
`BvMLik` form, whose two premises are the properness of the posterior and its first moment. introduced the
unconditional form `BvMLik'` (no premise on the posterior) and the generic tools `margPost_integrable_of_contOn`,
`bvmLik'_of_bvmLik`. Here these premises are **proved** for the working grid model:

* `P3FoldModelAB.foldCov_Sig_contOn_52o` (generic): `(u,η) ↦ Σₙ(u,η)` of the folded grid model is continuous on any set
  `S` on which the parameter `(ϑ₀ + Δₙu, η)` stays in a set `T ⊆ Θ'` where `f_{ϑ,η}(ξ)` is continuous for every `ξ`
  (termwise continuity of the folding, `continuousOn_foldSumV_param`, and dominated convergence in `specCov` with the
  bound `C(1+|ξ|)^{-s}` of Assumption A);
* `P3FoldModelAB.isCompact_boxU_52o`: the parameter box `Uₙ = {u : ϑ₀ + Δₙu ∈ [lo,hi]}` is compact;
* `HStar.working_logLik_contOn_52o`: under `ass:H`(i) (`P3AssHi`: `f` is `C²` on `U × H'`), the working
  log-likelihood ratio `(u,η) ↦ Lₙ(u,η)(y)` is continuous on `Uₙ × H` (`CovData.continuousOn_logLik`, 52h);
* **`HStar.semipar_grid_working_bvm_52o`**: `semipar_grid_working_bvm_52i` with `BvMLik'` (`H` is compact by
  `P3AssHi.H_compact`; `bvmLik'_of_bvmLik`).

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable (M : P3FoldModelAB q r d)

lemma pt_fst_ofLp_52o (n : ℕ) (u : Fin q → ℝ) (η : P3Vec r) (b : Fin q) :
    (M.pt n (WithLp.toLp 2 u) η).1.ofLp b = M.ϑ0.ofLp b + M.Δ n b * u b := by
  simp [pt]

lemma continuous_pt_52o (n : ℕ) :
    Continuous fun z : (Fin q → ℝ) × P3Vec r => M.pt n (WithLp.toLp 2 z.1) z.2 := by
  unfold pt
  refine Continuous.prodMk ?_ continuous_snd
  refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun b => ?_))
  exact continuous_const.mul ((continuous_apply b).comp ((PiLp.continuous_ofLp 2 _).comp
    ((PiLp.continuous_toLp 2 _).comp continuous_fst)))

/-- **The parameter box `Uₙ` is compact** (a closed box, since `Δₙ > 0`). -/
theorem isCompact_boxU_52o (lo hi : Fin q → ℝ) (n : ℕ) :
    IsCompact {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M.boxU lo hi n} := by
  have heq : {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M.boxU lo hi n} =
      ⋂ b, {u : Fin q → ℝ | lo b ≤ M.ϑ0.ofLp b + M.Δ n b * u b ∧ M.ϑ0.ofLp b + M.Δ n b * u b ≤ hi b} := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_iInter, boxU, P3FoldModelAB.InBox, M.pt_fst_ofLp_52o]
  have hcl : IsClosed {u : Fin q → ℝ | WithLp.toLp 2 u ∈ M.boxU lo hi n} := by
    rw [heq]
    refine isClosed_iInter fun b => ?_
    have hc : Continuous fun u : Fin q → ℝ => M.ϑ0.ofLp b + M.Δ n b * u b :=
      continuous_const.add (continuous_const.mul (continuous_apply b))
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  refine (isCompact_univ_pi fun b => isCompact_Icc (a := (lo b - M.ϑ0.ofLp b) / M.Δ n b)
    (b := (hi b - M.ϑ0.ofLp b) / M.Δ n b)).of_isClosed_subset hcl ?_
  intro u hu b _
  rw [heq] at hu
  obtain ⟨h1, h2⟩ := mem_iInter.1 hu b
  have hΔ := M.Δ_pos n b
  constructor
  · rw [div_le_iff₀ hΔ]; linarith
  · rw [le_div_iff₀ hΔ]; linarith

/-- **Continuity of the folded covariance in `(u,η)`**: on any set `S` on which `(ϑ₀ + Δₙu, η)` stays in a set
`T ⊆ Θ'` where `f_{ϑ,η}(ξ)` is continuous in `(ϑ,η)` for every `ξ`, `(u,η) ↦ Σₙ(u,η)` is continuous. -/
theorem foldCov_Sig_contOn_52o (n : ℕ) {T : Set (P3Vec q × P3Vec r)} (hT : T ⊆ M.Θ')
    (hfc : ∀ ξ, ContinuousOn (fun p => M.fθ p ξ) T) {S : Set ((Fin q → ℝ) × P3Vec r)}
    (hS : ∀ z ∈ S, M.pt n (WithLp.toLp 2 z.1) z.2 ∈ T ∧ (M.ϑ0, z.2) ∈ M.Θ') :
    ContinuousOn (fun z : (Fin q → ℝ) × P3Vec r => M.toFoldCov.Sig n (WithLp.toLp 2 z.1) z.2) S := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  set Sc : Set E := (Ch (M.h n) : Set E) with hSc
  have hSm : MeasurableSet Sc := measurableSet_Ch _
  -- on `S`, the parameter used is `(ϑ₀ + Δₙu, η)`
  have hptS : ∀ z ∈ S, M.ptS n (WithLp.toLp 2 z.1) z.2 = M.pt n (WithLp.toLp 2 z.1) z.2 := by
    intro z hz
    have hηs : M.ηs z.2 = z.2 := by unfold ηs; rw [ite_eq_left (hS z hz).2]
    unfold ptS; rw [hηs, ite_eq_left (hT (hS z hz).1)]
  set w : S → E → ℝ := fun b => Sc.indicator (M.toFoldCov.F n (WithLp.toLp 2 b.1.1) b.1.2) with hw
  have hF : ∀ b : S, M.toFoldCov.F n (WithLp.toLp 2 b.1.1) b.1.2 =
      foldE (M.h n) (M.fθ (M.pt n (WithLp.toLp 2 b.1.1) b.1.2)) := by
    intro b
    show foldE (M.h n) (M.fθ (M.ptS n _ _)) = _
    rw [hptS b.1 b.2]
  have hcpt : Continuous fun b : S => M.pt n (WithLp.toLp 2 b.1.1) b.1.2 :=
    (M.continuous_pt_52o n).comp continuous_subtypeVal
  have hmain := continuous_specCov_of_dominated (μ := volume) (β := S) (M.toFoldCov.x n) (w := w)
    (fun b => (aestronglyMeasurable_indicator_iff hSm).2 (M.toFoldCov.F_int n _ _).aestronglyMeasurable)
    (fun ω => by
      by_cases hω : ω ∈ Sc
      · simp only [hw, Set.indicator_of_mem hω, hF]
        have h := continuousOn_foldSumV_param (X := S) (S := univ)
          (G := fun b : S => M.fθ (M.pt n (WithLp.toLp 2 b.1.1) b.1.2)) (B := M.C) M.hAB.s_gt (M.hh n)
          (fun ξ => ((hfc ξ).comp_continuous hcpt fun b => (hS b.1 b.2).1).continuousOn)
          (fun b _ ξ => by
            rw [Real.norm_eq_abs]
            exact M.abs_f_le (hT (hS b.1 b.2).1) ξ)
          (WithLp.ofLp ω)
        exact continuousOn_univ.1 h
      · simp only [hw, Set.indicator_of_notMem hω]; exact continuous_const)
    (fun b₀ => ⟨Sc.indicator fun _ => M.C * foldOneConst 1 M.s d,
      (integrable_indicator_iff hSm).2 (integrableOn_const (volume_Ch_ne_top _)),
      Eventually.of_forall fun b ω => by
        by_cases hω : ω ∈ Sc
        · simp only [hw, Set.indicator_of_mem hω, hF]
          exact (abs_foldSum_le M.hAB.s_gt (M.hh n) (M.abs_f_le (hT (hS b.1 b.2).1)) _).trans
            (mul_le_mul_of_nonneg_left (foldSum_wpow_le M.hAB.s_gt (M.hh n) (M.hh1 n) _) M.C_nonneg)
        · simp [hw, Set.indicator_of_notMem hω]⟩)
  exact hmain

end P3FoldModelAB

namespace SemiparGrid52e

namespace HStar

open P3FoldModelAB (InBox)

variable {H' : Set (P3Vec r)} {CN γ'' : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Continuity of the working log-likelihood ratio on `Uₙ × H`** (`ass:H`(i): `f` is `C²` on `U × H'`; the box
`[lo,hi]` lies in `U`). -/
theorem working_logLik_contOn_52o (M : P3FoldModelABH q r d) (hJ : M.P3AssHi H' γ'' CN dηfJ dηdJ) (cD : ℝ)
    {lo hi : Fin q → ℝ} (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin ((M.toAB.withJNorm cD).toFoldCov.toCovData.N n))) :
    ContinuousOn (fun z : (Fin q → ℝ) × P3Vec r =>
        (M.toAB.withJNorm cD).toFoldCov.toCovData.toCovData.toExper.L n z.1 z.2 y)
      ({u : Fin q → ℝ | WithLp.toLp 2 u ∈ (M.toAB.withJNorm cD).boxU lo hi n} ×ˢ M.H) := by
  have hS : ContinuousOn (fun z : (Fin q → ℝ) × P3Vec r =>
        (M.toAB.withJNorm cD).toFoldCov.Sig n (WithLp.toLp 2 z.1) z.2)
      ({u : Fin q → ℝ | WithLp.toLp 2 u ∈ (M.toAB.withJNorm cD).boxU lo hi n} ×ˢ M.H) := by
    refine (M.toAB.withJNorm cD).foldCov_Sig_contOn_52o n (T := M.U ×ˢ M.H) (fun p hp => hp.1)
      (fun ξ => ?_) ?_
    · have h1 : ContinuousOn (fun p => M.fθ p ξ) (M.U ×ˢ M.H) :=
        ((hJ.C2 ξ).continuousOn).mono (prod_mono subset_rfl hJ.H_sub)
      refine h1.congr fun p hp => ?_
      show M.fθ (M.pH p) ξ = M.fθ p ξ
      rw [M.pH_of_mem hp.2]
    · rintro ⟨u, η⟩ ⟨hu, hη⟩
      exact ⟨⟨hΘ _ hu, hη⟩, M.ϑ0_mem⟩
  exact CovData.continuousOn_logLik (M.toAB.withJNorm cD).toFoldCov.toCovData.toCovData hS y

variable {hs : (Fin d → ℝ) → ℝ} {hs' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {γ' ch Cs : ℝ}
  (hH : HStar hs hs' γ' ch Cs) (M : P3FoldModelABH q r d)

set_option maxHeartbeats 1600000 in
/-- **`thm:semipar`(c), grid branch (v): the posterior of the working family under `f_⋆`, unconditional.** The
hypotheses of `semipar_grid_working_bvm_52i` (those of `thm:bvm` on grids for the working family, `h_⋆`), with a
closed nonempty `H₁ ⊆ H` carrying the working family's nuisance prior (`H₁ = H`, or `{η*}`: nuisance fixed). For the
working experiment `Xw` (working likelihood, parameter box `Uₙ`, nuisance prior on `H₁`) and every `(η,t) ∈ H × [0,1]`,
in particular the truth `(η₀,1)`, and **every** admissible prior: the posterior is proper, has a first moment, and
satisfies the Bernstein–von Mises statement (total variation and posterior mean, `thm:bvm`) under the law
`P_{ϑ₀,(η,t)}` of the data, centred at the working family's `Γₙ⁻¹Zₙ` at `(ϑ₀,η₀)` (`BvMLik'`: no premise on the
posterior). -/
theorem semipar_grid_working_bvm_52o (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q (r + 1) M.N)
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
    let Mw' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let Xw := Mw'.toFoldCov.toCovData.toCovData.toExper
    let M' := (hH.aug M).toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let X := M'.toFoldCov.toCovData.toCovData.toExper
    ∀ e ∈ (hH.aug M).H, BvMLik' (Pb X e) Xw.L (fun n => Xw.Z n Xw.η₀) (fun n => Xw.Γ n Xw.η₀)
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ Mw'.boxU lo hi n}) H1 := by
  intro Mw' Xw M' X e he
  have h := hH.semipar_grid_working_bvm_52i M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd
    hC1 hnoise nobs hC2 hΓ hAssD hJ hHv hH1 hH1c hH1n e he
  refine bvmLik'_of_bvmLik h hJ.H_compact hH1 fun n => ⟨_, Mw'.isCompact_boxU_52o lo hi n, subset_rfl,
    fun y => working_logLik_contOn_52o M hJ _ hΘ n y⟩

end HStar

end SemiparGrid52e

end MLEJets.Bridge
