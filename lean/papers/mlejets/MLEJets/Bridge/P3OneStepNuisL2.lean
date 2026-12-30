import MLEJets.Bridge.P3OneStepL2Paper
import MLEJets.Bridge.P3NuisLanPaperH
import GaussianLean.Probability.InfinitePiEvalOuter

/-!
# `thm:onestep`, `prop:uniform` with nuisance (`η* ≠ η₀`), known smoothness: general ingredients

* `P3CovData.IsStageStat`, `P3CovData.tendsto_stage_transfer`: on the concrete model (data sequence with law
  `infinitePi_n N(0,Σₙ(0,η))`), events determined by the `n`-th data vector inherit `P → 0` from `P_{ϑ₀,η₀}` to
  `P_{ϑ₀,η}` under contiguity of the `n`-th marginals (`P3Contig`), for arbitrary (not necessarily measurable) events
  (`GaussianLean.tendsto_infinitePi_eval_of_contig`). The laws of the whole sequence at `η ≠ η₀` need not be
  absolutely continuous, so no transfer on the sequence space is used.
* `P3CovData.expand_transfer_stat`: `Expand T η₀ → Expand T η` for a stage statistic `T` (the paper's
  `cor:adaptive`(b) step), from marginal contiguity, `Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}` and bounded `Γₙ⁻¹`.
* `nuisCondEigen_of_repMat`: (c) at `η` in the `W`-invariant form `NuisCondEigen hc.cov η` (with `W = hc.cov.W η`,
  `D' = Dw(η)`) from `P3PaperHyp0L2`, `P3PaperHypNuisL2` at `η` and `p3CovD = Dw(η₀)`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton AsymptoticStats
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace P3CovData

variable {q r : ℕ} (D : P3CovData q r) (A : P3Atoms q r D.N)

/-- A sequence of events on the sample space `∏ₙ ℝ^{Nₙ}` is **determined by the stage-`n` data**. -/
def IsStageSet (E : ℕ → Set D.Ω) : Prop := ∀ n (ω ω' : D.Ω), ω n = ω' n → (ω ∈ E n ↔ ω' ∈ E n)

/-- A sequence of maps on the sample space is a **statistic of the stage-`n` data** (`Xₙ(ω)` depends on `ω` only
through `ωₙ`, the data vector of the grid `G_h`). -/
def IsStageStat {α : Type*} (X : ℕ → D.Ω → α) : Prop := ∀ n (ω ω' : D.Ω), ω n = ω' n → X n ω = X n ω'

/-- **Transfer of `P → 0` for stage events** from `P_{ϑ₀,η₀}` to `P_{ϑ₀,η}` under contiguity of the `n`-th marginals. -/
theorem tendsto_stage_transfer {η : P3Vec r}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η))
    {Ev : ℕ → Set D.Ω} (hE : D.IsStageSet Ev)
    (h : Tendsto (fun n => (D.toModel A).QM D.η0 (Ev n)) atTop (𝓝 0)) :
    Tendsto (fun n => (D.toModel A).QM η (Ev n)) atTop (𝓝 0) := by
  classical
  let ω₀ : D.Ω := fun _ _ => 0
  let S : ∀ n, Set (Fin (D.N n) → ℝ) := fun n => {y | Function.update ω₀ n y ∈ Ev n}
  have hES : ∀ n, Ev n = (fun ω : D.Ω => ω n) ⁻¹' S n := fun n => by
    ext ω
    exact hE n ω _ (by simp)
  simp only [hES] at h ⊢
  exact tendsto_infinitePi_eval_of_contig (X := fun n => Fin (D.N n) → ℝ) (fun n => D.law n 0 D.η0)
    (fun n => D.law n 0 η) hc S h

/-- **`ConvP` transfer for stage statistics.** -/
theorem convP_stage_transfer {η : P3Vec r}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η))
    {X : ℕ → D.Ω → ℝ} (hX : D.IsStageStat X)
    (h : ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM D.η0) X) :
    ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η) X := fun ε hε =>
  D.tendsto_stage_transfer A hc (Ev := fun n => {ω | ε ≤ |X n ω|})
    (fun n ω ω' h => by simp only [Set.mem_ofPred_eq, hX n ω ω' h]) (h ε hε)

/-- The score of the concrete model is a stage statistic, at every `(u,η)`. -/
lemma isStageStat_score (u : ℕ → P3Vec q) (η : P3Vec r) :
    D.IsStageStat (fun n ω => (D.toModel A).score n (u n) η ω) := fun n ω ω' h => by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => D.logLikY n (u n + t • EuclideanSpace.single a 1) η
    (WithLp.toLp 2 (ω n))) 0) = WithLp.toLp 2 (fun a => deriv (fun t : ℝ => D.logLikY n (u n + t •
      EuclideanSpace.single a 1) η (WithLp.toLp 2 (ω' n))) 0)
  rw [h]

/-- **Transfer of an efficient expansion for a stage statistic** (`Expand T η₀ → Expand T η`): `T` a stage
statistic, contiguity of the `n`-th marginals `P_{ϑ₀,η₀} ◁ P_{ϑ₀,η}`, `Zₙ(η) - Zₙ(η₀) → 0` under `P_{ϑ₀,η}`,
`|Γₙ(η₀)⁻¹v| ≤ K|v|` eventually. -/
theorem expand_transfer_stat {η : P3Vec r}
    (hc : P3Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η))
    (hZ : TendstoInMeasure ((D.toModel A).QM η)
      (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0) {K : ℝ}
    (hK : ∀ᶠ n in atTop, ∀ v, ‖P3act ((D.toModel A).Γn n D.η0)⁻¹ v‖ ≤ K * ‖v‖)
    {T : ℕ → D.Ω → P3Vec q} (hTs : D.IsStageStat T) (hT : (D.toModel A).Expand T D.η0) :
    (D.toModel A).Expand T η := by
  unfold P3Model.Expand at hT ⊢
  rw [tendstoInMeasure_zero_iff_convP_norm] at hT hZ ⊢
  have hZ0 := D.isStageStat_score A (fun _ => 0) D.η0
  have ha := D.convP_stage_transfer A hc (X := fun n ω => ‖T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω)‖)
    (fun n ω ω' h => by
      show ‖T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).score n 0 D.η0 ω)‖ =
        ‖T n ω' - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).score n 0 D.η0 ω')‖
      rw [hTs n ω ω' h]
      exact congrArg (fun z => ‖T n ω' - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ z‖) (hZ0 n ω ω' h)) hT
  have hY := ha.add (hZ.const_mul K)
  refine hY.of_abs_le_ae (hK.mono fun n hn => ae_of_all _ fun ω => ?_)
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  have e : T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n η ω) =
      (T n ω - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω)) +
        P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n (D.toModel A).η0 ω - (D.toModel A).Z n η ω) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((hn _).trans (le_of_eq ?_)))
  rw [norm_sub_rev]; rfl

end P3CovData

section NuisEigen

variable {q r : ℕ} {M : P3Model q r} {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {Eη : ∀ n, P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {B : ∀ n, Fin q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {H : Set (P3Vec r)}
  {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {SigN : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSigN : ∀ n, P3Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- **(c) at `η` in the `W`-invariant form `NuisCondEigen hc.cov η`** from `RepMatConcl` (`P3PaperHyp0L2`),
`P3PaperHypNuisL2` at `η` and `p3CovD = Dw(η₀)` (as `p3GaussianNearEigen_of_repMat`, with the explicit whitening
change `W = hc.cov.W η` and `D' = Dw(η)`). -/
theorem nuisCondEigen_of_repMat (hc : P3IsCovModel M Sig dSig SigN dSigN)
    (h0 : P3PaperHyp0L2 M Sig dSig E D Eη B H V) (hD : p3CovD M Sig dSig = fun n a => hc.cov.Dw n hc.cov.η₀ a)
    {η : P3Vec r} (hη : P3PaperHypNuisL2 M SigN dSigN Eη B H V η) : NuisCondEigen hc.cov η := by
  obtain ⟨E', D', V', Eη', B', hV', hrep', hrepD', hR'⟩ := hη.lanη
  obtain ⟨hlan, hnD⟩ := lanCond_of_rep_rm hR' (fun n u => SigN n (WithLp.toLp 2 u) η) (fun n a => dSigN n η a) V'
    (fun n => invSqrt (SigN n 0 η)) hV' hrep' hrepD' (fun n => invSqrt_whiten (hη.pd n))
  have hwh : ∀ n, hc.cov.wh n η = invSqrt (SigN n 0 η) := fun n => by
    rw [CovData.wh, hc.cov_Sig_zero]
  have hW : ∀ n, hc.cov.W n η = invSqrt (Sig n 0) * (invSqrt (SigN n 0 η))⁻¹ := fun n => by
    rw [CovData.W, hc.wh_eq, hwh]
  have hDw : ∀ n a, hc.cov.Dw n η a = invSqrt (SigN n 0 η) * dSigN n η a * (invSqrt (SigN n 0 η))ᵀ :=
    fun n a => by rw [CovData.Dw, hwh]; rfl
  have hEw : ∀ n u, hc.cov.Ew n η u = invSqrt (SigN n 0 η) * SigN n (WithLp.toLp 2 u) η *
      (invSqrt (SigN n 0 η))ᵀ - 1 := fun n u => by rw [CovData.Ew, hwh]; rfl
  obtain ⟨-, hspec, htrF, htrM, hshift, hΔ⟩ := nuisConds_of_rep_rm h0.concl hη.mem (fun n => Sig n 0)
    (fun n => SigN n 0 η) (fun n a => M.Δ n a • dSig n a) (fun n a => dSigN n η a) V
    (fun n => invSqrt (Sig n 0)) (fun n => invSqrt (SigN n 0 η)) h0.whitens hη.repη h0.repD hη.repB
    (fun n => invSqrt_whiten (hc.Sig_pd n 0)) (fun n => invSqrt_whiten (hη.pd n))
    (fun n => hc.cov.W n η) (fun n a => hc.cov.Dw n η a) (fun n a => hc.cov.Dw n hc.cov.η₀ a) hW hDw
    (fun n a => by rw [← congrFun (congrFun hD n) a, p3CovD_eq])
  have hl : LANCond (fun n u => hc.cov.Ew n η u) (fun n a => hc.cov.Dw n η a) := by
    simp only [hEw, hDw]; exact hlan
  exact ⟨hl, hspec, htrF, htrM, hshift, hΔ, fun a => by simp only [hDw]; exact hnD a⟩

end NuisEigen

end MLEJets.Bridge
