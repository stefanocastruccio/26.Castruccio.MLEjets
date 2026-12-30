import MLEJets.Bridge.CorMaternD3Inst_51q
import MLEJets.Bridge.P3MaternGrid

/-!
# `cor:matern`(a): for `d ≤ 3` the range cannot be estimated consistently

Paper: `sections/part1.tex` l.71 ("If `d ≤ 3`, the range cannot be estimated consistently (it is a nuisance)").

* **`p3_not_consistent_of_contig`** (general): if the laws of the stage-`n` data at `(ϑ₀, η')` are contiguous
  to those at `(ϑ₀, η)`, `η ≠ η'`, no sequence of measurable functions of the data converges in probability to `η`
  under `P_{ϑ₀,η}` and to `η'` under `P_{ϑ₀,η'}`.
* **`p3_not_consistent_on_H`**: hence, under mutual contiguity at every `η ∈ H` (with `η₀ ∈ H`, `H` not a
  singleton), no estimator of the nuisance is consistent at every point of `H`.
* **`matern_d3_range_not_consistent_known`** (`ν` known, the model of `MaternParams`, contiguity from
  `onestep_ingredients_nuis_H`) and **`matern_d3_range_not_consistent_unknown`** (`ν` unknown, the unclipped model
  of `matern_d3_onestep_U_51q`, contiguity from `centNuisS_ingredientsU`): the Matérn instances, `1 ≤ d ≤ 3`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid Set

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- Consistency of an estimator `Tₙ(data)` of the nuisance at `η` (convergence in `P_{ϑ₀,η}`-probability). -/
def p3NuisConsistentAt {q r : ℕ} (P : P3Model q r) (T : ∀ n, (Fin (P.N n) → ℝ) → P3Vec r) (η : P3Vec r) :
    Prop :=
  ∀ ε > 0, Tendsto (fun n => P.QM η {ω | ε ≤ dist (T n (P.data n ω)) η}) atTop (𝓝 0)

theorem p3_not_consistent_of_contig {q r : ℕ} (P : P3Model q r) (hdata : ∀ n, Measurable (P.data n))
    {η η' : P3Vec r} (hne : η ≠ η') (hc : P3Contig (fun n => P.Pn n 0 η) (fun n => P.Pn n 0 η'))
    (T : ∀ n, (Fin (P.N n) → ℝ) → P3Vec r) (hT : ∀ n, Measurable (T n)) :
    ¬ (p3NuisConsistentAt P T η ∧ p3NuisConsistentAt P T η') := by
  rintro ⟨h1, h2⟩
  set ε := dist η η' / 2 with hεdef
  have hε : 0 < ε := by have := dist_pos.2 hne; positivity
  set A : ∀ n, Set (Fin (P.N n) → ℝ) := fun n => {x | ε ≤ dist (T n x) η}
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const ((hT n).dist measurable_const)
  have hpre : ∀ e n, P.Pn n 0 e (A n) = P.QM e {ω | ε ≤ dist (T n (P.data n ω)) η} := by
    intro e n
    rw [← P.Q_data n e, Measure.map_apply (hdata n) (hA n)]
    rfl
  have hPA : Tendsto (fun n => P.Pn n 0 η (A n)) atTop (𝓝 0) := by
    simp_rw [hpre]; exact h1 ε hε
  have hQA : Tendsto (fun n => P.QM η' {ω | ε ≤ dist (T n (P.data n ω)) η}) atTop (𝓝 0) := by
    have := hc A hA hPA
    simp_rw [hpre] at this; exact this
  have hsum := hQA.add (h2 ε hε)
  rw [add_zero] at hsum
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hsum).2 1 one_pos).exists
  have hcover : (univ : Set P.Ω) ⊆ {ω | ε ≤ dist (T n (P.data n ω)) η} ∪
      {ω | ε ≤ dist (T n (P.data n ω)) η'} := by
    intro ω _
    by_contra hc'
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc'
    have := dist_triangle_left η η' (T n (P.data n ω))
    linarith [hc'.1, hc'.2]
  have h1le : (1 : ENNReal) ≤ P.QM η' {ω | ε ≤ dist (T n (P.data n ω)) η} +
      P.QM η' {ω | ε ≤ dist (T n (P.data n ω)) η'} := by
    calc (1 : ENNReal) = P.QM η' univ := (measure_univ).symm
      _ ≤ P.QM η' ({ω | ε ≤ dist (T n (P.data n ω)) η} ∪ {ω | ε ≤ dist (T n (P.data n ω)) η'}) :=
          measure_mono hcover
      _ ≤ _ := measure_union_le _ _
  exact absurd hn (not_lt.2 h1le)

/-- **No estimator of the nuisance is consistent on `H`** (under mutual contiguity at every `η ∈ H`). -/
theorem p3_not_consistent_on_H {q r : ℕ} (P : P3Model q r) (hdata : ∀ n, Measurable (P.data n))
    {H : Set (P3Vec r)} (hη0 : P.η0 ∈ H) {η : P3Vec r} (hη : η ∈ H) (hne : η ≠ P.η0)
    (hmc : ∀ e ∈ H, P3MutContig (fun n => P.Pn n 0 e) (fun n => P.Pn n 0 P.η0))
    (T : ∀ n, (Fin (P.N n) → ℝ) → P3Vec r) (hT : ∀ n, Measurable (T n)) :
    ¬ ∀ e ∈ H, p3NuisConsistentAt P T e := fun hall =>
  p3_not_consistent_of_contig P hdata hne (hmc η hη).1 T hT ⟨hall η hη, hall P.η0 hη0⟩

lemma exists_ne_mem_closedBall {c e : P3Vec 1} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η ∈ Metric.closedBall c ρ, η ≠ e := by
  by_cases h : c = e
  · refine ⟨c + WithLp.toLp 2 (fun _ => ρ), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      rw [EuclideanSpace.norm_eq]; simp [abs_of_pos hρ, Real.sqrt_sq hρ.le]
    · intro h'; rw [← h] at h'
      have := congrArg (fun v : P3Vec 1 => v.ofLp 0) h'
      simp at this; linarith
  · exact ⟨c, Metric.mem_closedBall_self hρ.le, h⟩

end MLEJets.Bridge

namespace MLEJets.Bridge.MaternNuisD3

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge Microergodic

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

local notation "EE" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 6400000 in
/-- **`cor:matern`(a), `ν` unknown, `1 ≤ d ≤ 3`: the range cannot be estimated consistently**: on the unclipped
Matérn model (the model of `matern_d3_onestep_U_51q`), no sequence of measurable functions `Tₙ` of the stage-`n` grid
data is consistent for the squared range at every `a ∈ H`. -/
theorem matern_d3_range_not_consistent_unknown (hd : 1 ≤ d) (hd3 : d ≤ 3) {τ₀ β₀ τl τu βl βu : ℝ} (hτl : τl < τ₀) (hτu : τ₀ < τu)
    (hβl : (d : ℝ) < 2 * βl) (hβlo : βl < β₀) (hβhi : β₀ < βu)
    {c η0 : P3Vec 1} {ρ ρ' : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (noise : Option (Fin (0 + 2)))
    (A : P3Atoms (0 + 2) 1 (centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 hη0) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (T : ∀ n, (Fin (N n) → ℝ) → P3Vec 1) (hT : ∀ n, Measurable (T n)) :
    ¬ ∀ e ∈ Metric.closedBall c ρ, p3NuisConsistentAt ((centNuisCovU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0).F η0 hη0) hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend)) hh hh1 hm).toCovData.toModel A) T e := by
  obtain ⟨-, -, -, hmc⟩ := centNuisS_ingredientsU (nassHS_box (τ₀ := τ₀) (τl := τl) (τu := τu) (βl := βl) (βu := βu) hd3 (by linarith : (d : ℝ) < 2 * β₀) hρ hc hη0) (ncentAssKi_H (τl := τl) (τu := τu) hβl hρ hc) (nBox_isOpen τl τu βl βu) (nX0_mem_nBox hτl hτu hβlo hβhi) hd N noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid
      hη0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh hh1 htend) (nhG2 hd (pos_of_mem_H hρ hc hη0) (τ₀ := τ₀) (by linarith : (d : ℝ) < 2 * β₀) hDd0 hh htend) (gram2_posDef hd (by linarith : (d : ℝ) < 2 * β₀)) A
  obtain ⟨η, hη, hne⟩ := exists_ne_mem_closedBall (e := η0) hρ0
  exact p3_not_consistent_on_H _ (fun n => measurable_pi_apply n) hη0 hη hne
    (fun e he => (hmc e he).1) T hT

end MLEJets.Bridge.MaternNuisD3

namespace MLEJets.Bridge.MaternGrid.MaternParams

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid
open Set MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ} (P : MaternParams d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 3200000 in
/-- **`cor:matern`(a), `ν` known, `1 ≤ d ≤ 3`: the range cannot be estimated consistently**: on the Matérn grid
model of `matern_onestep` (`MaternParams`), no sequence of measurable functions of the grid data is consistent for
the range at every `α ∈ H`. -/
theorem matern_d3_range_not_consistent_known (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) :
    let M := P.model
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    ∀ (T : ∀ n, (Fin (Pm.N n) → ℝ) → P3Vec 1), (∀ n, Measurable (T n)) →
      ¬ ∀ e ∈ M.H, p3NuisConsistentAt Pm T e := by
  intro M cD M' Pm T hT
  have hcD := cD_pos hDd0
  have h0 := P.mem0
  have h := P3FoldModelABH.onestep_ingredients_nuis_H P.model one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf hgrid
    P.Aω_nonneg (fun η => P.hasFDeriv_ω _ (P.ne_H_mem h0) η) (fun η => P.norm_fω_le _ (P.abs_H_mem h0) η)
    (fun η => P.evenH _ h0 η) (fun a η => P.evenH _ h0 η)
    (g' := fun _ => P.fω (P.ϑ0, P.η0)) (fun a η _ => P.hasFDeriv_ω _ (P.ne_H_mem h0) η)
    (fun a η _ => by
      show _ ≤ _ * (1 + _) ^ (-(0:ℝ)) * _ * _
      rw [neg_zero, rpow_zero, mul_one]; exact P.norm_fω_le _ (P.abs_H_mem h0) η)
    hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs (P.hC2 hcD) Matrix.PosDef.one (P.assHi hd3)
    (fH := fun e => P.fω (P.ϑ0, e))
    (fun e he ω => P.hasFDeriv_ω _ (P.ne_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω)
    (fun e he ω => P.norm_fω_le _ (P.abs_H_mem (p := (P.ϑ0, e)) ⟨P.model.ϑ0_mem, he⟩) ω) P.model.η0_mem
  obtain ⟨-, -, -, -, -, hmc⟩ := h
  obtain ⟨η, hη, hne⟩ := exists_ne_mem_closedBall (e := P.η0) P.ρ_pos
  exact p3_not_consistent_on_H Pm (fun n => measurable_pi_apply n) P.model.η0_mem hη hne
    (fun e he => (hmc e he).1) T hT

end MLEJets.Bridge.MaternGrid.MaternParams
