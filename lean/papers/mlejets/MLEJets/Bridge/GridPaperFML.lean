import MLEJets.Bridge.GridPaperF
import MLEJets.Bridge.P3GridBPaperH
import MLEJets.Bridge.ComposePart3FarPaper
import MLEJets.Bridge.P3MaternRangeML
import MLEJets.Bridge.P3MaternRangeD5
import MLEJets.Bridge.MaternGridWitness

/-!
# Main-text `thm:grid`: the maximum-likelihood clause and the `d ≥ 4` Matérn witness on the full grid

Paper `sections/part1.tex`, `thm:grid`: "Theorems `thm:efficiency` and `thm:main1` apply", and the paragraph after
it: "With the smoothness unknown, maximum likelihood on grids is efficient under a weaker condition than in
Theorem `thm:main1`(c) … (Theorem `thm:globalmle`)".

* **`P3FoldModelABH.grid_paper_F_known_ML`** (known smoothness, general `P3FoldModelABH` with nuisance `η ∈ H`):
  the conclusions of `grid_paper_F_known` ((a), the minimax bound, (b) one step) **and** maximum likelihood
  (`P3_thm_grid_b_paper_H`: the maximiser with the nuisance fixed at any `η* ∈ H`, and the joint maximiser over
  `U × H`, are efficient under every `η ∈ H`). Hypotheses: those of `P3_thm_grid_b_paper_H` (Assumptions A–C,
  (B2) and evenness on `U × H`, Assumption D at `η₀`, `ass:H`(i)); the pointwise hypotheses of `grid_paper_F_known`
  are derived from (B2) and evenness. No `hac`, no `hcont`.
* **`grid_paper_F_ML`**: the above, and, smoothness unknown, `thm:globalmle` on grids (`P3_thm_globalmle_paper_grid`,
  `P3_thm_globalmle_paper_lan`; no `hac`; the near/far link hypotheses of `ComposePart3Far` are kept, and these
  statements are on an abstract `P3Model`, not on an `AssHS` model).
* **`rangeGridParams d`**: the Matérn model with the squared range a jet coordinate (`RangeParams`, `ν = 1`) on the
  full grid of `[0,1]^d`, `h = 1/(n+1)` (the design of `gridParams`).
* **`grid_paper_F_witness_range_d4`** (`d = 4`, known `ν`): every hypothesis discharged: (a) `Δ(I_h - J_h)Δ → 0`;
  (b) the one-step estimator, `⇒ N(0,1)`; maximum likelihood over a box, `⇒ N(0,1)`; the sharp constant
  `J_{h,22} ∼ |D̄|β²log(1/h)/(16π²)`.
* **`grid_paper_F_witness_range_d5`** (`d ≥ 5`, known `ν`): (a) and (b) with `Γ = gram2 d β`.
* **`grid_paper_F_witness_rangeS_d4`, `grid_paper_F_witness_rangeS_d5`** (unknown `ν`, centred coordinates, `d = 4`
  and `d ≥ 5`): `thm:grid`(c)(a) with the explicit limit and (c)(b), on the same full grid.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson AsymptoticStats

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section knownML

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **Main-text `thm:grid`, known smoothness, with maximum likelihood** ("Theorems `thm:efficiency` and `thm:main1`
apply"), general `P3FoldModelABH`. Hypotheses of `P3_thm_grid_b_paper_H`. Conclusions: (a) for every `η ∈ H`,
`Δ{Ĩ_h(η) - Ĩ_h(η₀)}Δ → 0`, `Δ{I_h(η) - Ĩ_h(η₀)}Δ → 0`; the minimax bound at every `η ∈ H`; (b) the one-step
estimator at any `η* ∈ H` from any pilot `O_P(1)` is efficient under every `η ∈ H`; (ML) every maximiser of the
likelihood over `Uₙ × {η*}` (`η* ∈ H`) computed from the grid data, and every joint maximiser over `Uₙ × H`, satisfies
`ûₙ = Γₙ⁻¹Zₙ(η) + o_P(1)` and `ûₙ ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}` (joint: under `P₀`, and under every `η ∈ H` when computed
from the grid data). -/
theorem grid_paper_F_known_ML (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      P3FoldModelAB.InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := M.toAB.withJNorm cD
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    let Pl := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A)
    -- (a) information
    (∀ η, ∀ hη : η ∈ M.H,
      Tendsto (fun n => P3norm (P.Δ n) ((M.toAB.rebase η (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem)).Jmat cD n -
        M.toAB.Jmat cD n)) atTop (𝓝 0) ∧
      Tendsto (fun n => P3norm (P.Δ n) (P.Info n 0 η - M.toAB.Jmat cD n)) atTop (𝓝 0)) ∧
    -- no estimator does better
    (∀ η ∈ M.H, LamMinimaxAt M'.toFoldCov.toCovData.covData.toExper η ∧
      Tendsto (fun n => M'.toFoldCov.toCovData.covData.toExper.Γ n η) atTop (𝓝 Γ)) ∧
    -- (b) the one-step estimator
    (∀ ηs ∈ M.H, ∀ (ut : ℕ → P.Ω → P3Vec q) (Ihat : ℕ → P.Ω → Matrix (Fin q) (Fin q) ℝ) (T : ℕ → P.Ω → P3Vec q),
      P3OP (P.QM P.η0) ut → M'.toFoldCov.toCovData.IsStageStat ut →
      (Ihat = (fun n ω => P.Info n (ut n ω) ηs) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) ηs)) →
      P.IsOneStep ηs M'.calUΘ ut Ihat T →
      ∀ η ∈ M.H, P.Expand T η ∧ ((∀ n, AEMeasurable (T n) (P.QM η)) →
        TendstoInDistribution T atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    -- maximum likelihood, nuisance fixed at `η* ∈ H`
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pl.Ω → P3Vec q) (eh : ℕ → Pl.Ω → P3Vec r), Pl.IsMax Pl.L (M'.boxU lo hi) {ηs} uh eh →
      M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pl.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pl.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pl.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    -- maximum likelihood, joint over `U × H`
    (∀ (uh : ℕ → Pl.Ω → P3Vec q) (eh : ℕ → Pl.Ω → P3Vec r), Pl.IsMax Pl.L (M'.boxU lo hi) M.H uh eh →
      (Pl.Expand uh Pl.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pl.QM Pl.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pl.QM Pl.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pl.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pl.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pl.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)))) := by
  intro cD M' P Pl
  have hm0 : (M.ϑ0, M.η0) ∈ M.U ×ˢ M.H := ⟨M.ϑ0_mem, M.η0_mem⟩
  have hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η := fun a η => by
    have h := P3FoldModelAB.dθ_even (M := M.toAB) (toAB_even heven) (p := (M.ϑ0, M.η0)) M.ϑ0_mem a η
    rwa [M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem] at h
  have K := grid_paper_F_known M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2.Aω_nonneg (fun η => hB2.hf _ hm0 η)
    (fun η => hB2.hf' _ hm0 η) (heven _ hm0) hde (fun a η _ => hB2.hd _ hm0 a η) (fun a η _ => hB2.hd' _ hm0 a η)
    hh0 hγd hC1 hnoise nobs hC2 hΓ hJ (fH := fun e ω => f' (M.ϑ0, e) ω)
    (fun e he ω => hB2.hf _ ⟨M.ϑ0_mem, he⟩ ω) (fun e he ω => hB2.hf' _ ⟨M.ϑ0_mem, he⟩ ω)
  have G := P3_thm_grid_b_paper_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
    nobs hC2 hΓ hAssD hJ hHv hHi
  exact ⟨K.1, K.2.1, K.2.2, G.1, G.2⟩

end P3FoldModelABH

end knownML

/-- **Main-text `thm:grid`, maximum-likelihood clause**: known smoothness, `grid_paper_F_known_ML` (general
`P3FoldModelABH`, nuisance `η ∈ H`, with (a), minimax, (b)); unknown smoothness, `thm:globalmle` on grids
(`P3_thm_globalmle_paper_grid`, `P3_thm_globalmle_paper_lan`, no nuisance, abstract `P3Model` with the
near/far-link hypotheses). Matérn witnesses: `MaternGrid.MaternParams.matern_grid_b` (`d ≤ 3`, range a nuisance) and
`MaternRange.RangeParams.range_mle_d4` (`d = 4`, range a jet coordinate). -/
theorem grid_paper_F_ML :
    (type_of% @P3FoldModelABH.grid_paper_F_known_ML) ∧ (type_of% @P3_thm_globalmle_paper_grid) ∧
    (type_of% @P3_thm_globalmle_paper_lan) ∧ (type_of% @MaternGrid.MaternParams.matern_grid_b) ∧
    (type_of% @MaternRange.RangeParams.range_mle_d4) :=
  ⟨@P3FoldModelABH.grid_paper_F_known_ML, @P3_thm_globalmle_paper_grid, @P3_thm_globalmle_paper_lan,
    @MaternGrid.MaternParams.matern_grid_b, @MaternRange.RangeParams.range_mle_d4⟩

/-! ## The Matérn range-as-jet model (`d ≥ 4`) on the full grid of `[0,1]^d` -/

section rangeWitness

open MaternRange

/-- **The range-as-jet Matérn parameters on the full grid of `[0,1]^d`**: `ν = 1`, `ϑ₀ = (0, 1)` (`log(C_νφ) = 0`,
`α² = 1`), `Θ' = (-1,1) × (1/2, 2)`; design of `gridParams d` (`h = 1/(n+1)`, all of `hℤ^d ∩ [0,1]^d`). -/
noncomputable def rangeGridParams (d : ℕ) : RangeParams d :=
  { ν := 1, ν_pos := one_pos, ϑ0 := WithLp.toLp 2 ![0, 1], L1 := -1, R1 := 1, L2 := 1 / 2, R2 := 2,
    L2_pos := by norm_num, mem1 := by simp, mem2 := by norm_num,
    N := fun n => gridK d n + 1, h := fun n => 1 / ((n : ℝ) + 1), m := gridM d, Δ := fun _ _ => 1,
    Δ_pos := fun _ _ => one_pos, hh := fun n => by positivity,
    hh1 := fun n => by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith,
    hm := gridM_injective }

lemma rangeGridParams_hgrid {d : ℕ} (n : ℕ) (k : Fin d → ℤ) :
    (rangeGridParams d).h n • zE k ∈ cubeD d ↔ ∃ j, (rangeGridParams d).m n j = k :=
  gridParams_hgrid n k

lemma rangeGridParams_N {d : ℕ} (n : ℕ) : 0 < (rangeGridParams d).N n := Nat.succ_pos _

lemma rangeGridParams_h0 {d : ℕ} : Tendsto (rangeGridParams d).h atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The ML box `[-1/2, 1/2] × [3/4, 3/2]` lies in `Θ'` and has `ϑ₀ = (0,1)` in its interior. -/
lemma rangeGridParams_box {d : ℕ} :
    let P := rangeGridParams d
    (∀ b, (![-1 / 2, 3 / 4] : Fin 2 → ℝ) b < P.ϑ0.ofLp b) ∧ (∀ b, P.ϑ0.ofLp b < (![1 / 2, 3 / 2] : Fin 2 → ℝ) b) ∧
    (∀ ϑ, P3FoldModelAB.InBox ![-1 / 2, 3 / 4] ![1 / 2, 3 / 2] ϑ → (ϑ, (0 : P3Vec 0)) ∈ P.Θ') := by
  intro P
  refine ⟨fun b => ?_, fun b => ?_, fun ϑ hϑ => ?_⟩
  · fin_cases b <;> simp [P, rangeGridParams] <;> norm_num
  · fin_cases b <;> simp [P, rangeGridParams] <;> norm_num
  · rw [RangeParams.mem_Θ']
    have h0 := hϑ 0
    have h1 := hϑ 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [P, rangeGridParams] <;> linarith [h0.1, h0.2, h1.1, h1.2]

set_option maxHeartbeats 1600000 in
/-- **Witness, `d = 4`, known `ν`, range a jet coordinate** (`cor:matern`(b), `thm:grid` on `gridParams`-type
designs): on `rangeGridParams 4`, every hypothesis discharged: (a) `Δ_h(I_h - J_h)Δ_h → 0`; (b) the one-step
estimator from any pilot `O_P(1)` is efficient, `⇒ N(0,1)`; maximum likelihood over the box is efficient,
`⇒ N(0,1)`; `J_{h,22} ∼ |D̄|β²log(1/h)/(16π²)`. -/
theorem grid_paper_F_witness_range_d4 :
    let P := rangeGridParams 4
    let cD := (volume (closure (cubeD 4))).toReal / (2 * π) ^ 4
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel
      (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) (trivAtoms 2 0 P.N))
    Tendsto (fun n => P3norm ((M'.toFoldCov.toCovData.toModel (trivAtoms 2 0 P.N)).Δ n)
      ((M'.toFoldCov.toCovData.toModel (trivAtoms 2 0 P.N)).Info n 0
        (M'.toFoldCov.toCovData.toModel (trivAtoms 2 0 P.N)).η0 - P.model.Jmat cD n)) atTop (𝓝 0) ∧
    (∀ (ut : ℕ → Pm.Ω → P3Vec 2) (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      P3OP (Pm.QM Pm.η0) ut →
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)))) ∧
    (∀ (uh : ℕ → Pm.Ω → P3Vec 2) (eh : ℕ → Pm.Ω → P3Vec 0),
      Pm.IsMax Pm.L (M'.boxU ![-1 / 2, 3 / 4] ![1 / 2, 3 / 2]) {Pm.η0} uh eh →
      Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)))) ∧
    Tendsto (fun n => P.model.Jmat cD n 1 1 /
      ((volume (closure (cubeD 4))).toReal * P.pw ^ 2 * Real.log (1 / P.h n) / (16 * π ^ 2))) atTop (𝓝 1) := by
  intro P cD M' Pm
  have hDm : MeasurableSet (cubeD 4) := cubeD_isClosed.measurableSet
  obtain ⟨hlo, hhi, hΘ⟩ := rangeGridParams_box (d := 4)
  exact ⟨P.range_grid_a le_rfl hDm cubeD_bounded cubeD_vol_pos cubeD_frontier rangeGridParams_hgrid
      (trivAtoms 2 0 P.N) rangeGridParams_h0,
    P.range_onestep_d4 rangeGridParams_N (trivAtoms 2 0 P.N) hDm cubeD_bounded cubeD_vol_pos cubeD_frontier
      rangeGridParams_hgrid rangeGridParams_h0 0,
    P.range_mle_d4 rangeGridParams_N (trivAtoms 2 0 P.N) hDm cubeD_bounded cubeD_vol_pos cubeD_frontier
      rangeGridParams_hgrid rangeGridParams_h0 0 hlo hhi hΘ,
    P.J11_sharp_paper cubeD_vol_pos rangeGridParams_h0⟩

set_option maxHeartbeats 1600000 in
/-- **Witness, `d ≥ 5`, known `ν`, range a jet coordinate** (`cor:matern`(c)): on `rangeGridParams d`, every
hypothesis discharged: (a) `Δ_h(I_h - J_h)Δ_h → 0`; (b) the one-step estimator from any pilot `O_P(1)` is efficient,
`⇒ N(0, Γ₂⁻¹)`, `Γ₂ = RangeParams.gram2 d β` the normalised Gram limit. -/
theorem grid_paper_F_witness_range_d5 {d : ℕ} (hd5 : 5 ≤ d) :
    let P := rangeGridParams d
    let cD := (volume (closure (cubeD d))).toReal / (2 * π) ^ d
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel
      (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) (trivAtoms 2 0 P.N))
    Tendsto (fun n => P3norm ((M'.toFoldCov.toCovData.toModel (trivAtoms 2 0 P.N)).Δ n)
      ((M'.toFoldCov.toCovData.toModel (trivAtoms 2 0 P.N)).Info n 0
        (M'.toFoldCov.toCovData.toModel (trivAtoms 2 0 P.N)).η0 - P.model.Jmat cD n)) atTop (𝓝 0) ∧
    (∀ (ut : ℕ → Pm.Ω → P3Vec 2) (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      P3OP (Pm.QM Pm.η0) ut →
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (RangeParams.gram2 d P.pw)⁻¹))) := by
  intro P cD M' Pm
  have hDm : MeasurableSet (cubeD d) := cubeD_isClosed.measurableSet
  exact ⟨P.range_grid_a (by omega) hDm cubeD_bounded cubeD_vol_pos cubeD_frontier rangeGridParams_hgrid
      (trivAtoms 2 0 P.N) rangeGridParams_h0,
    P.range_onestep_d5 hd5 rangeGridParams_N (trivAtoms 2 0 P.N) hDm cubeD_bounded cubeD_vol_pos cubeD_frontier
      rangeGridParams_hgrid rangeGridParams_h0 0⟩

end rangeWitness

/-! ## Unknown smoothness (`d ≥ 4`, centred coordinates) on the full grid of `[0,1]^d` -/

section rangeSWitness

open MaternInfoS

lemma gridH_pos {d : ℕ} (n : ℕ) : 0 < (fun n : ℕ => 1 / ((n : ℝ) + 1)) n := by positivity

lemma gridH_le {d : ℕ} (n : ℕ) : (fun n : ℕ => 1 / ((n : ℝ) + 1)) n ≤ 1 := by
  show 1 / ((n : ℝ) + 1) ≤ 1
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma gridBeta {d : ℕ} (hd : 4 ≤ d) : (d : ℝ) < 2 * (d : ℝ) := by
  have : (4 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- **Witness, `d ≥ 5`, unknown `ν`** (`thm:grid`(c), `cor:matern`(c)): the Matérn jet `ϑ = (τ, α², β)` in centred
coordinates (`τ₀ = 0`, `α₀² = 1`, `β₀ = d`) on the full grid of `[0,1]^d` (`h = 1/(n+1)`): every hypothesis
(Assumptions E–G, the design) discharged; (c)(a) `Δ_hI_hΔ_h → gramLim d β₀` and (c)(b) the centred one-step
estimator from any pilot `O_P(1)` is efficient, `⇒ N(0, (gramLim d β₀)⁻¹)`. -/
theorem grid_paper_F_witness_rangeS_d5 {d : ℕ} (hd5 : 5 ≤ d) :
    (type_of% (matern_infoS_limit_d5_all hd5 (by omega) (τ₀ := 0) one_pos (gridBeta (by omega))
      (fun n => gridK d n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM d) (gridH_pos (d := d))
      (gridH_le (d := d)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _))) ∧
    (type_of% (matern_onestepS_d5_all hd5 (by omega) (τ₀ := 0) one_pos (gridBeta (by omega))
      (fun n => gridK d n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM d) (gridH_pos (d := d))
      (gridH_le (d := d)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _))) :=
  ⟨matern_infoS_limit_d5_all hd5 (by omega) (τ₀ := 0) one_pos (gridBeta (by omega))
      (fun n => gridK d n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM d) (gridH_pos (d := d))
      (gridH_le (d := d)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _),
    matern_onestepS_d5_all hd5 (by omega) (τ₀ := 0) one_pos (gridBeta (by omega))
      (fun n => gridK d n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM d) (gridH_pos (d := d))
      (gridH_le (d := d)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _)⟩

/-- **Witness, `d = 4`, unknown `ν`** (`thm:grid`(c), `cor:matern`(b)): as `grid_paper_F_witness_rangeS_d5` with
`β₀ = 4`; (c)(a) `Δ_hI_hΔ_h → gamma4 ρ₀` and (c)(b) the centred one-step estimator `⇒ N(0, (gamma4 ρ₀)⁻¹)`. -/
theorem grid_paper_F_witness_rangeS_d4 :
    (type_of% (matern_infoS_limit_d4_all le_rfl (τ₀ := 0) one_pos (gridBeta le_rfl)
      (fun n => gridK 4 n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM 4) (gridH_pos (d := 4))
      (gridH_le (d := 4)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _))) ∧
    (type_of% (matern_onestepS_d4_all le_rfl (τ₀ := 0) one_pos (gridBeta le_rfl)
      (fun n => gridK 4 n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM 4) (gridH_pos (d := 4))
      (gridH_le (d := 4)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _))) :=
  ⟨matern_infoS_limit_d4_all le_rfl (τ₀ := 0) one_pos (gridBeta le_rfl)
      (fun n => gridK 4 n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM 4) (gridH_pos (d := 4))
      (gridH_le (d := 4)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _),
    matern_onestepS_d4_all le_rfl (τ₀ := 0) one_pos (gridBeta le_rfl)
      (fun n => gridK 4 n + 1) (0 : P3Vec 0) none (fun n : ℕ => 1 / ((n : ℝ) + 1)) (gridM 4) (gridH_pos (d := 4))
      (gridH_le (d := 4)) gridM_injective tendsto_one_div_add_atTop_nhds_zero_nat cubeD_isClosed.measurableSet
      cubeD_bounded cubeD_vol_pos cubeD_frontier (fun n k => gridParams_hgrid n k) (trivAtoms _ _ _)⟩

end rangeSWitness

end MLEJets.Bridge
