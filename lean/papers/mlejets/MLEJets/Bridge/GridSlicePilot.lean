import MLEJets.Bridge.GridPaperFUnifiedHi
import MLEJets.GridTaper.CompanionMaternJ0

/-!
# The companion pilot for the known-`ν` slice of the unified Matérn instance (`d ≤ 3`)

`matern_onestep_companion_unc` lives on `MaternParams.model` (nuisance the range `α`, `f = e^ϑ(α² + |ω|²)^{-ν-d/2}`).
The unified Matérn instance `grid_paper_F_unified_matern` has, for known smoothness, the `β = β₀` slice of `nassHSU`
(nuisance `a = α²`, `f = e^τ(a + |ω|²)^{-β₀}`). The reparametrisation `a ↦ √a`, `ν = β₀ - d/2`:

* `sliceParams`: the `MaternParams` with `ν = β₀ - d/2`, `ϑ₀ = τ₀`, `α₀ = √a₀`, the same grid design `(N, h, m)`;
* `sliceF_eq_maternF`: the slice density at `(τ₀, a₀)` is the Matérn density at `(τ₀, √a₀)`;
* `slice_QM_eq`: the two experiments have the same law of the data at the truth (any atoms, any `c_D`);
* `slice_pilot_OP`, `slice_pilot_stage`: the companion's spectral-moment pilot (`MaternParams.pilot`, `J = 0`,
  companion Theorem 5(a)) is `O_P(1)` under the slice's truth and a statistic of the stage-`n` data;
* **`grid_paper_F_unified_matern_pilot`**: the known-`ν` one-step clause of `grid_paper_F_unified_matern` with the
  companion pilot plugged in: efficient under every range `a ∈ H`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.Poisson GaussianLean.TaperGrid MLEJets.Partials19b AsymptoticStats ProbabilityTheory
open MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternNuisD3

variable {d : ℕ} {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `√a₀` as a point of `ℝ¹`. -/
noncomputable def sqrtPt (η0 : P3Vec 1) : P3Vec 1 := WithLp.toLp 2 fun _ => √(η0.ofLp 0)

lemma slOf_nX0_coord (τ₀ β₀ : ℝ) : (slOf (nX0 τ₀ β₀)).ofLp 0 = τ₀ := by simp [slOf, nX0]

/-- `|e₀ - c₀| ≤ ρ` gives `c₀ - ρ ≤ e₀ ≤ c₀ + ρ`. -/
lemma coord_bounds {c e : P3Vec 1} {ρ : ℝ} (he : e ∈ Metric.closedBall c ρ) :
    c.ofLp 0 - ρ ≤ e.ofLp 0 ∧ e.ofLp 0 ≤ c.ofLp 0 + ρ := by
  have h1 := MaternGrid.abs_coord_sub_le e c
  rw [Metric.mem_closedBall, dist_eq_norm] at he
  have := abs_le.1 (h1.trans he)
  constructor <;> linarith [this.1, this.2]

lemma norm_P3Vec1 (v : P3Vec 1) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]

/-- `√(c₀ - ρ)`, `√(c₀ + ρ)`. -/
noncomputable def sLo (c : P3Vec 1) (ρ : ℝ) : ℝ := √(c.ofLp 0 - ρ)
noncomputable def sHi (c : P3Vec 1) (ρ : ℝ) : ℝ := √(c.ofLp 0 + ρ)

lemma sLo_pos (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) : 0 < sLo c ρ := Real.sqrt_pos.2 (by linarith)

lemma sLo_le_sHi (hη0 : η0 ∈ Metric.closedBall c ρ) : sLo c ρ ≤ sHi c ρ := by
  have := coord_bounds hη0
  exact Real.sqrt_le_sqrt (by linarith)

lemma sLo_le_sqrt {e : P3Vec 1} (he : e ∈ Metric.closedBall c ρ) : sLo c ρ ≤ √(e.ofLp 0) :=
  Real.sqrt_le_sqrt (coord_bounds he).1

lemma sqrt_le_sHi {e : P3Vec 1} (he : e ∈ Metric.closedBall c ρ) : √(e.ofLp 0) ≤ sHi c ρ :=
  Real.sqrt_le_sqrt (coord_bounds he).2

/-- **The Matérn parameters of the slice** (`ν = β₀ - d/2`, `ϑ₀ = τ₀`, `α₀ = √a₀`, the ranges `α = √a`, `a ∈ B̄(c,ρ)`,
lie in `[√(c₀-ρ), √(c₀+ρ)]`, and the Matérn `H = B̄(s₊, s₊ - 3s₋/4)`, `H' = B(s₊, s₊ - s₋/2)`, so `a' = s₋/2`;
`U = (τ₀ - 1, τ₀ + 1)`; the grid design `(N, h, m)`). -/
noncomputable def sliceParams (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
    (hη0 : η0 ∈ Metric.closedBall c ρ) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) : MaternParams d where
  ν := β₀ - d / 2
  ν_pos := by linarith
  ϑ0 := slOf (nX0 τ₀ β₀)
  η0 := sqrtPt η0
  c := WithLp.toLp 2 fun _ => sHi c ρ
  ρ := sHi c ρ - 3 / 4 * sLo c ρ
  ρ' := sHi c ρ - 1 / 2 * sLo c ρ
  ρ_pos := by have := sLo_pos hρ hc; have := sLo_le_sHi hη0; linarith
  ρ_lt := by have := sLo_pos hρ hc; linarith
  ρ'_lt := by have := sLo_pos hρ hc; simp; linarith
  η0_mem := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_P3Vec1]
    have h1 := sLo_le_sqrt hη0; have h2 := sqrt_le_sHi hη0; have := sLo_pos hρ hc
    simp only [sqrtPt, WithLp.ofLp_sub, Pi.sub_apply]
    rw [abs_le]; constructor <;> linarith
  L := τ₀ - 1
  R := τ₀ + 1
  L_lt := by rw [slOf_nX0_coord]; linarith
  lt_R := by rw [slOf_nX0_coord]; linarith
  N := N
  h := h
  m := m
  Δ := fun _ _ => 1
  Δ_pos := fun _ _ => one_pos
  hh := hh
  hh1 := hh1
  hm := hm

/-- The slice density at `(v, a)` is the Matérn density at `(v, √a)`, `ν = β₀ - d/2`. -/
lemma sliceF_eq_maternF {e : P3Vec 1} (ha : 0 < e.ofLp 0) (v : P3Vec (0 + 1)) (ω : Fin d → ℝ) :
    sliceF (nL (d := d)) β₀ (v, e) ω = maternF (β₀ - d / 2) (v, sqrtPt e) ω := by
  have hs : 0 ≤ nsq ω := nsq_nonneg ω
  have hp : 0 < e.ofLp 0 + nsq ω := by linarith
  have e1 : (sqrtPt e).ofLp 0 ^ 2 = e.ofLp 0 := by simp [sqrtPt, Real.sq_sqrt ha.le]
  have e2 : MaternKernel.sq ω = nsq ω := rfl
  simp only [sliceF, maternF, maternKernel, e1, e2, nL, slJet]
  rw [show β₀ - (d : ℝ) / 2 + d / 2 = β₀ by ring, Real.rpow_def_of_pos hp, ← Real.exp_add]
  congr 1; ring_nf

section slice

variable (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
  (hη0 : η0 ∈ Metric.closedBall c ρ) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
  (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

/-- The known-`ν` slice of the unified Matérn instance. -/
noncomputable abbrev slM : P3FoldModelABH (0 + 1) 1 d :=
  sliceModel (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀) (nX0_mem τ₀ β₀) N (fun _ _ => 1) h m
    (fun _ _ => one_pos) hh hh1 hm

/-- Its Matérn parameters. -/
noncomputable abbrev slP : MaternParams d :=
  sliceParams (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm

lemma slM_fθ_base :
    (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.fθ
        ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).ϑ0, (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).η0) =
      (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.fθ
        ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).ϑ0, (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).η0) := by
  funext ω
  show (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).fθ ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).pH _) ω =
    (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.fθ ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.pH _) ω
  rw [P3FoldModelABH.pH_of_mem _ (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).η0_mem,
    P3FoldModelABH.pH_of_mem _ (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.η0_mem]
  exact sliceF_eq_maternF (pos_of_mem_H hρ hc hη0) _ ω

/-- **The two experiments have the same law of the data at the truth.** -/
theorem slice_QM_eq (cD : ℝ)
    (As : P3Atoms (0 + 1) 1 ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).toFoldCov.toCovData.N)
    (Am : P3Atoms 1 1 ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.withJNorm cD).toFoldCov.toCovData.N) :
    (((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).toFoldCov.toCovData.toModel As).QM
      (((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).toFoldCov.toCovData.toModel As).η0 =
    (((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.withJNorm cD).toFoldCov.toCovData.toModel Am).QM
      (((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.withJNorm cD).toFoldCov.toCovData.toModel Am).η0 := by
  set Ms := slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm
  set P := slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm
  have hS : ∀ n, (Ms.toAB.withJNorm cD).toFoldCov.toCovData.Sig n 0 (Ms.toAB.withJNorm cD).toFoldCov.toCovData.η0 =
      (P.model.toAB.withJNorm cD).toFoldCov.toCovData.Sig n 0 (P.model.toAB.withJNorm cD).toFoldCov.toCovData.η0 := by
    intro n
    show specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
        (foldE (h n) ((Ms.toAB.withJNorm cD).fθ ((Ms.toAB.withJNorm cD).ptS n 0 (Ms.toAB.withJNorm cD).η0)))) =
      specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
        (foldE (h n) ((P.model.toAB.withJNorm cD).fθ ((P.model.toAB.withJNorm cD).ptS n 0
          (P.model.toAB.withJNorm cD).η0))))
    rw [P3FoldModelAB.ptS_zero_eta0, P3FoldModelAB.ptS_zero_eta0]
    exact congrArg (fun f => specCov volume (fun j => h n • zE (m n j)) ((Ch (h n) : Set E).indicator
      (foldE (h n) f))) (slM_fθ_base hd3 hβ hρ hc hη0 N h m hh hh1 hm)
  show (Measure.infinitePi fun n => (Ms.toAB.withJNorm cD).toFoldCov.toCovData.law n 0
      (Ms.toAB.withJNorm cD).toFoldCov.toCovData.η0) =
    Measure.infinitePi fun n => (P.model.toAB.withJNorm cD).toFoldCov.toCovData.law n 0
      (P.model.toAB.withJNorm cD).toFoldCov.toCovData.η0
  have hL : ∀ n, (Ms.toAB.withJNorm cD).toFoldCov.toCovData.law n 0 (Ms.toAB.withJNorm cD).toFoldCov.toCovData.η0 =
      (P.model.toAB.withJNorm cD).toFoldCov.toCovData.law n 0 (P.model.toAB.withJNorm cD).toFoldCov.toCovData.η0 := by
    intro n; unfold P3CovData.law; rw [hS n]; rfl
  exact congrArg (fun μ => Measure.infinitePi μ) (funext hL)

/-- **The companion pilot is `O_P(1)` under the slice's truth** (companion Theorem 5(a), `J = 0`, via
`MaternParams.pilot_OP`, transported by `slice_QM_eq`). -/
theorem slice_pilot_OP (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {Dd : Set E}
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k) {V : ℝ} (hV : 0 < V)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (As : P3Atoms (0 + 1) 1 ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm
      (V / (2 * π) ^ d)).toFoldCov.toCovData.N) :
    P3OP ((((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm
        (V / (2 * π) ^ d)).toFoldCov.toCovData.toModel As).QM
      (((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm
        (V / (2 * π) ^ d)).toFoldCov.toCovData.toModel As).η0)
      ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pilot L K₀ cc χ
        (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM (V / (2 * π) ^ d)) := by
  set P := slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm
  have hOP := P.pilot_OP (P.gridModel_matern hd hd3 hL hK₀ hc0 hc1 htend hχs hχc hcube hχD hχ0 hgrid)
    (by simp [MaternParams.μM]) hV (trivAtoms _ _ _)
  rw [slice_QM_eq hd3 hβ hρ hc hη0 N h m hh hh1 hm _ As (trivAtoms _ _ _)]
  exact hOP

/-- The companion pilot is a statistic of the stage-`n` data of the slice. -/
lemma slice_pilot_stage (cD : ℝ) {L K₀ cc : ℝ} {χ : Freq d → ℝ} :
    ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm cD).toFoldCov.toCovData.IsStageStat
      ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pilot L K₀ cc χ
        (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM cD) :=
  fun n ω ω' h => by simp only [MaternParams.pilot, h]

end slice

/-- **`thm:grid`(b), known `ν`, for the unified Matérn instance, with the companion pilot** (`1 ≤ d ≤ 3`): the
one-step clause of `grid_paper_F_unified_matern` (the `β = β₀` slice of `nassHSU`, range `a = α²` a nuisance in
`H = B̄(c,ρ)`) with the pilot the companion's gridded spectral-moment estimator (`MaternParams.pilot` of the
reparametrised model `slP`, basis `b₀ = (a₀ + |ω|²)^{-β₀}`, any taper `χ` in `D` and in a cube of side `L`,
`χ(0) ≠ 0`): for every working range `a* ∈ H`, the one-step estimator with the observed or the Whittle information at
`a*` is efficient under every true range `a ∈ H`. Its `O_P(1)` and stage-statistic hypotheses are discharged
(`slice_pilot_OP`, `slice_pilot_stage`). -/
theorem grid_paper_F_unified_matern_pilot (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ')
    (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).toAssHS (nU_isOpen β₀)
      (nU_convex β₀) (nX0_mem τ₀ β₀) N (centDelta Dd (nL η0) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).F η0 (nassHSU (τ₀ := τ₀) hd3 hβ hρ hc hη0).η0_mem)
        hd hh hh1 hDd0 (nhG_seq hd (pos_of_mem_H hρ hc hη0) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) :
    type_of% (fun (ηs : P3Vec 1) (hηs : ηs ∈ Metric.closedBall c ρ) Ihat T =>
      (grid_paper_F_unified_matern (τ₀ := τ₀) hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf
        hgrid A As nobs).1.2.2 ηs hηs
        ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pilot L K₀ cc χ
          (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM ((volume (closure Dd)).toReal / (2 * π) ^ d)) Ihat T
        (slice_pilot_OP hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hDd0 hL hK₀ hc0 hc1 hχs hχc hcube hχD hχ0 _)
        (slice_pilot_stage hd3 hβ hρ hc hη0 N h m hh hh1 hm _)) :=
  fun (ηs : P3Vec 1) (hηs : ηs ∈ Metric.closedBall c ρ) Ihat T =>
      (grid_paper_F_unified_matern (τ₀ := τ₀) hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf
        hgrid A As nobs).1.2.2 ηs hηs
        ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pilot L K₀ cc χ
          (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM ((volume (closure Dd)).toReal / (2 * π) ^ d)) Ihat T
        (slice_pilot_OP hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hDd0 hL hK₀ hc0 hc1 hχs hχc hcube hχD hχ0 _)
        (slice_pilot_stage hd3 hβ hρ hc hη0 N h m hh hh1 hm _)

end MaternNuisD3

end MLEJets.Bridge
