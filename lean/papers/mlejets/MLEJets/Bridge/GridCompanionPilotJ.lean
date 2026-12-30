import MLEJets.Bridge.GridSlicePilot
import MLEJets.Bridge.GridSliceMaternML
import MLEJets.GridTaper.CompanionBoundaryJ
import MLEJets.GridTaper.CompanionRestJ2

/-!
# The companion pilot (Theorem 5(a), any `J`) for any grid model; known-`ν` `thm:grid`(b) for a general `AssHSU`

Main-text `thm:grid`(b): "One scoring step from the spectral moment estimator of [Castruccio2026, Theorem 5], with
the Whittle information in place of the Fisher information, is efficient under the conditions of that theorem."

* `GridModelPaper.gridRestJ`, **`grid_rates_J_full`**: `GridRestJ` and the coordinate rates of companion
  Theorem 5(a) for every `J`, from the companion model alone (via `gridRegJ`).
* `P3FoldModelABH.compDesignJ`: the companion design (`J + 1` basis functions) on the grid of any MLE-jets grid model.
* `P3FoldModelABH.fC`, `gE_fC`: the truth density on `Freq d`; its even part is itself (evenness at the truth).
* **`P3FoldModelABH.hasLaw_stageJ`**: under `P_{ϑ₀,η₀}` (any atoms) the stage-`n` data have the companion law
  `N(0, D.S f n)`.
* `compRate`: the companion rates `h^{d/2-γ_j}` (`γ_j < d/2`) and `log(1/h)^{-1/2}` (`γ_j = d/2`).
* `LinkOK`: the companion amplitudes `μ` are mapped to the jet coordinates by `g`, with the local-scale error bounded
  whenever the amplitude errors are within `K` rates (`g` locally Lipschitz in the normed scales).
* **`P3FoldModelABH.compPilotJ_OP`**, `compPilotJ_stage`: the pilot `Δₙ⁻¹(g(μ̂ₙ) - ϑ₀)` is `O_P(1)` under the truth
  and a stage statistic.
* **`grid_paper_F_unified_companion`**: for a general `AssHSU` family, the known-`ν` (b) clause of
  `grid_paper_F_unified''` with the pilot built from the companion estimator. The pilot hypotheses are gone; kept:
  the companion's conditions (`GridModelPaper` for the slice density at the truth, any `J`) and the link `g`.

All class 1 (no `sorry`, no `axiom`).
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton

noncomputable section

namespace Microergodic

variable {d J : ℕ}

/-- `GridRestJ` for every companion model (any `J`). -/
theorem GridModelPaper.gridRestJ {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR) :
    GridRestJ D f μ e β γ :=
  (M.gridRegJ.toRestJ2 M).toRestJ M

/-- **The coordinate rates of companion Theorem 5(a) for every `J`, from the model alone.** -/
theorem grid_rates_J_full (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    (∀ j, γ j < d / 2 → IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => D.h N ^ ((d : ℝ) / 2 - γ j))) ∧
    (∀ j, ¬ γ j < d / 2 → IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => (Real.sqrt (Real.log (1 / D.h N)))⁻¹)) ∧
    IsBigOP P atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 :=
  grid_rates_J_model D f μ e β γ γR M M.gridRestJ ξ hξ

/-- The companion rate of coordinate `j`. -/
def compRate (d : ℕ) (γ : Fin (J + 1) → ℝ) (h : ℝ) (j : Fin (J + 1)) : ℝ :=
  if γ j < d / 2 then h ^ ((d : ℝ) / 2 - γ j) else (Real.sqrt (Real.log (1 / h)))⁻¹

/-- Every coordinate of the companion estimator is `O_P` of its rate. -/
theorem grid_rates_J_compRate (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (j : Fin (J + 1)) :
    IsBigOP P atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j) (fun N => compRate d γ (D.h N) j) := by
  obtain ⟨h1, h2, -⟩ := grid_rates_J_full D f μ e β γ γR M ξ hξ
  by_cases hj : γ j < d / 2
  · simpa [compRate, hj] using h1 j hj
  · simpa [compRate, hj] using h2 j hj

end Microergodic

namespace MLEJets.Bridge

variable {q r d J : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

variable (M : P3FoldModelABH q r d)

/-- The companion design (`J + 1` basis functions) on the grid `hₙ m_{n,j}` of `M`. -/
def compDesignJ (L K₀ c : ℝ) (χ : Freq d → ℝ) (b : Fin (J + 1) → Freq d → ℝ) : GridDesign d J where
  L := L
  K₀ := K₀
  c := c
  h := M.h
  n := M.N
  pts := M.m
  χ := χ
  b := b

/-- The truth density `f_{ϑ₀,η₀}` of `M` on `Freq d`. -/
def fC : Freq d → ℝ := fun ω => M.fθ (M.ϑ0, M.η0) (WithLp.ofLp ω)

lemma gE_fC (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η) :
    CompanionLoc.gE M.fC = M.fθ (M.ϑ0, M.η0) := by
  funext y
  simp only [CompanionLoc.gE, CompanionLoc.fsym, fC, WithLp.ofLp_neg, hfe]
  ring

variable {M} {L K₀ c : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
  {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **The stage-`n` covariance of `M` at the truth is the companion's grid covariance.** -/
theorem sig_eq_companionJ (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (Mc : GridModelPaper (M.compDesignJ L K₀ c χ b) M.fC μ e β γ γR) (cD : ℝ) (n : ℕ) :
    (M.toAB.withJNorm cD).toFoldCov.toCovData.Sig n 0 (M.toAB.withJNorm cD).toFoldCov.toCovData.η0 =
      (M.compDesignJ L K₀ c χ b).S M.fC n := by
  set M' := M.toAB.withJNorm cD
  have hF : M'.F n 0 M'.η0 = foldE (M.h n) (CompanionLoc.gE M.fC) := by
    rw [M.gE_fC hfe]
    show foldE (M'.h n) (M'.fθ (M'.ptS n 0 M'.η0)) = _
    rw [M'.ptS_zero_eta0]
    show foldE (M.h n) (M.toAB.fθ (M.ϑ0, M.η0)) = _
    rw [P3FoldModelABH.toAB_fθ _ M.η0_mem]
  show specCov volume (fun j => M'.h n • zE (M'.m n j)) ((Ch (M'.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (M'.F n 0 M'.η0)) = _
  rw [hF]
  show specCov volume (fun j => M.h n • zE (M.m n j)) ((Ch (M.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (foldE (M.h n) (CompanionLoc.gE M.fC))) = _
  rw [specCov_grid_eq_covMat (CompanionLoc.dotB d) (M.hh n) CompanionLoc.dotB_apply (M.m n)
    (Mc.foldDens_gE (M.hh n) (M.hh1 n))]
  exact (CompanionLoc.gridCov_eq_covMat (Mc.density.integrable Mc.two_beta) (M.h n) (M.m n)).symm

/-- **Stage-`n` marginal**: under `P_{ϑ₀,η₀}` of `M` (any atoms) the stage-`n` data have law `N(0, D.S f n)`. -/
theorem hasLaw_stageJ (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (Mc : GridModelPaper (M.compDesignJ L K₀ c χ b) M.fC μ e β γ γR) (cD : ℝ)
    (A : P3Atoms q r (M.toAB.withJNorm cD).toFoldCov.toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (M.toAB.withJNorm cD).toFoldCov.toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((M.compDesignJ L K₀ c χ b).n n))))
      (multivariateGaussian 0 ((M.compDesignJ L K₀ c χ b).S M.fC n))
      (((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).η0) := by
  set Dc := (M.toAB.withJNorm cD).toFoldCov.toCovData
  have hmeas : Measurable (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  refine ⟨hmeas.aemeasurable, ?_⟩
  show (Measure.infinitePi fun n => Dc.law n 0 Dc.η0).map
    (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) = _
  have e : (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) =
      (WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ fun ω : Dc.Ω => ω n := rfl
  rw [e, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_pi_apply n),
    Measure.infinitePi_map_eval]
  unfold P3CovData.law
  rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
  have e2 : ((WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ WithLp.ofLp) = id := by
    funext x; simp
  rw [e2, Measure.map_id]
  exact congrArg _ (sig_eq_companionJ hfe Mc cD n)

variable (M)

/-- The link `g` in the local scale: `Δₙ⁻¹(g(x) - ϑ₀)`. -/
def scaledLink (cD : ℝ) (g : (Fin (J + 1) → ℝ) → P3Vec q) (n : ℕ) (x : Fin (J + 1) → ℝ) : P3Vec q :=
  WithLp.toLp 2 fun a => ((M.toAB.withJNorm cD).Δ n a)⁻¹ * ((g x).ofLp a - M.ϑ0.ofLp a)

/-- **The link condition**: amplitude errors within `K` companion rates give a local-scale error at most `K'`. -/
def LinkOK (cD : ℝ) (μ : Fin (J + 1) → ℝ) (γ : Fin (J + 1) → ℝ) (g : (Fin (J + 1) → ℝ) → P3Vec q) : Prop :=
  ∀ K : ℝ, ∃ K' : ℝ, ∀ᶠ n in atTop, ∀ x : Fin (J + 1) → ℝ,
    (∀ j, |x j - μ j| ≤ K * ‖compRate d γ (M.h n) j‖) → ‖M.scaledLink cD g n x‖ ≤ K'

/-- The companion pilot in the local scale of `ϑ`: `Δₙ⁻¹(g(μ̂^h_n) - ϑ₀)`. -/
def compPilotJ (L K₀ c : ℝ) (χ : Freq d → ℝ) (b : Fin (J + 1) → Freq d → ℝ) (cD : ℝ)
    (g : (Fin (J + 1) → ℝ) → P3Vec q) : ℕ → (∀ n, Fin (M.N n) → ℝ) → P3Vec q := fun n ω =>
  M.scaledLink cD g n ((M.compDesignJ L K₀ c χ b).est n (ω n))

/-- The pilot is a statistic of the stage-`n` data. -/
lemma compPilotJ_stage (cD : ℝ) (g : (Fin (J + 1) → ℝ) → P3Vec q) :
    (M.toAB.withJNorm cD).toFoldCov.toCovData.IsStageStat (M.compPilotJ L K₀ c χ b cD g) :=
  fun n ω ω' h => by simp only [compPilotJ, h]

variable {M}

/-- **The companion pilot is `O_P(1)` under `P_{ϑ₀,η₀}`** (companion Theorem 5(a), any `J`, `grid_rates_J_full`),
for any atoms, when the link is locally Lipschitz in the normed scales (`LinkOK`). -/
theorem compPilotJ_OP (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (Mc : GridModelPaper (M.compDesignJ L K₀ c χ b) M.fC μ e β γ γR) (cD : ℝ)
    {g : (Fin (J + 1) → ℝ) → P3Vec q} (hg : M.LinkOK cD μ γ g)
    (A : P3Atoms q r (M.toAB.withJNorm cD).toFoldCov.toCovData.N) :
    P3OP (((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A).η0)
      (M.compPilotJ L K₀ c χ b cD g) := by
  set Pm := (M.toAB.withJNorm cD).toFoldCov.toCovData.toModel A
  set D := M.compDesignJ L K₀ c χ b
  have hR := fun j => grid_rates_J_compRate D M.fC μ e β γ γR Mc (Ω := fun _ => Pm.Ω)
    (P := fun _ => Pm.QM Pm.η0)
    (fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin (D.n N))))
    (fun N => hasLaw_stageJ hfe Mc cD A N) j
  intro ε hε
  have hδ : (0 : ENNReal) < ENNReal.ofReal (ε / (J + 1)) := by
    rw [ENNReal.ofReal_pos]; positivity
  choose Mj hMj using fun j => hR j _ hδ
  obtain ⟨K', hK'⟩ := hg (∑ j, |Mj j|)
  refine ⟨K', ((Filter.eventually_all.2 hMj).and hK').mono fun n ⟨hn, hL⟩ => ?_⟩
  have hsub : {ω | K' < ‖M.compPilotJ L K₀ c χ b cD g n ω‖} ⊆
      ⋃ j, {ω | Mj j * ‖compRate d γ (D.h n) j‖ < ‖D.est n (WithLp.toLp 2 (ω n) :
        EuclideanSpace ℝ (Fin (D.n n))).ofLp j - μ j‖} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    have hx : ∀ j, |D.est n (ω n) j - μ j| ≤ (∑ j, |Mj j|) * ‖compRate d γ (M.h n) j‖ := by
      intro j
      have h1 := hc j
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Mj j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))
    exact absurd (hL _ hx) (not_le.2 hω)
  calc Pm.QM Pm.η0 {ω | K' < ‖M.compPilotJ L K₀ c χ b cD g n ω‖}
      ≤ ∑ j, Pm.QM Pm.η0 {ω | Mj j * ‖compRate d γ (D.h n) j‖ < ‖D.est n (WithLp.toLp 2 (ω n) :
        EuclideanSpace ℝ (Fin (D.n n))).ofLp j - μ j‖} := (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _j : Fin (J + 1), ENNReal.ofReal (ε / (J + 1)) := Finset.sum_le_sum fun j _ => hn j
    _ = ENNReal.ofReal ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; field_simp

end P3FoldModelABH

end MLEJets.Bridge

/-! ## The general `AssHSU` family -/

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section unified

variable {p r d : ℕ} {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Main-text `thm:grid`(b), known smoothness, for a general `AssHSU` family, with the companion pilot**: the
known-`ν` one-step clause of `grid_paper_F_unified''` (the `β = β₀` slice `Ms`) with the pilot
`Δₙ⁻¹(g(μ̂^h_n) - ϑ₀)` built from the companion's gridded spectral-moment estimator `μ̂^h_n` (`J + 1` basis
functions, any `J`; companion Theorem 5(a), now proved for every `GridModelPaper`). For every working nuisance
`η* ∈ H`, the one-step estimator with the observed or the Whittle information at `η*` is efficient under every
`η ∈ H`. The pilot hypotheses (`P3OP`, `IsStageStat`) are discharged (`compPilotJ_OP`, `compPilotJ_stage`).
Kept: "the conditions of [companion] Theorem 5": the companion model `Mc` for the slice density at the truth
(taper, design, basis, Assumptions A–C there), and the link `g` from amplitudes to jet coordinates (`LinkOK`). -/
theorem grid_paper_F_unified_companion (hH : AssHSU L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (noise : Option (Fin (p + 2)))
    (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef)
    (A : P3Atoms (p + 2) r (centNuisCov hH.toAssHS hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) noise h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData.N)
    (As : P3Atoms (p + 1) r N) (nobs : ℕ → ℝ)
    -- the companion's conditions, for the slice density at the truth
    {J : ℕ} {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γc : Fin (J + 1) → ℝ} {γR : ℝ}
    (Mc : GridModelPaper ((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).compDesignJ
      Lc K₀ cc χ b) (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).fC μ e β γc γR)
    {g : (Fin (J + 1) → ℝ) → P3Vec (p + 1)}
    (hg : (sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).LinkOK
      ((volume (closure Dd)).toReal / (2 * π) ^ d) μ γc g) :
    type_of% (fun (ηs : P3Vec r) (hηs : ηs ∈ H) Ihat T =>
      (grid_paper_F_unified'' hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
        A As nobs).1.2.2 ηs hηs
        ((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).compPilotJ Lc K₀ cc χ b
          ((volume (closure Dd)).toReal / (2 * π) ^ d) g) Ihat T
        (P3FoldModelABH.compPilotJ_OP ((hH.E η0 hH.η0_mem).even x₀ hx₀) Mc _ hg _)
        (P3FoldModelABH.compPilotJ_stage _ _ _)) :=
  fun (ηs : P3Vec r) (hηs : ηs ∈ H) Ihat T =>
      (grid_paper_F_unified'' hH hU hUc hx₀ hd N hN noise h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
        A As nobs).1.2.2 ηs hηs
        ((sliceModel hH hU hUc hx₀ N (fun _ _ => 1) h m (fun _ _ => one_pos) hh hh1 hm).compPilotJ Lc K₀ cc χ b
          ((volume (closure Dd)).toReal / (2 * π) ^ d) g) Ihat T
        (P3FoldModelABH.compPilotJ_OP ((hH.E η0 hH.η0_mem).even x₀ hx₀) Mc _ hg _)
        (P3FoldModelABH.compPilotJ_stage _ _ _)

end unified

end MLEJets.Bridge

/-! ## The Matérn slice pilot with the taper supplied (`D ⊇ B(0,r)`) -/

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternNuisD3

variable {d : ℕ} {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`grid_paper_F_unified_matern_pilot` with the taper supplied** (`1 ≤ d ≤ 3`, known `ν`): when the domain
contains a ball `B(0,r)`, a taper `χ` (a smooth bump in `B(0,r/2)`, `χ(0) = 1`, in a cube of side `r`) exists
(`MaternParams.exists_taper`), and with it, `L = r`, `K₀ = 1`, `c = 1/2`, the companion pilot makes the one-step
estimator efficient under every range `a ∈ H`, for every working range `a* ∈ H`, with observed or Whittle
information. No taper hypothesis is left. -/
theorem grid_paper_F_unified_matern_pilot_ball (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ')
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
    (As : P3Atoms (0 + 1) 1 N) (nobs : ℕ → ℝ) {r : ℝ} (hr : 0 < r) (hB : Metric.ball (0 : E) r ⊆ Dd) :
    ∃ (χ : Freq d → ℝ) (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
      (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + r})
      (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0),
      type_of% (grid_paper_F_unified_matern_pilot (τ₀ := τ₀) hd hd3 hβ hρ hc hη0 N hN noise h m hh hh1 hm htend
        hDm hDd hDd0 hDf hgrid A As nobs hr one_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube hχD hχ0) := by
  obtain ⟨χ, hχs, hχc, hcube, hχD, hχ0⟩ := MLEJets.Bridge.MaternGrid.MaternParams.exists_taper hr hB
  exact ⟨χ, hχs, hχc, hcube, hχD, hχ0, grid_paper_F_unified_matern_pilot hd hd3 hβ hρ hc hη0 N hN noise h m hh
    hh1 hm htend hDm hDd hDd0 hDf hgrid A As nobs hr one_pos (by norm_num) (by norm_num) hχs hχc hcube hχD hχ0⟩

end MaternNuisD3

end MLEJets.Bridge

/-! ## The link condition for the `log` link (`J = 0`, one jet coordinate) -/

namespace MLEJets.Bridge

namespace P3FoldModelABH

variable {r d : ℕ}

lemma abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℝ} (hm : 0 < m) (hmx : m ≤ x) (hmy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have h1 : Real.log x - Real.log y ≤ (x - y) / y := by
    have := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at this
    rw [sub_div, div_self hy.ne']; exact this
  have h2 : Real.log y - Real.log x ≤ (y - x) / x := by
    have := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at this
    rw [sub_div, div_self hx.ne']; exact this
  have e1 : (x - y) / y ≤ |x - y| / m :=
    (div_le_div_of_nonneg_right (le_abs_self _) hy.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hm hmy)
  have e2 : (y - x) / x ≤ |x - y| / m := by
    rw [abs_sub_comm]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hx.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hm hmx)
  rw [abs_le]; constructor <;> linarith

/-- **The `log` link satisfies `LinkOK`** (`J = 0`, one jet coordinate `ϑ = log μ₀`): when `ϑ₀ = log μ₀`,
`μ₀ > 0`, `γ₀ = 0`, `h → 0`, and the norming obeys `Δₙ⁻¹ ≤ C h^{-d/2}` eventually. -/
theorem linkOK_log (M : P3FoldModelABH 1 r d) (hd : 0 < d) (cD : ℝ) {μ : Fin 1 → ℝ} (hμ : 0 < μ 0)
    (hϑ : M.ϑ0.ofLp 0 = Real.log (μ 0)) {γ : Fin 1 → ℝ} (hγ : γ 0 = 0) (hh0 : Tendsto M.h atTop (𝓝 0))
    {C : ℝ} (hΔ : ∀ᶠ n in atTop, |((M.toAB.withJNorm cD).Δ n 0)⁻¹| ≤ C * (M.h n ^ ((d : ℝ) / 2))⁻¹) :
    M.LinkOK cD μ γ (fun x => WithLp.toLp 2 fun _ => Real.log (x 0)) := by
  intro K
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < d / 2 := by linarith
  have ht : Tendsto (fun n => |K| * M.h n ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 ((d : ℝ) / 2) (Or.inr hd2.le)).tendsto.comp hh0)
    rw [Real.zero_rpow hd2.ne'] at this
    simpa using this.const_mul |K|
  refine ⟨2 * |C| * |K| / μ 0 + 1, ?_⟩
  filter_upwards [hΔ, ht.eventually (gt_mem_nhds (half_pos hμ))] with n hn hsmall x hx
  have hhn := M.hh n
  have hp : 0 < M.h n ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hhn _
  have hr0 : ‖Microergodic.compRate d γ (M.h n) 0‖ = M.h n ^ ((d : ℝ) / 2) := by
    simp [Microergodic.compRate, hγ, hd2, Real.norm_eq_abs, abs_of_pos hp]
  have hx0 := hx 0
  rw [hr0] at hx0
  have hK : |x 0 - μ 0| ≤ |K| * M.h n ^ ((d : ℝ) / 2) :=
    hx0.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hp.le)
  have hxpos : μ 0 / 2 ≤ x 0 := by
    have := (abs_le.1 (hK.trans hsmall.le)).1; linarith
  have hlog := abs_log_sub_log_le (by linarith) hμ (half_pos hμ) hxpos (by linarith)
  rw [MaternNuisD3.norm_P3Vec1]
  simp only [scaledLink, hϑ]
  rw [abs_mul]
  have hC : |((M.toAB.withJNorm cD).Δ n 0)⁻¹| ≤ |C| * (M.h n ^ ((d : ℝ) / 2))⁻¹ :=
    hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (inv_nonneg.2 hp.le))
  calc |((M.toAB.withJNorm cD).Δ n 0)⁻¹| * |Real.log (x 0) - Real.log (μ 0)|
      ≤ (|C| * (M.h n ^ ((d : ℝ) / 2))⁻¹) * (|K| * M.h n ^ ((d : ℝ) / 2) / (μ 0 / 2)) :=
        mul_le_mul hC (hlog.trans (div_le_div_of_nonneg_right hK (half_pos hμ).le)) (abs_nonneg _) (by positivity)
    _ = 2 * |C| * |K| / μ 0 := by field_simp
    _ ≤ _ := by linarith

end P3FoldModelABH

end MLEJets.Bridge

/-! ## The hypotheses of `grid_paper_F_unified_companion` hold for the Matérn slice (`J = 0`): non-vacuity -/

namespace MLEJets.Bridge

open Set GaussianLean.L2Compression MLEJets.Partials19b MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternNuisD3

variable {d : ℕ} {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}
  (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
  (hη0 : η0 ∈ Metric.closedBall c ρ) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
  (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

/-- The slice's truth density is the Matérn truth density of `slP`. -/
lemma slM_fC : (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).fC =
    (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).fC := by
  funext ω
  have := congrFun (slM_fθ_base (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm) (WithLp.ofLp ω)
  rw [P3FoldModelABH.toAB_fθ _ (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).η0_mem,
    P3FoldModelABH.toAB_fθ _ (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.η0_mem] at this
  exact this

/-- **The companion model for the Matérn slice** (`J = 0`, basis `b₀ = (a₀ + |ω|²)^{-β₀}`), any taper in `D`. -/
theorem slM_companion_model (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {Dd : Set (Freq d)}
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) :
    Microergodic.GridModelPaper ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).compDesignJ L K₀ cc χ
        (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM)
      (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).fC (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).μM
      MaternParams.eM (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pw (fun _ => 0) 2 := by
  rw [slM_fC]
  exact (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).gridModel_matern hd hd3 hL hK₀ hc0 hc1 htend hχs hχc hcube
    hχD hχ0 hgrid

/-- **The `log` link satisfies `LinkOK` for the Matérn slice** (`ϑ = τ = log μ₀`, `Δₙ⁻¹ = √(V/2) h^{-d/2}`). -/
theorem slM_linkOK (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {V : ℝ} (hV : 0 < V) :
    (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).LinkOK (V / (2 * π) ^ d)
      (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).μM (fun _ => 0)
      (fun x => WithLp.toLp 2 fun _ => Real.log (x 0)) := by
  refine P3FoldModelABH.linkOK_log _ (by omega) _ (Real.exp_pos _) ?_ rfl htend
    (C := (V / 2) ^ ((1 : ℝ) / 2)) (Filter.Eventually.of_forall fun n => ?_)
  · simp only [MaternParams.μM, Real.log_exp]; rfl
  · have e1 : ((slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).toAB.withJNorm (V / (2 * π) ^ d)).Δ n 0 =
        ((slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).model.toAB.withJNorm (V / (2 * π) ^ d)).Δ n 0 :=
      slM_normD hd3 hβ hρ hc hη0 N h m hh hh1 hm _ n 0
    rw [e1, (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).normD_inv_eq hV n]
    show |(V / 2) ^ ((1 : ℝ) / 2) * (h n ^ ((d : ℝ) / 2))⁻¹| ≤ (V / 2) ^ ((1 : ℝ) / 2) * (h n ^ ((d : ℝ) / 2))⁻¹
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (inv_nonneg.2 (Real.rpow_nonneg (hh n).le _)))]

end MaternNuisD3

end MLEJets.Bridge
