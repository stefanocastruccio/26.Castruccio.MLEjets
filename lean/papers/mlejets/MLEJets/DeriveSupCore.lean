import MLEJets.GaussianMorreyWithin
import MLEJets.HSAnalysisRes
import AsymptoticStats.CubeIntegrals

/-!
# `LkSupMatCondWithin` from uniform matrix bounds on `K_T`

The moment fields `lim0`, `lim1` of `LkSupMatCondWithin` (`MLEJets.Bridge.MorreyWithinCond`) are integrals over the
compact set `K_T = [-T,T]^q × Hc` of the Hilbert–Schmidt moment proxies `chaosMom s` of the residual and of its
directional derivatives. They follow from **uniform** smallness on `K_T` of the matrix quantities
`tr(resMat²)`, `|resConst|`, `tr((∂ᵢresMat)²)`, `|∂ᵢresConst|` (the form in which `tool_lik.tex`, proof of (d), bounds
them: Hilbert–Schmidt norms uniformly on `𝒰ₙ × H`), since `K_T` has finite `volume ⊗ ν` measure.

## Main results

* `kT`, `isCompact_kT`, `measurableSet_kT`, `measure_kT_lt_top`: the sets `K_T` and their finiteness.
* `tendsto_setLIntegral_of_unif`: a uniform bound `fₙ ≤ g(ε)` on a finite-measure set with `g(ε) → 0` (`ε → 0⁺`)
  gives `∫_K fₙ → 0`.
* `chaosMom_le_of`, `tendsto_chaosBound`: `chaosMom s M c ≤ b_s(ε)` when `tr(M²) ≤ ε`, `|c| ≤ ε`, `b_s(ε) → 0`.
* `ResUnifSmall`: **the named matrix-level hypothesis**: uniform smallness on every `K_T` of the residual and of its
  directional derivatives along a basis.
* `SigC1Within`: `C¹` of `w ↦ Σₙ(u,η)` and `w ↦ Σₙ(0,η)` within every `K_T` (continuous symmetric derivatives).
* `lkSupMatCondWithin_of_unif`: `SigC1Within` + `ResUnifSmall` (for the derivatives `resMatDer`, `resConstDer`) +
  `Hc` convex compact with nonempty interior `⊇ H₁` ⇒ `LkSupMatCondWithin` (with `s = q + dim N + 2`; the `reg` field by
  `HSAnalysis.Res.matC1On_resMat`).

These are stated for a general finite-dimensional nuisance space `N`; they are applied (`MLEJets.DeriveSupReg`) to the
reparametrized data on `ℝ^r` (`MLEJets.AffineParam`), where the parameter set has nonempty interior.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveSup

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Matrix Set MLEJets.Bridge GaussianLean.Skeleton.LK
open AsymptoticStats (chaosMom dirMat MatC1On)
open MLEJets.HSAnalysis AsymptoticStats
open scoped ENNReal

export AsymptoticStats (tendsto_setLIntegral_of_unif chaosBound chaosMom_le_of tendsto_chaosBound kT isCompact_cube
  isCompact_kT norm_le_of_mem_cube measurableSet_kT measure_kT_lt_top)

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-! ### The named hypotheses -/

/-- **`C¹` of the covariances within every `K_T`**, eventually in `n`: `w = (u,η) ↦ Σₙ(u,η)` and `w ↦ Σₙ(0,η)`
have entrywise derivatives `S' n w`, `S0' n w` within `K_T` at every point of `K_T`, continuous on `K_T` and symmetric
(`S' n w a b = S' n w b a`). -/
def SigC1Within (C : CovData m q N) (Hc : Set N)
    (S' S0' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ) : Prop :=
  ∀ T : ℝ, ∀ᶠ n in atTop,
    (∀ w ∈ kT T Hc, MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n w.1 w.2) (S' n w) (kT T Hc) w) ∧
    (∀ w ∈ kT T Hc, MatDerivWithin (fun w : (Fin q → ℝ) × N => C.Sig n 0 w.2) (S0' n w) (kT T Hc) w) ∧
    (∀ a b, ContinuousOn (fun w => S' n w a b) (kT T Hc)) ∧ (∀ a b, ContinuousOn (fun w => S0' n w a b) (kT T Hc)) ∧
    (∀ w ∈ kT T Hc, ∀ a b, S' n w a b = S' n w b a) ∧ (∀ w ∈ kT T Hc, ∀ a b, S0' n w a b = S0' n w b a)

/-- **Uniform smallness of the residual on `K_T`** (the named analytic estimate; `tool_lik.tex`, proof of (d),
Steps 2–3, Hilbert–Schmidt form): for every `T` and `ε > 0`, eventually in `n`, at every `w = (u,η) ∈ K_T`,
`tr(resMat²) ≤ ε`, `|resConst| ≤ ε`, and along every basis vector `bᵢ`, `tr((∂_{bᵢ}resMat)²) ≤ ε` and
`|∂_{bᵢ}resConst| ≤ ε`, for given derivative fields `M'`, `c'`. -/
structure ResUnifSmall (C : CovData m q N) {ι : Type*} [Fintype ι] (bE : Module.Basis ι ℝ ((Fin q → ℝ) × N))
    (Hc : Set N) (M' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ)
    (c' : ℕ → (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ) : Prop where
  /-- the residual is uniformly small. -/
  res : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ kT T Hc,
    (C.resMat n w.1 w.2 * C.resMat n w.1 w.2).trace ≤ ε ∧ |C.resConst n w.1 w.2| ≤ ε
  /-- its directional derivatives are uniformly small. -/
  der : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ kT T Hc, ∀ i,
    (dirMat (M' n w) (bE i) * dirMat (M' n w) (bE i)).trace ≤ ε ∧ |c' n w (bE i)| ≤ ε

/-- The derivative fields of the residual built from `S'`, `S0'`. -/
noncomputable def resM' (C : CovData m q N)
    (S' S0' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ) :
    ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  fun n w => Res.resMatDer C n (S' n w) (S0' n w) w

/-- The derivative field of the residual constant built from `S'`, `S0'`. -/
noncomputable def resC' (C : CovData m q N)
    (S' S0' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ) :
    ℕ → (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ :=
  fun n w => Res.resConstDer C n (S' n w) (S0' n w) w

/-! ### The condition -/

/-- **`LkSupMatCondWithin` from uniform bounds.** With `Hc` convex compact with nonempty interior containing `H₁`,
`C¹` covariances within every `K_T` (`SigC1Within`) and the uniform smallness `ResUnifSmall` of the residual and of
its derivatives `resM'`, `resC'`, the residual condition holds with `s = q + dim N + 2`. -/
theorem lkSupMatCondWithin_of_unif {C : CovData m q N} {H₁ Hc : Set N} (ν : Measure N) [ν.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (bE : Module.Basis ι ℝ ((Fin q → ℝ) × N))
    {S' S0' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (hcov : H₁ ⊆ Hc) (hconv : Convex ℝ Hc) (hcpt : IsCompact Hc) (hint : (interior Hc).Nonempty)
    (hS : SigC1Within C Hc S' S0') (hU : ResUnifSmall C bE Hc (resM' C S' S0') (resC' C S' S0')) :
    LkSupMatCondWithin C H₁ ν bE Hc ((q + Module.finrank ℝ N : ℕ) + 2) (resM' C S' S0') (resC' C S' S0') := by
  set s : ℝ := ((q + Module.finrank ℝ N : ℕ) : ℝ) + 2 with hsdef
  have hs0 : 0 < s := by positivity
  refine ⟨hcov, hconv, hcpt, hint, fun T => ?_, by rw [hsdef]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((q + Module.finrank ℝ N : ℕ) : ℝ))],
    by rw [hsdef]; linarith, fun T => ?_, fun T => ?_⟩
  · filter_upwards [hS T] with n ⟨h1, h2, h3, h4, h5, h6⟩
    exact Res.matC1On_resMat h1 h2 h3 h4 h5 h6
  · refine tendsto_setLIntegral_of_unif (measurableSet_kT T hcpt) (measure_kT_lt_top T hcpt ν)
      ((tendsto_chaosBound hs0).mono_left nhdsWithin_le_nhds) fun ε hε => ?_
    filter_upwards [hU.res T ε hε] with n hn w hw
    exact chaosMom_le_of hs0.le (hn w hw).1 (hn w hw).2
  · have hg : Tendsto (fun ε => ∑ _i : ι, chaosBound s ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_finsetSum (Finset.univ : Finset ι) fun _ _ => tendsto_chaosBound hs0).mono_left
        nhdsWithin_le_nhds
    refine tendsto_setLIntegral_of_unif (measurableSet_kT T hcpt) (measure_kT_lt_top T hcpt ν) hg
      fun ε hε => ?_
    filter_upwards [hU.der T ε hε] with n hn w hw
    exact Finset.sum_le_sum fun i _ => chaosMom_le_of hs0.le (hn w hw i).1 (hn w hw i).2

end MLEJets.DeriveSup
