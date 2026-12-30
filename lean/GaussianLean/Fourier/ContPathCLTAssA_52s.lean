import Mathlib
import GaussianLean.Fourier.SpecLocLattice_52s

/-!
# The continuous-path CLT (companion `thm:clt`) from Assumption A, the taper and the remaining analytic inputs

Setting of the companion paper (Castruccio 2026), Section `sec:estimator`: a spectral density `f` with
`c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, `s = 2β > d` (Assumption A), even; the stationary Gaussian field with spectral
measure `f(ω)dω` (`gaussianField (specMeasure_52s f)`); a real taper `χ ∈ C_c^∞` with `χ̂ ≢ 0`; frequencies on the
lattice `Λ = a ℤ^d` (`a = 2π/L`); the coefficients `X_k = ∫ χ(t)e^{-ik·t}Y(t)dt`.

Proved here, with no hypothesis beyond the above: the Gaussian law of the coefficients and their covariances
(`ContPathCLT_52s`), and the four inputs that come from Lemma `lem:loc`: `var_pos`, `loc_rowSum`, `loc_sqRowSum`
and `step2_factors` (the latter from (C2) in decay form). `ContPathRest_52s` keeps the other inputs of the proof of
`thm:clt`: Lemma `lem:G` (`D_{N,jj} → ∞`, `H̃_N → G ≻ 0`), the smoothing-lemma consequences (C1), (C2), (C3), and the
Step-2 limits (symmetrization, completion `→ κ_χ`, conjugate terms).

* `isFiniteMeasure_specMeasure_52s`, `map_neg_specMeasure_52s`: the spectral measure is finite and symmetric;
* `ContPathRest_52s.toSpecInputs`;
* **`thm_clt_contPath_52s`**: `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀²κG⁻¹)` for the estimator computed from the pathwise
  coefficients of a continuous modification of the field (the paper's "path of `Y` observed on `D`").

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Complex Real
open scoped Topology ComplexConjugate ENNReal NNReal

namespace GaussianLean.ContPathR52s

variable {d : ℕ}

/-- The spectral measure `f(ω)dω` is finite when `f ≤ C(1+|ω|)^{-s}`, `s > d`. -/
theorem isFiniteMeasure_specMeasure_52s {f : Freq d → ℝ} {C s : ℝ} (hs : (d : ℝ) < s)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Measurable f) :
    IsFiniteMeasure (specMeasure_52s f) := by
  have hint : Integrable (fun ω : Freq d => C * (1 + ‖ω‖) ^ (-s)) := by
    refine (integrable_one_add_norm ?_).const_mul C
    simpa [finrank_euclideanSpace] using hs
  have hfi : Integrable f := hint.mono' hf.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]; exact hup ω)
  exact isFiniteMeasure_withDensity_ofReal hfi.2

/-- The spectral measure of an even density is symmetric. -/
theorem map_neg_specMeasure_52s {f : Freq d → ℝ} (heven : ∀ ω, f (-ω) = f ω) :
    (specMeasure_52s f).map Neg.neg = specMeasure_52s f := by
  ext A hA
  rw [Measure.map_apply measurable_neg hA, specMeasure_52s, withDensity_apply _ (measurable_neg hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_neg hA), ← lintegral_indicator hA,
    ← lintegral_neg_eq_self]
  congr 1
  funext ω
  by_cases h : ω ∈ A
  · have h' : -ω ∈ Neg.neg ⁻¹' A := by simpa using h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h', heven]
  · have h' : -ω ∉ Neg.neg ⁻¹' A := by simpa using h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- `Σ` on the lattice `a ℤ^d`. -/
noncomputable abbrev sgL_52s (f χ : Freq d → ℝ) (a : ℝ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  specSigma_52s (specMeasure_52s f) volume χ (latticePt d a)

/-- `Π` on the lattice `a ℤ^d`. -/
noncomputable abbrev pgL_52s (f χ : Freq d → ℝ) (a : ℝ) : (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  specPi_52s (specMeasure_52s f) volume χ (latticePt d a)

/-- **The inputs of `thm:clt` not covered by Lemma `lem:loc`** (companion paper, proof of `thm:clt`, Steps 1–2 and
Lemma `lem:G`), for the continuous-path covariances on the lattice. -/
structure ContPathRest_52s {p : ℕ} (f χ : Freq d → ℝ) (a : ℝ) (K : ℕ → Finset (Fin d → ℤ))
    (reg : ℕ → (Fin d → ℤ) → Fin p → ℝ) (B0 : ℕ → (Fin d → ℤ) → ℝ) (μv : Fin p → ℝ) (μ0 κ : ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) : Prop where
  /-- `μ₀ = c₀ > 0` -/
  mu0_ne : μ0 ≠ 0
  /-- `κ_χ ≥ 1` -/
  kappa_nonneg : 0 ≤ κ
  /-- Lemma `lem:G`: `G ≻ 0` -/
  gram_posDef : G.PosDef
  /-- Lemma `lem:G`: `D_{N,jj} → ∞` -/
  diag_tendsto : ∀ j, Tendsto (fun N => gramDiag (K N) (reg N) j) atTop atTop
  /-- Lemma `lem:G`: `H̃_N → G` -/
  normGram_tendsto : Tendsto (fun N => normGram (K N) (reg N)) atTop (𝓝 G)
  /-- (C1): bounded regressors -/
  regressor_bdd : ∃ A, ∀ N, ∀ k ∈ K N, ∀ j, |reg N k j| ≤ A
  /-- `B₀(k) ≠ 0` -/
  B0_ne : ∀ N, ∀ k ∈ K N, B0 N k ≠ 0
  /-- (C3): square-summable remainder -/
  remainder : ∃ η : (Fin d → ℤ) → ℝ, (Summable fun k => η k ^ 2) ∧
    ∀ N, ∀ k ∈ K N, |specVar_52s (sgL_52s f χ a) k / B0 N k - reg N k ⬝ᵥ μv| ≤ η k
  /-- (C2) in decay form: `|ε_k| ≤ η₁(k) → 0` -/
  eps_decay : ∃ η₁ : (Fin d → ℤ) → ℝ, (∀ l, 0 ≤ η₁ l) ∧ Tendsto η₁ cofinite (𝓝 0) ∧
    ∀ N, ∀ k ∈ K N, |specEps_52s (sgL_52s f χ a) (B0 N) μ0 k| ≤ η₁ k
  /-- Step 2, item 2 (symmetrization) -/
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, specRSq_52s (sgL_52s f χ a) k l *
      (uW (K N) (reg N) t k - uW (K N) (reg N) t l) ^ 2) atTop (𝓝 0)
  /-- Step 2, item 3 (completion, Lemma `lem:locstat`) -/
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (reg N) t k ^ 2 *
      |∑ l ∈ K N, specRSq_52s (sgL_52s f χ a) k l - κ|) atTop (𝓝 0)
  /-- Step 2, item 4 (conjugate terms) -/
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, |uW (K N) (reg N) t k| *
      |uW (K N) (reg N) t l| * specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l) atTop (𝓝 0)

section Assembly

variable {f χ : Freq d → ℝ} {c C s a : ℝ}

/-- **Assembly**: Lemma `lem:loc` (proved) and `ContPathRest_52s` give `SpecInputs_52s`. -/
theorem ContPathRest_52s.toSpecInputs {p : ℕ} {K : ℕ → Finset (Fin d → ℤ)} {reg : ℕ → (Fin d → ℤ) → Fin p → ℝ}
    {B0 : ℕ → (Fin d → ℤ) → ℝ} {μv : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (R : ContPathRest_52s f χ a K reg B0 μv μ0 κ G)
    (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (ha : 0 < a) :
    SpecInputs_52s (sgL_52s f χ a) (pgL_52s f χ a) K reg B0 μv μ0 κ G := by
  have hM : (d : ℝ) < d + 1 := by linarith
  have hZ := lattice_rowWeight_le_52s (d := d) ha hM
  obtain ⟨ρ, hρ⟩ := specRowSum_le_52s hc hlow hup hs hf hχ hcs hχ0 (latticePt d a) (by positivity) hZ
  obtain ⟨CW, hCW⟩ := specSqRowSum_le_52s hc hlow hup hs hf hχ hcs hχ0 (latticePt d a) (by positivity) hZ
  obtain ⟨η₁, hη0, hη, hε⟩ := R.eps_decay
  obtain ⟨η₂, hη₂, hloc⟩ := specLocEps_52s hc hlow hup hs hf hχ hcs hχ0 ha hη0 hη
  obtain ⟨A, hA⟩ := R.regressor_bdd
  have hv := specVar_pos_52s hc hlow hup hs hf hχ hcs hχ0 (latticePt d a)
  refine
    { mu0_ne := R.mu0_ne
      kappa_nonneg := R.kappa_nonneg
      gram_posDef := R.gram_posDef
      diag_tendsto := R.diag_tendsto
      normGram_tendsto := R.normGram_tendsto
      regressor_bdd := R.regressor_bdd
      B0_ne := R.B0_ne
      var_pos := fun _ k _ => hv k
      remainder := R.remainder
      eps_bdd := ?_
      loc_rowSum := ⟨ρ, fun N k _ => hρ (K N) k⟩
      loc_sqRowSum := ⟨CW, fun N k _ => hCW (K N) k⟩
      step2_factors := fun t => step2_factors_of_decay R.gram_posDef R.diag_tendsto R.normGram_tendsto hA
        (fun N => specEps_52s (sgL_52s f χ a) (B0 N) μ0)
        (fun _ k l => specRSq_52s (sgL_52s f χ a) k l + specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l)
        (fun _ k l => specRSq_add_specPSq_nonneg_52s _ _ hv k l) η₁ η₂ hε
        (fun N k _ => hloc (K N) _ (fun l hl => hε N l hl) k) hη hη₂ t
      step2_symm := R.step2_symm
      step2_complete := R.step2_complete
      step2_conj := R.step2_conj }
  obtain ⟨B, hB⟩ := hη.bddAbove_range_of_cofinite
  exact ⟨max B 0, le_max_right _ _, fun N k hk =>
    (hε N k hk).trans ((hB ⟨k, rfl⟩).trans (le_max_left _ _))⟩

/-- **Companion Theorem `thm:clt` (continuous path), reduced to `ContPathRest_52s`.** Let `f` be even and measurable
with `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, `s > d`; let `Y'` be a modification of the stationary Gaussian field with
spectral density `f` that has continuous paths (it exists since `s > d`); let `χ ∈ C_c^∞` be a real taper with
`χ̂ ≢ 0`, and `Λ = a ℤ^d`. For the estimator `μ̂_N = H_N⁻¹∑_{k ∈ 𝒦_N} a(k)|X_k|²/B₀(k)` computed from the pathwise
coefficients `X_k = ∫ χ(t)e^{-ik·t}Y'(t)dt`, under `ContPathRest_52s`,
`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀²κG⁻¹)`. -/
theorem thm_clt_contPath_52s [IsFiniteMeasure (specMeasure_52s f)] {p : ℕ} {K : ℕ → Finset (Fin d → ℤ)}
    {reg : ℕ → (Fin d → ℤ) → Fin p → ℝ}
    {B0 : ℕ → (Fin d → ℤ) → ℝ} {μv : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hs : 0 ≤ s) (hf : Measurable f) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (ha : 0 < a)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    (R : ContPathRest_52s f χ a K reg B0 μv μ0 κ G)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hY : HasLaw Y (multivariateGaussian 0 ((μ0 ^ 2 * κ) • G⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (reg N))
        (toLp 2 (contEst_52s (K N) (reg N) (B0 N)
          (fun k => pathCoeff_52s volume χ Y' (latticePt d a k) ω)) - toLp 2 μv))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  have hχi : Integrable χ := by
    have h1 : Integrable (fun t => (χ t : ℂ)) := hχ.continuous.integrable_of_hasCompactSupport hcs
    simpa using h1.re
  exact thm_clt_path_of_specInputs_52s (specMeasure_52s f) volume (map_neg_specMeasure_52s heven) hχi hcont hm
    hmod (latticePt d a) (R.toSpecInputs hc hlow hup hs hf hχ hcs hχ0 ha) hY

end Assembly

end GaussianLean.ContPathR52s
