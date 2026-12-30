import GaussianLean.Traces.NoisyDesignChristoffel

/-!
# Traces against the noisy design density

For `n` locations `x_j`, a density `f > 0` (integrable), noise variance `σ²` and `Σ₀ = Σ[f] + σ²I`, the noisy
design density `k^ε_Tf = f·e*Σ₀⁻¹e` (`gramDensEps`) represents the traces `tr(Σ₀⁻¹Σ[g])` (`lem:gdhs`(a), the
trace identity `tr(Π g Π) = ∫ g dμ^ε_T` with `μ^ε_T = k^ε_T f dω` and symbol `g/f`):

* `trace_inv_mul_specCov_eq`: `tr(Σ₀⁻¹Σ[g]) = ∫ (∑_{jk}(Σ₀⁻¹)_{jk}cos⟨ω,x_j-x_k⟩) g(ω) dω`;
* `trace_inv_mul_specCov_eq_gramDensEps`: `tr(Σ₀⁻¹Σ[g]) = ∫ (g/f)·k^ε_Tf` (`f > 0`);
* `trace_inv_mul_specCov_abs_le`: for `g = s·f` with `|s|` measurable, the sum of the traces against the positive
  and negative parts `Σ[g⁺]`, `Σ[g⁻]` is `(∫⁻ |s| dμ^ε_T).toReal`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Matrix
open scoped RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

/-- `tr(AΣ[g]) = ∫ (∑_{jk}A_{jk}cos⟨ω,x_j-x_k⟩) g`. -/
theorem trace_mul_specCov_eq {m : ℕ} (x : Fin m → V) (A : Matrix (Fin m) (Fin m) ℝ) {g : V → ℝ}
    (hg : Integrable g μ) :
    (A * specCov μ x g).trace = ∫ ω, (∑ j, ∑ k, A j k * Real.cos ⟪ω, x j - x k⟫) * g ω ∂μ := by
  rw [integral_sum_cos (μ := μ) x (fun j k => A j k) hg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [specCov_comm x _ k j]

/-- **`tr(Σ₀⁻¹Σ[g]) = ∫(g/f)k^ε_Tf`** for `f > 0` (the noisy design density as trace density). -/
theorem trace_inv_mul_specCov_eq_gramDensEps {m : ℕ} (x : Fin m → V) {f g : V → ℝ} (hf : ∀ ω, 0 < f ω)
    (σ2 : ℝ) (hg : Integrable g μ) :
    ((specCov μ x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov μ x g).trace =
      ∫ ω, g ω / f ω * gramDensEps μ x f σ2 ω ∂μ := by
  rw [trace_mul_specCov_eq x _ hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [gramDensEps]
  have := (hf ω).ne'
  field_simp

/-- **The split traces as an integral against `μ^ε_T`**: for `g = s·f` (`f > 0`, `s` measurable, `g`
integrable, `σ² > 0`), `tr(Σ₀⁻¹Σ[g⁺]) + tr(Σ₀⁻¹Σ[g⁻]) = (∫⁻|s| dμ^ε_T).toReal`, `μ^ε_T = k^ε_Tf dω`. -/
theorem trace_inv_mul_specCov_posneg_eq {m : ℕ} (x : Fin m → V) {f g s : V → ℝ} (hf : ∀ ω, 0 < f ω)
    (hfi : Integrable f μ) (hfm : Measurable f) {σ2 : ℝ} (hσ : 0 < σ2) (hg : Integrable g μ)
    (hs : Measurable s) (hgs : ∀ ω, g ω = s ω * f ω) :
    ((specCov μ x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov μ x (fun ω => max (g ω) 0)).trace +
      ((specCov μ x f + σ2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * specCov μ x (fun ω => max (-g ω) 0)).trace =
      (∫⁻ ω, ENNReal.ofReal |s ω| ∂(μ.withDensity fun ω => ENNReal.ofReal (gramDensEps μ x f σ2 ω))).toReal := by
  have hk0 := gramDensEps_nonneg (μ := μ) x (fun ω => (hf ω).le) hfi hσ
  have hkm := measurable_gramDensEps (μ := μ) x hfm σ2
  have hcos : ∀ (h : V → ℝ), Integrable h μ → ∀ j k : Fin m,
      Integrable (fun ω => Real.cos ⟪ω, x j - x k⟫ * h ω) μ := fun h hh j k =>
    hh.bdd_mul (c := 1) (continuous_cos_inner _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _)
  have hsum : specCov μ x (fun ω => max (g ω) 0) + specCov μ x (fun ω => max (-g ω) 0) =
      specCov μ x (fun ω => |g ω|) := by
    ext j k
    simp only [specCov, Matrix.add_apply, Matrix.of_apply]
    rw [← integral_add (hcos _ hg.pos_part j k) (hcos (fun ω => max (-g ω) 0) hg.neg.pos_part j k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [← mul_add]; congr 1
    rcases le_total 0 (g ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  rw [← Matrix.trace_add, ← Matrix.mul_add, hsum, trace_inv_mul_specCov_eq_gramDensEps x hf σ2 hg.abs]
  have e : (fun ω => |g ω| / f ω * gramDensEps μ x f σ2 ω) = fun ω => |s ω| * gramDensEps μ x f σ2 ω := by
    funext ω; rw [hgs, abs_mul, abs_of_pos (hf ω)]; have := (hf ω).ne'; field_simp
  rw [e, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => mul_nonneg (abs_nonneg _) (hk0 ω))
    ((hs.abs.mul hkm).aestronglyMeasurable), lintegral_withDensity_eq_lintegral_mul₀
    (f := fun ω => ENNReal.ofReal (gramDensEps μ x f σ2 ω)) (ENNReal.measurable_ofReal.comp hkm).aemeasurable
    (g := fun ω => ENNReal.ofReal |s ω|) (ENNReal.measurable_ofReal.comp hs.abs).aemeasurable]
  congr 1
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hk0 ω), mul_comm]

end GaussianLean
