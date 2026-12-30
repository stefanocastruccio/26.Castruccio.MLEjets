import Mathlib
import GaussianLean.SamplePaths.ContPathCLT_52s
import GaussianLean.Fourier.Localization

/-!
# Lemma `lem:loc` for the spectral covariances of the continuous-path coefficients

For a spectral density `f ≥ 0` (spectral measure `f(ω) dω`, `specMeasure_52s f`) and a real taper `χ`, the
covariances `Σ_{kℓ}`, `Π_{kℓ}` of the coefficients `X_k = ∫ χ(t) e^{-ik·t} Y(t) dt` (`specSigma_52s`, `specPi_52s`,
`SamplePaths/ContPathCLT_52s.lean`) are the conjugates of the library's `locCov`, `pseudoCov` with the window
`A = χ̂` (`Fourier/Localization.lean`), and `v_k = Re Σ_{kk}` is `locVar` (`specSigma_eq_conj_locCov_52s`,
`specPi_eq_conj_pseudoCov_52s`, `specVar_eq_locVar_52s`). Hence Lemma `lem:loc` (`lem_loc_taper`) gives three of
the inputs of `SpecInputs_52s` under Assumption A (`c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`) and a taper
`χ ∈ C_c^∞`, `χ̂ ≢ 0`:

* `specVar_pos_52s`: `v_k > 0` for every `k` (field `var_pos`);
* `specRowSum_le_52s`: bounded normalized row sums (field `loc_rowSum`), for frequencies `φ(k)` with uniformly
  summable `(1+|φ(k) ∓ φ(ℓ)|)^{-M}` (true on a lattice, `M > d`);
* `specSqRowSum_le_52s`: bounded squared row sums (field `loc_sqRowSum`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Complex Real
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal

namespace GaussianLean.ContPathR52s

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [DecidableEq V]

/-- The spectral measure `f(ω) dω` of a spectral density `f` (negative values are cut at `0`). -/
noncomputable def specMeasure_52s (f : V → ℝ) : Measure V :=
  volume.withDensity fun ω => ((f ω).toNNReal : ℝ≥0∞)

omit [DecidableEq V] in
lemma integral_specMeasure_52s {f : V → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (g : V → ℂ) :
    ∫ ω, g ω ∂(specMeasure_52s f) = ∫ ω, (f ω : ℂ) * g ω := by
  rw [specMeasure_52s, integral_withDensity_eq_integral_smul hf.real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hf0 ω), Complex.real_smul]

omit [DecidableEq V] in
/-- `taperFT volume χ = χ̂` in the convention `paperFT` of `Fourier/FourierDecay.lean`. -/
lemma taperFT_eq_paperFT_52s (χ : V → ℝ) (ξ : V) :
    taperFT volume χ ξ = paperFT (fun t => (χ t : ℂ)) ξ := by
  unfold taperFT paperFT
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [real_inner_comm ξ t]
  ring

/-- **`Σ_{kℓ} = conj(locCov f χ̂ χ̂ k ℓ)`.** -/
theorem specSigma_eq_conj_locCov_52s {f : V → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (χ : V → ℝ)
    {ι : Type*} (φ : ι → V) (k l : ι) :
    specSigma_52s (specMeasure_52s f) volume χ φ k l =
      conj (locCov f (paperFT fun t => (χ t : ℂ)) (paperFT fun t => (χ t : ℂ)) (φ k) (φ l)) := by
  rw [specSigma_52s, integral_specMeasure_52s hf hf0, locCov, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← neg_sub ω (φ k), ← neg_sub ω (φ l), taperFT_neg, taperFT_neg, taperFT_eq_paperFT_52s,
    taperFT_eq_paperFT_52s]
  simp only [map_mul, conj_ofReal]
  ring

/-- **`Π_{kℓ} = conj(pseudoCov f χ̂ k ℓ)`.** -/
theorem specPi_eq_conj_pseudoCov_52s {f : V → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (χ : V → ℝ)
    {ι : Type*} (φ : ι → V) (k l : ι) :
    specPi_52s (specMeasure_52s f) volume χ φ k l =
      conj (pseudoCov f (paperFT fun t => (χ t : ℂ)) (φ k) (φ l)) := by
  rw [specPi_52s, integral_specMeasure_52s hf hf0, pseudoCov, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← neg_sub ω (φ k), show φ l + ω = -(-ω - φ l) by abel, taperFT_neg, taperFT_neg,
    taperFT_eq_paperFT_52s, taperFT_eq_paperFT_52s]
  simp only [map_mul, conj_ofReal]
  ring

omit [DecidableEq V] in
/-- `Re locCov f A A k k = locVar f A k`. -/
lemma re_locCov_self_52s {f : V → ℝ} (A : V → ℂ) (k : V)
    (hint : Integrable fun ω => (f ω : ℂ) * A (ω - k) * conj (A (ω - k))) :
    (locCov f A A k k).re = locVar f A k := by
  rw [locCov, locVar, ← reCLM_apply, ← ContinuousLinearMap.integral_comp_comm reCLM hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [reCLM_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- **`v_k = Re Σ_{kk} = locVar f χ̂ k`.** -/
theorem specVar_eq_locVar_52s {f : V → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (χ : V → ℝ)
    {ι : Type*} (φ : ι → V) (k : ι)
    (hint : Integrable fun ω => (f ω : ℂ) * paperFT (fun t => (χ t : ℂ)) (ω - φ k) *
      conj (paperFT (fun t => (χ t : ℂ)) (ω - φ k))) :
    specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k =
      locVar f (paperFT fun t => (χ t : ℂ)) (φ k) := by
  rw [specVar_52s, specSigma_eq_conj_locCov_52s hf hf0, Complex.conj_re, re_locCov_self_52s _ _ hint]

/-! ### Lemma `lem:loc` gives `var_pos`, `loc_rowSum`, `loc_sqRowSum` -/

section LocInputs

variable {f : V → ℝ} {c C s : ℝ} {χ : V → ℝ}

omit [DecidableEq V] in
lemma integrable_f_window_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (k : V) :
    Integrable fun ω => (f ω : ℂ) * paperFT (fun t => (χ t : ℂ)) (ω - k) *
      conj (paperFT (fun t => (χ t : ℂ)) (ω - k)) := by
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  have hg := ((integrable_weight_normSq hA hAc 0).comp_sub_right k).const_mul C
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · refine ((Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable.mul ?_).mul ?_
    · exact (hAc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    · exact (Complex.continuous_conj.comp (hAc.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  · have hf0 : 0 ≤ f ω := le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow ω)
    have hfC : f ω ≤ C := by
      have h1 : (1 + ‖ω‖) ^ (-s) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
        (by linarith)
      have hC0 : 0 ≤ C := by
        have := (hlow ω).trans (hup ω)
        nlinarith [rpow_pos_of_pos (show (0 : ℝ) < 1 + ‖ω‖ by positivity) (-s)]
      nlinarith [hup ω]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf0]
    simp only [rpow_zero, one_mul]
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hfC (sq_nonneg _)

/-- `v_k = locVar f χ̂ (φ k)` under Assumption A. -/
theorem specVar_eq_locVar'_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    {ι : Type*} (φ : ι → V) (k : ι) :
    specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k =
      locVar f (paperFT fun t => (χ t : ℂ)) (φ k) :=
  specVar_eq_locVar_52s hf (fun ω => le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow ω)) χ φ k
    (integrable_f_window_52s hc hlow hup hs hf hχ hcs (φ k))

/-- **Field `var_pos`**: `v_k > 0` for every frequency. -/
theorem specVar_pos_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {ι : Type*} (φ : ι → V) (k : ι) :
    0 < specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k := by
  rw [specVar_eq_locVar'_52s hc hlow hup hs hf hχ hcs]
  obtain ⟨⟨a, b, ha, hb, hab⟩, -, -⟩ := lem_loc_taper hχ hcs hχ0 hc hlow hup hf.aestronglyMeasurable
    (M := 0) le_rfl
  have hfk : 0 < f (φ k) := lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow _)
  exact lt_of_lt_of_le (mul_pos ha hfk) (hab _).1

/-- The bounds `|r_{kℓ}| ≤ K w_-(k,ℓ)`, `|p_{kℓ}| ≤ K w_+(k,ℓ)` of Lemma `lem:loc`(b) for the spectral
covariances, with one constant `K ≥ 0`. -/
theorem spec_loc_bounds_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {ι : Type*} (φ : ι → V) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k l,
      ‖specSigma_52s (specMeasure_52s f) volume χ φ k l‖ ≤ K * (1 + ‖φ k - φ l‖) ^ (-M) *
        √(specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k *
          specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) l) ∧
      ‖specPi_52s (specMeasure_52s f) volume χ φ k l‖ ≤ K * (1 + ‖φ k + φ l‖) ^ (-M) *
        √(specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k *
          specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) l) := by
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow ω)
  obtain ⟨-, ⟨K1, hK1⟩, ⟨K2, hK2⟩⟩ := lem_loc_taper hχ hcs hχ0 hc hlow hup hf.aestronglyMeasurable hM
  refine ⟨max (max K1 K2) 0, le_max_right _ _, fun k l => ?_⟩
  rw [specVar_eq_locVar'_52s hc hlow hup hs hf hχ hcs, specVar_eq_locVar'_52s hc hlow hup hs hf hχ hcs,
    specSigma_eq_conj_locCov_52s hf hf0, specPi_eq_conj_pseudoCov_52s hf hf0, Complex.norm_conj,
    Complex.norm_conj]
  have hw1 : 0 ≤ (1 + ‖φ k - φ l‖) ^ (-M) * √(locVar f (paperFT fun t => (χ t : ℂ)) (φ k) *
      locVar f (paperFT fun t => (χ t : ℂ)) (φ l)) := mul_nonneg (rpow_nonneg (by positivity) _) (sqrt_nonneg _)
  have hw2 : 0 ≤ (1 + ‖φ k + φ l‖) ^ (-M) * √(locVar f (paperFT fun t => (χ t : ℂ)) (φ k) *
      locVar f (paperFT fun t => (χ t : ℂ)) (φ l)) := mul_nonneg (rpow_nonneg (by positivity) _) (sqrt_nonneg _)
  constructor
  · calc _ ≤ K1 * (1 + ‖φ k - φ l‖) ^ (-M) * _ := hK1 _ _
      _ = K1 * ((1 + ‖φ k - φ l‖) ^ (-M) * _) := by ring
      _ ≤ max (max K1 K2) 0 * ((1 + ‖φ k - φ l‖) ^ (-M) * _) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hw1
      _ = _ := by ring
  · calc _ ≤ K2 * (1 + ‖φ k + φ l‖) ^ (-M) * _ := hK2 _ _
      _ = K2 * ((1 + ‖φ k + φ l‖) ^ (-M) * _) := by ring
      _ ≤ max (max K1 K2) 0 * ((1 + ‖φ k + φ l‖) ^ (-M) * _) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hw2
      _ = _ := by ring

/-- **Field `loc_rowSum`** (Lemma `lem:loc` and the Schur test): bounded normalized row sums, for frequencies with
uniformly summable weights `(1+|φ(k) ∓ φ(ℓ)|)^{-M}` (e.g. a lattice with `M > d`). -/
theorem specRowSum_le_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {ι : Type*} (φ : ι → V) {M Z : ℝ} (hM : 0 ≤ M)
    (hZ : ∀ k (T : Finset ι), ∑ l ∈ T, ((1 + ‖φ k - φ l‖) ^ (-M) + (1 + ‖φ k + φ l‖) ^ (-M)) ≤ Z) :
    ∃ ρ, ∀ (T : Finset ι) k,
      specRowSum_52s (specSigma_52s (specMeasure_52s f) volume χ φ)
        (specPi_52s (specMeasure_52s f) volume χ φ) T k ≤ ρ := by
  obtain ⟨K, hK0, hK⟩ := spec_loc_bounds_52s hc hlow hup hs hf hχ hcs hχ0 φ hM
  refine ⟨K * Z, fun T k => ?_⟩
  unfold specRowSum_52s
  have hv := specVar_pos_52s hc hlow hup hs hf hχ hcs hχ0 φ
  calc _ ≤ ∑ l ∈ T, K * ((1 + ‖φ k - φ l‖) ^ (-M) + (1 + ‖φ k + φ l‖) ^ (-M)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hq : 0 < √(specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k *
            specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) l) :=
          sqrt_pos.2 (mul_pos (hv k) (hv l))
        rw [div_le_iff₀ hq]
        have h1 := (hK k l).1
        have h2 := (hK k l).2
        nlinarith
    _ = K * ∑ l ∈ T, ((1 + ‖φ k - φ l‖) ^ (-M) + (1 + ‖φ k + φ l‖) ^ (-M)) := by rw [Finset.mul_sum]
    _ ≤ K * Z := mul_le_mul_of_nonneg_left (hZ k T) hK0

/-- **Field `loc_sqRowSum`**: bounded row sums of `|r_{kℓ}|² + |p_{kℓ}|²`. -/
theorem specSqRowSum_le_52s (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : 0 ≤ s) (hf : Measurable f)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {ι : Type*} (φ : ι → V) {M Z : ℝ} (hM : 0 ≤ M)
    (hZ : ∀ k (T : Finset ι), ∑ l ∈ T, ((1 + ‖φ k - φ l‖) ^ (-M) + (1 + ‖φ k + φ l‖) ^ (-M)) ≤ Z) :
    ∃ CW, ∀ (T : Finset ι) k,
      ∑ l ∈ T, (specRSq_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k l +
        specPSq_52s (specSigma_52s (specMeasure_52s f) volume χ φ)
          (specPi_52s (specMeasure_52s f) volume χ φ) k l) ≤ CW := by
  obtain ⟨K, hK0, hK⟩ := spec_loc_bounds_52s hc hlow hup hs hf hχ hcs hχ0 φ hM
  refine ⟨K ^ 2 * Z, fun T k => ?_⟩
  have hv := specVar_pos_52s hc hlow hup hs hf hχ hcs hχ0 φ
  have hw1 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-M) ≤ 1 := fun x hx =>
    rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  calc _ ≤ ∑ l ∈ T, K ^ 2 * ((1 + ‖φ k - φ l‖) ^ (-M) + (1 + ‖φ k + φ l‖) ^ (-M)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        set v := specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) k *
          specVar_52s (specSigma_52s (specMeasure_52s f) volume χ φ) l with hvdef
        have hvp : 0 < v := mul_pos (hv k) (hv l)
        have hsq : √v ^ 2 = v := sq_sqrt hvp.le
        set a := (1 + ‖φ k - φ l‖) ^ (-M)
        set b := (1 + ‖φ k + φ l‖) ^ (-M)
        have ha0 : 0 ≤ a := rpow_nonneg (by positivity) _
        have hb0 : 0 ≤ b := rpow_nonneg (by positivity) _
        have ha1 : a ≤ 1 := hw1 _ (norm_nonneg _)
        have hb1 : b ≤ 1 := hw1 _ (norm_nonneg _)
        have h1 : ‖specSigma_52s (specMeasure_52s f) volume χ φ k l‖ ^ 2 ≤ (K * a) ^ 2 * v := by
          rw [← hsq, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (by have := (hK k l).1; linarith) 2
        have h2 : ‖specPi_52s (specMeasure_52s f) volume χ φ k l‖ ^ 2 ≤ (K * b) ^ 2 * v := by
          rw [← hsq, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (by have := (hK k l).2; linarith) 2
        unfold specRSq_52s specPSq_52s
        rw [← hvdef, ← add_div, div_le_iff₀ hvp]
        have : (K * a) ^ 2 + (K * b) ^ 2 ≤ K ^ 2 * (a + b) := by
          have : a ^ 2 ≤ a := by nlinarith
          have : b ^ 2 ≤ b := by nlinarith
          nlinarith [sq_nonneg K]
        nlinarith
    _ = K ^ 2 * ∑ l ∈ T, ((1 + ‖φ k - φ l‖) ^ (-M) + (1 + ‖φ k + φ l‖) ^ (-M)) := by rw [Finset.mul_sum]
    _ ≤ K ^ 2 * Z := mul_le_mul_of_nonneg_left (hZ k T) (sq_nonneg K)

end LocInputs

end GaussianLean.ContPathR52s
