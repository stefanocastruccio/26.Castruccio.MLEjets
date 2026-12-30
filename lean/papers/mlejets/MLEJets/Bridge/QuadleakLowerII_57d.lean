import Mathlib
import MLEJets.Bridge.QuadleakLowerCube_57d
import MLEJets.Bridge.QuadleakIIContPath_53i

/-!
# `lem:quadleak` (II), lower bound on the concrete field

* `DesignII.condVar_eq_57d`: `E(|E_k|² | Y) = h^{2d}Σ_j Var(g(T_j))`, exact;
* `integral_var_cell_57d`: `E Var(g(T_j)) = ∫ (E|χ(T)e_{k-ω}(T)|² - |E χ(T)e_{k-ω}(T)|²) dF(ω)` (spectral
  representation);
* `exists_good_cells_57d`: at least `ch^{-d}` cubes on which `χ` has one sign and `|χ| ≥ ½|χ(t₀)|`;
* **`quadleakII_lower_57d`**: `e_k² ≥ c h^d {min(1, h²|k|²) + h^{2β-d}}` for `2 ≤ |k| ≤ 1/(2h)`, `h` small.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Real Metric Set
open scoped Topology ComplexConjugate InnerProductSpace ENNReal

namespace MLEJets.QuadleakR57d

open GaussianLean GaussianLean.ContPathR52s MLEJets.ContPathBridgeR53b MLEJets.QuadCoupR53e
open MLEJets.StratInfoR53i AsymptoticStats.RandomDesign

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [DecidableEq E]
  {ν : Measure E} [IsFiniteMeasureOnCompacts ν] {χ : E → ℝ} {J : Type*} [Fintype J]
  {cell : J → Set E} {U : J → Measure E} [∀ j, IsProbabilityMeasure (U j)] {vol r L M : ℝ}

/-- Conditional variance of design (II), exact. -/
lemma condVar_eq_57d (hD : DesignII ν χ cell U vol r L M) {h : E → ℂ} (hh : Continuous h) :
    ∫ θ, ‖(vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * h (θ j) - ∫ x, (χ x : ℂ) * h x ∂ν‖ ^ 2 ∂(Measure.pi U) =
      vol ^ 2 * ∑ j, (∫ x, ‖(χ x : ℂ) * h x‖ ^ 2 ∂U j - ‖∫ x, (χ x : ℂ) * h x ∂U j‖ ^ 2) := by
  have hpt : ∀ θ : J → E, (vol : ℂ) * ∑ j, (χ (θ j) : ℂ) * h (θ j) - ∫ x, (χ x : ℂ) * h x ∂ν =
      ∑ j, (vol : ℂ) * ((χ (θ j) : ℂ) * h (θ j) - ∫ x, (χ x : ℂ) * h x ∂U j) := by
    intro θ
    rw [← hD.sum_integral_U hh, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hpt]
  have hZ : ∀ j, MemLp (fun x => (vol : ℂ) * ((χ x : ℂ) * h x - ∫ x, (χ x : ℂ) * h x ∂U j)) 2 (U j) :=
    fun j => ((hD.memLp_g hh j).sub (memLp_const _)).const_mul _
  rw [integral_normSq_sum_pi U (fun j x => (vol : ℂ) * ((χ x : ℂ) * h x - ∫ x, (χ x : ℂ) * h x ∂U j)) hZ
    fun j => by
      rw [integral_const_mul, integral_sub ((hD.memLp_g hh j).integrable le_rfl) (integrable_const _),
        integral_const]; simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [norm_mul (vol : ℂ), mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, integral_normSq_sub_mean (U j) (hD.memLp_g hh j)]

variable {μ : Measure E} [IsFiniteMeasure μ] {Y : E → (E → ℝ) → ℝ}

/-- `E|∫ χ e_{-ik·t}Y dU|² = ∫ |∫ χ(t)e^{-i(k-ω)·t}dU(t)|² dF(ω)` for any finite law `U`. -/
lemma integral_normSq_pathX_57d (hY : IsContMod μ Y) (hsymm : μ.map Neg.neg = μ) (U : Measure E) [SFinite U]
    (hχ : Integrable χ U) (k : E) :
    ∫ ω, ‖pathX U Y χ k ω‖ ^ 2 ∂(gaussianField μ) = ∫ ω, ‖∫ x, (χ x : ℂ) * ew (k - ω) x ∂U‖ ^ 2 ∂μ := by
  have hae := pathIntegral_ae_eq_fourierCoeff_of_continuous μ U hY.cont hY.meas hY.mod hχ k
  have h3 := covCoeff_eq μ (ν := U) hsymm hχ k k
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  refine Eq.trans ?_ (h3.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [hae] with ω h
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← h]; rfl
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl

/-- Integrability of `ω ↦ |∫ χ(t)e^{-i(k-ω)·t}dU(t)|²`. -/
lemma integrable_specSq_57d (U : Measure E) [IsProbabilityMeasure U] (hχc : Continuous χ) {M : ℝ}
    (hM : ∀ x, |χ x| ≤ M) (k : E) : Integrable (fun ω => ‖∫ x, (χ x : ℂ) * ew (k - ω) x ∂U‖ ^ 2) μ := by
  have hm : Measurable fun ω : E => ∫ x, (χ x : ℂ) * ew (k - ω) x ∂U := by
    have : StronglyMeasurable (Function.uncurry fun (ω : E) (x : E) => (χ x : ℂ) * ew (k - ω) x) := by
      refine Continuous.stronglyMeasurable ?_
      unfold ew
      fun_prop
    exact this.integral_prod_right.measurable
  refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have := norm_integral_le_of_norm_le_const (μ := U) (C := M) (f := fun x => (χ x : ℂ) * ew (k - ω) x)
      (Eventually.of_forall fun x => by rw [norm_mul, norm_ew, mul_one, Complex.norm_real]; exact hM x)
  simpa using this

lemma integrable_var_spec_57d (U : Measure E) [IsProbabilityMeasure U] (hχc : Continuous χ) {M : ℝ}
    (hM : ∀ x, |χ x| ≤ M) (k : E) : Integrable (fun ω => ∫ x, ‖(χ x : ℂ) * ew (k - ω) x‖ ^ 2 ∂U -
      ‖∫ x, (χ x : ℂ) * ew (k - ω) x ∂U‖ ^ 2) μ := by
  have e3 : ∀ ω, ∫ x, ‖(χ x : ℂ) * ew (k - ω) x‖ ^ 2 ∂U = ∫ x, χ x ^ 2 ∂U := fun ω => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, norm_ew, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [e3]
  exact (integrable_const _).sub (integrable_specSq_57d U hχc hM k)

/-- **Spectral representation of the mean conditional variance in one cell**, with integrability. -/
lemma integral_var_cell_57d (hY : IsContMod μ Y) (hsymm : μ.map Neg.neg = μ) (U : Measure E)
    [IsProbabilityMeasure U] (hχc : Continuous χ) {M : ℝ} (hM : ∀ x, |χ x| ≤ M) (k : E) :
    Integrable (fun ω => ∫ x, ‖(χ x : ℂ) * (ew k x * (Y x ω : ℂ))‖ ^ 2 ∂U -
        ‖∫ x, (χ x : ℂ) * (ew k x * (Y x ω : ℂ)) ∂U‖ ^ 2) (gaussianField μ) ∧
    ∫ ω, (∫ x, ‖(χ x : ℂ) * (ew k x * (Y x ω : ℂ))‖ ^ 2 ∂U -
        ‖∫ x, (χ x : ℂ) * (ew k x * (Y x ω : ℂ)) ∂U‖ ^ 2) ∂(gaussianField μ) =
      ∫ ω, (∫ x, ‖(χ x : ℂ) * ew (k - ω) x‖ ^ 2 ∂U - ‖∫ x, (χ x : ℂ) * ew (k - ω) x ∂U‖ ^ 2) ∂μ ∧
    Integrable (fun ω => ∫ x, ‖(χ x : ℂ) * ew (k - ω) x‖ ^ 2 ∂U - ‖∫ x, (χ x : ℂ) * ew (k - ω) x ∂U‖ ^ 2) μ := by
  have hχi : Integrable χ U := Integrable.of_bound hχc.aestronglyMeasurable M (Eventually.of_forall hM)
  have hχ2 : Integrable (fun x => χ x ^ 2) U := Integrable.of_bound (hχc.pow 2).aestronglyMeasurable (M ^ 2)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
  have hw := hY.integral_weight (ν := U) hχ2 (hχc.pow 2).measurable
  have hG := (hY.gaussC_pathX (ν := U) hχi k).integrable_normSq
  have e1 : ∀ ω, ∫ x, ‖(χ x : ℂ) * (ew k x * (Y x ω : ℂ))‖ ^ 2 ∂U = ∫ x, χ x ^ 2 * Y x ω ^ 2 ∂U := fun ω => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, norm_ew, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have e2 : ∀ ω, ∫ x, (χ x : ℂ) * (ew k x * (Y x ω : ℂ)) ∂U = pathX U Y χ k ω := fun ω => by
    simp only [pathX, mul_assoc]
  simp_rw [e1, e2]
  rw [← and_assoc]
  refine ⟨⟨hw.1.sub hG, ?_⟩, ?_⟩
  swap
  · exact integrable_var_spec_57d U hχc hM k
  rw [integral_sub hw.1 hG, hw.2, integral_normSq_pathX_57d hY hsymm U hχi k]
  have e3 : ∀ ω, ∫ x, ‖(χ x : ℂ) * ew (k - ω) x‖ ^ 2 ∂U = ∫ x, χ x ^ 2 ∂U := fun ω => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, norm_ew, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [e3]
  have hint := integrable_specSq_57d (μ := μ) U hχc hM k
  rw [integral_sub (integrable_const _) hint, integral_const, spectralCov]
  simp [mul_comm]

end General

section Cells

variable {d : ℕ}

/-- **Enough good cubes**: there are `V₀, s, h₀ > 0` such that for `0 < h < h₀` a set `S` of cubes `Q_j ⊆ D` with
`#S·h^d ≥ V₀` has `χ(x)χ(y) ≥ s²` for `x, y` in one cube of `S`. -/
theorem exists_good_cells_57d {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχc : Continuous χ) (hχ0 : ∃ t, χ t ≠ 0)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D) :
    ∃ V₀ s h₀ : ℝ, 0 < V₀ ∧ 0 < s ∧ 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ →
      ∃ S : Finset ↥(cellsF_53i D h), V₀ ≤ (S.card : ℝ) * h ^ d ∧
        ∀ j ∈ S, ∀ x ∈ cube h j.1, ∀ y ∈ cube h j.1, s ^ 2 ≤ χ x * χ y := by
  classical
  obtain ⟨t₀, ht₀⟩ := hχ0
  set m := |χ t₀| with hm
  have hm0 : 0 < m := abs_pos.2 ht₀
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.continuousAt_iff.1 hχc.continuousAt (m / 2) (by positivity)
  have ht₀D : t₀ ∈ interior D := hsupp (subset_tsupport χ (Function.mem_support.2 ht₀))
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.isOpen_iff.1 isOpen_interior t₀ ht₀D
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hpos : ∀ x ∈ ball t₀ r, ∀ y ∈ ball t₀ r, (m / 2) ^ 2 ≤ χ x * χ y := by
    intro x hx y hy
    have h1 := hr₁' ((mem_ball.1 hx).trans_le (min_le_left _ _))
    have h2 := hr₁' ((mem_ball.1 hy).trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h1 h2
    rcases lt_or_gt_of_ne ht₀ with h | h
    · have : m = -χ t₀ := abs_of_neg h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    · have : m = χ t₀ := abs_of_pos h
      nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hVpos : 0 < volume (ball t₀ (r / 2)) := measure_ball_pos _ _ (by positivity)
  have hVfin : volume (ball t₀ (r / 2)) ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(volume (ball t₀ (r / 2))).toReal, m / 2, r / 2 / (Real.sqrt d + 1), ENNReal.toReal_pos hVpos.ne' hVfin,
    by positivity, by positivity, fun h hh hh0 => ?_⟩
  have hsd : Real.sqrt d * h < r / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hh0
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  refine ⟨Finset.univ.filter fun j => cube h j.1 ⊆ ball t₀ r, ?_, fun j hj x hx y hy => ?_⟩
  swap
  · have := (Finset.mem_filter.1 hj).2
    exact hpos x (this hx) y (this hy)
  set S := (Finset.univ : Finset ↥(cellsF_53i D h)).filter fun j => cube h j.1 ⊆ ball t₀ r
  have hcov : ball t₀ (r / 2) ⊆ ⋃ j ∈ S, cube h j.1 := by
    intro t ht
    have hc : cube h (fun i => ⌊t i / h⌋) ⊆ ball t₀ r := fun x hx => by
      have h1 := dist_le_of_mem_cube hh hx (mem_cube_floor hh t)
      have h2 := mem_ball.1 ht
      exact mem_ball.2 (by linarith [dist_triangle x t t₀])
    have hcD : cube h (fun i => ⌊t i / h⌋) ⊆ D := hc.trans
      ((ball_subset_ball (min_le_right _ _)).trans (hr₂'.trans interior_subset))
    exact mem_iUnion₂.2 ⟨⟨_, (mem_cellsF_53i hDb hh).2 hcD⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩,
      mem_cube_floor hh t⟩
  have hle : volume (ball t₀ (r / 2)) ≤ S.card * ENNReal.ofReal (h ^ d) := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [volume_cube_53i hh, Finset.sum_const, nsmul_eq_mul]
    exact le_rfl
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this

end Cells

section Spectral

variable {d : ℕ}

/-- **The spectral integral**: if `f ≥ c₁(1+|ω|)^{-2β}`, then for `h` small and `κ₀ ≤ |k| ≤ 1/(2h)` (`κ₀ > 0`),
`∫ min(1, h²|k-ω|²) dF ≥ c {min(1, h²|k|²) + h^{2β-d}}`. -/
theorem spectral_lower_57d {f : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)] (hfm : Measurable f) {c₁ β : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 ≤ β) (hf : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ c > 0, ∀ h, 0 < h → h ≤ 1 → ∀ k : Freq d, κ₀ ≤ ‖k‖ → ‖k‖ ≤ 1 / (2 * h) →
      c * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ (2 * β - d)) ≤
        ∫ ω, min 1 (h ^ 2 * ‖k - ω‖ ^ 2) ∂(specMeasure_52s f) := by
  set F := specMeasure_52s f
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hf ω)
  -- `F(A) ≥ a |A|` when `f ≥ a` on `A`
  have hFlow : ∀ (A : Set (Freq d)) (a : ℝ), MeasurableSet A → 0 ≤ a → volume A ≠ ⊤ → (∀ ω ∈ A, a ≤ f ω) →
      a * (volume A).toReal ≤ F.real A := fun A a hA ha hAfin hfa => by
    have h1 : ENNReal.ofReal a * volume A ≤ F A := by
      rw [show F A = ∫⁻ ω in A, ((f ω).toNNReal : ℝ≥0∞) from withDensity_apply _ hA, ← setLIntegral_const]
      exact setLIntegral_mono' hA fun ω hω => ENNReal.ofReal_le_ofReal (hfa ω hω)
    have := ENNReal.toReal_mono (measure_ne_top F A) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at this
  set v := (volume (ball (0 : Freq d) 1)).toReal
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set r₀ := min 1 (κ₀ / 2)
  have hr₀ : 0 < r₀ := lt_min one_pos (by positivity)
  set A₀ : Set (Freq d) := ball 0 r₀
  set v₀ := (volume (ball (0 : Freq d) r₀)).toReal
  have hv₀ : 0 < v₀ := ENNReal.toReal_pos (measure_ball_pos _ _ hr₀).ne' measure_ball_lt_top.ne
  have hA₀ : c₁ * 2 ^ (-(2 * β)) * v₀ ≤ F.real A₀ := hFlow _ _ measurableSet_ball (by positivity)
    measure_ball_lt_top.ne fun ω hω => (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity)
      (by have := (mem_ball_zero_iff.1 hω).trans_le (min_le_left _ _); linarith) (by linarith)) hc₁.le).trans (hf ω)
  set c := min (c₁ * 2 ^ (-(2 * β)) * v₀ / 8) (c₁ * 3 ^ (-(2 * β)) * v / 8)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc, fun h hh hh1 k hk1 hk2 => ?_⟩
  set A₁ : Set (Freq d) := closedBall 0 (2 / h) \ ball 0 (1 / h)
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · exfalso; have : ‖k‖ = 0 := by rw [Subsingleton.elim k 0, norm_zero]
      linarith
    · exact h0
  have hgi : Integrable (fun ω : Freq d => min 1 (h ^ 2 * ‖k - ω‖ ^ 2)) F :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (by positivity))]; exact min_le_left _ _)
  have hg0 : ∀ ω : Freq d, 0 ≤ min 1 (h ^ 2 * ‖k - ω‖ ^ 2) := fun ω => le_min zero_le_one (by positivity)
  have hres : ∀ (A : Set (Freq d)) (a : ℝ), MeasurableSet A → (∀ ω ∈ A, a ≤ min 1 (h ^ 2 * ‖k - ω‖ ^ 2)) →
      a * F.real A ≤ ∫ ω, min 1 (h ^ 2 * ‖k - ω‖ ^ 2) ∂F := fun A a hA ha => by
    calc a * F.real A = ∫ _ω in A, a ∂F := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, min 1 (h ^ 2 * ‖k - ω‖ ^ 2) ∂F :=
          setIntegral_mono_on (integrable_const _).integrableOn hgi.integrableOn hA ha
      _ ≤ _ := setIntegral_le_integral hgi (Eventually.of_forall hg0)
  have hh2 : 1 / (2 * h) = 1 / h - 1 / (2 * h) := by field_simp; ring
  -- low frequencies
  have hm0 : 0 ≤ min 1 (h ^ 2 * ‖k‖ ^ 2) := le_min zero_le_one (by positivity)
  have h1 := hres A₀ (min 1 (h ^ 2 * ‖k‖ ^ 2) / 4) measurableSet_ball fun ω hω => by
    have hω1 : ‖ω‖ < κ₀ / 2 := (mem_ball_zero_iff.1 hω).trans_le (min_le_right _ _)
    have hx : ‖k‖ / 2 ≤ ‖k - ω‖ := by linarith [norm_sub_norm_le k ω]
    have hx2 : (‖k‖ / 2) ^ 2 ≤ ‖k - ω‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    refine le_min (by linarith [min_le_left 1 (h ^ 2 * ‖k‖ ^ 2)]) ?_
    have := min_le_right 1 (h ^ 2 * ‖k‖ ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg h)]
  -- high frequencies
  have h2 := hres A₁ (1 / 4) (measurableSet_closedBall.diff measurableSet_ball) fun ω hω => by
    have hω1 : 1 / h ≤ ‖ω‖ := by
      have := hω.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
    have hx : 1 / (2 * h) ≤ ‖k - ω‖ := by
      have := norm_sub_norm_le ω k
      rw [norm_sub_rev] at this
      linarith
    have hx2 : (1 / (2 * h)) ^ 2 ≤ ‖k - ω‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    refine le_min (by norm_num) ?_
    calc (1 : ℝ) / 4 = h ^ 2 * (1 / (2 * h)) ^ 2 := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hx2 (sq_nonneg h)
  have hfr : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  haveI : Nontrivial (Freq d) := ⟨⟨k, 0, fun h0 => by rw [h0, norm_zero] at hk1; linarith⟩⟩
  have hvc : (volume (closedBall (0 : Freq d) (2 / h))).toReal = (2 / h) ^ d * v := by
    rw [Measure.addHaar_closedBall _ _ (by positivity), hfr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hvb : (volume (ball (0 : Freq d) (1 / h))).toReal = (1 / h) ^ d * v := by
    rw [Measure.addHaar_ball _ _ (by positivity), hfr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hvA : v * h ^ (-(d : ℝ)) ≤ (volume A₁).toReal := by
    have e : (volume A₁).toReal = (2 / h) ^ d * v - (1 / h) ^ d * v := by
      rw [← hvc, ← hvb]
      refine measureReal_diff (μ := volume) (s₁ := closedBall (0 : Freq d) (2 / h)) (s₂ := ball (0 : Freq d) (1 / h)) ?_ measurableSet_ball ?_
      · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by gcongr; norm_num))
      · exact measure_closedBall_lt_top.ne
    have e2 : (2 / h) ^ d = 2 ^ d * (1 / h) ^ d := by rw [← mul_pow]; ring
    have e3 : h ^ (-(d : ℝ)) = (1 / h) ^ d := by rw [rpow_neg hh.le, rpow_natCast, one_div, inv_pow]
    have e4 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    have e5 : 0 < (1 / h) ^ d := by positivity
    rw [e, e2, e3]
    nlinarith [mul_pos e5 hv]
  have hA₁ : c₁ * (3 / h) ^ (-(2 * β)) * (volume A₁).toReal ≤ F.real A₁ :=
    hFlow _ _ (measurableSet_closedBall.diff measurableSet_ball) (by positivity)
      ((measure_mono diff_subset).trans_lt measure_closedBall_lt_top).ne fun ω hω => by
        have hω1 : ‖ω‖ ≤ 2 / h := mem_closedBall_zero_iff.1 hω.1
        have h3 : 1 + ‖ω‖ ≤ 3 / h := by
          have : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
          calc 1 + ‖ω‖ ≤ 1 / h + 2 / h := by linarith
            _ = 3 / h := by ring
        exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)) hc₁.le).trans (hf ω)
  have h3 : c₁ * 3 ^ (-(2 * β)) * v * h ^ (2 * β - d) ≤ F.real A₁ := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hvA (by positivity)).trans hA₁)
    rw [div_rpow (by norm_num) hh.le, sub_eq_add_neg, rpow_add hh, rpow_neg hh.le (2 * β)]
    have : 0 < h ^ (2 * β) := by positivity
    field_simp
  have hp : 0 ≤ h ^ (2 * β - d) := by positivity
  have k1 : c * min 1 (h ^ 2 * ‖k‖ ^ 2) ≤ min 1 (h ^ 2 * ‖k‖ ^ 2) / 4 * F.real A₀ / 2 := by
    have : c ≤ c₁ * 2 ^ (-(2 * β)) * v₀ / 8 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_left hA₀ hm0, mul_le_mul_of_nonneg_left this hm0]
  have k2 : c * h ^ (2 * β - d) ≤ 1 / 4 * F.real A₁ / 2 := by
    have : c ≤ c₁ * 3 ^ (-(2 * β)) * v / 8 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right this hp]
  linarith

end Spectral

section Main

variable {d : ℕ}

/-- **`lem:quadleak` (II), lower bound**: `e_k² ≥ c h^d{min(1, h²|k|²) + h^{2β-d}}` for `κ₀ ≤ |k| ≤ 1/(2h)` and `h` small
(`κ₀ > 0` fixed; `κ₀ = 2` in the lemma, `κ₀ = K₀` in `prop:quad`(d)),
`e_k² = E|E_k|²` over field and stratified design. -/
theorem quadleakII_lower_57d {f χ : Freq d → ℝ} [IsFiniteMeasure (specMeasure_52s f)] (hfm : Measurable f)
    {c₁ β : ℝ} (hc₁ : 0 < c₁) (hβ : 0 ≤ β) (hf : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω)
    (heven : ∀ ω, f (-ω) = f ω) (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ c > 0, ∃ h₀ > 0, ∀ {ι : Type} (hs : ι → ℝ) (i : ι), 0 < hs i → hs i < h₀ →
      ∀ k : Freq d, κ₀ ≤ ‖k‖ → ‖k‖ ≤ 1 / (2 * hs i) →
        c * hs i ^ d * (min 1 (hs i ^ 2 * ‖k‖ ^ 2) + hs i ^ (2 * β - d)) ≤
          ∫ ω, ‖quadErrII_53i (D := D) (hs := hs) i Y' χ k ω‖ ^ 2
            ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) := by
  classical
  have hY := isContMod_53e hYcont hm hmod
  set F := specMeasure_52s f with hF
  have hsymm := map_neg_specMeasure_52s heven
  have hχc : Continuous χ := hχ.smooth.continuous
  obtain ⟨Lc, Mc, h₁, hLc, hh₁, hDII⟩ := designII_cellsF_53i hχ hDb hsupp
  have hMc : ∀ x, |χ x| ≤ Mc := (hDII (h₁ / 2) (by positivity) (by linarith)).bdd
  obtain ⟨V₀, s, h₂, hV₀, hs0, hh₂, hcells⟩ := exists_good_cells_57d hχc hχ0 hDb hsupp
  obtain ⟨c, hc, hspec⟩ := spectral_lower_57d hfm hc₁ hβ hf hκ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, 1, one_pos, fun hs i _ _ k hk _ => ?_⟩
    exfalso; have : ‖k‖ = 0 := by rw [Subsingleton.elim k 0, norm_zero]
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨V₀ * s ^ 2 * (47 / 1200 / d / 4) * c, by positivity, min (min h₁ h₂) 1, by positivity, ?_⟩
  intro ι hs i hh hi k hk1 hk2
  set h := hs i with hhdef
  have hi1 : h < h₁ := hi.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hi2 : h < h₂ := hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hi3 : h ≤ 1 := (hi.trans_le (min_le_right _ _)).le
  have hDh := hDII h hh hi1
  obtain ⟨S, hS, hSs⟩ := hcells h hh hi2
  -- `e_k²` as an iterated integral
  have hI := integrable_quadErrII_sq_53i (D := D) (hs := hs) i hMc hχc hχ.compact hYcont hm hmod k
  have hGm : Measurable (Function.uncurry fun (ω : Freq d → ℝ) (θ : ↥(cellsF_53i D (hs i)) → Freq d) =>
      ‖quadCoeffII (hs i ^ d) Y' χ k ω θ - pathX volume Y' χ k ω‖ ^ 2) :=
    (measurable_quadErr_uncurryII_53i hYcont hm hχc.measurable _ k).norm.pow_const 2
  have e1 := integral_prod_eval_53i (f := f) D hs i hGm hI
  set U : ↥(cellsF_53i D (hs i)) → Measure (Freq d) := fun j => cubeU_53i (hs i) j.1 with hU
  set W : ↥(cellsF_53i D (hs i)) → (Freq d → ℝ) → ℝ := fun j ω =>
    ∫ x, ‖(χ x : ℂ) * (ew k x * (Y' x ω : ℂ))‖ ^ 2 ∂U j - ‖∫ x, (χ x : ℂ) * (ew k x * (Y' x ω : ℂ)) ∂U j‖ ^ 2
  have hct : ∀ ω, Continuous fun t => ew k t * (Y' t ω : ℂ) := fun ω =>
    (continuous_ew k).mul (Complex.continuous_ofReal.comp (hYcont ω))
  have e2 : ∀ ω, ∫ θ, ‖quadCoeffII (hs i ^ d) Y' χ k ω θ - pathX volume Y' χ k ω‖ ^ 2 ∂(Measure.pi U) =
      (hs i ^ d) ^ 2 * ∑ j, W j ω := fun ω => by
    have := condVar_eq_57d hDh (h := fun t => ew k t * (Y' t ω : ℂ)) (hct ω)
    refine Eq.trans ?_ this
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [quadCoeffII, pathX, mul_assoc]
    rfl
  have hW := fun j => integral_var_cell_57d hY hsymm (U j) hχc hMc k
  -- one good cell
  have hcell : ∀ j ∈ S, s ^ 2 * (47 / 1200 / d / 4) * (c * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ (2 * β - d))) ≤
      ∫ ω, W j ω ∂(gaussianField F) := fun j hj => by
    rw [(hW j).2.1]
    have hae : ∀ᵐ x ∂U j, x ∈ cube h j.1 := ae_cubeU_mem_53i hh j.1
    have hpt : ∀ ω, s ^ 2 * (47 / 1200 / d / 4) * min 1 (h ^ 2 * ‖k - ω‖ ^ 2) ≤
        ∫ x, ‖(χ x : ℂ) * ew (k - ω) x‖ ^ 2 ∂U j - ‖∫ x, (χ x : ℂ) * ew (k - ω) x ∂U j‖ ^ 2 := fun ω => by
      refine le_trans ?_ (var_taper_lower_57d (U j) hχc.measurable (continuous_ew (k - ω)).measurable
        (norm_ew (k - ω)) hMc (s := s) (hae.mono fun y hy => hae.mono fun x hx => hSs j hj x hx y hy))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
      linarith [norm_integral_ew_cube_le_57d hd hh j.1 (k - ω)]
    refine (mul_le_mul_of_nonneg_left (hspec h hh hi3 k hk1 hk2) (by positivity)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) ?_ (Eventually.of_forall hpt)
    · exact mul_nonneg (by positivity) (le_min zero_le_one (by positivity))
    · exact (hW j).2.2
  have hW0 : ∀ j, 0 ≤ ∫ ω, W j ω ∂(gaussianField F) := fun j => integral_nonneg fun ω => by
    simp only [W]
    have := integral_normSq_sub_mean (U j) (hDh.memLp_g (h := fun t => ew k t * (Y' t ω : ℂ)) (hct ω) j (p := 2))
    exact (integral_nonneg fun _ => sq_nonneg _).trans_eq this
  have e3 : ∫ ω, ‖quadErrII_53i (D := D) (hs := hs) i Y' χ k ω‖ ^ 2
      ∂((gaussianField (specMeasure_52s f)).prod (stratLaw_53i D hs)) =
      (h ^ d) ^ 2 * ∑ j, ∫ ω, W j ω ∂(gaussianField F) := by
    refine Eq.trans ?_ (e1.trans ?_)
    · rfl
    · refine (integral_congr_ae (Eventually.of_forall e2)).trans ?_
      rw [integral_const_mul, integral_finsetSum _ fun j _ => (hW j).1]
  rw [e3]
  set X := s ^ 2 * (47 / 1200 / d / 4) * (c * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ (2 * β - d)))
  have hX0 : 0 ≤ X := by
    have : 0 ≤ min 1 (h ^ 2 * ‖k‖ ^ 2) := le_min zero_le_one (by positivity)
    positivity
  have hsum : (S.card : ℝ) * X ≤ ∑ j, ∫ ω, W j ω ∂(gaussianField F) := by
    calc (S.card : ℝ) * X = ∑ _j ∈ S, X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, ∫ ω, W j ω ∂(gaussianField F) := Finset.sum_le_sum hcell
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hW0 j
  have hhd : 0 < h ^ d := pow_pos hh d
  calc V₀ * s ^ 2 * (47 / 1200 / d / 4) * c * h ^ d * (min 1 (h ^ 2 * ‖k‖ ^ 2) + h ^ (2 * β - d))
      = h ^ d * (V₀ * X) := by simp only [X]; ring
    _ ≤ h ^ d * ((S.card : ℝ) * h ^ d * X) := by gcongr
    _ = (h ^ d) ^ 2 * ((S.card : ℝ) * X) := by ring
    _ ≤ _ := by gcongr

end Main

end MLEJets.QuadleakR57d
