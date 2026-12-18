import Mathlib
import AsymptoticStats.Rates.DeltaMethod

/-!
# `prop:quad`(a): the limit of the quadrature estimator (class 2)

Paper: `part1.tex`, Proposition `prop:quad`(a) and its proof.

* `quad_a_slutsky`: Theorem 3 of Castruccio (2026) for the continuous-path estimator,
  `D_N^{1/2}(μ̂_N - μ) ⇒ Z` (named hypothesis `hThm3`), and the conclusion of Lemma `lem:quadcoup`,
  `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability (named hypothesis `hcoup`), give `D_N^{1/2}(μ̂^T_N - μ) ⇒ Z` (Slutsky).
* **`quad_a_limit`**: the delta method in the coordinates `ϑ = (τ, θ)`, `τ = log μ₀`, `θ_j = μ_j/μ₀`, with the
  heterogeneous normalization `D_N^{1/2}`: if `D_{N,jj} → ∞` and `D_{N,jj}/D_{N,00} → 0` for `j ≥ 1` (true as
  `γ_j > 0`), then `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹ Z`, jointly. The proof is the paper's: coordinatewise,
  `D_{N,jj}^{1/2}(ϑ̂^T_j - ϑ_j) = D_{N,jj}^{1/2}(μ̂^T_{N,j} - μ_j)/μ₀ + o_P(1)`.
* `quad_a_law`: if `Z ~ N(0, μ₀² κ_χ G⁻¹)` then `μ₀⁻¹ Z ~ N(0, κ_χ G⁻¹)`.
* `quad_a_conditional`: "also conditionally on the design": on a product space (design × field), if
  `W_N → 0` in probability then `P(‖W_N‖ ≥ ε | T) → 0` in probability over the design (Markov on the expectation,
  Tonelli).
-/

open MeasureTheory Filter Topology ProbabilityTheory Matrix
open scoped ENNReal
open GaussianLean AsymptoticStats

namespace MLEJets.Quad

section Coord

variable {n : Type*} [Fintype n]

lemma euclid_norm_le_sum_abs (x : EuclideanSpace ℝ n) : ‖x‖ ≤ ∑ j, |x j| := by
  rw [EuclideanSpace.norm_eq]
  have hs : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |x j|)
    (fun j _ => abs_nonneg _)
  rw [Real.sqrt_le_left hs]
  simpa [Real.norm_eq_abs, sq_abs] using this

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
  {l : Filter ι}

lemma isLittleOP_finset_sum {κ : Type*} (s : Finset κ) {f : κ → ∀ i, Ω i → ℝ}
    (hf : ∀ j ∈ s, IsLittleOP P l (f j) 1) : IsLittleOP P l (fun i ω => ∑ j ∈ s, f j i ω) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isLittleOP_zero (P := P) (l := l) (E := ℝ) (r := 1))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A random vector of `EuclideanSpace` is `o_P(1)` as soon as every coordinate is. -/
theorem isLittleOP_of_coord {X : ∀ i, Ω i → EuclideanSpace ℝ n}
    (h : ∀ j, IsLittleOP P l (fun i ω => X i ω j) 1) : IsLittleOP P l X 1 := by
  have hs := isLittleOP_finset_sum (P := P) (l := l) Finset.univ (f := fun j i ω => |X i ω j|)
    (fun j _ => (h j).of_norm_le 1 (Eventually.of_forall fun i ω => by simp))
  refine hs.of_norm_le 1 (Eventually.of_forall fun i ω => ?_)
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
  exact euclid_norm_le_sum_abs _

end Coord

/-- The normalization `x ↦ D^{1/2} x`, `D = diag(D_j)`. -/
noncomputable def sqrtDiag {n : Type*} [Fintype n] [DecidableEq n] (D : n → ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j => Real.sqrt (D j))

@[simp] lemma sqrtDiag_apply {n : Type*} [Fintype n] [DecidableEq n] (D : n → ℝ)
    (x : EuclideanSpace ℝ n) (j : n) : sqrtDiag D x j = Real.sqrt (D j) * x j := by
  show (WithLp.ofLp (sqrtDiag D x)) j = _
  rw [sqrtDiag, ofLp_toEuclideanCLM, mulVec_diagonal]

/-- The coordinates `ϑ = (τ, θ)`: `τ = log μ₀`, `θ_j = μ_j/μ₀` (`j ≥ 1`). -/
noncomputable def vartheta {q : ℕ} (x : EuclideanSpace ℝ (Fin (q + 1))) : EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2 fun j => if j = 0 then Real.log (x 0) else x j / x 0

lemma vartheta_apply {q : ℕ} (x : EuclideanSpace ℝ (Fin (q + 1))) (j : Fin (q + 1)) :
    vartheta x j = if j = 0 then Real.log (x 0) else x j / x 0 := rfl

lemma measurable_coord {n : Type*} [Fintype n] (j : n) :
    Measurable fun x : EuclideanSpace ℝ n => x j :=
  (PiLp.continuous_apply 2 _ j).measurable

lemma measurable_vartheta {q : ℕ} : Measurable (vartheta (q := q)) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
  by_cases hj : j = 0
  · simp only [hj, ite_true]; exact (measurable_coord 0).log
  · simp only [hj, ite_false]; exact (measurable_coord j).div (measurable_coord 0)

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Slutsky step of `prop:quad`(a).** Theorem 3 of Castruccio (2026) for the continuous-path estimator (`hThm3`) and
the coupling conclusion of Lemma `lem:quadcoup` (`hcoup`) give the same limit for the quadrature estimator. -/
theorem quad_a_slutsky [l.IsCountablyGenerated] {n : Type*} [Fintype n] [DecidableEq n]
    {μT μhat : ∀ i, Ω i → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {D : ι → n → ℝ}
    {Z : Ω' → EuclideanSpace ℝ n}
    (hThm3 : TendstoInDistribution (fun i ω => sqrtDiag (D i) (μhat i ω - μ)) l Z P P')
    (hcoup : TendstoInProb P l (fun i ω => sqrtDiag (D i) (μT i ω - μhat i ω)) 0)
    (hm : ∀ i, AEMeasurable (μT i) (P i)) :
    TendstoInDistribution (fun i ω => sqrtDiag (D i) (μT i ω - μ)) l Z P P' := by
  refine tendstoInDistribution_of_tendstoInProb_sub hThm3 ?_
    fun i => (sqrtDiag (D i)).continuous.measurable.comp_aemeasurable ((hm i).sub_const μ)
  have : (fun i ω => sqrtDiag (D i) (μT i ω - μ) - sqrtDiag (D i) (μhat i ω - μ)) =
      fun i ω => sqrtDiag (D i) (μT i ω - μhat i ω) := by
    funext i ω; rw [← map_sub]; congr 1; abel
  rw [this]; exact hcoup

/-- **`prop:quad`(a), delta method.** If `D_N^{1/2}(μ̂^T_N - μ) ⇒ Z`, `μ₀ > 0`, every `D_{N,jj} → ∞` and
`D_{N,jj}/D_{N,00} → 0` for `j ≥ 1`, then `D_N^{1/2}(ϑ̂^T - ϑ) ⇒ μ₀⁻¹ Z` (jointly), with `ϑ = (log μ₀, μ_j/μ₀)`. -/
theorem quad_a_limit [l.IsCountablyGenerated] {q : ℕ}
    {μT : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1))} {μ : EuclideanSpace ℝ (Fin (q + 1))} (hμ0 : 0 < μ 0)
    {D : ι → Fin (q + 1) → ℝ} (hD : ∀ j, Tendsto (fun i => D i j) l atTop)
    (hratio : ∀ j, j ≠ 0 → Tendsto (fun i => D i j / D i 0) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin (q + 1))}
    (hY : TendstoInDistribution (fun i ω => sqrtDiag (D i) (μT i ω - μ)) l Z P P')
    (hm : ∀ i, AEMeasurable (μT i) (P i)) :
    TendstoInDistribution (fun i ω => sqrtDiag (D i) (vartheta (μT i ω) - vartheta μ)) l
      (fun ω => (μ 0)⁻¹ • Z ω) P P' := by
  set Y : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1)) := fun i ω => sqrtDiag (D i) (μT i ω - μ) with hYdef
  have hYc : ∀ i ω j, Y i ω j = Real.sqrt (D i j) * (μT i ω j - μ j) := fun i ω j => by
    simp [hYdef, mul_sub]
  have hYO : IsBigOP P l Y 1 := GaussianLean.TendstoInDistribution.isBigOP_one hY
  have hYj : ∀ j, IsBigOP P l (fun i ω => Y i ω j) 1 := fun j =>
    hYO.of_norm_le 1 (Eventually.of_forall fun i ω => by rw [one_mul]; exact PiLp.norm_apply_le _ j)
  have hDpos : ∀ᶠ i in l, ∀ j, 0 < D i j := eventually_all.mpr fun j => (hD j).eventually_gt_atTop 0
  have hμne : μ 0 ≠ 0 := hμ0.ne'
  -- (1) `μ̂^T_0 → μ₀` in probability
  have hinvs : Tendsto (fun i => (Real.sqrt (D i 0))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hD 0))
  have h1 : IsLittleOP P l (fun i ω => μT i ω 0 - μ 0) 1 := by
    have := (hYj 0).of_norm_le_mul_isLittleOP
      (isLittleOP_of_isLittleO (P := P) ((Asymptotics.isLittleO_one_iff ℝ).mpr hinvs)) 1
      (W := fun i ω => μT i ω 0 - μ 0) (hDpos.mono fun i hi ω => by
        have hs : 0 < Real.sqrt (D i 0) := Real.sqrt_pos.mpr (hi 0)
        have : μT i ω 0 - μ 0 = Y i ω 0 * (Real.sqrt (D i 0))⁻¹ := by
          rw [hYc]; field_simp
        rw [this, norm_mul, one_mul])
    rw [one_mul] at this; exact this
  have hT0 : TendstoInProb P l (fun i ω => μT i ω 0) (μ 0) := tendstoInProb_iff_isLittleOP.mpr h1
  have hB : TendstoInProb P l (fun i ω => (μT i ω 0)⁻¹) (μ 0)⁻¹ :=
    hT0.continuousAt_comp (g := fun x : ℝ => x⁻¹) (continuousAt_inv₀ hμne)
  have hA : IsLittleOP P l (fun i ω => (μT i ω 0)⁻¹ - (μ 0)⁻¹) 1 := tendstoInProb_iff_isLittleOP.mp hB
  have hBO : IsBigOP P l (fun i ω => (μT i ω 0)⁻¹) 1 := hB.isBigOP
  have hzero : Tendsto (fun i => P i {ω | μT i ω 0 = 0}) l (𝓝 0) := by
    refine tendsto_zero_of_eventually_le (hT0 (μ 0) hμ0)
      (Eventually.of_forall fun i => measure_mono fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hμ0]
  -- the difference `V = D^{1/2}(ϑ̂ - ϑ) - μ₀⁻¹ Y`
  set V : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1)) :=
    fun i ω => sqrtDiag (D i) (vartheta (μT i ω) - vartheta μ) - (μ 0)⁻¹ • Y i ω with hVdef
  have hVc : ∀ i ω j, V i ω j = Real.sqrt (D i j) * (vartheta (μT i ω) j - vartheta μ j) -
      (μ 0)⁻¹ * Y i ω j := fun i ω j => by simp [hVdef, mul_sub]
  have hVj : ∀ j, IsLittleOP P l (fun i ω => V i ω j) 1 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      -- delta method with zero derivative for `g₀(x) = log x - x/μ₀`
      set g0 : ℝ → ℝ := fun x => Real.log x - (μ 0)⁻¹ * x with hg0
      have hd : HasDerivAt g0 ((μ 0)⁻¹ - (μ 0)⁻¹ * 1) (μ 0) :=
        (Real.hasDerivAt_log hμne).sub ((hasDerivAt_id _).const_mul _)
      rw [mul_one, sub_self] at hd
      have hg : HasFDerivAt g0 (0 : ℝ →L[ℝ] ℝ) (μ 0) := by
        have := hd.hasFDerivAt; simpa using this
      have hY0 : TendstoInDistribution (fun i ω => Real.sqrt (D i 0) • (μT i ω 0 - μ 0)) l
          (fun ω => Z ω 0) P P' := by
        have := GaussianLean.TendstoInDistribution.continuous_comp' (h := hY) (PiLp.continuous_apply 2 _ (0 : Fin (q + 1)))
        convert this using 2 with i
        funext ω; simp [smul_eq_mul, hYc]
      have hdm := tendstoInDistribution_delta_method hg (Real.tendsto_sqrt_atTop.comp (hD 0)) hY0
        (fun i => ((Real.measurable_log.sub (measurable_const.mul measurable_id)).comp
          (measurable_coord 0)).comp_aemeasurable (hm i))
      have hl0 : (fun ω => (0 : ℝ →L[ℝ] ℝ) (Z ω 0)) = fun _ => (0 : ℝ) := by funext ω; rfl
      rw [hl0] at hdm
      have hp := tendstoInProb_zero_iff.mp (GaussianLean.TendstoInDistribution.tendstoInProb_of_const hdm)
      refine hp.of_norm_le 1 (Eventually.of_forall fun i ω => le_of_eq ?_)
      rw [one_mul]; congr 1
      rw [hVc, hYc, vartheta_apply, vartheta_apply]
      simp only [ite_true, hg0, smul_eq_mul, Function.comp]; ring
    · -- algebra on the event `μ̂^T_0 ≠ 0`
      set ρ : ι → ℝ := fun i => Real.sqrt (D i j) / Real.sqrt (D i 0) with hρ
      have hρ0 : Tendsto ρ l (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp (hratio j hj)
        rw [Real.sqrt_zero] at this
        refine this.congr' (hDpos.mono fun i hi => ?_)
        simp only [Function.comp, hρ]; rw [Real.sqrt_div (hi j).le]
      have hT1 : IsLittleOP P l (fun i ω => Y i ω j * ((μT i ω 0)⁻¹ - (μ 0)⁻¹)) 1 := by
        have := (hYj j).of_norm_le_mul_isLittleOP hA 1
          (W := fun i ω => Y i ω j * ((μT i ω 0)⁻¹ - (μ 0)⁻¹))
          (Eventually.of_forall fun i ω => by rw [one_mul, norm_mul])
        rw [one_mul] at this; exact this
      have hYB : IsBigOP P l (fun i ω => Y i ω 0 * (μT i ω 0)⁻¹) 1 := by
        have := (hYj 0).of_norm_le_mul hBO 1 (W := fun i ω => Y i ω 0 * (μT i ω 0)⁻¹)
          (Eventually.of_forall fun i ω => by rw [one_mul, norm_mul])
        rw [one_mul] at this; exact this
      have hT2 : IsLittleOP P l (fun i ω => μ j / μ 0 * ρ i * (Y i ω 0 * (μT i ω 0)⁻¹)) 1 := by
        have := hYB.of_norm_le_mul_isLittleOP
          (isLittleOP_of_isLittleO (P := P) ((Asymptotics.isLittleO_one_iff ℝ).mpr hρ0)) (‖μ j / μ 0‖)
          (W := fun i ω => μ j / μ 0 * ρ i * (Y i ω 0 * (μT i ω 0)⁻¹))
          (Eventually.of_forall fun i ω => le_of_eq (by simp only [norm_mul]; ring))
        rw [one_mul] at this; exact this
      have hR : IsLittleOP P l (fun i ω => V i ω j -
          (Y i ω j * ((μT i ω 0)⁻¹ - (μ 0)⁻¹) - μ j / μ 0 * ρ i * (Y i ω 0 * (μT i ω 0)⁻¹))) 1 := by
        intro ε hε
        refine tendsto_zero_of_eventually_le hzero (hDpos.mono fun i hi => measure_mono fun ω hω => ?_)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        by_contra h0
        have hs0 : 0 < Real.sqrt (D i 0) := Real.sqrt_pos.mpr (hi 0)
        have hzero' : V i ω j -
            (Y i ω j * ((μT i ω 0)⁻¹ - (μ 0)⁻¹) - μ j / μ 0 * ρ i * (Y i ω 0 * (μT i ω 0)⁻¹)) = 0 := by
          rw [hVc, hYc, hYc, vartheta_apply, vartheta_apply]
          simp only [hj, ite_false, hρ]
          field_simp
          ring
        rw [hzero', norm_zero] at hω
        have : 0 ≤ ε * ‖(1 : ι → ℝ) i‖ := by positivity
        linarith
      have := (hT1.sub hT2).add hR
      refine this.of_norm_le 1 (Eventually.of_forall fun i ω => le_of_eq ?_)
      rw [one_mul]; congr 1; ring
  have hVO : IsLittleOP P l V 1 := isLittleOP_of_coord hVj
  have hlimY : TendstoInDistribution (fun i ω => (μ 0)⁻¹ • Y i ω) l (fun ω => (μ 0)⁻¹ • Z ω) P P' :=
    GaussianLean.TendstoInDistribution.continuous_comp' (h := hY) (continuous_const_smul _)
  exact tendstoInDistribution_of_isLittleOP_sub hlimY hVO fun i =>
    (sqrtDiag (D i)).continuous.measurable.comp_aemeasurable
      ((measurable_vartheta.comp_aemeasurable (hm i)).sub_const _)

omit [IsProbabilityMeasure P'] in
/-- **The limit law of `prop:quad`(a).** If `Z ~ N(0, μ₀² κ_χ G⁻¹)` (Theorem 3 of Castruccio 2026), then
`μ₀⁻¹ Z ~ N(0, κ_χ G⁻¹)`. -/
theorem quad_a_law {n : Type*} [Fintype n] [DecidableEq n] {Z : Ω' → EuclideanSpace ℝ n} {μ0 κ : ℝ}
    (hμ0 : μ0 ≠ 0) {Ginv : Matrix n n ℝ} (hS : ((μ0 ^ 2 * κ) • Ginv).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 ((μ0 ^ 2 * κ) • Ginv)) P') :
    HasLaw (fun ω => μ0⁻¹ • Z ω) (multivariateGaussian 0 (κ • Ginv)) P' := by
  have := hasLaw_toEuclideanCLM_multivariateGaussian hS hZ (μ0⁻¹ • (1 : Matrix n n ℝ))
  convert this using 2
  · simp
  · rw [transpose_smul, transpose_one, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, smul_smul,
      smul_smul]
    congr 1; field_simp

/-- **"Also conditionally on the design"** (proof of `prop:quad`(a)). On the product of the design space and the field
space, if `W_N → 0` in probability (the coupling of Lemma `lem:quadcoup`), then for every `ε > 0` the conditional
probability `P(‖W_N‖ ≥ ε | T) = P_Y{y : ‖W_N(T, y)‖ ≥ ε}` tends to `0` in probability over the design: its expectation
is `P(‖W_N‖ ≥ ε) → 0` (Tonelli), and Markov's inequality applies. -/
theorem quad_a_conditional {ΩT ΩY : ι → Type*} [∀ i, MeasurableSpace (ΩT i)] [∀ i, MeasurableSpace (ΩY i)]
    (PT : ∀ i, Measure (ΩT i)) (PY : ∀ i, Measure (ΩY i)) [∀ i, IsProbabilityMeasure (PT i)]
    [∀ i, IsProbabilityMeasure (PY i)] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {W : ∀ i, ΩT i × ΩY i → E} (hW : ∀ i, Measurable (W i))
    (hcoup : TendstoInProb (fun i => (PT i).prod (PY i)) l W 0) :
    ∀ ε : ℝ, 0 < ε → TendstoInProb PT l
      (fun i t => (PY i {y | ε ≤ ‖W i (t, y)‖}).toReal) 0 := by
  intro ε hε δ hδ
  have hs : ∀ i, MeasurableSet {z : ΩT i × ΩY i | ε ≤ ‖W i z‖} := fun i =>
    measurableSet_le measurable_const (hW i).norm
  have hlim : Tendsto (fun i => (PT i).prod (PY i) {z | ε ≤ ‖W i z‖} / ENNReal.ofReal δ) l (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (hcoup ε hε) (Or.inr (ENNReal.ofReal_pos.mpr hδ).ne')
    simpa using this
  refine tendsto_zero_of_eventually_le hlim (Eventually.of_forall fun i => ?_)
  have hmeas : Measurable fun t => PY i (Prod.mk t ⁻¹' {z | ε ≤ ‖W i z‖}) :=
    measurable_measure_prodMk_left (hs i)
  calc PT i {t | δ ≤ ‖(PY i {y | ε ≤ ‖W i (t, y)‖}).toReal - 0‖}
      ≤ PT i {t | ENNReal.ofReal δ ≤ PY i (Prod.mk t ⁻¹' {z | ε ≤ ‖W i z‖})} := by
        refine measure_mono fun t ht => ?_
        simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, ENNReal.abs_toReal] at ht ⊢
        refine (ENNReal.ofReal_le_ofReal ht).trans ?_
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl
    _ ≤ (∫⁻ t, PY i (Prod.mk t ⁻¹' {z | ε ≤ ‖W i z‖}) ∂PT i) / ENNReal.ofReal δ :=
        meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top
    _ = (PT i).prod (PY i) {z | ε ≤ ‖W i z‖} / ENNReal.ofReal δ := by
        rw [Measure.prod_apply (hs i)]

end MLEJets.Quad
