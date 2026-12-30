import Mathlib
import MLEJets.Bridge.CorQuadPaper_53k

/-!
# `cor:quad`: the limit **conditionally on the design**

Main-text `cor:quad` (`supp/part1.tex` l.867): "the quadrature estimator has the limit of Theorem 3 ... also
conditionally on the design". Proof of `prop:quad`(a): `μ̂_N` does not depend on the design, its limit is that of
Theorem 3, and `D_N^{1/2}(μ̂^T_N - μ̂_N) → 0` in probability; then conditional Slutsky and the delta method.

Here this is stated as conditional weak convergence in probability: for every bounded Lipschitz
`g : ℝ^{J+1} → ℝ` (which suffice, portmanteau),
`T ↦ E[g(D_N^{1/2}(ϑ̂^T - ϑ)) | T] = ∫ g(D_N^{1/2}(ϑ(μ̂^T(y, T)) - ϑ)) dP_Y(y) → ∫ g(μ₀⁻¹z) dN(0, μ₀²κ_χG⁻¹)(z)`
in probability over the design.

General:
* `delta_remainder_53q`: the remainder of the delta method, `D^{1/2}(ϑ(μ̂) - ϑ) - μ₀⁻¹D^{1/2}(μ̂ - μ) = o_P(1)` (the
  proof of `MLEJets.Quad.quad_a_limit`, whose conclusion only records the limit).
* **`vartheta_coupling_53q`**: the `ϑ`-version of the coupling, `D^{1/2}(ϑ(μ̂^T) - ϑ(μ̂)) → 0` in probability.
* **`cond_weak_of_coupling_53q`**: on `P_Y ⊗ P_T`, if `B_N(y) ⇒ X` and `A_N - B_N → 0` in probability, then
  `∫ g(A_N(y, t)) dP_Y(y) → E g(X)` in `P_T`-probability for bounded Lipschitz `g`.

Concrete:
* **`cond_limit_designI_53q`**: design (I);
* **`cond_limit_strat_53q`**: design (II).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology ProbabilityTheory Matrix
open scoped ENNReal NNReal BoundedContinuousFunction
open GaussianLean AsymptoticStats

namespace MLEJets.Quad.CondR53q

open MLEJets.Quad

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The remainder of the delta method** (the proof of `quad_a_limit`): if `D^{1/2}(μ̂ - μ) ⇒ Z`, `μ₀ > 0`,
`D_{jj} → ∞`, `D_{jj}/D_{00} → 0` (`j ≥ 1`), then `D^{1/2}(ϑ(μ̂) - ϑ(μ)) - μ₀⁻¹D^{1/2}(μ̂ - μ) = o_P(1)`. -/
theorem delta_remainder_53q [l.IsCountablyGenerated] {q : ℕ}
    {μT : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1))} {μ : EuclideanSpace ℝ (Fin (q + 1))} (hμ0 : 0 < μ 0)
    {D : ι → Fin (q + 1) → ℝ} (hD : ∀ j, Tendsto (fun i => D i j) l atTop)
    (hratio : ∀ j, j ≠ 0 → Tendsto (fun i => D i j / D i 0) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin (q + 1))}
    (hY : TendstoInDistribution (fun i ω => sqrtDiag (D i) (μT i ω - μ)) l Z P P')
    (hm : ∀ i, AEMeasurable (μT i) (P i)) :
    IsLittleOP P l (fun i ω => sqrtDiag (D i) (vartheta (μT i ω) - vartheta μ) -
      (μ 0)⁻¹ • sqrtDiag (D i) (μT i ω - μ)) 1 := by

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
  exact isLittleOP_of_coord hVj

/-- **The coupling in the coordinates `ϑ`**: if `D^{1/2}(μ̂ - μ) ⇒ Z` and `D^{1/2}(μ̂^T - μ̂) → 0` in probability,
then `D^{1/2}(ϑ(μ̂^T) - ϑ) - D^{1/2}(ϑ(μ̂) - ϑ) = D^{1/2}(ϑ(μ̂^T) - ϑ(μ̂)) → 0` in probability. -/
theorem vartheta_coupling_53q [l.IsCountablyGenerated] {q : ℕ}
    {μT μh : ∀ i, Ω i → EuclideanSpace ℝ (Fin (q + 1))} {μ : EuclideanSpace ℝ (Fin (q + 1))} (hμ0 : 0 < μ 0)
    {D : ι → Fin (q + 1) → ℝ} (hD : ∀ j, Tendsto (fun i => D i j) l atTop)
    (hratio : ∀ j, j ≠ 0 → Tendsto (fun i => D i j / D i 0) l (𝓝 0))
    {Z : Ω' → EuclideanSpace ℝ (Fin (q + 1))}
    (hY : TendstoInDistribution (fun i ω => sqrtDiag (D i) (μh i ω - μ)) l Z P P')
    (hcoup : TendstoInProb P l (fun i ω => sqrtDiag (D i) (μT i ω - μh i ω)) 0)
    (hmT : ∀ i, AEMeasurable (μT i) (P i)) (hmh : ∀ i, AEMeasurable (μh i) (P i)) :
    TendstoInProb P l (fun i ω => sqrtDiag (D i) (vartheta (μT i ω) - vartheta μ) -
      sqrtDiag (D i) (vartheta (μh i ω) - vartheta μ)) 0 := by
  have hYT := quad_a_slutsky hY hcoup hmT
  have h1 := delta_remainder_53q hμ0 hD hratio hYT hmT
  have h2 := delta_remainder_53q hμ0 hD hratio hY hmh
  have h3 := (tendstoInProb_zero_iff.mp hcoup).const_smul (μ 0)⁻¹
  refine tendstoInProb_zero_iff.mpr (((h1.sub h2).add h3).of_norm_le 1
    (Eventually.of_forall fun i ω => le_of_eq ?_))
  rw [one_mul]
  congr 1
  have e : μT i ω - μh i ω = (μT i ω - μ) - (μh i ω - μ) := by abel
  rw [e]
  simp only [map_sub, smul_sub]
  abel

/-- **Conditional weak convergence from a coupling.** On `P_Y ⊗ P_T`: if `B_i(y) ⇒ X` (as a function of the first
coordinate) and `A_i - B_i → 0` in probability, then for every bounded Lipschitz `g`,
`t ↦ ∫ g(A_i(y, t)) dP_Y(y)` tends to `E g(X)` in `P_T`-probability. -/
theorem cond_weak_of_coupling_53q {ΩY ΩT : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩT]
    {PY : Measure ΩY} {PT : Measure ΩT} [IsProbabilityMeasure PY] [IsProbabilityMeasure PT]
    {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {A : ι → ΩY × ΩT → F} {B : ι → ΩY → F} (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    {X : Ω' → F}
    (hlim : TendstoInDistribution (fun i (ω : ΩY × ΩT) => B i ω.1) l X (fun _ => PY.prod PT) P')
    (hcoup : TendstoInProb (fun _ => PY.prod PT) l (fun i ω => A i ω - B i ω.1) 0)
    {g : F → ℝ} {Kg : ℝ≥0} (hg : LipschitzWith Kg g) {Mg : ℝ} (hgb : ∀ x, |g x| ≤ Mg) :
    TendstoInProb (fun _ => PT) l (fun i t => ∫ y, g (A i (y, t)) ∂PY) (∫ ω, g (X ω) ∂P') := by
  have hgc : Continuous g := hg.continuous
  have hgm : Measurable g := hgc.measurable
  have hM0 : 0 ≤ Mg := le_trans (abs_nonneg _) (hgb 0)
  have hdiff : ∀ x y, |g x - g y| ≤ 2 * Mg := fun x y => by
    have h1 := hgb x; have h2 := hgb y
    calc |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ 2 * Mg := by linarith
  let gb : F →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hgc⟩ (2 * Mg) (fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]; exact hdiff x y)
  -- (1) `c_i = ∫ g(B_i) dP_Y → E g(X)`
  set c : ι → ℝ := fun i => ∫ y, g (B i y) ∂PY
  set cl := ∫ ω, g (X ω) ∂P'
  have hc : Tendsto c l (𝓝 cl) := by
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hlim.forall_aemeasurable
      hlim.aemeasurable_limit).mp hlim gb
    have e : ∀ i, ∫ ω, gb (B i ω.1) ∂(PY.prod PT) = c i := fun i => by
      rw [integral_fun_fst (fun y => gb (B i y))]
      simp [gb, c]
    simp only [e] at h
    exact h
  -- (2) the integrand on the product
  set Φ : ι → ΩY × ΩT → ℝ := fun i ω => |g (A i ω) - g (B i ω.1)|
  have hΦm : ∀ i, Measurable (Φ i) := fun i =>
    ((hgm.comp (hA i)).sub (hgm.comp ((hB i).comp measurable_fst))).abs
  have hΦb : ∀ i ω, ‖Φ i ω‖ ≤ 2 * Mg := fun i ω => by
    simp only [Φ, Real.norm_eq_abs, abs_abs]; exact hdiff _ _
  have hΦi : ∀ i, Integrable (Φ i) (PY.prod PT) := fun i =>
    Integrable.of_bound (hΦm i).aestronglyMeasurable (2 * Mg) (Eventually.of_forall (hΦb i))
  have hΦ0 : ∀ i ω, 0 ≤ Φ i ω := fun i ω => abs_nonneg _
  -- (3) `E Φ_i → 0`
  have hE : Tendsto (fun i => ∫ ω, Φ i ω ∂(PY.prod PT)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set ε := δ / (2 * (Kg + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hKε : (Kg : ℝ) * ε < δ / 2 := by
      rw [hε]
      have hK1 : (0 : ℝ) < Kg + 1 := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [NNReal.coe_nonneg Kg]
    set S : ι → Set (ΩY × ΩT) := fun i => {ω | ε ≤ ‖A i ω - B i ω.1 - 0‖}
    have hS : ∀ i, MeasurableSet (S i) := fun i =>
      measurableSet_le measurable_const (((hA i).sub ((hB i).comp measurable_fst)).sub measurable_const).norm
    have hP : Tendsto (fun i => ((PY.prod PT) (S i)).toReal) l (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hcoup ε hε0)
      simpa [S, Function.comp_def] using this
    have hev : ∀ᶠ i in l, 2 * Mg * ((PY.prod PT) (S i)).toReal < δ / 2 := by
      have h2 : Tendsto (fun i => 2 * Mg * ((PY.prod PT) (S i)).toReal) l (𝓝 0) := by
        simpa using hP.const_mul (2 * Mg)
      exact h2.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with i hi
    have hpt : ∀ ω, Φ i ω ≤ (Kg : ℝ) * ε + 2 * Mg * (S i).indicator 1 ω := fun ω => by
      by_cases hω : ω ∈ S i
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        have := hΦb i ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 i ω)] at this
        have : (0 : ℝ) ≤ Kg * ε := by positivity
        linarith
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        simp only [S, Set.mem_ofPred_eq, sub_zero, not_le] at hω
        calc Φ i ω = |g (A i ω) - g (B i ω.1)| := rfl
          _ ≤ Kg * dist (A i ω) (B i ω.1) := by rw [← Real.dist_eq]; exact hg.dist_le_mul _ _
          _ ≤ Kg * ε := by
            rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left hω.le (NNReal.coe_nonneg Kg)
    have hind : Integrable (fun ω => 2 * Mg * (S i).indicator 1 ω) (PY.prod PT) := by
      exact ((integrable_const (1 : ℝ)).indicator (hS i)).const_mul (2 * Mg)
    have hint2 : Integrable (fun ω => (Kg : ℝ) * ε + 2 * Mg * (S i).indicator 1 ω) (PY.prod PT) :=
      (integrable_const _).add hind
    have hle : ∫ ω, Φ i ω ∂(PY.prod PT) ≤ (Kg : ℝ) * ε + 2 * Mg * ((PY.prod PT) (S i)).toReal := by
      refine (integral_mono (hΦi i) hint2 hpt).trans (le_of_eq ?_)
      rw [integral_add (integrable_const _) hind, integral_const, integral_const_mul,
        integral_indicator_one (hS i)]
      simp [Measure.real]
    have h0 : 0 ≤ ∫ ω, Φ i ω ∂(PY.prod PT) := integral_nonneg (hΦ0 i)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  -- (4) the conditional remainder `R_i(t) = ∫ Φ_i(y, t) dP_Y(y)`
  set R : ι → ΩT → ℝ := fun i t => ∫ y, Φ i (y, t) ∂PY
  have hRi : ∀ i, Integrable (R i) PT := fun i => (hΦi i).integral_prod_right
  have hR0 : ∀ i t, 0 ≤ R i t := fun i t => integral_nonneg fun y => hΦ0 i _
  have hER : ∀ i, ∫ t, R i t ∂PT = ∫ ω, Φ i ω ∂(PY.prod PT) := fun i =>
    (integral_prod_symm _ (hΦi i)).symm
  have hsec : ∀ i t, Integrable (fun y => g (A i (y, t))) PY := fun i t =>
    Integrable.of_bound ((hgm.comp ((hA i).comp measurable_prodMk_right)).aestronglyMeasurable) Mg
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgb _)
  have hsecB : ∀ i, Integrable (fun y => g (B i y)) PY := fun i =>
    Integrable.of_bound ((hgm.comp (hB i)).aestronglyMeasurable) Mg
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hgb _)
  have hcond : ∀ i t, |∫ y, g (A i (y, t)) ∂PY - c i| ≤ R i t := fun i t => by
    rw [← integral_sub (hsec i t) (hsecB i)]
    exact abs_integral_le_integral_abs
  -- (5) Markov
  intro δ hδ
  have hδ2 : 0 < δ / 2 := by positivity
  have hcev : ∀ᶠ i in l, |c i - cl| < δ / 2 := by
    have := (Metric.tendsto_nhds.mp hc) (δ / 2) hδ2
    filter_upwards [this] with i hi
    rwa [Real.dist_eq] at hi
  have hlimE : Tendsto (fun i => ENNReal.ofReal ((∫ ω, Φ i ω ∂(PY.prod PT)) / (δ / 2))) l (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hE.div_const (δ / 2))
    simpa using this
  refine tendsto_zero_of_eventually_le hlimE ?_
  filter_upwards [hcev] with i hi
  calc PT {t | δ ≤ ‖∫ y, g (A i (y, t)) ∂PY - cl‖} ≤ PT {t | δ / 2 ≤ R i t} := by
        refine measure_mono fun t ht => ?_
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at ht ⊢
        have h1 := hcond i t
        have h2 : |∫ y, g (A i (y, t)) ∂PY - cl| ≤ |∫ y, g (A i (y, t)) ∂PY - c i| + |c i - cl| := by
          have := abs_sub_le (∫ y, g (A i (y, t)) ∂PY) (c i) cl
          exact this
        linarith
    _ = ENNReal.ofReal (PT.real {t | δ / 2 ≤ R i t}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((∫ ω, Φ i ω ∂(PY.prod PT)) / (δ / 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hδ2, mul_comm, ← hER i]
        exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hR0 i)) (hRi i) (δ / 2)

end MLEJets.Quad.CondR53q

namespace MLEJets.CorQuadR53q

open MeasureTheory ProbabilityTheory Filter Real Metric Matrix WithLp Asymptotics
open scoped Topology NNReal
open GaussianLean GaussianLean.ContPathR52s GaussianLean.ContPathR52x MLEJets.ContPathBridgeR52y
open MLEJets.ContPathBridgeR52s MLEJets.ContPathBridgeR52x MLEJets.ContPathBridgeR53b MLEJets.PolarR53e
open MLEJets.QuadCoupR53e MLEJets.StratInfoR53i

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`, "also conditionally on the design", design (I)** (`n` i.i.d. points, `h = n^{-1/d}`,
`N = h^{-a}`, `0 < a < a_iid`, any jet): for every bounded Lipschitz `g`,
`E[g(D_N^{1/2}(ϑ̂^T - ϑ)) | T] → E g(μ₀⁻¹Z)`, `Z ∼ N(0, μ₀²κ_χG⁻¹)` (i.e. `μ₀⁻¹Z ∼ N(0, κ_χG⁻¹)`), in probability
over the design `T ∼ ρ^{⊗ℕ}`. -/
theorem cond_limit_designI_53q {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {ρ : Measure (Freq d)} [IsProbabilityMeasure ρ] {p : Freq d → ℝ≥0} {p₀ : ℝ}
    (hD : DesignI volume ρ p χ p₀) {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aIid β d)
    {g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ} {Kg : ℝ≥0} (hg : LipschitzWith Kg g) {Mg : ℝ}
    (hgb : ∀ x, |g x| ≤ Mg) :
    AsymptoticStats.TendstoInProb (fun _ => Measure.infinitePi fun _ : ℕ => ρ) atTop
      (fun (n : ℕ) Θ => ∫ y, g (MLEJets.Quad.sqrtDiag
        (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
          (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) (y, Θ)) - MLEJets.Quad.vartheta (toLp 2 μ)))
          ∂(gaussianField (specMeasure_52s f)))
      (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹))) := by
  set S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := HasLaw.id
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have H := step2GenHyp_cont_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK
  have hh := tendsto_hIid_53e hd
  have hφ := cutoff_tendsto_53b ha0 hh
  set ν := Measure.infinitePi fun _ : ℕ => ρ
  have hχm : Measurable χ := hχ.smooth.continuous.measurable
  have hXm : ∀ x, Measurable fun ω : Freq d → ℝ => pathCoeff_52s volume χ Y' x ω := fun x =>
    (stronglyMeasurable_pathCoeff_53e hYcont hm hχm x).measurable
  have hmuT : ∀ n : ℕ, Measurable (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
      (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ)))))) := fun n =>
    measurable_quadMuHat_53e _ _ (fun k => (hXm _).comp measurable_fst)
      (fun k => (measurable_quadErrI_53e hYcont hm hD.meas hχm n (freqPt L k)).measurable)
  have hmuh : ∀ N : ℕ, Measurable (contMuHat_53b b χ L K₀ Y' N) := fun N =>
    measurable_contMuHat_53e _ (fun k => hXm _)
  have hY : TendstoInDistribution (fun (n : ℕ) (ω : (Freq d → ℝ) × (ℕ → Freq d)) =>
      MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
        (contMuHat_53b b χ L K₀ Y' (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω.1 - toLp 2 μ)) atTop id
      (fun _ => (gaussianField (specMeasure_52s f)).prod ν) (multivariateGaussian 0 S) :=
    hThm3_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK (K₀ := K₀) hYcont hm hmod ν hφ hZ
  have hcoup := coupling_designI_53e HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hD ha0 ha
  have hDt : ∀ j, Tendsto (fun n : ℕ => contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j)
      atTop atTop := fun j => (H.diag_tendsto_52y j).comp hφ
  have hrat : ∀ j, j ≠ 0 → Tendsto (fun n : ℕ => contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) j /
      contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) 0) atTop (𝓝 0) := fun j hj =>
    (diag_ratio_tendsto_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK j hj).comp hφ
  have hμ0 : 0 < (toLp 2 μ : EuclideanSpace ℝ (Fin (J + 1))) 0 := HAB.mu0_pos
  have hvc := MLEJets.Quad.CondR53q.vartheta_coupling_53q hμ0 hDt hrat hY hcoup
    (fun n => (hmuT n).aemeasurable) (fun n => ((hmuh _).comp measurable_fst).aemeasurable)
  have hlimB := MLEJets.Quad.quad_a_limit hμ0 hDt hrat hY (fun n => ((hmuh _).comp measurable_fst).aemeasurable)
  have hAm : ∀ n : ℕ, Measurable (fun ω : (Freq d → ℝ) × (ℕ → Freq d) => MLEJets.Quad.sqrtDiag
      (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
      (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y' (fun k => quadErrI_53e n p Y' χ (freqPt L k))
        (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) ω) - MLEJets.Quad.vartheta (toLp 2 μ))) := fun n =>
    (MLEJets.Quad.sqrtDiag _).continuous.measurable.comp
      ((MLEJets.Quad.measurable_vartheta.comp (hmuT n)).sub measurable_const)
  have hBm : ∀ n : ℕ, Measurable (fun y : Freq d → ℝ => MLEJets.Quad.sqrtDiag
      (contD_53b b χ L K₀ (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))))
      (MLEJets.Quad.vartheta (contMuHat_53b b χ L K₀ Y' (cutoff_53b a ((n : ℝ) ^ (-(1 / (d : ℝ))))) y) -
        MLEJets.Quad.vartheta (toLp 2 μ))) := fun n =>
    (MLEJets.Quad.sqrtDiag _).continuous.measurable.comp
      ((MLEJets.Quad.measurable_vartheta.comp (hmuh _)).sub measurable_const)
  exact MLEJets.Quad.CondR53q.cond_weak_of_coupling_53q hAm hBm hlimB hvc hg hgb

set_option maxHeartbeats 4000000 in
/-- **`cor:quad`, "also conditionally on the design", design (II)** (the stratified design on `stratLaw_53i`,
`0 < a < a_strat`, any jet): for every bounded Lipschitz `g`, `E[g(D_N^{1/2}(ϑ̂^T - ϑ)) | T] → E g(μ₀⁻¹Z)` in
probability over the design. -/
theorem cond_limit_strat_53q {J : ℕ} {f χ : Freq d → ℝ} {b e : Fin (J + 1) → Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR L K₀ : ℝ} [IsFiniteMeasure (specMeasure_52s f)]
    (HC : Microergodic.AssC b e β γ γR) (HAB : Microergodic.AssAB f b μ β γR) (hd : 0 < d)
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hmono : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : Taper.IsTaper χ) (hχ0 : ∃ t, χ t ≠ 0) {x₀ : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : Freq d | ∀ i, x₀ i ≤ x i ∧ x i ≤ x₀ i + L}) (hL : 0 < L) (hK : 0 < K₀)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hYcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    {D : Set (Freq d)} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝[>] 0)) (hhpos : ∀ i, 0 < h i)
    {a : ℝ} (ha0 : 0 < a) (ha : a < MLEJets.Quad.aStrat β d)
    {g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ} {Kg : ℝ≥0} (hg : LipschitzWith Kg g) {Mg : ℝ}
    (hgb : ∀ x, |g x| ≤ Mg) :
    AsymptoticStats.TendstoInProb (fun _ => stratLaw_53i D h) atTop
      (fun m Θ => ∫ y, g (MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h m)))
        (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
          (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b a (h m)) (y, Θ)) -
          MLEJets.Quad.vartheta (toLp 2 μ))) ∂(gaussianField (specMeasure_52s f)))
      (∫ z, g ((μ 0)⁻¹ • z) ∂(multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹))) := by
  set S := (μ 0 ^ 2 * kappaChi_53b L χ) • (GcContBd_52y e γ)⁻¹
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)))
      (multivariateGaussian 0 S) (multivariateGaussian 0 S) := HasLaw.id
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hR : ∀ j, γ j < γR := fun j => lt_of_le_of_lt (hγle j) hγR
  have HD := contBasisDecay_of_assAB_52s HAB HC hβ hγ0 hmono hR
  have HV := contBasisValue_of_assC_52s HC hβ hγ0 hmono hR
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ.smooth
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hχ.compact.comp_left Complex.ofReal_zero
  have hχ0' := paperFT_ne_zero_52x hχ hχ0
  have H := step2GenHyp_cont_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK
  have hφ := cutoff_tendsto_53b ha0 hh
  set ν := stratLaw_53i D h
  have hχm : Measurable χ := hχ.smooth.continuous.measurable
  have hXm : ∀ x, Measurable fun ω : Freq d → ℝ => pathCoeff_52s volume χ Y' x ω := fun x =>
    (stronglyMeasurable_pathCoeff_53e hYcont hm hχm x).measurable
  have hmuT : ∀ m : ℕ, Measurable (quadMuHat_53e b χ L K₀ Y'
      (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b a (h m))) := fun m =>
    measurable_quadMuHat_53e _ _ (fun k => (hXm _).comp measurable_fst)
      (fun k => (measurable_quadErrII_53i hYcont hm hχm m (freqPt L k)).measurable)
  have hmuh : ∀ N : ℕ, Measurable (contMuHat_53b b χ L K₀ Y' N) := fun N =>
    measurable_contMuHat_53e _ (fun k => hXm _)
  have hY : TendstoInDistribution (fun (m : ℕ) (ω : (Freq d → ℝ) × StratSpace_53i D h) =>
      MLEJets.Quad.sqrtDiag (contD_53b b χ L K₀ (cutoff_53b a (h m)))
        (contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h m)) ω.1 - toLp 2 μ)) atTop id
      (fun _ => (gaussianField (specMeasure_52s f)).prod ν) (multivariateGaussian 0 S) :=
    hThm3_contPath_53b HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hbox hL hK (K₀ := K₀) hYcont hm hmod ν hφ hZ
  have hcoup := coupling_strat_53i HC HAB hd hβd hγ0 hmono hγle hγR heven hχ hχ0 hL hK hYcont hm hmod hDb hsupp
    hh hhpos ha0 ha
  have hDt : ∀ j, Tendsto (fun m : ℕ => contD_53b b χ L K₀ (cutoff_53b a (h m)) j) atTop atTop := fun j =>
    (H.diag_tendsto_52y j).comp hφ
  have hrat : ∀ j, j ≠ 0 → Tendsto (fun m : ℕ => contD_53b b χ L K₀ (cutoff_53b a (h m)) j /
      contD_53b b χ L K₀ (cutoff_53b a (h m)) 0) atTop (𝓝 0) := fun j hj =>
    (diag_ratio_tendsto_53b HD HV hd HC.e_even HC.e_ne hγle hχC hsC hχ0' hL hK j hj).comp hφ
  have hμ0 : 0 < (toLp 2 μ : EuclideanSpace ℝ (Fin (J + 1))) 0 := HAB.mu0_pos
  have hvc := MLEJets.Quad.CondR53q.vartheta_coupling_53q hμ0 hDt hrat hY hcoup
    (fun n => (hmuT n).aemeasurable) (fun n => ((hmuh _).comp measurable_fst).aemeasurable)
  have hlimB := MLEJets.Quad.quad_a_limit hμ0 hDt hrat hY (fun n => ((hmuh _).comp measurable_fst).aemeasurable)
  have hAm : ∀ m : ℕ, Measurable (fun ω : (Freq d → ℝ) × StratSpace_53i D h => MLEJets.Quad.sqrtDiag
      (contD_53b b χ L K₀ (cutoff_53b a (h m)))
      (MLEJets.Quad.vartheta (quadMuHat_53e b χ L K₀ Y'
        (fun k => quadErrII_53i (D := D) (hs := h) m Y' χ (freqPt L k)) (cutoff_53b a (h m)) ω) -
        MLEJets.Quad.vartheta (toLp 2 μ))) := fun m =>
    (MLEJets.Quad.sqrtDiag _).continuous.measurable.comp
      ((MLEJets.Quad.measurable_vartheta.comp (hmuT m)).sub measurable_const)
  have hBm : ∀ m : ℕ, Measurable (fun y : Freq d → ℝ => MLEJets.Quad.sqrtDiag
      (contD_53b b χ L K₀ (cutoff_53b a (h m)))
      (MLEJets.Quad.vartheta (contMuHat_53b b χ L K₀ Y' (cutoff_53b a (h m)) y) -
        MLEJets.Quad.vartheta (toLp 2 μ))) := fun m =>
    (MLEJets.Quad.sqrtDiag _).continuous.measurable.comp
      ((MLEJets.Quad.measurable_vartheta.comp (hmuh _)).sub measurable_const)
  exact MLEJets.Quad.CondR53q.cond_weak_of_coupling_53q hAm hBm hlimB hvc hg hgb

end MLEJets.CorQuadR53q
