import MLEJets.LowerHilbert

/-!
# `gd-ass:boundary` (score part) for the Matérn family in `d = 4`

Paper: `supp/part1.tex`, after Assumption `gd-ass:boundary`: "For the Matérn family in `d = 4` with `ν` known,
`θ_J = a`, `A = β²`, and the only other coordinate is `τ` (`s_τ = 1`, `γ = 0`)." For `f = e^τ(α + |ω|²)^{-β}`,
`s_a = -β/(α + |ω|²)` and `s_τ = 1`.

* `maternBoundaryScore`: `BoundaryScoreAss 4 2 0 s ![2, 0] β²` for `s = ![-β/(α+|ω|²), 1]`, `α, β > 0`.
  This rules out vacuity of the hypothesis structure used by `lowerStepInputs_of_boundary`.
* `matern_lowerStepInputs`: `lowerStepInputs_of_boundary` specialised to it.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped Matrix InnerProductSpace

/-- The Matérn score symbols in `d = 4`: `s_a = -β/(α+|ω|²)` (coordinate `0`), `s_τ = 1` (coordinate `1`). -/
def maternScore (α β : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 4) → ℝ :=
  ![fun ω => -β / (α + ‖ω‖ ^ 2), fun _ => 1]

lemma maternScore_zero (α β : ℝ) (ω : EuclideanSpace ℝ (Fin 4)) :
    maternScore α β 0 ω = -β / (α + ‖ω‖ ^ 2) := rfl

lemma maternScore_one (α β : ℝ) (ω : EuclideanSpace ℝ (Fin 4)) : maternScore α β 1 ω = 1 := rfl

lemma vol_ball_pos4 : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

lemma vol_closedBall4 {K : ℝ} (hK : 0 ≤ K) :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.closedBall 0 K) =
      K ^ 4 * (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1) := by
  rw [Measure.addHaar_real_closedBall volume 0 hK, finrank_euclideanSpace_fin]

lemma bPaper_matern_one (α β : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    bPaper (maternScore α β) 1 K =
      K ^ 2 * Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1)) := by
  unfold bPaper
  simp only [maternScore_one, one_pow, setIntegral_const, smul_eq_mul, mul_one]
  rw [vol_closedBall4 hK, Real.sqrt_mul (by positivity), show K ^ 4 = (K ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

lemma subtype_ne_zero_eq (j : {i : Fin 2 // i ≠ 0}) : j = ⟨1, by decide⟩ := by
  obtain ⟨j, hj⟩ := j
  fin_cases j
  · exact absurd rfl hj
  · rfl

lemma matern_hasDerivAt {α : ℝ} (hα : 0 < α) (β x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun x : ℝ => -β / (α + x)) (β / (α + x) ^ 2) x := by
  have h1 := ((hasDerivAt_id x).const_add α).inv (by simp; positivity)
  have h2 := h1.const_mul (-β)
  convert h2 using 1
  · funext x; simp [div_eq_mul_inv]
  · simp; ring

set_option maxHeartbeats 1000000 in
/-- **Matérn instance of `gd-ass:boundary` (score part)**, `d = 4`, `θ_J = a`, `A = β²`, `γ = (2, 0)`. -/
theorem maternBoundaryScore {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    BoundaryScoreAss 4 2 0 (maternScore α β) ![2, 0] (β ^ 2) where
  diff := by
    intro a
    fin_cases a
    · show Differentiable ℝ fun ω : EuclideanSpace ℝ (Fin 4) => -β / (α + ‖ω‖ ^ 2)
      intro ω
      have h := (matern_hasDerivAt hα β (‖ω‖ ^ 2) (by positivity)).comp_hasFDerivAt ω
        (hasStrictFDerivAt_norm_sq ω).hasFDerivAt
      exact h.differentiableAt
    · exact differentiable_const _
  bdd := by
    refine ⟨max (β / α) 1, fun a ω => ?_⟩
    fin_cases a
    · show |-β / (α + ‖ω‖ ^ 2)| ≤ _
      rw [abs_div, abs_neg, abs_of_pos hβ, abs_of_pos (by positivity)]
      exact le_trans (div_le_div_of_nonneg_left hβ.le hα (by nlinarith [sq_nonneg ‖ω‖])) (le_max_left _ _)
    · show |(1 : ℝ)| ≤ _
      rw [abs_one]; exact le_max_right _ _
  γJ := by simp; norm_num
  γa := by
    intro a ha
    fin_cases a
    · exact absurd rfl ha
    · simp
  grad := by
    set m := min α 1
    have hm : 0 < m := lt_min hα one_pos
    refine ⟨8 * β / m ^ 2, fun a ω => ?_⟩
    fin_cases a
    · show ‖fderiv ℝ (fun ω : EuclideanSpace ℝ (Fin 4) => -β / (α + ‖ω‖ ^ 2)) ω‖ ≤ _ * wP (![2, 0] 0 + 1) ω
      set t := ‖ω‖
      set u := α + t ^ 2
      have hu : 0 < u := by positivity
      have hg := matern_hasDerivAt hα β (t ^ 2) (by positivity)
      have hN := (hasStrictFDerivAt_norm_sq ω).hasFDerivAt
      have hcomp := hg.comp_hasFDerivAt ω hN
      have hf : (fun ω : EuclideanSpace ℝ (Fin 4) => -β / (α + ‖ω‖ ^ 2)) =
          (fun x : ℝ => -β / (α + x)) ∘ fun x => ‖x‖ ^ 2 := rfl
      rw [hf, hcomp.fderiv]
      have hw : wP (![(2 : ℝ), 0] 0 + 1) ω = ((1 + t) ^ 3)⁻¹ := by
        simp only [wP, Matrix.cons_val_zero]
        rw [show -((2 : ℝ) + 1) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
      rw [hw]
      calc ‖(β / u ^ 2) • (2 • innerSL ℝ ω)‖ = |β / u ^ 2| * ‖(2 : ℕ) • innerSL ℝ ω‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |β / u ^ 2| * (2 * t) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine norm_nsmul_le.trans (le_of_eq ?_)
            simp [innerSL_apply_norm, t]
        _ ≤ 8 * β / m ^ 2 * ((1 + t) ^ 3)⁻¹ := by
            rw [abs_of_pos (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
              (by positivity)]
            have ht : 0 ≤ t := norm_nonneg _
            have hmα : m ≤ α := min_le_left _ _
            have hm1 : m ≤ 1 := min_le_right _ _
            -- `u ≥ m(1+t²) ≥ m(1+t)²/2`
            have hu1 : m * (1 + t) ^ 2 ≤ 2 * u := by
              have h1 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
              simp only [u]
              nlinarith [mul_le_mul_of_nonneg_left h1 hm.le, mul_le_mul_of_nonneg_right hm1 (sq_nonneg t)]
            have hu2 : m ^ 2 * (1 + t) ^ 4 ≤ 4 * u ^ 2 := by
              have h0 : 0 ≤ m * (1 + t) ^ 2 := by positivity
              nlinarith [mul_le_mul hu1 hu1 h0 (by positivity)]
            have ht1 : t * (1 + t) ^ 3 ≤ (1 + t) ^ 4 := by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + t) 3]
            have h5 : 2 * β * (1 + t) ^ 4 ≤ 8 * β / m ^ 2 * u ^ 2 := by
              have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ 2 * β / m ^ 2)
              have k : 2 * β / m ^ 2 * (m ^ 2 * (1 + t) ^ 4) = 2 * β * (1 + t) ^ 4 := by field_simp
              have k2 : 2 * β / m ^ 2 * (4 * u ^ 2) = 8 * β / m ^ 2 * u ^ 2 := by ring
              linarith
            nlinarith [mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 2 * β)]
    · show ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) => (1 : ℝ)) ω‖ ≤ _
      rw [fderiv_const_apply, norm_zero]
      unfold wP; positivity
  limJ := by
    intro η hη
    refine ⟨Real.sqrt (2 * β ^ 2 * α / η), fun ω hω => ?_⟩
    show |‖ω‖ ^ 4 * (-β / (α + ‖ω‖ ^ 2)) ^ 2 - β ^ 2| ≤ η
    set t := ‖ω‖
    set u := α + t ^ 2
    have hu : 0 < u := by positivity
    have ht2 : 2 * β ^ 2 * α / η ≤ t ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * β ^ 2 * α / η)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hω 2
    have key : t ^ 4 * (-β / u) ^ 2 - β ^ 2 = -(β ^ 2 * α * (α + 2 * t ^ 2) / u ^ 2) := by
      simp only [u]; field_simp; ring
    rw [key, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : 2 * β ^ 2 * α ≤ η * t ^ 2 := by rwa [div_le_iff₀' hη] at ht2
    have hut : t ^ 2 ≤ u := by simp only [u]; linarith
    have h2 : η * t ^ 2 * u ≤ η * u ^ 2 := by
      rw [sq u, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hut hη.le) hu.le
    have h3 : β ^ 2 * α * (α + 2 * t ^ 2) ≤ 2 * β ^ 2 * α * u := by
      simp only [u]; nlinarith [mul_pos (pow_pos hβ 2) hα]
    nlinarith [mul_le_mul_of_nonneg_right h1 hu.le]
  env := by
    refine ⟨1, fun a ha ω => ?_⟩
    fin_cases a
    · exact absurd rfl ha
    · show |(1 : ℝ)| ≤ 1 * wP (![(2 : ℝ), 0] 1) ω
      simp [wP]
  blow := by
    refine ⟨Real.sqrt ((volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1)),
      Real.sqrt_pos.2 vol_ball_pos4, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with K hK a ha
    fin_cases a
    · exact absurd rfl ha
    · show _ * K ^ (((4 : ℕ) : ℝ) / 2 - ![(2 : ℝ), 0] 1) ≤ bPaper (maternScore α β) 1 K
      rw [bPaper_matern_one α β hK]
      have : K ^ (((4 : ℕ) : ℝ) / 2 - ![(2 : ℝ), 0] 1) = K ^ 2 := by
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [show ((4 : ℕ) : ℝ) / 2 - 0 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [this, mul_comm]
  gram := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with K hK x
    set i0 : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
    set V := (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1)
    have hV := vol_ball_pos4
    have hsum : ∀ f : {i : Fin 2 // i ≠ 0} → ℝ, ∑ i, f i = f i0 := fun f =>
      Fintype.sum_eq_single i0 fun j hj => absurd (subtype_ne_zero_eq j) hj
    have hb : bPaper (maternScore α β) (i0 : Fin 2) K = K ^ 2 * Real.sqrt V := bPaper_matern_one α β (by linarith)
    have hint : ∀ ω, (∑ i, x i * (maternScore α β i ω / bPaper (maternScore α β) i K)) ^ 2 =
        (x i0 / (K ^ 2 * Real.sqrt V)) ^ 2 := fun ω => by
      rw [hsum (fun i => x i * (maternScore α β i ω / bPaper (maternScore α β) i K)), hb]
      simp only [i0, maternScore_one]; ring
    simp only [hint, setIntegral_const, smul_eq_mul]
    rw [dotProduct, hsum (fun i => x i * x i)]
    -- `|{1 ≤ |ω| ≤ K}| ≥ (K⁴ - 1)|B₁|`
    have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) K) ⊆
        closedAnnulus 1 K ∪ Metric.ball 0 1 := fun ω hω => by
      rw [Metric.mem_closedBall, dist_zero_right] at hω
      by_cases h1 : 1 ≤ ‖ω‖
      · exact Or.inl ⟨h1, hω⟩
      · exact Or.inr (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hvol : (K ^ 4 - 1) * V ≤
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (closedAnnulus 1 K) := by
      have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 4)))
          ((closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin 4))) ∪ Metric.ball 0 1) ≠ ⊤ :=
        (measure_union_lt_top (closedAnnulus_isCompact 1 K).measure_lt_top measure_ball_lt_top).ne
      have h1 := measureReal_mono hsub hfin
      have h2 := measureReal_union_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))))
        (closedAnnulus 1 K : Set (EuclideanSpace ℝ (Fin 4))) (Metric.ball 0 1)
      rw [vol_closedBall4 (by linarith)] at h1
      linarith
    have hK4 : 2 ≤ K ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 4]
    have hsV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV.le
    have hKp : 0 < K ^ 2 := by positivity
    rw [div_pow, mul_pow, hsV]
    have hx := sq_nonneg (x i0)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hV' : 0 < V := hV
    have e : (K ^ 2) ^ 2 = K ^ 4 := by ring
    rw [e]
    have h6 : K ^ 4 * V / 2 ≤ (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (closedAnnulus 1 K) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h6 hx]

/-- `lowerStepInputs_of_boundary` for the Matérn family in `d = 4` (`A = β²`): only the design, `ρ`, `ε' → 0`,
`I_n ⪰ 0` and the trace link remain as hypotheses. -/
theorem matern_lowerStepInputs {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {C Cd C₀ : ℝ} (hC : 0 ≤ C) (hCd : 0 ≤ Cd) :
    ∃ c₁ > 0, ∃ C' ≥ 0, ∃ cb > 0, ∀ (I : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (a a' Xj η R τ r : ℝ)
      (h K ρ ε' oh : ℕ → ℝ), a < 1 → a' < 1 → 0 ≤ Xj → 0 ≤ r →
      (∀ n, 0 < h n) → (∀ n, K n = h n ^ (-(1 - a))) → Tendsto oh atTop (𝓝 0) →
      (∀ᶠ n in atTop, (1 / ((4 : ℕ) : ℝ) - oh n) * Real.log n ≤ Real.log (1 / h n)) →
      (∀ n, 1 ≤ ρ n) → Tendsto ρ atTop atTop → Tendsto (fun n => Real.log (ρ n) / Real.log n) atTop (𝓝 0) →
      Tendsto ε' atTop (𝓝 0) → (∀ n v, 0 ≤ v ⬝ᵥ (I n *ᵥ v)) →
      TraceLinkHyp I 0 (maternScore α β) ![2, 0] C Cd C₀ r R τ a' Xj η K ρ ε' →
      LowerStepInputs I 0 (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 4)))) {v | v 0 = 1} ((4 : ℕ) : ℝ) a a' 0
        Xj (β ^ 2 * Vd 4) c₁ (2 : ℕ)
        (C' * R ^ 2 * (2 * ((4 : ℕ) : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1)))
        (C' * max (2 * Vd 4) cb⁻¹ * τ ^ 2) η :=
  lowerStepInputs_of_boundary (C₀ := C₀) (by norm_num) 0 (maternBoundaryScore hα hβ) (by positivity) hC hCd

end MLEJets.Part1Lower
