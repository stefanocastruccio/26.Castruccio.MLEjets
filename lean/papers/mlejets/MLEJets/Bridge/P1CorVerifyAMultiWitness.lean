import MLEJets.Bridge.P1CorVerifyAMultiIdent
import MLEJets.Bridge.P1CorVerifyWitness

/-!
# A witness for `cor:verify`(a) with `τ` and two boundary coordinates, direction-dependent `σ`, `d = 4`

General:
* `gramDir_posDef_of_indep`: `𝒜 = ∫_Sσσᵀ ≻ 0` for continuous bounded `σ_j` whose combinations `∑w_jσ_j`, `w ≠ 0`,
  do not vanish identically on the sphere (`toSphere` is an open-positive measure).

The family `log f_{ϑ,η}(ω) = τ + θ₁v(ω) + θ₂u(ω) + ηw₃(ω) − 5log(1+|ω|)`, `v(ω) = (2+2|ω|²)^{-1}` and
`u(ω) = 4ω₁²v(ω)²`, so that `|ω|²v → σ₁ ≡ 1/2` and `|ω|²u - σ₂(ω̂) → 0` with the direction-dependent
`σ₂(y) = y₁²`; `𝒜 = [[|S|/4, ∫y₁²/2], [∫y₁²/2, ∫y₁⁴]] ≻ 0`. On the cube design of `[0,1]⁴`,
`Θ = B̄(0,1/2) ⊆ ℝ³` (a box), `H = B̄(0,1/4)`, every hypothesis of `cor_verify_a_multi_main1b_full` is discharged
(`cor_verify_a_multi_witness`), so the result with several boundary coordinates is not vacuous.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open MeasureTheory Filter Topology Real Matrix Metric Set

variable {d q : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`𝒜 ≻ 0` from pointwise independence on the sphere**: if the `σ_j` are continuous and bounded and, for every
`w ≠ 0`, `∑w_jσ_j` is nonzero at some point of `S^{d-1}`, then `gramDir σ` is positive definite. -/
theorem gramDir_posDef_of_indep {σ : Fin q → E → ℝ} (hσc : ∀ j, Continuous (σ j)) {M : ℝ}
    (hσb : ∀ j ω, |σ j ω| ≤ M)
    (hind : ∀ w : Fin q → ℝ, w ≠ 0 → ∃ y : sphere (0 : E) 1, ∑ j, w j * σ j y ≠ 0) :
    (gramDir σ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w hw => ?_⟩
  · have h := gramDir_symm σ
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using h.eq
  rw [star_trivial, ← integral_sphere_sq_eq_gram (fun j => (hσc j).measurable) hσb w]
  obtain ⟨y, hy⟩ := hind w hw
  have hc : Continuous fun y : sphere (0 : E) 1 => (∑ j, w j * σ j y) ^ 2 :=
    (continuous_finsetSum _ fun j _ => continuous_const.mul ((hσc j).comp continuous_subtypeVal)).pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (HasCompactSupport.of_compactSpace _)
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hy)

end MLEJets.Part1Lower

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### The second boundary score `u(ω) = 2ω₁²v(ω)²` -/

/-- `u(ω) = 2ω₁²v(ω)² = ω₁²/{2(1+|ω|²)²}`. -/
noncomputable def uB (ω : E4) : ℝ := 2 * (ω 0) ^ 2 * vB ω ^ 2

lemma coord_abs_le (ω : E4) (i : Fin 4) : |ω i| ≤ ‖ω‖ := by simpa using PiLp.norm_apply_le ω i

lemma coord_sq_le (ω : E4) (i : Fin 4) : ω i ^ 2 ≤ ‖ω‖ ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (coord_abs_le ω i) 2

lemma uB_nonneg (ω : E4) : 0 ≤ uB ω := by unfold uB; positivity

lemma uB_eq (ω : E4) : uB ω = ω 0 ^ 2 / (2 * (1 + ‖ω‖ ^ 2) ^ 2) := by
  unfold uB vB; field_simp

lemma uB_le (ω : E4) : uB ω ≤ wN 2 ‖ω‖ := by
  rw [uB_eq]
  unfold wN
  rw [abs_norm, Real.rpow_neg (by positivity), Real.rpow_two]
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs := coord_sq_le ω 0
  rw [← hr] at hs
  rw [div_le_iff₀ (by positivity)]
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have h1 : ω 0 ^ 2 * (1 + r) ^ 2 ≤ r ^ 2 * (1 + r) ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  nlinarith [sq_nonneg (r - 1), sq_nonneg r, mul_nonneg hr0 (sq_nonneg (r - 1)), pow_nonneg hr0 3,
    pow_nonneg hr0 4, sq_nonneg (r ^ 2 - r), sq_nonneg (r ^ 2 - 1)]

lemma uB_le_one (ω : E4) : uB ω ≤ 1 := (uB_le ω).trans (wN_le_one (by norm_num) _)

lemma uB_even (ω : E4) : uB (-ω) = uB ω := by simp [uB, vB_even]

lemma uB_hasFDerivAt (ω : E4) :
    HasFDerivAt uB ((4 * ω 0 ^ 2 * vB ω) • fderiv ℝ vB ω +
      (4 * ω 0 * vB ω ^ 2) • (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ)) ω := by
  have h0 : HasFDerivAt (fun ω : E4 => ω 0) (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ) ω :=
    PiLp.hasFDerivAt_apply 2 ω 0
  have h := ((h0.pow 2).const_mul 2).mul ((vB_differentiable ω).hasFDerivAt.pow 2)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; unfold uB; ring
  · ext v; simp; ring

lemma uB_differentiable : Differentiable ℝ uB := fun ω => (uB_hasFDerivAt ω).differentiableAt

lemma uB_meas : Measurable uB := uB_differentiable.continuous.measurable

lemma proj0_norm_le : ‖(PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    rw [one_mul, PiLp.proj_apply, Real.norm_eq_abs]; exact coord_abs_le h 0

lemma uB_grad (ω : E4) : ‖fderiv ℝ uB ω‖ ≤ 20 * GaussianLean.R1.wP (((4 : ℕ) : ℝ) / 2 + 1) ω := by
  rw [(uB_hasFDerivAt ω).fderiv]
  have hV := vB_grad ω
  set W := GaussianLean.R1.wP (((4 : ℕ) : ℝ) / 2 + 1) ω with hW
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hW' : W = ((1 + r) ^ 3)⁻¹ := by
    have he : ((4 : ℕ) : ℝ) / 2 + 1 = ((3 : ℕ) : ℝ) := by norm_num
    show (1 + ‖ω‖) ^ (-(((4 : ℕ) : ℝ) / 2 + 1)) = _
    rw [he, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hv0 := (vB_pos ω).le
  have hvr : r ^ 2 * vB ω ≤ 1 / 2 := by
    unfold vB; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
  have habs := coord_abs_le ω 0
  have hs := coord_sq_le ω 0
  rw [← hr] at habs hs
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |4 * ω 0 ^ 2 * vB ω| * ‖fderiv ℝ vB ω‖ ≤ 16 * W := by
    rw [abs_of_nonneg (by positivity)]
    calc 4 * ω 0 ^ 2 * vB ω * ‖fderiv ℝ vB ω‖ ≤ 4 * (r ^ 2 * vB ω) * (8 * W) := by
          have : ω 0 ^ 2 * vB ω ≤ r ^ 2 * vB ω := mul_le_mul_of_nonneg_right hs hv0
          have := mul_le_mul this hV (norm_nonneg _) (by positivity)
          nlinarith
      _ ≤ 4 * (1 / 2) * (8 * W) := by
          have : 0 ≤ W := by rw [hW']; positivity
          gcongr
      _ = 16 * W := by ring
  have h2 : |4 * ω 0 * vB ω ^ 2| * ‖(PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ)‖ ≤ 4 * W := by
    refine (mul_le_of_le_one_right (abs_nonneg _) proj0_norm_le).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), abs_of_nonneg (by positivity : 0 ≤ vB ω ^ 2)]
    calc 4 * |ω 0| * vB ω ^ 2 ≤ 4 * r * vB ω ^ 2 := by gcongr
      _ ≤ 4 * W := by
          rw [hW']
          unfold vB
          rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (r - 1), sq_nonneg r, mul_nonneg hr0 (sq_nonneg (r - 1)), pow_nonneg hr0 3,
            pow_nonneg hr0 4, sq_nonneg (r ^ 2 - r), sq_nonneg (r ^ 2 - 1), mul_nonneg hr0 (sq_nonneg (r - 2))]
  linarith

/-! ### The angular functions and their Gram matrix -/

/-- `σ₁ ≡ 1/2`, `σ₂(y) = min(y₁², 1)/2` (`= y₁²/2` on the sphere). -/
noncomputable def mσ : Fin 2 → E4 → ℝ := ![fun _ => 1 / 2, fun y => min (y 0 ^ 2) 1 / 2]

lemma mσ_cont (j : Fin 2) : Continuous (mσ j) := by
  fin_cases j
  · exact continuous_const
  · show Continuous fun y : E4 => min (y 0 ^ 2) 1 / 2
    have : Continuous fun y : E4 => y 0 := (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : E4 →L[ℝ] ℝ).continuous
    fun_prop

lemma mσ_bound (j : Fin 2) (y : E4) : |mσ j y| ≤ 1 := by
  fin_cases j
  · show |(1 : ℝ) / 2| ≤ 1; norm_num [abs_of_pos]
  · show |min (y 0 ^ 2) 1 / 2| ≤ 1
    have h0 : 0 ≤ min (y 0 ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    rw [abs_of_nonneg (by positivity)]
    linarith [min_le_right (y 0 ^ 2) 1]

lemma mσ_gram_posDef : (Part1Lower.gramDir mσ).PosDef := by
  refine Part1Lower.gramDir_posDef_of_indep mσ_cont mσ_bound fun w hw => ?_
  have hs : ∀ i : Fin 4, EuclideanSpace.single i (1 : ℝ) ∈ sphere (0 : E4) 1 := fun i => by
    exact mem_sphere_zero_iff_norm.2 ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).1 i)
  by_contra hc
  push Not at hc
  have h1 := hc ⟨_, hs 1⟩
  have h0 := hc ⟨_, hs 0⟩
  simp [mσ, Fin.sum_univ_two, PiLp.single_apply] at h0 h1
  apply hw
  funext j
  fin_cases j
  · simpa using h1
  · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]; linarith

/-- `|ω|²v(ω) → 1/2`. -/
lemma vB_lim2 : ∀ η > 0, ∃ R : ℝ, ∀ ω : E4, R ≤ ‖ω‖ → |‖ω‖ ^ 2 * vB ω - 1 / 2| ≤ η := by
  intro η hη
  refine ⟨1 / η, fun ω hω => ?_⟩
  set r := ‖ω‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hηr : 1 ≤ η * r := by rwa [div_le_iff₀' hη] at hω
  have e : r ^ 2 * vB ω - 1 / 2 = -(1 / (2 * (1 + r ^ 2))) := by
    unfold vB; field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (r - 1), mul_nonneg hη.le (sq_nonneg (r - 1)), mul_nonneg hη.le (sq_nonneg r)]

/-- `|ω|²u(ω) - σ₂(ω̂) → 0` uniformly. -/
lemma uB_lim2 : ∀ η > 0, ∃ R : ℝ, ∀ ω : E4, R ≤ ‖ω‖ →
    |‖ω‖ ^ 2 * uB ω - Part1Lower.dirN (mσ 1) ω| ≤ η := by
  intro η hη
  refine ⟨1 / η, fun ω hω => ?_⟩
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hηr : 1 ≤ η * r := by rwa [div_le_iff₀' hη] at hω
  have hrp : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hηr; simp at hηr; linarith
  have hs := coord_sq_le ω 0
  rw [← hr] at hs
  have hdir : Part1Lower.dirN (mσ 1) ω = ω 0 ^ 2 / (2 * r ^ 2) := by
    show min ((r⁻¹ • ω) 0 ^ 2) 1 / 2 = _
    have hc : (r⁻¹ • ω) 0 = r⁻¹ * ω 0 := by simp
    have hle : (r⁻¹ * ω 0) ^ 2 ≤ 1 := by
      rw [mul_pow, inv_pow]
      rw [← div_eq_inv_mul, div_le_one (by positivity)]; exact hs
    rw [hc, min_eq_left hle, mul_pow, inv_pow]
    field_simp
  rw [hdir, uB_eq, ← hr]
  have e : r ^ 2 * (ω 0 ^ 2 / (2 * (1 + r ^ 2) ^ 2)) - ω 0 ^ 2 / (2 * r ^ 2) =
      -(ω 0 ^ 2 * (1 + 2 * r ^ 2) / (2 * r ^ 2 * (1 + r ^ 2) ^ 2)) := by
    field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h1 : ω 0 ^ 2 * (1 + 2 * r ^ 2) ≤ r ^ 2 * (1 + 2 * r ^ 2) := mul_le_mul_of_nonneg_right hs (by positivity)
  have h2 : r ^ 2 * (1 + 2 * r ^ 2) ≤ η * (2 * r ^ 2 * (1 + r ^ 2) ^ 2) := by
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have key : 1 + 2 * r ^ 2 ≤ η * (2 * (1 + r ^ 2) ^ 2) := by
      nlinarith [mul_nonneg hη.le (sq_nonneg (r - 1)), mul_nonneg hη.le (sq_nonneg r),
        mul_nonneg (mul_nonneg hη.le hr0) (sq_nonneg r), pow_nonneg hr0 3, pow_nonneg hr0 4,
        mul_nonneg hη.le (pow_nonneg hr0 4), mul_nonneg hη.le (pow_nonneg hr0 3)]
    nlinarith
  linarith

/-! ### The family -/

/-- The log-density `τ + θ₁v + θ₂u + ηw₃ − 5log(1+|ω|)`. -/
noncomputable def mℓ (θ : Fin 3 → ℝ) (η : ℝ) (ω : E4) : ℝ :=
  θ 0 + θ 1 * vB ω + θ 2 * uB ω + η * wN 3 ‖ω‖ - 5 * Real.log (1 + ‖ω‖)

/-- Its `θ`-gradient. -/
noncomputable def mDℓ (ω : E4) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    vB ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
    uB ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

lemma mDℓ_single (ω : E4) (a : Fin 3) : mDℓ ω (Pi.single a 1) = ![1, vB ω, uB ω] a := by
  fin_cases a <;> simp [mDℓ]

lemma mℓ_truth (ω : E4) : mℓ 0 0 ω = bℓ 0 0 ω := by simp [mℓ, bℓ]

/-- **The family** (`θ₀ = 0`, `η₀ = 0`, closed unit balls, `C_ℓ = 1`, `γ = (0, 2, 2)`, `γ' = 3`, `s = 5`). -/
noncomputable def mFamily : P1ScoreFamily 3 ℝ 4 where
  ℓ := mℓ
  Dℓ _ _ ω := mDℓ ω
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ ω := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (wN 3 ‖ω‖)
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := 5
  γ := ![0, 2, 2]
  γ' := 3
  U := Metric.closedBall 0 1
  H' := Metric.closedBall 0 1
  Cℓ := 1
  RU := 1
  RH := 1
  s_gt := by norm_num
  γ_nonneg a := by fin_cases a <;> simp
  γ'_gt := by norm_num
  U_convex := convex_closedBall _ _
  H'_convex := convex_closedBall _ _
  θ0_mem := Metric.mem_closedBall_self zero_le_one
  η0_mem := Metric.mem_closedBall_self zero_le_one
  U_bd θ h := by simpa [dist_eq_norm] using h
  H'_bd η h := by simpa [dist_eq_norm] using h
  Cℓ_nonneg := zero_le_one
  d1 θ η ω := by
    have e : (fun t : Fin 3 → ℝ => mℓ t η ω) = fun t =>
        mDℓ ω t + (η * wN 3 ‖ω‖ - 5 * Real.log (1 + ‖ω‖)) := by
      funext t; simp [mℓ, mDℓ]; ring
    rw [e]; exact (mDℓ ω).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := by
    have e : (fun e : ℝ => mℓ θ e ω) = fun e =>
        (θ 0 + θ 1 * vB ω + θ 2 * uB ω - 5 * Real.log (1 + ‖ω‖)) + e * wN 3 ‖ω‖ := by
      funext e; simp [mℓ]; ring
    rw [e]
    have := ((hasDerivAt_id η).mul_const (wN 3 ‖ω‖)).const_add
      (θ 0 + θ 1 * vB ω + θ 2 * uB ω - 5 * Real.log (1 + ‖ω‖))
    refine this.hasFDerivAt.congr_fderiv ?_
    ext; simp
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold mℓ
    exact (((measurable_const.add (measurable_const.mul vB_meas)).add (measurable_const.mul uB_meas)).add
      (measurable_const.mul (measurable_wN 3))).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_norm)))
  measD θ η a := by
    simp only [mDℓ_single]
    fin_cases a
    · exact measurable_const
    · exact vB_meas
    · exact uB_meas
  even θ η ω := by simp [mℓ, vB_even, uB_even]
  c0 := 1
  C0 := 1
  c0_pos := one_pos
  lo ω := by
    have : Real.exp (mℓ 0 0 ω) = (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [mℓ]; ring_nf
    rw [this, one_mul]
  hi ω := by
    have : Real.exp (mℓ 0 0 ω) = (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [mℓ]; ring_nf
    rw [this, one_mul]
  b1 θ _ η _ a ω := by
    rw [mDℓ_single]
    fin_cases a
    · simp [wN]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
      rw [abs_of_pos (vB_pos ω)]; exact vB_le ω
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, one_mul]
      rw [abs_of_nonneg (uB_nonneg ω)]; exact uB_le ω
  b2 θ _ η _ a b ω := by
    have : |((0 : (Fin 3 → ℝ) →L[ℝ] ℝ) (Pi.single b 1))| = 0 := by simp
    refine this.le.trans ?_
    exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  bη θ _ η _ ω := by
    rw [ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, abs_of_nonneg (wN_nonneg _ _), one_mul]
    exact mul_le_of_le_one_left (wN_nonneg _ _) ContinuousLinearMap.norm_id_le
  bηd a θ _ η _ ω := by
    have : ‖(0 : ℝ →L[ℝ] ℝ)‖ = 0 := norm_zero
    refine this.le.trans ?_
    exact mul_nonneg zero_le_one (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  locDom θ η := by
    refine ⟨1, one_pos, max (Real.exp (3 * (‖θ‖ + 1) + |η|)) 1, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have hc : ∀ i, |t i| ≤ ‖θ‖ + 1 := fun i => by
        have := norm_le_pi_norm t i; rw [Real.norm_eq_abs] at this; linarith
      have w1 := (vB_pos ω).le
      have w1' := vB_le_one ω
      have u1 := uB_nonneg ω
      have u1' := uB_le_one ω
      have w2 := wN_nonneg 3 ‖ω‖
      have w2' := wN_le_one (by norm_num : (0 : ℝ) ≤ 3) ‖ω‖
      have hb : t 0 + t 1 * vB ω + t 2 * uB ω + η * wN 3 ‖ω‖ ≤ 3 * (‖θ‖ + 1) + |η| := by
        have key : ∀ (c g : ℝ), 0 ≤ g → g ≤ 1 → c * g ≤ |c| := fun c g h0 h1 =>
          calc c * g ≤ |c| * g := mul_le_mul_of_nonneg_right (le_abs_self _) h0
            _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = |c| := mul_one _
        have a1 := key (t 1) _ w1 w1'
        have a2 := key (t 2) _ u1 u1'
        have a3 := key η _ w2 w2'
        linarith [le_abs_self (t 0), hc 0, hc 1, hc 2]
      have e : Real.exp (mℓ t η ω) = Real.exp (t 0 + t 1 * vB ω + t 2 * uB ω + η * wN 3 ‖ω‖) *
          (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; unfold mℓ; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hb).trans (le_max_left _ _)) (by positivity)
    · show |mDℓ ω (Pi.single a 1)| ≤ _
      rw [mDℓ_single]
      refine le_trans ?_ (le_max_right _ _)
      fin_cases a
      · simp
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_of_pos (vB_pos ω)]; exact vB_le_one ω
      · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [abs_of_nonneg (uB_nonneg ω)]; exact uB_le_one ω

/-- **The family on the open unit balls** (a `P1ScoreLocal'`). -/
noncomputable def mLocal : P1ScoreLocal' 3 ℝ 4 :=
  mFamily.toLocal' (ball 0 1) (ball 0 1)
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩

lemma mLocal_scoreC2 : mLocal.ScoreC2 := by
  intro ω
  refine ContDiff.contDiffOn ?_
  simp only [mLocal, P1ScoreFamily.toLocal', mFamily, mℓ]
  fun_prop

lemma mLocal_sc (ω : E4) (a : Fin 3) :
    mLocal.Dℓ mLocal.θ0 mLocal.η0 ω (Pi.single a 1) = ![1, vB ω, uB ω] a := mDℓ_single ω a

lemma mLocal_scj (j : Fin 2) :
    (fun ω => mLocal.Dℓ mLocal.θ0 mLocal.η0 ω (Pi.single j.succ 1)) = ![vB, uB] j := by
  funext ω
  rw [mLocal_sc]
  fin_cases j <;> rfl

/-! ### The parameter sets -/

/-- `Θ = B̄(0,1/2) ⊆ ℝ³` (a box for the sup norm). -/
noncomputable def mΘ : Set (Fin 3 → ℝ) := closedBall 0 (1 / 2)

lemma mΘ_compact : IsCompact mΘ := isCompact_closedBall _ _
lemma mΘ_convex : Convex ℝ mΘ := convex_closedBall _ _
lemma mΘ_U : mΘ ⊆ mLocal.U := closedBall_subset_ball (by norm_num)
lemma mΘ_nhds : mΘ ∈ 𝓝 mLocal.θ0 := closedBall_mem_nhds _ (by norm_num)

lemma mΘ_proj : ∀ ϑ ∈ mΘ, mLocal.θ0 + P1ScoreFamily.bdir mLocal.θ0 ϑ ∈ mΘ := by
  intro ϑ hϑ
  have h0 : mLocal.θ0 = 0 := rfl
  rw [h0]
  simp only [mΘ, mem_closedBall_zero_iff] at hϑ ⊢
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun a => ?_
  have h1 := norm_le_pi_norm ϑ a
  by_cases ha : a = 0
  · subst ha; simp [P1ScoreFamily.bdir]
  · simp only [zero_add, P1ScoreFamily.bdir, Function.update_apply, ha, ite_false, sub_zero]
    linarith

lemma m_scale : ∀ ϑ ∈ mΘ, ∀ ω, mLocal.ℓ ϑ mLocal.η0 ω =
    (ϑ 0 - mLocal.θ0 0) + mLocal.ℓ (mLocal.θ0 + P1ScoreFamily.bdir mLocal.θ0 ϑ) mLocal.η0 ω := by
  intro ϑ _ ω
  show mℓ ϑ 0 ω = (ϑ 0 - (0 : Fin 3 → ℝ) 0) + mℓ (0 + P1ScoreFamily.bdir 0 ϑ) 0 ω
  simp [mℓ, P1ScoreFamily.bdir, Function.update_apply]
  ring

lemma m_slow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E4, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
    Real.exp (mLocal.ℓ mLocal.θ0 mLocal.η0 ω) / Real.exp (mLocal.ℓ mLocal.θ0 mLocal.η0 (ω + ζ)) ≤ 1 + ε := by
  intro R hR ε hε
  obtain ⟨ρ₀, h⟩ := b_slow R hR ε hε
  refine ⟨ρ₀, fun ω ζ hω hζ => ?_⟩
  show Real.exp (mℓ 0 0 ω) / Real.exp (mℓ 0 0 (ω + ζ)) ≤ 1 + ε
  rw [mℓ_truth, mℓ_truth]
  exact h ω ζ hω hζ

lemma rpow_four_half (r : ℝ) : r ^ (((4 : ℕ) : ℝ) / 2) = r ^ 2 := by
  rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`cor:verify`(a) with `τ` and two boundary coordinates, witness** (`d = 4`, unit cube, the direction-dependent
`σ₂(y) = y₁²/2`, `𝒜 ≻ 0`): every hypothesis of `cor_verify_a_multi_main1b_full` holds for `mLocal` on the cube
design, so `ass:info`, `ass:ident` and the maximum-likelihood clause of `thm:main1`(b) hold there. -/
theorem cor_verify_a_multi_witness :
    let Pe := (P1ScoreLocal.retΘ mLocal.toLocal mΘ_compact mΘ_convex mΘ_U (mem_of_mem_nhds mΘ_nhds)).extend
      (1 / 2) (by norm_num)
    let x := Part1Lower.cubePt 4
    let hx := fun n => Part1Lower.cubePt_injective (d := 4) (by norm_num) n
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) mΘ
      (Part1Lower.unitCube 4)
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Part1Lower.unitCube 4))
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    InfoAss M ∧ IdentAss M bH ∧
    (∀ H₁ ∈ ({{(0 : ℝ)}, bH} : Set (Set ℝ)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 3 → ℝ) × ℝ,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ bH, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe x hx M
  have hHsub : bH ⊆ ball (0 : ℝ) 1 := closedBall_subset_ball (by norm_num)
  exact mLocal.cor_verify_a_multi_main1b_full (R := 1 / 2) (by norm_num) (by norm_num) hx mΘ_compact mΘ_convex
    mΘ_U mΘ_nhds mLocal_scoreC2 Part1Lower.unitCube_bounded
    (Part1Lower.unitCube_convex.addHaar_frontier volume) (by rw [Part1Lower.unitCube_volume]; norm_num)
    (fun n j => Part1Lower.cubePt_mem j) (Part1Lower.assDesign_cube (by norm_num))
    (fun ω => by rw [mLocal_sc]; simp) rfl
    (fun j => (show mLocal.γ j.succ = 2 by fin_cases j <;> rfl).trans (by norm_num))
    (fun j => by rw [mLocal_scj]; fin_cases j; exacts [vB_differentiable, uB_differentiable]) (Cg := 20)
    (fun j ω => by
      rw [mLocal_scj]
      fin_cases j
      · exact (vB_grad ω).trans (by
          have : 0 ≤ GaussianLean.R1.wP (((4 : ℕ) : ℝ) / 2 + 1) ω := by
            show 0 ≤ (1 + ‖ω‖) ^ _; positivity
          linarith)
      · exact uB_grad ω)
    (σ := mσ) (M := 1) (fun j => (mσ_cont j).measurable) mσ_bound
    (fun η hη => by
      obtain ⟨R1, h1⟩ := vB_lim2 η hη
      obtain ⟨R2, h2⟩ := uB_lim2 η hη
      refine ⟨max R1 R2, fun j ω hω => ?_⟩
      have hs := congrFun (mLocal_scj j) ω
      rw [hs, rpow_four_half]
      fin_cases j
      · have := h1 ω ((le_max_left _ _).trans hω)
        simpa [mσ, Part1Lower.dirN] using this
      · exact h2 ω ((le_max_right _ _).trans hω))
    mσ_gram_posDef m_slow mΘ_proj m_scale hHsub (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
    (convex_closedBall _ _) (mem_closedBall_self (by norm_num))
    (Set.Nonempty.intrinsicInterior (convex_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩)
    (mem_closedBall_self (by norm_num))

end MLEJets.Bridge
