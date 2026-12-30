import MLEJets.Bridge.P1CorVerifyMain
import MLEJets.MaternWitness

/-!
# A witness for `cor:verify`(a) ⇒ `thm:main1`(b) (`τ` + one boundary coordinate), `d = 4`, unit-cube design

The family `log f_{ϑ,η}(ω) = τ + θ v(ω) + η w_3(ω) − 5 log(1+|ω|)`, `v(ω) = (2+2|ω|²)^{-1}` (boundary order
`d/2 = 2`: `|ω|⁴v² → 1/4`; `v` smooth, `|∇v| ≤ 8(1+|ω|)^{-3}`), `U = B(0,1) ⊆ ℝ²`, `H' = B(0,1) ⊆ ℝ`, on the cube
design `cubePt 4` of `[0,1]⁴` (`ass:design`, `assDesign_cube`), `Θ = B̄(0,1/2)`, `H = B̄(0,1/4)`.
Every hypothesis of `cor_verify_a_main1b_full` is discharged (`cor_verify_a_witness`).
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric

set_option linter.unusedSectionVars false

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- `v(ω) = (2 + 2|ω|²)^{-1}`. -/
noncomputable def vB (ω : E4) : ℝ := (2 + 2 * ‖ω‖ ^ 2)⁻¹

lemma vB_pos (ω : E4) : 0 < vB ω := by unfold vB; positivity

lemma vB_le (ω : E4) : vB ω ≤ wN 2 ‖ω‖ := by
  unfold vB wN
  rw [abs_norm, Real.rpow_neg (by positivity), Real.rpow_two]
  exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (‖ω‖ - 1)])

lemma vB_le_one (ω : E4) : vB ω ≤ 1 := (vB_le ω).trans (wN_le_one (by norm_num) _)

lemma vB_meas : Measurable vB := by unfold vB; fun_prop

lemma vB_even (ω : E4) : vB (-ω) = vB ω := by simp [vB]

/-- The log-density. -/
noncomputable def bℓ (θ : Fin 2 → ℝ) (η : ℝ) (ω : E4) : ℝ :=
  θ 0 + θ 1 * vB ω + η * wN 3 ‖ω‖ - 5 * Real.log (1 + ‖ω‖)

/-- Its `θ`-gradient `e₀* + v(ω)e₁*`. -/
noncomputable def bDℓ (ω : E4) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    vB ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

lemma bDℓ_single (ω : E4) (a : Fin 2) : bDℓ ω (Pi.single a 1) = if a = 0 then 1 else vB ω := by
  fin_cases a <;> simp [bDℓ]

/-- **The family** (`θ₀ = 0`, `η₀ = 0`, `U`, `H'` the closed unit balls, `C_ℓ = 1`, `γ = (0, 2)`, `γ' = 3`, `s = 5`). -/
noncomputable def bFamily : P1ScoreFamily 2 ℝ 4 where
  ℓ := bℓ
  Dℓ _ _ ω := bDℓ ω
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ ω := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (wN 3 ‖ω‖)
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := 5
  γ := ![0, 2]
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
    have e : (fun t : Fin 2 → ℝ => bℓ t η ω) = fun t =>
        bDℓ ω t + (η * wN 3 ‖ω‖ - 5 * Real.log (1 + ‖ω‖)) := by
      funext t; simp [bℓ, bDℓ]; ring
    rw [e]; exact (bDℓ ω).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := by
    have e : (fun e : ℝ => bℓ θ e ω) = fun e =>
        (θ 0 + θ 1 * vB ω - 5 * Real.log (1 + ‖ω‖)) + e * wN 3 ‖ω‖ := by
      funext e; simp [bℓ]; ring
    rw [e]
    have := ((hasDerivAt_id η).mul_const (wN 3 ‖ω‖)).const_add
      (θ 0 + θ 1 * vB ω - 5 * Real.log (1 + ‖ω‖))
    refine this.hasFDerivAt.congr_fderiv ?_
    ext; simp
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold bℓ
    exact ((measurable_const.add (measurable_const.mul vB_meas)).add
      (measurable_const.mul (measurable_wN 3))).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_const.add measurable_norm)))
  measD θ η a := by
    simp only [bDℓ_single]
    split_ifs
    · exact measurable_const
    · exact vB_meas
  even θ η ω := by simp [bℓ, vB_even]
  c0 := 1
  C0 := 1
  c0_pos := one_pos
  lo ω := by
    have : Real.exp (bℓ 0 0 ω) = (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [bℓ]; ring_nf
    rw [this, one_mul]
  hi ω := by
    have : Real.exp (bℓ 0 0 ω) = (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; simp [bℓ]; ring_nf
    rw [this, one_mul]
  b1 θ _ η _ a ω := by
    rw [bDℓ_single]
    fin_cases a
    · simp [wN]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul]
      rw [abs_of_pos (vB_pos ω)]; exact vB_le ω
  b2 θ _ η _ a b ω := by
    have : |((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (Pi.single b 1))| = 0 := by simp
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
    refine ⟨1, one_pos, max (Real.exp (2 * (‖θ‖ + 1) + |η|)) 1, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have h0 : |t 0| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 0; rw [Real.norm_eq_abs] at this; linarith
      have h1 : |t 1| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 1; rw [Real.norm_eq_abs] at this; linarith
      have w1 := (vB_pos ω).le
      have w1' := vB_le_one ω
      have w2 := wN_nonneg 3 ‖ω‖
      have w2' := wN_le_one (by norm_num : (0 : ℝ) ≤ 3) ‖ω‖
      have hb : t 0 + t 1 * vB ω + η * wN 3 ‖ω‖ ≤ 2 * (‖θ‖ + 1) + |η| := by
        have a1 : t 1 * vB ω ≤ |t 1| := by
          calc t 1 * vB ω ≤ |t 1| * vB ω := mul_le_mul_of_nonneg_right (le_abs_self _) w1
            _ ≤ |t 1| * 1 := mul_le_mul_of_nonneg_left w1' (abs_nonneg _)
            _ = |t 1| := mul_one _
        have a2 : η * wN 3 ‖ω‖ ≤ |η| := by
          calc η * wN 3 ‖ω‖ ≤ |η| * wN 3 ‖ω‖ := mul_le_mul_of_nonneg_right (le_abs_self _) w2
            _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left w2' (abs_nonneg _)
            _ = |η| := mul_one _
        linarith [le_abs_self (t 0)]
      have e : Real.exp (bℓ t η ω) = Real.exp (t 0 + t 1 * vB ω + η * wN 3 ‖ω‖) *
          (1 + ‖ω‖) ^ (-(5 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]; unfold bℓ; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 hb).trans (le_max_left _ _)) (by positivity)
    · show |bDℓ ω (Pi.single a 1)| ≤ _
      rw [bDℓ_single]
      refine le_trans ?_ (le_max_right _ _)
      split_ifs
      · simp
      · rw [abs_of_pos (vB_pos ω)]; exact vB_le_one ω

/-- **The family on the open unit balls** (a `P1ScoreLocal'`). -/
noncomputable def bLocal : P1ScoreLocal' 2 ℝ 4 :=
  bFamily.toLocal' (ball 0 1) (ball 0 1)
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩

lemma bLocal_scoreC2 : bLocal.ScoreC2 := by
  intro ω
  refine ContDiff.contDiffOn ?_
  simp only [bLocal, P1ScoreFamily.toLocal', bFamily, bℓ]
  fun_prop

lemma bLocal_sc (ω : E4) (a : Fin 2) :
    bLocal.Dℓ bLocal.θ0 bLocal.η0 ω (Pi.single a 1) = if a = 0 then 1 else vB ω := bDℓ_single ω a

/-! ### The analytic facts about `v` -/

lemma vB_hasFDerivAt (ω : E4) :
    HasFDerivAt vB (-((2 + 2 * ‖ω‖ ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • (2 • (innerSL ℝ ω).comp
      (ContinuousLinearMap.id ℝ E4)))) ω := by
  have h1 : HasFDerivAt (fun y : E4 => ‖y‖ ^ 2) (2 • (innerSL ℝ ω).comp (ContinuousLinearMap.id ℝ E4)) ω :=
    (hasFDerivAt_id ω).norm_sq
  have h2 : HasFDerivAt (fun y : E4 => 2 + 2 * ‖y‖ ^ 2)
      ((2 : ℝ) • (2 • (innerSL ℝ ω).comp (ContinuousLinearMap.id ℝ E4))) ω :=
    (h1.const_smul (2 : ℝ)).const_add 2
  exact (hasDerivAt_inv (by positivity : (2 + 2 * ‖ω‖ ^ 2) ≠ 0)).comp_hasFDerivAt ω h2

lemma vB_differentiable : Differentiable ℝ vB := fun ω => (vB_hasFDerivAt ω).differentiableAt

lemma vB_grad (ω : E4) : ‖fderiv ℝ vB ω‖ ≤ 8 * GaussianLean.R1.wP (((4 : ℕ) : ℝ) / 2 + 1) ω := by
  rw [(vB_hasFDerivAt ω).fderiv]
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hn : ‖(-((2 + 2 * r ^ 2) ^ 2)⁻¹ • ((2 : ℝ) • (2 • (innerSL ℝ ω).comp
      (ContinuousLinearMap.id ℝ E4))) : E4 →L[ℝ] ℝ)‖ ≤ ((2 + 2 * r ^ 2) ^ 2)⁻¹ * (4 * r) := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_two]
    have : ‖(2 • (innerSL ℝ ω).comp (ContinuousLinearMap.id ℝ E4) : E4 →L[ℝ] ℝ)‖ ≤ 2 * r := by
      rw [two_smul]
      refine (norm_add_le _ _).trans ?_
      have h := ContinuousLinearMap.opNorm_comp_le (innerSL ℝ ω) (ContinuousLinearMap.id ℝ E4)
      rw [innerSL_apply_norm] at h
      have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E4)
      have : ‖(innerSL ℝ ω).comp (ContinuousLinearMap.id ℝ E4)‖ ≤ r := h.trans (by
        calc ‖ω‖ * ‖ContinuousLinearMap.id ℝ E4‖ ≤ ‖ω‖ * 1 := mul_le_mul_of_nonneg_left hid hr0
          _ = r := mul_one _)
      linarith
    linarith
  refine hn.trans ?_
  have he : ((4 : ℕ) : ℝ) / 2 + 1 = ((3 : ℕ) : ℝ) := by norm_num
  show _ ≤ 8 * (1 + ‖ω‖) ^ (-(((4 : ℕ) : ℝ) / 2 + 1))
  rw [he, Real.rpow_neg (by positivity), Real.rpow_natCast, ← hr]
  have hA : 0 < (2 + 2 * r ^ 2) ^ 2 := by positivity
  have hB : 0 < (1 + r) ^ 3 := by positivity
  rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ hA hB]
  nlinarith [sq_nonneg (r - 1), sq_nonneg r, mul_nonneg hr0 (sq_nonneg (r - 1)), pow_nonneg hr0 3,
    pow_nonneg hr0 4, mul_nonneg hr0 (sq_nonneg r)]

lemma vB_lim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E4, R ≤ ‖ω‖ → |‖ω‖ ^ 4 * vB ω ^ 2 - 1 / 4| ≤ η := by
  intro η hη
  refine ⟨1 / η, fun ω hω => ?_⟩
  set r := ‖ω‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hηr : 1 ≤ η * r := by rwa [div_le_iff₀' hη] at hω
  have e : r ^ 4 * vB ω ^ 2 - 1 / 4 = -((2 * r ^ 2 + 1) / (4 * (1 + r ^ 2) ^ 2)) := by
    unfold vB; field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (r - 1), mul_nonneg hη.le (sq_nonneg (r - 1)), mul_nonneg hη.le (sq_nonneg r),
    mul_nonneg (mul_nonneg hη.le hr0) (sq_nonneg r)]

lemma b_slow : ∀ R > 0, ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ω ζ : E4, ρ₀ ≤ ‖ω‖ → ‖ζ‖ ≤ R →
    Real.exp (bℓ 0 0 ω) / Real.exp (bℓ 0 0 (ω + ζ)) ≤ 1 + ε := by
  intro R hR ε hε
  have hL : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  refine ⟨5 * R / Real.log (1 + ε), fun ω ζ hω hζ => ?_⟩
  rw [← Real.exp_sub]
  have hp : 0 < 1 + ‖ω‖ := by positivity
  have hq : 0 < 1 + ‖ω + ζ‖ := by positivity
  have e : bℓ 0 0 ω - bℓ 0 0 (ω + ζ) = 5 * Real.log ((1 + ‖ω + ζ‖) / (1 + ‖ω‖)) := by
    rw [Real.log_div hq.ne' hp.ne']; simp [bℓ]; ring
  rw [e]
  have h1 : Real.log ((1 + ‖ω + ζ‖) / (1 + ‖ω‖)) ≤ R / (1 + ‖ω‖) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hp.ne', div_le_div_iff_of_pos_right hp]
    linarith [norm_add_le ω ζ]
  have hρ : 0 < 5 * R / Real.log (1 + ε) := by positivity
  have h2 : 5 * (R / (1 + ‖ω‖)) ≤ Real.log (1 + ε) := by
    rw [mul_div_assoc', div_le_iff₀ hp]
    rw [div_le_iff₀ hL] at hω
    nlinarith
  calc Real.exp (5 * Real.log ((1 + ‖ω + ζ‖) / (1 + ‖ω‖))) ≤ Real.exp (Real.log (1 + ε)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 1 + ε := Real.exp_log (by linarith)

/-! ### The parameter sets -/

/-- `Θ = B̄(0,1/2)`. -/
noncomputable def bΘ : Set (Fin 2 → ℝ) := closedBall 0 (1 / 2)
/-- `H = B̄(0,1/4)`. -/
noncomputable def bH : Set ℝ := closedBall 0 (1 / 4)

lemma bΘ_compact : IsCompact bΘ := isCompact_closedBall _ _
lemma bΘ_convex : Convex ℝ bΘ := convex_closedBall _ _
lemma bΘ_U : bΘ ⊆ bLocal.U := closedBall_subset_ball (by norm_num)
lemma bΘ_nhds : bΘ ∈ 𝓝 bLocal.θ0 := closedBall_mem_nhds _ (by norm_num)

lemma bΘ_proj : ∀ ϑ ∈ bΘ, bLocal.θ0 + (ϑ 1 - bLocal.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ bΘ := by
  intro ϑ hϑ
  have h0 : bLocal.θ0 = 0 := rfl
  rw [h0]
  simp only [bΘ, mem_closedBall_zero_iff] at hϑ ⊢
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun a => ?_
  have h1 := norm_le_pi_norm ϑ 1
  fin_cases a
  · simp
  · simp only [zero_add, Pi.zero_apply, sub_zero, Fin.mk_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    linarith

lemma b_scale : ∀ ϑ ∈ bΘ, ∀ ω, bLocal.ℓ ϑ bLocal.η0 ω =
    (ϑ 0 - bLocal.θ0 0) + bLocal.ℓ (bLocal.θ0 + (ϑ 1 - bLocal.θ0 1) • (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ))
      bLocal.η0 ω := by
  intro ϑ _ ω
  show bℓ ϑ 0 ω = (ϑ 0 - (0 : Fin 2 → ℝ) 0) + bℓ (0 + (ϑ 1 - (0 : Fin 2 → ℝ) 1) • Pi.single 1 1) 0 ω
  simp [bℓ]; ring

/-- **`cor:verify`(a) ⇒ `thm:main1`(b), witness** (`τ` + one boundary coordinate, `d = 4`, unit cube): every
hypothesis of `cor_verify_a_main1b_full` holds for `bLocal` on the cube design, so `ass:info`, `ass:ident` and the
maximum-likelihood clause of `thm:main1`(b) hold there. -/
theorem cor_verify_a_witness :
    let Pe := (P1ScoreLocal.retΘ bLocal.toLocal bΘ_compact bΘ_convex bΘ_U (mem_of_mem_nhds bΘ_nhds)).extend
      (1 / 2) (by norm_num)
    let x := Part1Lower.cubePt 4
    let hx := fun n => Part1Lower.cubePt_injective (d := 4) (by norm_num) n
    let M := P1ScoreFamily.model Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) bΘ
      (Part1Lower.unitCube 4)
      (P1ScoreFamily.fieldO Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)) (Part1Lower.unitCube 4))
      (P1ScoreFamily.trG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klG Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
      (P1ScoreFamily.klM' Pe (fun n => n + 1) (fun n => x (n + 1)) (fun n => hx (n + 1)))
    InfoAss M ∧ IdentAss M bH ∧
    (∀ H₁ ∈ ({{(0 : ℝ)}, bH} : Set (Set ℝ)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (n + 1)) → (Fin 2 → ℝ) × ℝ,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ bH, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro Pe x hx M
  have hsc1 : (fun ω => bLocal.Dℓ bLocal.θ0 bLocal.η0 ω (Pi.single 1 1)) = vB :=
    funext fun ω => by rw [bLocal_sc]; simp
  have hHsub : bH ⊆ ball (0 : ℝ) 1 := closedBall_subset_ball (by norm_num)
  exact bLocal.cor_verify_a_main1b_full (R := 1 / 2) (by norm_num) (by norm_num) hx bΘ_compact bΘ_convex bΘ_U
    bΘ_nhds bLocal_scoreC2 Part1Lower.unitCube_bounded
    (Part1Lower.unitCube_convex.addHaar_frontier volume) (by rw [Part1Lower.unitCube_volume]; norm_num)
    (fun n j => Part1Lower.cubePt_mem j) (Part1Lower.assDesign_cube (by norm_num))
    (fun ω => by rw [bLocal_sc]; simp) rfl (by show (![0, 2] : Fin 2 → ℝ) 1 = _; norm_num)
    (by rw [hsc1]; exact vB_differentiable) (by rw [hsc1]; exact ⟨8, vB_grad⟩) (A := 1 / 4) (by norm_num)
    (fun η hη => by
      obtain ⟨R, hR⟩ := vB_lim η hη
      exact ⟨R, fun ω hω => by rw [bLocal_sc]; simpa using hR ω hω⟩)
    b_slow bΘ_proj b_scale hHsub (closedBall_subset_ball (by norm_num)) (isCompact_closedBall _ _)
    (convex_closedBall _ _) (mem_closedBall_self (by norm_num))
    (Set.Nonempty.intrinsicInterior (convex_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩)
    (mem_closedBall_self (by norm_num))

end MLEJets.Bridge
