import MLEJets.Bridge.NoisyInfoEpsNd_52v
import MLEJets.MaternConcrete

/-!
# the Matérn model with known smoothness as a noisy `P1ScoreFamily` (`d ≤ 3`)

`f_{τ,η}(ω) = e^τ(e^η + |ω|²)^{-s/2}` on `ℝ^d`: the Matérn spectral density with known smoothness `ν = (s-d)/2 > 0`,
log-scale `τ = log(σ²α^{2ν}c_{ν,d})` (the microergodic jet coordinate, order `γ_τ = 0`) and log-squared range
`η = log α²` (the nuisance, `∂_η log f = -(s/2)e^η/(e^η+|ω|²)`, of order `γ' = 2`; `d < 2γ' = 4`, i.e. `d ≤ 3`, is
exactly the paper's condition for the range to be a nuisance rather than a jet coordinate). Truth `τ₀ = 0`,
`η₀ = 0` (any truth is obtained by rescaling), `U = H' = B(0,1)` (open).

* `maternNoisy_52v s hs hd4`: the family (`P1ScoreFamily 1 (P2Vec 1) d`);
* `maternNoisy_exp_52v`: `f_{τ,η} = e^τ · maternDens (e^η) (s/2)`;
* `maternNoisy_scale_52v`: `f_{τ,η} = e^{τ-τ₀}f_{τ₀,η}` (at every `η`);
* `maternNoisy_score_52v`: `∂_τ log f = 1`;
* `maternNoisy_nlNondegAt_52v`: `ass:nlnondeg` at the truth;
* `maternNoisy_jointC2_52v`: `ass:score`(a), `C²` clause (`JointC2`);
* `maternNoisyLocal_52v`, `maternNoisyLocal_scoreC2_52v`: the same family as a `P1ScoreLocal'` (input of
  `noisy_bvm_lin_paper_52h`) and its `C²` clause.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.NoisyScaleR52v

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton
open MLEJets.Bridge MLEJets.Bridge.P1ScoreFamily

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The log spectral density `τ - (s/2)log(e^η + |ω|²)`. -/
def mℓ_52v (s : ℝ) (θ : Fin 1 → ℝ) (η : P2Vec 1) (ω : E) : ℝ :=
  θ 0 - s / 2 * Real.log (Real.exp (η 0) + ‖ω‖ ^ 2)

lemma mpos_52v (η : P2Vec 1) (ω : E) : 0 < Real.exp (η 0) + ‖ω‖ ^ 2 := by positivity

lemma exp_mℓ_52v (s : ℝ) (θ : Fin 1 → ℝ) (η : P2Vec 1) (ω : E) :
    Real.exp (mℓ_52v s θ η ω) = Real.exp (θ 0) * Part1Lower.maternDens (Real.exp (η 0)) (s / 2) ω := by
  unfold mℓ_52v Part1Lower.maternDens
  rw [Real.rpow_def_of_pos (mpos_52v η ω), sub_eq_add_neg, Real.exp_add]
  congr 2; ring

/-- The Matérn bounds `c(1+|ω|)^{-s} ≤ (e^η + |ω|²)^{-s/2} ≤ C(1+|ω|)^{-s}`. -/
lemma mBounds_52v {s : ℝ} (hs : (d : ℝ) < s) (η : P2Vec 1) :
    ∃ c C : ℝ, 0 < c ∧ ∀ ω : E, c * (1 + ‖ω‖) ^ (-s) ≤ Part1Lower.maternDens (Real.exp (η 0)) (s / 2) ω ∧
      Part1Lower.maternDens (Real.exp (η 0)) (s / 2) ω ≤ C * (1 + ‖ω‖) ^ (-s) := by
  have hν : (d : ℝ) < 2 * (s / 2) := by linarith
  obtain ⟨c, C, hc, h⟩ := (Part1Lower.maternBoundaryDensity (d := d) (Real.exp_pos (η 0)) hν).bounds
  refine ⟨c, C, hc, fun ω => ?_⟩
  have e : -(2 * (s / 2)) = -s := by ring
  rw [e] at h
  exact h ω

lemma mBounds_C_nonneg_52v {s : ℝ} (hs : (d : ℝ) < s) (η : P2Vec 1) {c C : ℝ} (hc : 0 < c)
    (h : ∀ ω : E, c * (1 + ‖ω‖) ^ (-s) ≤ Part1Lower.maternDens (Real.exp (η 0)) (s / 2) ω ∧
      Part1Lower.maternDens (Real.exp (η 0)) (s / 2) ω ≤ C * (1 + ‖ω‖) ^ (-s)) : 0 ≤ C := by
  have h0 := h 0
  have hp : (0 : ℝ) < (1 + ‖(0 : E)‖) ^ (-s) := by positivity
  have := h0.1.trans h0.2
  by_contra hC
  push Not at hC
  have : C * (1 + ‖(0 : E)‖) ^ (-s) < 0 := mul_neg_of_neg_of_pos hC hp
  nlinarith [mul_pos hc hp]

/-- The `η`-derivative of `log f`. -/
def mDη_52v (s : ℝ) (η : P2Vec 1) (ω : E) : P2Vec 1 →L[ℝ] ℝ :=
  (-(s / 2) * (Real.exp (η 0) / (Real.exp (η 0) + ‖ω‖ ^ 2))) • EuclideanSpace.proj (0 : Fin 1)

lemma hasFDerivAt_mℓ_eta_52v (s : ℝ) (θ : Fin 1 → ℝ) (η : P2Vec 1) (ω : E) :
    HasFDerivAt (fun e => mℓ_52v s θ e ω) (mDη_52v s η ω) η := by
  have h1 : HasFDerivAt (fun e : P2Vec 1 => e 0) (EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ) η :=
    (EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ).hasFDerivAt
  have h2 := (h1.exp.add_const (‖ω‖ ^ 2)).log (mpos_52v η ω).ne'
  have h3 := (h2.const_mul (s / 2)).const_sub (θ 0)
  refine h3.congr_fderiv ?_
  ext v
  simp [mDη_52v]
  ring

lemma proj_norm_le_52v : ‖(EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact PiLp.norm_apply_le v 0

lemma mDη_bound_52v {s : ℝ} (hs0 : 0 < s) {η : P2Vec 1} (hη : η ∈ ball (0 : P2Vec 1) 1) (ω : E) :
    ‖mDη_52v s η ω‖ ≤ s * Real.exp 1 ^ 2 * wN 2 ‖ω‖ := by
  have hη0 : |η 0| ≤ 1 := by
    have h1 : ‖η 0‖ ≤ ‖η‖ := PiLp.norm_apply_le η 0
    rw [mem_ball_zero_iff] at hη
    rw [Real.norm_eq_abs] at h1; linarith
  set Ee := Real.exp (η 0) with hEe
  set X := ‖ω‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have hEpos : 0 < Ee := Real.exp_pos _
  have hEle : Ee ≤ Real.exp 1 := Real.exp_le_exp.2 (abs_le.1 hη0).2
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hwN : wN 2 X = ((1 + X) ^ 2)⁻¹ := by
    rw [wN, abs_of_nonneg hX0, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hcoef : |-(s / 2) * (Ee / (Ee + X ^ 2))| ≤ s * Real.exp 1 ^ 2 * wN 2 X := by
    rw [hwN, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < s / 2), abs_of_pos (by positivity)]
    rw [show s * Real.exp 1 ^ 2 * ((1 + X) ^ 2)⁻¹ = s * Real.exp 1 ^ 2 / (1 + X) ^ 2 by ring]
    rw [show s / 2 * (Ee / (Ee + X ^ 2)) = s / 2 * Ee / (Ee + X ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : (1 + X) ^ 2 ≤ 2 * (1 + X ^ 2) := by nlinarith [sq_nonneg (1 - X)]
    have k2 : Ee ≤ Real.exp 1 ^ 2 * Ee := le_mul_of_one_le_left hEpos.le (by nlinarith)
    have k3 : Ee * X ^ 2 ≤ Real.exp 1 ^ 2 * X ^ 2 :=
      mul_le_mul_of_nonneg_right (hEle.trans (by nlinarith)) (sq_nonneg X)
    have k4 : s / 2 * Ee * (1 + X) ^ 2 ≤ s / 2 * Ee * (2 * (1 + X ^ 2)) :=
      mul_le_mul_of_nonneg_left k1 (by positivity)
    nlinarith
  calc ‖mDη_52v s η ω‖ ≤ |-(s / 2) * (Ee / (Ee + X ^ 2))| * ‖(EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ)‖ := by
        rw [mDη_52v, norm_smul, Real.norm_eq_abs]
    _ ≤ |-(s / 2) * (Ee / (Ee + X ^ 2))| * 1 := mul_le_mul_of_nonneg_left proj_norm_le_52v (abs_nonneg _)
    _ ≤ s * Real.exp 1 ^ 2 * wN 2 X := by rw [mul_one]; exact hcoef

/-- **The Matérn family with known smoothness** (`d < s`, `d < 4`). -/
def maternNoisy_52v (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4) : P1ScoreFamily 1 (P2Vec 1) d where
  ℓ := mℓ_52v s
  Dℓ _ _ _ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  D2ℓ _ _ _ _ := 0
  Dηℓ _ η ω := mDη_52v s η ω
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := s
  γ _ := 0
  γ' := 2
  U := ball 0 1
  H' := ball 0 1
  Cℓ := max 1 (s * Real.exp 1 ^ 2)
  RU := 1
  RH := 1
  s_gt := hs
  γ_nonneg _ := le_rfl
  γ'_gt := by linarith
  U_convex := convex_ball _ _
  H'_convex := convex_ball _ _
  θ0_mem := mem_ball_self one_pos
  η0_mem := mem_ball_self one_pos
  U_bd θ h := by rw [mem_ball, dist_eq_norm] at h; exact h.le
  H'_bd η h := by rw [mem_ball, dist_eq_norm] at h; exact h.le
  Cℓ_nonneg := le_trans zero_le_one (le_max_left _ _)
  d1 θ η ω := by
    have e : (fun t : Fin 1 → ℝ => mℓ_52v s t η ω) = fun t =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 t +
          (-(s / 2 * Real.log (Real.exp (η 0) + ‖ω‖ ^ 2))) := by
      funext t; simp [mℓ_52v]; ring
    rw [e]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := hasFDerivAt_mℓ_eta_52v s θ η ω
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold mℓ_52v
    exact measurable_const.sub (measurable_const.mul (Real.measurable_log.comp
      (measurable_const.add (measurable_norm.pow_const 2))))
  measD θ η a := measurable_const
  even θ η ω := by simp [mℓ_52v]
  c0 := (mBounds_52v (d := d) hs 0).choose
  C0 := (mBounds_52v (d := d) hs 0).choose_spec.choose
  c0_pos := (mBounds_52v (d := d) hs 0).choose_spec.choose_spec.1
  lo ω := by
    have h := ((mBounds_52v (d := d) hs 0).choose_spec.choose_spec.2 ω).1
    rw [exp_mℓ_52v]; simpa using h
  hi ω := by
    have h := ((mBounds_52v (d := d) hs 0).choose_spec.choose_spec.2 ω).2
    rw [exp_mℓ_52v]; simpa using h
  b1 θ _ η _ a ω := by
    rw [Subsingleton.elim a 0]
    simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same, abs_one, wN, neg_zero, Real.rpow_zero,
      mul_one]
    exact le_max_left _ _
  b2 θ _ η _ a b ω := by
    have : |((0 : (Fin 1 → ℝ) →L[ℝ] ℝ) (Pi.single b 1))| = 0 := by simp
    refine this.le.trans ?_
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  bη θ _ η hη ω := by
    have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
    exact (mDη_bound_52v hs0 hη ω).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (wN_nonneg _ _))
  bηd a θ _ η _ ω := by
    have : ‖(0 : P2Vec 1 →L[ℝ] ℝ)‖ = 0 := norm_zero
    refine this.le.trans ?_
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (mul_nonneg (wN_nonneg _ _) (wN_nonneg _ _))
  locDom θ η := by
    obtain ⟨c, C, hc, h⟩ := mBounds_52v (d := d) hs η
    have hC := mBounds_C_nonneg_52v hs η hc h
    refine ⟨1, one_pos, max (Real.exp (‖θ‖ + 1) * C) 1, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have h0 : t 0 ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 0; rw [Real.norm_eq_abs] at this; linarith [le_abs_self (t 0)]
      rw [exp_mℓ_52v]
      calc Real.exp (t 0) * Part1Lower.maternDens (Real.exp (η 0)) (s / 2) ω
          ≤ Real.exp (‖θ‖ + 1) * (C * (1 + ‖ω‖) ^ (-s)) :=
            mul_le_mul (Real.exp_le_exp.2 h0) (h ω).2 (le_of_lt (Real.rpow_pos_of_pos
              (by positivity) _)) (Real.exp_pos _).le
        _ = Real.exp (‖θ‖ + 1) * C * (1 + ‖ω‖) ^ (-s) := by ring
        _ ≤ max (Real.exp (‖θ‖ + 1) * C) 1 * (1 + ‖ω‖) ^ (-s) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [Subsingleton.elim a 0]
      simp only [ContinuousLinearMap.proj_apply, Pi.single_eq_same, abs_one]
      exact le_max_right _ _

section Props

variable (s : ℝ) (hs : (d : ℝ) < s) (hd4 : (d : ℝ) < 4)

lemma maternNoisy_exp_52v (θ : Fin 1 → ℝ) (η : P2Vec 1) (ω : E) :
    Real.exp ((maternNoisy_52v s hs hd4).ℓ θ η ω) =
      Real.exp (θ 0) * Part1Lower.maternDens (Real.exp (η 0)) (s / 2) ω := exp_mℓ_52v s θ η ω

/-- **Scale property**: `log f_{τ,η} = log f_{τ₀,η} + (τ - τ₀)` at every `η`. -/
lemma maternNoisy_scale_52v (θ : Fin 1 → ℝ) (η : P2Vec 1) (ω : E) :
    (maternNoisy_52v s hs hd4).ℓ θ η ω =
      (maternNoisy_52v s hs hd4).ℓ (maternNoisy_52v s hs hd4).θ0 η ω + (θ 0 - (maternNoisy_52v s hs hd4).θ0 0) := by
  show mℓ_52v s θ η ω = mℓ_52v s 0 η ω + (θ 0 - (0 : Fin 1 → ℝ) 0)
  simp only [mℓ_52v, Pi.zero_apply]; ring

/-- **The score of the log-scale is `1`**. -/
lemma maternNoisy_score_52v (θ : Fin 1 → ℝ) (η : P2Vec 1) (ω : E) (b : Fin 1) :
    (maternNoisy_52v s hs hd4).Dℓ θ η ω (Pi.single b 1) = 1 := by
  rw [Subsingleton.elim b 0]
  show ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 (Pi.single 0 1) = 1
  simp

lemma maternNoisy_U_52v : (maternNoisy_52v s hs hd4).U ∈ 𝓝 (maternNoisy_52v s hs hd4).θ0 :=
  isOpen_ball.mem_nhds (mem_ball_self one_pos)

/-- **`ass:nlnondeg` at the truth** (`log f₀` slowly varying; the score `≡ 1` is smooth, `b_τ(K)² ≍ ∫1`, one
jet coordinate). -/
theorem maternNoisy_nlNondegAt_52v : (maternNoisy_52v s hs hd4).NlNondegAt (maternNoisy_52v s hs hd4).η0 := by
  have hν : (d : ℝ) < 2 * (s / 2) := by linarith
  have hsl := (Part1Lower.maternBoundaryDensity (d := d) (Real.exp_pos ((0 : P2Vec 1) 0)) hν).slowVar
  have hf : (fun ω : E => Real.exp ((maternNoisy_52v s hs hd4).ℓ (maternNoisy_52v s hs hd4).θ0
      (maternNoisy_52v s hs hd4).η0 ω)) = Part1Lower.maternDens (Real.exp ((0 : P2Vec 1) 0)) (s / 2) := by
    funext ω
    show Real.exp (mℓ_52v s 0 0 ω) = _
    rw [exp_mℓ_52v]; simp
  have hD : ∀ b, (fun ω : E => (maternNoisy_52v s hs hd4).Dℓ (maternNoisy_52v s hs hd4).θ0
      (maternNoisy_52v s hs hd4).η0 ω (Pi.single b 1)) = fun _ => 1 := fun b => by
    funext ω; exact maternNoisy_score_52v s hs hd4 _ _ ω b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]; exact hsl
  · intro b; rw [hD]; exact differentiable_const _
  · refine ⟨0, fun b ω => ?_⟩
    rw [hD]
    have : fderiv ℝ (fun _ : E => (1 : ℝ)) ω = 0 := fderiv_const_apply 1
    rw [this, norm_zero, zero_mul]
  · refine ⟨1, one_pos, Eventually.of_forall fun K' b => ?_⟩
    simp only [maternNoisy_score_52v]
    show 1 * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * (0 : ℝ))) ≤ _
    simp
  · refine ⟨1, one_pos, Eventually.of_forall fun K' vj => ?_⟩
    simp only [maternNoisy_score_52v, Fin.sum_univ_one, one_pow, mul_one, one_mul]
    rw [integral_const, integral_const]
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (vj 0)]

/-- **`ass:score`(a), `C²` clause**: `(τ,η) ↦ log f_{τ,η}(ω)` is smooth. -/
lemma maternNoisy_contDiff_52v (ω : E) :
    ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × P2Vec 1 => (maternNoisy_52v s hs hd4).ℓ p.1 p.2 ω) := by
  show ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × P2Vec 1 => p.1 0 - s / 2 * Real.log (Real.exp (p.2 0) + ‖ω‖ ^ 2))
  have h1 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × P2Vec 1 => p.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × P2Vec 1 => p.2 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : P2Vec 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × P2Vec 1 => Real.log (Real.exp (p.2 0) + ‖ω‖ ^ 2)) :=
    ((Real.contDiff_exp.comp h2).add contDiff_const).log fun p => (mpos_52v p.2 ω).ne'
  exact h1.sub (contDiff_const.mul h3)

lemma maternNoisy_jointC2_52v : (maternNoisy_52v s hs hd4).JointC2 :=
  ⟨isOpen_ball, isOpen_ball, fun ω => (maternNoisy_contDiff_52v s hs hd4 ω).contDiffOn⟩

/-- **The Matérn family as a `P1ScoreLocal'`** on `U = H' = B(0,1)` (the input type of `noisy_bvm_lin_paper_52h`). -/
def maternNoisyLocal_52v : P1ScoreLocal' 1 (P2Vec 1) d :=
  (maternNoisy_52v s hs hd4).toLocal' (ball 0 1) (ball 0 1)
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, subset_rfl⟩
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, subset_rfl⟩

lemma maternNoisyLocal_scoreC2_52v : (maternNoisyLocal_52v s hs hd4).ScoreC2 :=
  fun ω => (maternNoisy_contDiff_52v s hs hd4 ω).contDiffOn

end Props

end MLEJets.Bridge.NoisyScaleR52v
