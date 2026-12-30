import MLEJets.Bridge.PropSecondLimitPaper_58e

/-!
# Non-vacuity of `prop:secondorder` and `prop:secondlimit`

For every `d` and every `β > d/2`: `D` the open unit ball of `ℝ^d`, one parameter `θ ∈ (-1,1)`,
`f_θ(ω) = exp{θ(1+|ω|²)^{-d/4}}(1+|ω|²)^{-β}`, so that `∂_θ log f_θ = (1+|ω|²)^{-d/4}` has order exactly `d/2`.
* `lipBoundary_ball_58e`: the unit ball has a Lipschitz boundary;
* `witAB_58e`: Assumptions A-B (`AssAB_56a`) with `γ = d/2`;
* `second_witness_58e`: all the hypotheses of the two propositions hold together, and both conclusions, for the full grids.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Set Metric Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Skeleton MLEJets.SecondR58d
open MLEJets.Partials19b (nsq gradNorm nsq_nonneg eNorm_sq nsq_neg gradNorm_radial contDiff_nsq)
open GaussianLean.Poisson
open scoped Real InnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The unit ball -/

/-- `m(y) = min(|y - ⟨e,y⟩e|, 1/2)`. -/
def capR_58e (e y : EuclideanSpace ℝ (Fin d)) : ℝ := min ‖y - ⟪e, y⟫_ℝ • e‖ (1 / 2)

lemma capR_mem_58e (e y : E) : 0 ≤ capR_58e e y ∧ capR_58e e y ≤ 1 / 2 :=
  ⟨le_min (norm_nonneg _) (by norm_num), min_le_right _ _⟩

lemma perp_sq_58e {e : E} (he : ‖e‖ = 1) (y : E) : ‖y - ⟪e, y⟫_ℝ • e‖ ^ 2 = ‖y‖ ^ 2 - ⟪e, y⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm]; ring

lemma perp_le_58e {e : E} (he : ‖e‖ = 1) (y : E) : ‖y - ⟪e, y⟫_ℝ • e‖ ≤ ‖y‖ := by
  refine le_of_sq_le_sq_58e (norm_nonneg _) ?_
  rw [perp_sq_58e he]; linarith [sq_nonneg ⟪e, y⟫_ℝ]

theorem lipBoundary_ball_58e : LipBoundary_56e (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  intro x hx
  have hx1 : ‖x‖ = 1 := by
    have h1 := frontier_ball_subset_sphere hx
    simpa using h1
  refine ⟨-x, 1 / 2, 1, fun y => -√(1 - capR_58e (-x) y ^ 2), by rw [norm_neg, hx1], by norm_num, fun y z => ?_, fun y s => ?_, fun y hy => ?_⟩
  · have he : ‖-x‖ = 1 := by rw [norm_neg, hx1]
    obtain ⟨a0, a1⟩ := capR_mem_58e (-x) y
    obtain ⟨b0, b1⟩ := capR_mem_58e (-x) z
    set a := capR_58e (-x) y
    set b := capR_58e (-x) z
    have hab : |a - b| ≤ ‖y - z‖ := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e1 : y - ⟪-x, y⟫_ℝ • -x - (z - ⟪-x, z⟫_ℝ • -x) = (y - z) - ⟪-x, y - z⟫_ℝ • -x := by
        rw [inner_sub_right, sub_smul]; abel
      rw [e1]; exact perp_le_58e he _
    set A := √(1 - a ^ 2)
    set B := √(1 - b ^ 2)
    have hA2 : A ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
    have hB2 : B ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
    have hA : 1 / 2 ≤ A := Real.le_sqrt_of_sq_le (by nlinarith)
    have hB : 1 / 2 ≤ B := Real.le_sqrt_of_sq_le (by nlinarith)
    have h1 : |A - B| * (A + B) = |a - b| * (a + b) := by
      calc |A - B| * (A + B) = |(A - B) * (A + B)| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + B)]
        _ = |(a - b) * (a + b)| := by
          rw [show (A - B) * (A + B) = -((a - b) * (a + b)) by linear_combination hA2 - hB2, abs_neg]
        _ = _ := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    have h2 : |A - B| ≤ |a - b| := by
      nlinarith [abs_nonneg (A - B), abs_nonneg (a - b), mul_nonneg (abs_nonneg (A - B)) (by linarith : 0 ≤ A + B - 1),
        mul_nonneg (abs_nonneg (a - b)) (by linarith : 0 ≤ 1 - (a + b))]
    rw [one_mul, show -A - -B = -(A - B) by ring, abs_neg]
    exact h2.trans hab
  · have he : ‖-x‖ = 1 := by rw [norm_neg, hx1]
    have h1 : ⟪-x, y + s • -x⟫_ℝ = ⟪-x, y⟫_ℝ + s := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he]; ring
    have h2 : capR_58e (-x) (y + s • -x) = capR_58e (-x) y := by
      unfold capR_58e
      rw [h1]; congr 2; rw [add_smul]; abel
    simp only [h2]
  · have he : ‖-x‖ = 1 := by rw [norm_neg, hx1]
    set t := ⟪-x, y⟫_ℝ
    rw [mem_ball, dist_eq_norm] at hy
    have e1 : y - t • -x = (y - x) - ⟪-x, y - x⟫_ℝ • -x := by
      have : ⟪-x, y - x⟫_ℝ = t + 1 := by
        rw [inner_sub_right, inner_neg_left x x, real_inner_self_eq_norm_sq, hx1]; ring
      rw [this, add_smul, one_smul]; abel
    have hp : ‖y - t • -x‖ < 1 / 2 := by rw [e1]; exact (perp_le_58e he _).trans_lt hy
    have hcap : capR_58e (-x) y = ‖y - t • -x‖ := min_eq_left hp.le
    have hsq := perp_sq_58e he y
    have ht : t < 0 := by
      have h3 := abs_real_inner_le_norm (-x) (y - x)
      rw [he, one_mul] at h3
      have : ⟪-x, y - x⟫_ℝ = t + 1 := by
        rw [inner_sub_right, inner_neg_left x x, real_inner_self_eq_norm_sq, hx1]; ring
      rw [this] at h3
      linarith [le_of_abs_le h3]
    beta_reduce
    rw [hcap, isOpen_ball.interior_eq]
    set p := ‖y - t • -x‖
    have hR2 : √(1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg (y - t • -x)])
    have hR := Real.sqrt_nonneg (1 - p ^ 2)
    constructor
    · intro h
      rw [mem_ball_zero_iff]
      have : ‖y‖ ^ 2 < 1 := by nlinarith
      nlinarith [norm_nonneg y]
    · intro h hcl
      have h4 : ‖y‖ ≤ 1 := by simpa using closure_ball_subset_closedBall hcl
      have : 1 < ‖y‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg y]

/-! ### The family of densities -/

/-- `Φ_{t,κ,β}(u) = exp{t(1+u)^{-κ}}(1+u)^{-β}`. -/
def witP_58e (t κ β u : ℝ) : ℝ := Real.exp (t * (1 + u) ^ (-κ)) * (1 + u) ^ (-β)

/-- `f_θ(ω) = exp{θ(1+|ω|²)^{-d/4}}(1+|ω|²)^{-β}`. -/
def witF_58e (d : ℕ) (β : ℝ) (θ : P3Vec 1) (ω : Fin d → ℝ) : ℝ := witP_58e (θ 0) (d / 4) β (nsq ω)

lemma witP_pos_58e (t κ β : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < witP_58e t κ β u := by
  unfold witP_58e; have : 0 < 1 + u := by linarith
  positivity

lemma witP_deriv_58e (t κ β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (witP_58e t κ β) (witP_58e t κ β u * (-(t * κ * (1 + u) ^ (-κ)) - β) * (1 + u)⁻¹) u := by
  have h0 : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := (hasDerivAt_id u).const_add 1
  have hr : ∀ r : ℝ, HasDerivAt (fun u : ℝ => (1 + u) ^ (-r)) (-r * (1 + u) ^ (-r) * (1 + u)⁻¹) u := fun r => by
    have := h1.rpow_const (p := -r) (Or.inl h0.ne')
    refine this.congr_deriv ?_
    rw [Real.rpow_sub_one h0.ne']; field_simp
  have h2 := (((hr κ).const_mul t).exp).mul (hr β)
  refine h2.congr_deriv ?_
  unfold witP_58e; ring

lemma witQ_deriv_58e (t κ β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun u => (1 + u) ^ (-κ) * witP_58e t κ β u)
      ((1 + u) ^ (-κ) * (witP_58e t κ β u * (-(t * κ * (1 + u) ^ (-κ)) - β - κ) * (1 + u)⁻¹)) u := by
  have h0 : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := (hasDerivAt_id u).const_add 1
  have h3 : HasDerivAt (fun u : ℝ => (1 + u) ^ (-κ)) (-κ * (1 + u) ^ (-κ) * (1 + u)⁻¹) u := by
    have := h1.rpow_const (p := -κ) (Or.inl h0.ne')
    refine this.congr_deriv ?_
    rw [Real.rpow_sub_one h0.ne']; field_simp
  refine (h3.mul (witP_deriv_58e t κ β hu)).congr_deriv ?_
  ring

section Env

variable (ω : Fin d → ℝ)

lemma eN_nonneg_58e : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _

/-- `(1+|ω|²)^{-r} ≤ 2^r(1+|ω|)^{-2r}` and `≥ (1+|ω|)^{-2r}`. -/
lemma env_58e {r : ℝ} (hr : 0 ≤ r) : (1 + Partials19b.eNorm ω) ^ (-(2 * r)) ≤ (1 + nsq ω) ^ (-r) ∧
    (1 + nsq ω) ^ (-r) ≤ 2 ^ r * (1 + Partials19b.eNorm ω) ^ (-(2 * r)) := by
  have he := eN_nonneg_58e ω
  have h2 := eNorm_sq ω
  have hn := nsq_nonneg ω
  have e : (1 + Partials19b.eNorm ω) ^ (-(2 * r)) = ((1 + Partials19b.eNorm ω) ^ 2) ^ (-r) := by
    rw [← Real.rpow_natCast (1 + Partials19b.eNorm ω) 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
  rw [e]
  constructor
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  · have h3 : (1 + Partials19b.eNorm ω) ^ 2 / 2 ≤ 1 + nsq ω := by nlinarith [sq_nonneg (Partials19b.eNorm ω - 1)]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

/-- `2|ω|(1+|ω|²)^{-1} ≤ 4(1+|ω|)^{-1}`. -/
lemma env_one_58e : 2 * Partials19b.eNorm ω * (1 + nsq ω)⁻¹ ≤ 4 * Partials19b.wEnv 1 ω := by
  have he := eN_nonneg_58e ω
  have h2 := eNorm_sq ω
  have hn := nsq_nonneg ω
  unfold Partials19b.wEnv
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Env

lemma contDiff_env_58e (r : ℝ) : ContDiff ℝ 1 fun ω : Fin d → ℝ => (1 + nsq ω) ^ (-r) := by
  refine contDiff_iff_contDiffAt.2 fun ω => ?_
  exact ((contDiff_const.add contDiff_nsq).contDiffAt).rpow_const_of_ne (by linarith [nsq_nonneg ω] : (0 : ℝ) < 1 + nsq ω).ne'

lemma witF_dir_58e (β : ℝ) (θ : P3Vec 1) (j : Fin 1) (ω : Fin d → ℝ) :
    dirD_56a (fun θ => witF_58e d β θ ω) θ (EuclideanSpace.single j 1) = (1 + nsq ω) ^ (-((d : ℝ) / 4)) * witF_58e d β θ ω := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h1 : HasDerivAt (fun t : ℝ => witF_58e d β (θ + t • EuclideanSpace.single 0 1) ω)
      ((1 + nsq ω) ^ (-((d : ℝ) / 4)) * witF_58e d β θ ω) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (θ 0 + t) * (1 + nsq ω) ^ (-((d : ℝ) / 4))) (1 * (1 + nsq ω) ^ (-((d : ℝ) / 4))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (θ 0)).mul_const _
    have h3 := (h2.exp).mul_const ((1 + nsq ω) ^ (-β))
    have e : (fun t : ℝ => witF_58e d β (θ + t • EuclideanSpace.single 0 1) ω) =
        fun t : ℝ => Real.exp ((θ 0 + t) * (1 + nsq ω) ^ (-((d : ℝ) / 4))) * (1 + nsq ω) ^ (-β) := by
      funext t; simp [witF_58e, witP_58e]
    rw [e]
    refine h3.congr_deriv ?_
    simp only [add_zero, witF_58e, witP_58e]; ring
  exact h1.deriv

set_option maxHeartbeats 1600000 in
/-- **Assumptions A-B for the family**, `γ = d/2`. -/
theorem witAB_58e {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    ∃ C : ℝ, AssAB_56a {θ : P3Vec 1 | |θ 0| < 1} (witF_58e d β) (fun _ => (d : ℝ) / 2) (Real.exp (-1)) C β := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 < β := by linarith
  set κ : ℝ := (d : ℝ) / 4
  have hκ : 0 ≤ κ := by positivity
  set P : ℝ := 2 ^ κ
  have hP : 1 ≤ P := Real.one_le_rpow (by norm_num) hκ
  set C : ℝ := Real.exp 1 * 2 ^ β + P ^ 2 + 4 * (2 * κ + β) * P
  have hC1 : Real.exp 1 * 2 ^ β ≤ C := by simp only [C]; have : 0 ≤ P ^ 2 + 4 * (2 * κ + β) * P := by positivity
                                          linarith
  have hC2 : P ^ 2 ≤ C := by simp only [C]; have : 0 ≤ Real.exp 1 * 2 ^ β + 4 * (2 * κ + β) * P := by positivity
                             linarith
  have hC3 : 4 * (2 * κ + β) * P ≤ C := by simp only [C]; have : 0 ≤ Real.exp 1 * 2 ^ β + P ^ 2 := by positivity
                                           linarith
  have hC4 : P ≤ C := le_trans (by nlinarith) hC2
  have hC0 : 0 ≤ C := by linarith
  have hC5 : 4 * (κ + β) ≤ C := le_trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * (2 * κ + β)) (by linarith : 0 ≤ P - 1)]) hC3
  have ha : ∀ ω : Fin d → ℝ, 0 < (1 + nsq ω) ^ (-κ) ∧ (1 + nsq ω) ^ (-κ) ≤ 1 ∧
      (1 + nsq ω) ^ (-κ) ≤ P * Partials19b.wEnv ((d : ℝ) / 2) ω := fun ω => by
    have hn := nsq_nonneg ω
    refine ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith), ?_⟩
    have := (env_58e ω hκ).2
    rwa [show 2 * κ = (d : ℝ) / 2 by simp only [κ]; ring] at this
  have hw : ∀ (g : ℝ) (ω : Fin d → ℝ), 0 < Partials19b.wEnv g ω := fun g ω =>
    Real.rpow_pos_of_pos (by linarith [eN_nonneg_58e ω]) _
  have hf0 : ∀ (θ : P3Vec 1) (ω : Fin d → ℝ), 0 < witF_58e d β θ ω := fun θ ω => witP_pos_58e _ _ _ (nsq_nonneg ω)
  have hD1 : ∀ (θ : P3Vec 1) (ω : Fin d → ℝ) (j : Fin 1), dirD_56a (fun θ => witF_58e d β θ ω) θ (EuclideanSpace.single j 1) =
      (1 + nsq ω) ^ (-κ) * witF_58e d β θ ω := fun θ ω j => witF_dir_58e β θ j ω
  have hcF : ∀ θ : P3Vec 1, ContDiff ℝ 1 (witF_58e d β θ) := fun θ =>
    ((contDiff_const.mul (contDiff_env_58e _)).exp).mul (contDiff_env_58e β)
  -- the bracket in the derivatives
  have hbr : ∀ θ ∈ {θ : P3Vec 1 | |θ 0| < 1}, ∀ (ω : Fin d → ℝ), |θ 0 * κ * (1 + nsq ω) ^ (-κ)| ≤ κ := fun θ hθ ω => by
    rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_pos (ha ω).1]
    have h1 : |θ 0| ≤ 1 := le_of_lt hθ
    calc |θ 0| * κ * (1 + nsq ω) ^ (-κ) ≤ 1 * κ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hκ) (ha ω).2.1 (ha ω).1.le (by positivity)
      _ = κ := by ring
  refine ⟨C, ?_⟩
  refine
    { c_pos := Real.exp_pos _
      decay := hβ
      even := fun θ _ ω => by simp only [witF_58e, nsq_neg]
      bounds := fun θ hθ ω => ?_
      order := fun _ => ⟨by positivity, le_rfl⟩
      smooth := fun ω => ?_
      b1 := fun θ _ ω j => ?_
      b1' := fun θ _ ω j k => ?_
      c1 := fun θ _ => ⟨hcF θ, fun j => ?_⟩
      b2 := fun θ hθ ω => ?_
      b2' := fun θ hθ ω j => ?_ }
  · have h1 : |θ 0 * (1 + nsq ω) ^ (-κ)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (ha ω).1]
      exact mul_le_one₀ (le_of_lt hθ) (ha ω).1.le (ha ω).2.1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    obtain ⟨h4, h5⟩ := env_58e ω hβ0.le
    have hn := nsq_nonneg ω
    have p1 : 0 < (1 + Partials19b.eNorm ω) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by linarith [eN_nonneg_58e ω]) _
    constructor
    · exact mul_le_mul (Real.exp_le_exp.2 h2) h4 p1.le (Real.exp_pos _).le
    · refine (mul_le_mul (Real.exp_le_exp.2 h3) h5 (by positivity) (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC1 p1.le
  · have hp : ContDiff ℝ 2 fun θ : P3Vec 1 => θ 0 := (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ).contDiff
    exact (((hp.mul contDiff_const).exp).mul contDiff_const).contDiffOn
  · rw [hD1, abs_of_pos (mul_pos (ha ω).1 (hf0 θ ω))]
    refine mul_le_mul_of_nonneg_right ((ha ω).2.2.trans ?_) (hf0 θ ω).le
    exact mul_le_mul_of_nonneg_right hC4 (hw _ ω).le
  · have h1 : dirD2_56a (fun θ => witF_58e d β θ ω) θ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
        (1 + nsq ω) ^ (-κ) * ((1 + nsq ω) ^ (-κ) * witF_58e d β θ ω) := by
      unfold dirD2_56a
      simp only [hD1]
      rw [deriv_const_mul_field]
      congr 1
      exact hD1 θ ω j
    rw [h1, abs_of_pos (mul_pos (ha ω).1 (mul_pos (ha ω).1 (hf0 θ ω))), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hf0 θ ω).le
    refine (mul_le_mul (ha ω).2.2 (ha ω).2.2 (ha ω).1.le (mul_nonneg (by linarith) (hw _ ω).le)).trans ?_
    calc _ = P ^ 2 * (Partials19b.wEnv ((d : ℝ) / 2) ω * Partials19b.wEnv ((d : ℝ) / 2) ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (hw _ ω).le (hw _ ω).le)
  · simp only [hD1]; exact (contDiff_env_58e κ).mul (hcF θ)
  · have hd1 := witP_deriv_58e (θ 0) κ β (nsq_nonneg ω)
    have h1 : gradNorm (witF_58e d β θ) ω = 2 * Partials19b.eNorm ω * |deriv (witP_58e (θ 0) κ β) (nsq ω)| :=
      (gradNorm_radial hd1.differentiableAt).trans (by ring)
    rw [h1, hd1.deriv]
    have hn := nsq_nonneg ω
    have hb : |-(θ 0 * κ * (1 + nsq ω) ^ (-κ)) - β| ≤ κ + β := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_of_pos hβ0]; linarith [hbr θ hθ ω]
    have hF : 0 < witP_58e (θ 0) κ β (nsq ω) := hf0 θ ω
    rw [abs_mul, abs_mul, abs_of_pos hF, abs_of_nonneg (by positivity : 0 ≤ (1 + nsq ω)⁻¹)]
    calc 2 * Partials19b.eNorm ω * (witP_58e (θ 0) κ β (nsq ω) * |-(θ 0 * κ * (1 + nsq ω) ^ (-κ)) - β| * (1 + nsq ω)⁻¹)
        = |-(θ 0 * κ * (1 + nsq ω) ^ (-κ)) - β| * (2 * Partials19b.eNorm ω * (1 + nsq ω)⁻¹) * witP_58e (θ 0) κ β (nsq ω) := by ring
      _ ≤ (κ + β) * (4 * Partials19b.wEnv 1 ω) * witP_58e (θ 0) κ β (nsq ω) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hb (env_one_58e ω) ?_ (by positivity)) hF.le
        have := eN_nonneg_58e ω; positivity
      _ = 4 * (κ + β) * Partials19b.wEnv 1 ω * witP_58e (θ 0) κ β (nsq ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5 (hw _ ω).le) hF.le
  · have hd1 := witQ_deriv_58e (θ 0) κ β (nsq_nonneg ω)
    simp only [hD1]
    have h1 : gradNorm (fun ω : Fin d → ℝ => (1 + nsq ω) ^ (-κ) * witF_58e d β θ ω) ω =
        2 * Partials19b.eNorm ω * |deriv (fun u => (1 + u) ^ (-κ) * witP_58e (θ 0) κ β u) (nsq ω)| :=
      (gradNorm_radial hd1.differentiableAt).trans (by ring)
    rw [h1, hd1.deriv]
    have hn := nsq_nonneg ω
    have hb : |-(θ 0 * κ * (1 + nsq ω) ^ (-κ)) - β - κ| ≤ 2 * κ + β := by
      refine (abs_sub _ _).trans ?_
      have := abs_sub (-(θ 0 * κ * (1 + nsq ω) ^ (-κ))) β
      rw [abs_neg, abs_of_pos hβ0] at this
      rw [abs_of_nonneg hκ]; linarith [hbr θ hθ ω]
    have hF : 0 < witP_58e (θ 0) κ β (nsq ω) := hf0 θ ω
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hF, abs_of_pos (ha ω).1, abs_of_nonneg (by positivity : 0 ≤ (1 + nsq ω)⁻¹)]
    have he := eN_nonneg_58e ω
    calc 2 * Partials19b.eNorm ω * ((1 + nsq ω) ^ (-κ) * (witP_58e (θ 0) κ β (nsq ω) * |-(θ 0 * κ * (1 + nsq ω) ^ (-κ)) - β - κ| * (1 + nsq ω)⁻¹))
        = |-(θ 0 * κ * (1 + nsq ω) ^ (-κ)) - β - κ| * ((1 + nsq ω) ^ (-κ) * (2 * Partials19b.eNorm ω * (1 + nsq ω)⁻¹)) *
            witP_58e (θ 0) κ β (nsq ω) := by ring
      _ ≤ (2 * κ + β) * ((P * Partials19b.wEnv ((d : ℝ) / 2) ω) * (4 * Partials19b.wEnv 1 ω)) * witP_58e (θ 0) κ β (nsq ω) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hb (mul_le_mul (ha ω).2.2 (env_one_58e ω) (by positivity)
          (mul_nonneg (by linarith) (hw _ ω).le)) (by have := (ha ω).1; positivity) (by positivity)) hF.le
      _ = 4 * (2 * κ + β) * P * (Partials19b.wEnv ((d : ℝ) / 2) ω * Partials19b.wEnv 1 ω) * witP_58e (θ 0) κ β (nsq ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (mul_nonneg (hw _ ω).le (hw _ ω).le)) hF.le

/-- **The hypotheses of `prop:secondorder` and `prop:secondlimit` hold together**, for every `d` and `β > d/2`: `D` the unit
ball, `Θ' = {|θ| < 1}`, truth `θ = 0`, `f_θ = witF_58e d β θ`, `γ = d/2`, the full grids `m`. The last two conjuncts are the
conclusions of the two theorems for this model (the upper bound for every design in `D`; the limit along the full grids). -/
theorem second_witness_58e {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    ∃ (C : ℝ) (N : ℝ → ℕ) (m : ∀ h, Fin (N h) → Fin d → ℤ),
      (Bornology.IsBounded (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧ 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
        LipBoundary_56e (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧ IsOpen {θ : P3Vec 1 | |θ 0| < 1} ∧
        (0 : P3Vec 1) ∈ {θ : P3Vec 1 | |θ 0| < 1} ∧
        AssAB_56a {θ : P3Vec 1 | |θ 0| < 1} (witF_58e d β) (fun _ => (d : ℝ) / 2) (Real.exp (-1)) C β ∧
        FullGrid_58e (ball (0 : EuclideanSpace ℝ (Fin d)) 1) N m) ∧
      (∃ B h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (n : ℕ) (m : Fin n → Fin d → ℤ), Function.Injective m →
        (∀ k, h • zE (m k) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1) →
        fisherJJ_58d h m (witF_58e d β) 0 0 ≤ whittleJJ_58d (ball (0 : EuclideanSpace ℝ (Fin d)) 1) h (witF_58e d β) 0 0 + B) ∧
      ∃ _ : IsFiniteMeasure (specMeas_56e (witF_58e d β 0)),
        Tendsto (fun h => fisherJJ_58d h (m h) (witF_58e d β) 0 0 -
          whittleJJ_58d (ball (0 : EuclideanSpace ℝ (Fin d)) 1) h (witF_58e d β) 0 0) (𝓝[>] 0)
          (𝓝 (limLD_58e (ball (0 : EuclideanSpace ℝ (Fin d)) 1) (witF_58e d β 0) (logScore_58e (witF_58e d β) 0 0))) := by
  obtain ⟨C, H⟩ := witAB_58e (d := d) hβ
  have hb : Bornology.IsBounded (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := isBounded_ball
  obtain ⟨N, m, hG⟩ := exists_fullGrid_58e hb
  have hv : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have ho : IsOpen {θ : P3Vec 1 | |θ 0| < 1} := isOpen_lt (by fun_prop) continuous_const
  have h0 : (0 : P3Vec 1) ∈ {θ : P3Vec 1 | |θ 0| < 1} := by simp
  refine ⟨C, N, m, ⟨hb, hv, lipBoundary_ball_58e, ho, h0, H, hG⟩,
    prop_secondorder_paper_58d hb hv lipBoundary_ball_58e ho H h0 0 rfl, ?_⟩
  obtain ⟨h1, -, -, -, -, h2, -⟩ := prop_secondlimit_paper_58e hb hv lipBoundary_ball_58e ho H h0 0 rfl hG
  exact ⟨h1, h2⟩

end MLEJets.Bridge
#print axioms MLEJets.Bridge.second_witness_58e
