import MLEJets.Bridge.PcNuisSets_58a

/-!
# Non-vacuity of `lem:pc-nuis`, smoothness known (58a)

For every `d ≥ 1` and `β > d/2`: `f_{θ,η}(ω) = exp{θ(1+|ω|²)^{-d/4} + η(1+|ω|²)^{-d/2}}(1+|ω|²)^{-β}`, `|θ| < 1`, `H = K = {|η| ≤ 1}`,
`H' = {|η| < 2}`, truth `θ₀ = 0`, `η₀ = 0`; `γ = d/2`, `γ' = d`. The nuisance is real: `∂_ηlog f = (1+|ω|²)^{-d/2} > 0`.
`pc_nuis_known_witness_58a`: all the hypotheses of `lem_pc_nuis_known_58a` hold (with the extra conditions of clause (iii)), for the grid
in the unit ball, `h = 1/(n+1)`, `𝒰_h = {|u| ≤ T_h}`; and its conclusions. (The proof of Assumptions A-B follows SecondWitness_58e.)
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Set Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Skeleton GaussianLean.Poisson
open MLEJets.Partials19b (nsq gradNorm nsq_nonneg eNorm_sq nsq_neg gradNorm_radial contDiff_nsq)
open scoped Real

variable {d : ℕ}

/-- `Φ(u) = exp{t(1+u)^{-κ} + e(1+u)^{-κ'}}(1+u)^{-β}`. -/
def witP_w58a (t e κ κ' β u : ℝ) : ℝ := Real.exp (t * (1 + u) ^ (-κ) + e * (1 + u) ^ (-κ')) * (1 + u) ^ (-β)

/-- `f_{θ,e}(ω)`. -/
def witF_w58a (d : ℕ) (β e : ℝ) (θ : P3Vec 1) (ω : Fin d → ℝ) : ℝ := witP_w58a (θ 0) e (d / 4) (d / 2) β (nsq ω)

lemma witP_pos_w58a (t e κ κ' β : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < witP_w58a t e κ κ' β u := by
  unfold witP_w58a; have : 0 < 1 + u := by linarith
  positivity

lemma rp_deriv_w58a (r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun u : ℝ => (1 + u) ^ (-r)) (-r * (1 + u) ^ (-r) * (1 + u)⁻¹) u := by
  have h0 : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := (hasDerivAt_id u).const_add 1
  refine (h1.rpow_const (p := -r) (Or.inl h0.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one h0.ne']; field_simp

lemma witP_deriv_w58a (t e κ κ' β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (witP_w58a t e κ κ' β)
      (witP_w58a t e κ κ' β u * (-(t * κ * (1 + u) ^ (-κ) + e * κ' * (1 + u) ^ (-κ')) - β) * (1 + u)⁻¹) u := by
  have h2 := ((((rp_deriv_w58a κ hu).const_mul t).add ((rp_deriv_w58a κ' hu).const_mul e)).exp).mul (rp_deriv_w58a β hu)
  refine h2.congr_deriv ?_
  simp only [witP_w58a, Pi.add_apply]; ring

lemma witQ_deriv_w58a (t e κ κ' β : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun u => (1 + u) ^ (-κ) * witP_w58a t e κ κ' β u)
      ((1 + u) ^ (-κ) * (witP_w58a t e κ κ' β u * (-(t * κ * (1 + u) ^ (-κ) + e * κ' * (1 + u) ^ (-κ')) - β - κ) * (1 + u)⁻¹)) u := by
  refine ((rp_deriv_w58a κ hu).mul (witP_deriv_w58a t e κ κ' β hu)).congr_deriv ?_
  ring

section Env

variable (ω : Fin d → ℝ)

lemma eN_nonneg_w58a : 0 ≤ Partials19b.eNorm ω := Real.sqrt_nonneg _

/-- `(1+|ω|²)^{-r} ≤ 2^r(1+|ω|)^{-2r}` and `≥ (1+|ω|)^{-2r}`. -/
lemma env_w58a {r : ℝ} (hr : 0 ≤ r) : (1 + Partials19b.eNorm ω) ^ (-(2 * r)) ≤ (1 + nsq ω) ^ (-r) ∧
    (1 + nsq ω) ^ (-r) ≤ 2 ^ r * (1 + Partials19b.eNorm ω) ^ (-(2 * r)) := by
  have he := eN_nonneg_w58a ω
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
lemma env_one_w58a : 2 * Partials19b.eNorm ω * (1 + nsq ω)⁻¹ ≤ 4 * Partials19b.wEnv 1 ω := by
  have he := eN_nonneg_w58a ω
  have h2 := eNorm_sq ω
  have hn := nsq_nonneg ω
  unfold Partials19b.wEnv
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Env

lemma contDiff_env_w58a (r : ℝ) : ContDiff ℝ 1 fun ω : Fin d → ℝ => (1 + nsq ω) ^ (-r) := by
  refine contDiff_iff_contDiffAt.2 fun ω => ?_
  exact ((contDiff_const.add contDiff_nsq).contDiffAt).rpow_const_of_ne (by linarith [nsq_nonneg ω] : (0 : ℝ) < 1 + nsq ω).ne'

lemma witF_dir_w58a (β e : ℝ) (θ : P3Vec 1) (j : Fin 1) (ω : Fin d → ℝ) :
    dirD_56a (fun θ => witF_w58a d β e θ ω) θ (EuclideanSpace.single j 1) = (1 + nsq ω) ^ (-((d : ℝ) / 4)) * witF_w58a d β e θ ω := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h1 : HasDerivAt (fun t : ℝ => witF_w58a d β e (θ + t • EuclideanSpace.single 0 1) ω)
      ((1 + nsq ω) ^ (-((d : ℝ) / 4)) * witF_w58a d β e θ ω) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (θ 0 + t) * (1 + nsq ω) ^ (-((d : ℝ) / 4)) + e * (1 + nsq ω) ^ (-((d : ℝ) / 2)))
        (1 * (1 + nsq ω) ^ (-((d : ℝ) / 4))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (θ 0)).mul_const _).add_const _
    have h3 := (h2.exp).mul_const ((1 + nsq ω) ^ (-β))
    have e1 : (fun t : ℝ => witF_w58a d β e (θ + t • EuclideanSpace.single 0 1) ω) =
        fun t : ℝ => Real.exp ((θ 0 + t) * (1 + nsq ω) ^ (-((d : ℝ) / 4)) + e * (1 + nsq ω) ^ (-((d : ℝ) / 2))) * (1 + nsq ω) ^ (-β) := by
      funext t; simp [witF_w58a, witP_w58a]
    rw [e1]
    refine h3.congr_deriv ?_
    simp only [add_zero, witF_w58a, witP_w58a]; ring
  exact h1.deriv

set_option maxHeartbeats 1600000 in
/-- **Assumptions A-B at every `η ∈ H`**, one pair of constants, `γ = d/2`. -/
theorem witAB_w58a {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    ∃ C : ℝ, ∀ e ∈ Metric.closedBall (0 : P3Vec 1) 1,
      AssAB_56a {θ : P3Vec 1 | |θ 0| < 1} (witF_w58a d β (e 0)) (fun _ => (d : ℝ) / 2) (Real.exp (-2)) C β := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 < β := by linarith
  set κ : ℝ := (d : ℝ) / 4
  have hκ : 0 ≤ κ := by positivity
  set κ' : ℝ := (d : ℝ) / 2
  have hκ' : 0 ≤ κ' := by positivity
  set P : ℝ := 2 ^ κ
  have hP : 1 ≤ P := Real.one_le_rpow (by norm_num) hκ
  set C : ℝ := Real.exp 2 * 2 ^ β + P ^ 2 + 4 * (2 * κ + κ' + β) * P
  have hC1 : Real.exp 2 * 2 ^ β ≤ C := by simp only [C]; have : 0 ≤ P ^ 2 + 4 * (2 * κ + κ' + β) * P := by positivity
                                          linarith
  have hC2 : P ^ 2 ≤ C := by simp only [C]; have : 0 ≤ Real.exp 2 * 2 ^ β + 4 * (2 * κ + κ' + β) * P := by positivity
                             linarith
  have hC3 : 4 * (2 * κ + κ' + β) * P ≤ C := by
    have : 0 ≤ Real.exp 2 * 2 ^ β + P ^ 2 := by positivity
    simp only [C]; linarith
  have hC4 : P ≤ C := le_trans (by nlinarith) hC2
  have hC0 : 0 ≤ C := by linarith
  have hC5 : 4 * (κ + κ' + β) ≤ C := le_trans (by nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * (2 * κ + κ' + β)) (by linarith : 0 ≤ P - 1)]) hC3
  have ha : ∀ ω : Fin d → ℝ, 0 < (1 + nsq ω) ^ (-κ) ∧ (1 + nsq ω) ^ (-κ) ≤ 1 ∧
      (1 + nsq ω) ^ (-κ) ≤ P * Partials19b.wEnv ((d : ℝ) / 2) ω := fun ω => by
    have hn := nsq_nonneg ω
    refine ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith), ?_⟩
    have := (env_w58a ω hκ).2
    rwa [show 2 * κ = (d : ℝ) / 2 by simp only [κ]; ring] at this
  have hw : ∀ (g : ℝ) (ω : Fin d → ℝ), 0 < Partials19b.wEnv g ω := fun g ω =>
    Real.rpow_pos_of_pos (by linarith [eN_nonneg_w58a ω]) _
  have ha' : ∀ ω : Fin d → ℝ, 0 < (1 + nsq ω) ^ (-κ') ∧ (1 + nsq ω) ^ (-κ') ≤ 1 := fun ω => by
    have hn := nsq_nonneg ω
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)⟩
  refine ⟨C, fun e he => ?_⟩
  have he1 : |e 0| ≤ 1 := by
    have h1 := (PiLp.norm_apply_le e 0).trans (mem_closedBall_zero_iff.1 he)
    rwa [Real.norm_eq_abs] at h1
  have hf0 : ∀ (θ : P3Vec 1) (ω : Fin d → ℝ), 0 < witF_w58a d β (e 0) θ ω := fun θ ω => witP_pos_w58a _ _ _ _ _ (nsq_nonneg ω)
  have hD1 : ∀ (θ : P3Vec 1) (ω : Fin d → ℝ) (j : Fin 1), dirD_56a (fun θ => witF_w58a d β (e 0) θ ω) θ (EuclideanSpace.single j 1) =
      (1 + nsq ω) ^ (-κ) * witF_w58a d β (e 0) θ ω := fun θ ω j => witF_dir_w58a β (e 0) θ j ω
  have hcF : ∀ θ : P3Vec 1, ContDiff ℝ 1 (witF_w58a d β (e 0) θ) := fun θ =>
    (((contDiff_const.mul (contDiff_env_w58a _)).add (contDiff_const.mul (contDiff_env_w58a _))).exp).mul (contDiff_env_w58a β)
  -- the bracket in the derivatives
  have hbr : ∀ θ ∈ {θ : P3Vec 1 | |θ 0| < 1}, ∀ (ω : Fin d → ℝ),
      |θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ')| ≤ κ + κ' := fun θ hθ ω => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_pos (ha ω).1]
      calc |θ 0| * κ * (1 + nsq ω) ^ (-κ) ≤ 1 * κ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_of_lt hθ) hκ) (ha ω).2.1 (ha ω).1.le (by positivity)
        _ = κ := by ring
    · rw [abs_mul, abs_mul, abs_of_nonneg hκ', abs_of_pos (ha' ω).1]
      calc |e 0| * κ' * (1 + nsq ω) ^ (-κ') ≤ 1 * κ' * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right he1 hκ') (ha' ω).2 (ha' ω).1.le (by positivity)
        _ = κ' := by ring
  refine
    { c_pos := Real.exp_pos _
      decay := hβ
      even := fun θ _ ω => by simp only [witF_w58a, nsq_neg]
      bounds := fun θ hθ ω => ?_
      order := fun _ => ⟨by positivity, le_rfl⟩
      smooth := fun ω => ?_
      b1 := fun θ _ ω j => ?_
      b1' := fun θ _ ω j k => ?_
      c1 := fun θ _ => ⟨hcF θ, fun j => ?_⟩
      b2 := fun θ hθ ω => ?_
      b2' := fun θ hθ ω j => ?_ }
  · have h1 : |θ 0 * (1 + nsq ω) ^ (-κ) + e 0 * (1 + nsq ω) ^ (-κ')| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (ha ω).1, abs_of_pos (ha' ω).1]
      have h1 : |θ 0| * (1 + nsq ω) ^ (-κ) ≤ 1 := mul_le_one₀ (le_of_lt hθ) (ha ω).1.le (ha ω).2.1
      have h2 := mul_le_one₀ he1 (ha' ω).1.le (ha' ω).2
      linarith
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    obtain ⟨h4, h5⟩ := env_w58a ω hβ0.le
    have hn := nsq_nonneg ω
    have p1 : 0 < (1 + Partials19b.eNorm ω) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by linarith [eN_nonneg_w58a ω]) _
    constructor
    · exact mul_le_mul (Real.exp_le_exp.2 h2) h4 p1.le (Real.exp_pos _).le
    · refine (mul_le_mul (Real.exp_le_exp.2 h3) h5 (by positivity) (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC1 p1.le
  · have hp : ContDiff ℝ 2 fun θ : P3Vec 1 => θ 0 := (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ).contDiff
    exact ((((hp.mul contDiff_const).add contDiff_const).exp).mul contDiff_const).contDiffOn
  · rw [hD1, abs_of_pos (mul_pos (ha ω).1 (hf0 θ ω))]
    refine mul_le_mul_of_nonneg_right ((ha ω).2.2.trans ?_) (hf0 θ ω).le
    exact mul_le_mul_of_nonneg_right hC4 (hw _ ω).le
  · have h1 : dirD2_56a (fun θ => witF_w58a d β (e 0) θ ω) θ (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
        (1 + nsq ω) ^ (-κ) * ((1 + nsq ω) ^ (-κ) * witF_w58a d β (e 0) θ ω) := by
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
  · simp only [hD1]; exact (contDiff_env_w58a κ).mul (hcF θ)
  · have hd1 := witP_deriv_w58a (θ 0) (e 0) κ κ' β (nsq_nonneg ω)
    have h1 : gradNorm (witF_w58a d β (e 0) θ) ω = 2 * Partials19b.eNorm ω * |deriv (witP_w58a (θ 0) (e 0) κ κ' β) (nsq ω)| :=
      (gradNorm_radial hd1.differentiableAt).trans (by ring)
    rw [h1, hd1.deriv]
    have hn := nsq_nonneg ω
    have hb : |-(θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ')) - β| ≤ κ + κ' + β := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_of_pos hβ0]; linarith [hbr θ hθ ω]
    have hF : 0 < witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := hf0 θ ω
    rw [abs_mul, abs_mul, abs_of_pos hF, abs_of_nonneg (by positivity : 0 ≤ (1 + nsq ω)⁻¹)]
    calc 2 * Partials19b.eNorm ω * (witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) * |-(θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ')) - β| * (1 + nsq ω)⁻¹)
        = |-(θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ')) - β| * (2 * Partials19b.eNorm ω * (1 + nsq ω)⁻¹) * witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := by ring
      _ ≤ (κ + κ' + β) * (4 * Partials19b.wEnv 1 ω) * witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hb (env_one_w58a ω) ?_ (by positivity)) hF.le
        have := eN_nonneg_w58a ω; positivity
      _ = 4 * (κ + κ' + β) * Partials19b.wEnv 1 ω * witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC5 (hw _ ω).le) hF.le
  · have hd1 := witQ_deriv_w58a (θ 0) (e 0) κ κ' β (nsq_nonneg ω)
    simp only [hD1]
    have h1 : gradNorm (fun ω : Fin d → ℝ => (1 + nsq ω) ^ (-κ) * witF_w58a d β (e 0) θ ω) ω =
        2 * Partials19b.eNorm ω * |deriv (fun u => (1 + u) ^ (-κ) * witP_w58a (θ 0) (e 0) κ κ' β u) (nsq ω)| :=
      (gradNorm_radial hd1.differentiableAt).trans (by ring)
    rw [h1, hd1.deriv]
    have hn := nsq_nonneg ω
    have hb : |-(θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ')) - β - κ| ≤ 2 * κ + κ' + β := by
      refine (abs_sub _ _).trans ?_
      have := abs_sub (-(θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ'))) β
      rw [abs_neg, abs_of_pos hβ0] at this
      rw [abs_of_nonneg hκ]; linarith [hbr θ hθ ω]
    have hF : 0 < witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := hf0 θ ω
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hF, abs_of_pos (ha ω).1, abs_of_nonneg (by positivity : 0 ≤ (1 + nsq ω)⁻¹)]
    have he := eN_nonneg_w58a ω
    calc 2 * Partials19b.eNorm ω * ((1 + nsq ω) ^ (-κ) * (witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) * |-(θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ')) - β - κ| * (1 + nsq ω)⁻¹))
        = |-(θ 0 * κ * (1 + nsq ω) ^ (-κ) + e 0 * κ' * (1 + nsq ω) ^ (-κ')) - β - κ| * ((1 + nsq ω) ^ (-κ) * (2 * Partials19b.eNorm ω * (1 + nsq ω)⁻¹)) *
            witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := by ring
      _ ≤ (2 * κ + κ' + β) * ((P * Partials19b.wEnv ((d : ℝ) / 2) ω) * (4 * Partials19b.wEnv 1 ω)) * witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hb (mul_le_mul (ha ω).2.2 (env_one_w58a ω) (by positivity)
          (mul_nonneg (by linarith) (hw _ ω).le)) (by have := (ha ω).1; positivity) (by positivity)) hF.le
      _ = 4 * (2 * κ + κ' + β) * P * (Partials19b.wEnv ((d : ℝ) / 2) ω * Partials19b.wEnv 1 ω) * witP_w58a (θ 0) (e 0) κ κ' β (nsq ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3 (mul_nonneg (hw _ ω).le (hw _ ω).le)) hF.le


/-! ### The family as `exp L(η, θ, ω)`, and Assumption H -/

/-- `L(η, θ, ω) = θ(1+|ω|²)^{-d/4} + η(1+|ω|²)^{-d/2} - βlog(1+|ω|²)`. -/
def witL_w58a (d : ℕ) (β : ℝ) (e θ : P3Vec 1) (ω : Fin d → ℝ) : ℝ :=
  θ 0 * (1 + nsq ω) ^ (-((d : ℝ) / 4)) + e 0 * (1 + nsq ω) ^ (-((d : ℝ) / 2)) - β * Real.log (1 + nsq ω)

lemma exp_witL_w58a (β : ℝ) (e θ : P3Vec 1) (ω : Fin d → ℝ) : Real.exp (witL_w58a d β e θ ω) = witF_w58a d β (e 0) θ ω := by
  have h0 : 0 < 1 + nsq ω := by linarith [nsq_nonneg ω]
  rw [witL_w58a, witF_w58a, witP_w58a, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos h0 (-β)]
  congr 2; ring

/-- `∂_ηlog f = (1+|ω|²)^{-d/2}`, which is positive: the nuisance parameter is real. -/
lemma witL_fderiv_w58a (β : ℝ) (θ e : P3Vec 1) (ω : Fin d → ℝ) :
    HasFDerivAt (fun e => witL_w58a d β e θ ω) ((1 + nsq ω) ^ (-((d : ℝ) / 2)) • (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ)) e := by
  have h1 : HasFDerivAt (fun e : P3Vec 1 => e 0) (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ) e :=
    (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ).hasFDerivAt
  exact ((h1.mul_const ((1 + nsq ω) ^ (-((d : ℝ) / 2)))).const_add _).sub_const _

lemma witL_dir_w58a (β : ℝ) (θ e : P3Vec 1) (a : Fin 1) (ω : Fin d → ℝ) :
    dirD_56a (fun θ => witL_w58a d β e θ ω) θ (EuclideanSpace.single a 1) = (1 + nsq ω) ^ (-((d : ℝ) / 4)) := by
  obtain rfl : a = 0 := Subsingleton.elim _ _
  have h2 : HasDerivAt (fun t : ℝ => (θ 0 + t) * (1 + nsq ω) ^ (-((d : ℝ) / 4)) + e 0 * (1 + nsq ω) ^ (-((d : ℝ) / 2)) - β * Real.log (1 + nsq ω))
      (1 * (1 + nsq ω) ^ (-((d : ℝ) / 4))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add (θ 0)).mul_const _).add_const _).sub_const _
  have e1 : (fun t : ℝ => witL_w58a d β e (θ + t • EuclideanSpace.single 0 1) ω) =
      fun t : ℝ => (θ 0 + t) * (1 + nsq ω) ^ (-((d : ℝ) / 4)) + e 0 * (1 + nsq ω) ^ (-((d : ℝ) / 2)) - β * Real.log (1 + nsq ω) := by
    funext t; simp [witL_w58a]
  unfold dirD_56a
  rw [e1, h2.deriv, one_mul]

/-- `Θ' = {|θ| < 1}`. -/
def witTh_w58a : Set (P3Vec 1) := {θ | |θ 0| < 1}

lemma proj_le_w58a : ‖(EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact PiLp.norm_apply_le x 0

/-- **Assumption H** (smoothness known), `H = {|η| ≤ 1}`, `H' = {|η| < 2}`, `η₀ = 0`, `γ = d/2`, `γ' = d`. -/
theorem witHi_w58a (hd : 1 ≤ d) (β : ℝ) :
    AssHi_56a (witL_w58a d β) witTh_w58a (Metric.closedBall 0 1) (Metric.ball 0 2) 0 (fun _ => (d : ℝ) / 2) d (2 ^ ((d : ℝ) / 2)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : ContDiff ℝ 2 fun θ : P3Vec 1 => θ 0 := (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ).contDiff
  have hw : ∀ (g : ℝ) (ω : Fin d → ℝ), 0 < Partials19b.wEnv g ω := fun g ω => Real.rpow_pos_of_pos (by linarith [eN_nonneg_w58a ω]) _
  refine ⟨?_, Metric.isOpen_ball, convex_ball _ _, isCompact_closedBall _ _, Metric.closedBall_subset_ball (by norm_num),
    Metric.mem_closedBall_self zero_le_one, by linarith, by positivity, fun ω => ?_, fun θ _ e _ ω => ?_, fun θ _ e _ ω a => ?_⟩
  · exact isOpen_lt (hp.continuous.abs) continuous_const
  · exact ((((hp.comp contDiff_fst).mul contDiff_const).add ((hp.comp contDiff_snd).mul contDiff_const)).sub contDiff_const).contDiffOn
  · rw [(witL_fderiv_w58a β θ e ω).fderiv, norm_smul]
    have hn := nsq_nonneg ω
    have h0 : 0 < (1 + nsq ω) ^ (-((d : ℝ) / 2)) := by positivity
    have h1 := (env_w58a ω (by positivity : (0 : ℝ) ≤ d / 2)).2
    rw [show 2 * ((d : ℝ) / 2) = d by ring] at h1
    rw [Real.norm_eq_abs, abs_of_pos h0]
    exact (mul_le_of_le_one_right h0.le proj_le_w58a).trans h1
  · have : (fun e => dirD_56a (fun θ => witL_w58a d β e θ ω) θ (EuclideanSpace.single a 1)) = fun _ => (1 + nsq ω) ^ (-((d : ℝ) / 4)) := by
      funext e; exact witL_dir_w58a β θ e a ω
    rw [this, fderiv_fun_const]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hw _ ω).le (hw _ ω).le)

/-- The bound on `∂²_ηlog f` in clause (iii). -/
lemma witL_fderiv2_w58a (β : ℝ) (θ e : P3Vec 1) (ω : Fin d → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fun e => witL_w58a d β e θ ω)) e‖ ≤ 2 ^ ((d : ℝ) / 2) * Partials19b.wEnv d ω := by
  have : fderiv ℝ (fun e => witL_w58a d β e θ ω) = fun _ => (1 + nsq ω) ^ (-((d : ℝ) / 2)) • (EuclideanSpace.proj (0 : Fin 1) : P3Vec 1 →L[ℝ] ℝ) := by
    funext e; exact (witL_fderiv_w58a β θ e ω).fderiv
  rw [this, fderiv_fun_const]
  have hw : 0 < Partials19b.wEnv (d : ℝ) ω := Real.rpow_pos_of_pos (by linarith [eN_nonneg_w58a ω]) _
  have h2 : (0 : ℝ) ≤ 2 ^ ((d : ℝ) / 2) * Partials19b.wEnv (d : ℝ) ω := by positivity
  exact (le_of_eq (norm_zero (E := P3Vec 1 →L[ℝ] P3Vec 1 →L[ℝ] ℝ))).trans h2

/-! ### The first part of Assumption C -/

/-- `∫_{C_h}m_{d/2}² ≤ C·Ĩ_h` at `θ₀ = 0`, `η₀ = 0`, uniformly in `0 < h ≤ 1`. -/
theorem witG_w58a {β : ℝ} (hβ : (d : ℝ) < 2 * β) {D : Set (EuclideanSpace ℝ (Fin d))} (hD0 : 0 < (volume (closure D)).toReal) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ j, ∫ ω in gridCube (d := d) h 0, mEnv h ((d : ℝ) / 2) ω ^ 2 ≤
      C * infoK_58a D (fun θ ω => Real.exp (witL_w58a d β 0 θ ω)) 0 h j := by
  obtain ⟨C, hC⟩ := witAB_w58a (d := d) hβ
  have hAB := hC 0 (Metric.mem_closedBall_self zero_le_one)
  have h0Θ : (0 : P3Vec 1) ∈ {θ : P3Vec 1 | |θ 0| < 1} := by simp
  have hCp := hAB.C_pos h0Θ
  have hs0 : 0 ≤ 2 * β := (Nat.cast_nonneg d).trans hβ.le
  have hsup := sup_bounds_56a hAB.c_pos hCp.le hs0 (hAB.bounds 0 h0Θ)
  set f : (Fin d → ℝ) → ℝ := witF_w58a d β ((0 : P3Vec 1) 0) 0 with hf
  set c' : ℝ := Real.exp (-2) * (√d + 1) ^ (-(2 * β))
  have hc' : 0 < c' := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  set a : (Fin d → ℝ) → ℝ := fun ω => (1 + nsq ω) ^ (-((d : ℝ) / 4)) with ha
  have ha0 : ∀ ω, 0 < a ω := fun ω => Real.rpow_pos_of_pos (by linarith [nsq_nonneg ω]) _
  have ha1 : ∀ ω, a ω ≤ 1 := fun ω => Real.rpow_le_one_of_one_le_of_nonpos (by linarith [nsq_nonneg ω]) (neg_nonpos.2 (by positivity))
  have hfpos : ∀ ω, 0 < f ω := fun ω => witP_pos_w58a _ _ _ _ _ (nsq_nonneg ω)
  have hg0 : ∀ ω, 0 ≤ a ω * f ω := fun ω => (mul_pos (ha0 ω) (hfpos ω)).le
  have hgf : ∀ ω, a ω * f ω ≤ f ω := fun ω => mul_le_of_le_one_left (hfpos ω).le (ha1 ω)
  have hgC : ∀ ω, a ω * f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => (hgf ω).trans (hsup ω).2
  have hsc : ∀ h j ω, scoreK_58a (fun θ ω => Real.exp (witL_w58a d β 0 θ ω)) 0 h j ω = foldSum h (fun ω => a ω * f ω) ω / foldSum h f ω := by
    intro h j ω
    unfold scoreK_58a
    simp only [exp_witL_w58a, witF_dir_w58a]
    rfl
  set K₁ := foldOneConst C (2 * β) d
  have hK : 0 < K₁ := by
    obtain ⟨h1, h2⟩ := fold_one hc' (fun η => (hsup η).1) (fun η => (hsup η).2) hβ one_pos le_rfl (0 : Fin d → ℝ)
    have h3 := mEnv_pos 1 (2 * β) (0 : Fin d → ℝ)
    exact pos_of_mul_pos_left ((mul_pos hc' h3).trans_le (h1.trans h2)) h3.le
  set c₂ : ℝ := (√d + 1) ^ (-((d : ℝ) / 2)) * c' / K₁
  have hr : 0 < (√(d : ℝ) + 1) ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos (by positivity) _
  have hc₂ : 0 < c₂ := by positivity
  have hq : 0 < (volume (closure D)).toReal / (2 * π) ^ d / 2 := by positivity
  refine ⟨(c₂ ^ 2)⁻¹ * ((volume (closure D)).toReal / (2 * π) ^ d / 2)⁻¹, fun h hh hh1 j => ?_⟩
  set s : (Fin d → ℝ) → ℝ := fun ω => foldSum h (fun ω => a ω * f ω) ω / foldSum h f ω with hs
  have hF : ∀ ω, 0 < foldSum h f ω := foldSum_pos hc' (fun η => (hsup η).1) (fun η => (hsup η).2) hβ hh
  have hs0' : ∀ ω, 0 ≤ s ω := fun ω => div_nonneg (tsum_nonneg fun _ => hg0 _) (hF ω).le
  have hs1 : ∀ ω, s ω ≤ 1 := fun ω => by
    refine (div_le_one (hF ω)).2 ?_
    have := fold_two_value_all (g := fun ω => a ω * f ω) (f := f) (A := 1) (γ := 0) hβ le_rfl hh zero_le_one hCp.le
      (fun η => (hfpos η).le) (fun η => (hsup η).2) (fun η => by
        rw [abs_of_nonneg (hg0 η)]; simpa [wEnv] using hgf η) ω
    simpa [mEnv] using (le_abs_self _).trans this
  have hlow : ∀ ω ∈ gridCube (d := d) h 0, c₂ * mEnv h ((d : ℝ) / 2) ω ≤ s ω := fun ω hω => by
    have hω' : ‖ω‖ ≤ π / h := by
      have := (mem_gridCube (by have := Real.pi_pos; positivity)).1 hω
      simpa using this
    refine le_trans ?_ (foldSum_div_ge_cell hc' (fun η => (hsup η).1) (fun η => (hsup η).2) hβ hh hh1 hg0 hgC hω')
    rw [mEnv_eq_wEnv hh hω']
    have hw : 0 < wEnv (2 * β) ω := Real.rpow_pos_of_pos (by positivity) _
    rw [le_div_iff₀ (mul_pos hK hw)]
    have h1 := (hsup ω).1
    have h2 := (env_w58a ω (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4)).1
    rw [show 2 * ((d : ℝ) / 4) = d / 2 by ring] at h2
    have h3 := (sup_bounds_56a (c := 1) (C := 1) (s := (d : ℝ) / 2) one_pos zero_le_one (by positivity)
      (f := fun ω : Fin d → ℝ => (1 + Partials19b.eNorm ω) ^ (-((d : ℝ) / 2))) (fun ω => by simp) ω).1
    rw [one_mul] at h3
    calc c₂ * wEnv ((d : ℝ) / 2) ω * (K₁ * wEnv (2 * β) ω)
        = ((√d + 1) ^ (-((d : ℝ) / 2)) * wEnv ((d : ℝ) / 2) ω) * (c' * wEnv (2 * β) ω) := by simp only [c₂]; field_simp
      _ ≤ a ω * f ω := mul_le_mul (h3.trans h2) h1 (mul_pos hc' hw).le (ha0 ω).le
  have hmf : Measurable f := ((hAB.c1 0 h0Θ).1).continuous.measurable
  have hma : Measurable a := (contDiff_env_w58a (d := d) ((d : ℝ) / 4)).continuous.measurable
  have hms : Measurable s := (measurable_foldSum (hma.mul hmf) h).div (measurable_foldSum hmf h)
  have hint : IntegrableOn (fun ω => (c₂ ^ 2)⁻¹ * (s ω * s ω)) (gridCube (d := d) h 0) := by
    refine Integrable.const_mul (Measure.integrableOn_of_bounded (M := 1) (isCompact_Icc.measure_lt_top).ne (hms.mul hms).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)) _
    show ‖s ω * s ω‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hs0' ω) (hs0' ω))]
    exact mul_le_one₀ (hs1 ω) (hs0' ω) (hs1 ω)
  have key : ∫ ω in gridCube (d := d) h 0, mEnv h ((d : ℝ) / 2) ω ^ 2 ≤ ∫ ω in gridCube (d := d) h 0, (c₂ ^ 2)⁻¹ * (s ω * s ω) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hint ?_
    refine (ae_restrict_iff' (gridCube_measurable _ _)).2 (ae_of_all _ fun ω hω => ?_)
    have h1 := hlow ω hω
    have h2 := mul_pos hc₂ (mEnv_pos h ((d : ℝ) / 2) ω)
    show _ ≤ (c₂ ^ 2)⁻¹ * (s ω * s ω)
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  refine key.trans (le_of_eq ?_)
  rw [integral_const_mul]
  unfold infoK_58a
  simp only [hsc]
  rw [mul_assoc, inv_mul_cancel_left₀ hq.ne']

/-! ### The design: all the points of `hℤ^d` in the open unit ball -/

lemma witGrid_w58a (d : ℕ) {h : ℝ} (hh : 0 < h) : ∃ (N : ℕ) (m : Fin N → (Fin d → ℤ)), Function.Injective m ∧
    ∀ k, (∃ j, m j = k) ↔ h • (zE k : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have hfin : {k : Fin d → ℤ | h • (zE k : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1}.Finite := by
    refine (Set.finite_Icc (fun _ : Fin d => -⌈h⁻¹⌉) (fun _ => ⌈h⁻¹⌉)).subset fun k hk => ?_
    have h1 : h * ‖(zE k : EuclideanSpace ℝ (Fin d))‖ < 1 := by
      have hk' : h • (zE k : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := hk
      have := mem_ball_zero_iff.1 hk'
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at this
    have h2 : ‖(zE k : EuclideanSpace ℝ (Fin d))‖ ≤ h⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hh]; linarith
    have h3 : ∀ i, |k i| ≤ ⌈h⁻¹⌉ := fun i => by
      have h4 : |((k i : ℤ) : ℝ)| ≤ h⁻¹ := (PiLp.norm_apply_le (zE k : EuclideanSpace ℝ (Fin d)) i).trans h2
      exact_mod_cast h4.trans (Int.le_ceil _)
    exact ⟨fun i => (abs_le.1 (h3 i)).1, fun i => (abs_le.1 (h3 i)).2⟩
  haveI := hfin.fintype
  set G := {k : Fin d → ℤ | h • (zE k : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1}
  refine ⟨Fintype.card G, fun j => ((Fintype.equivFin G).symm j : G).1, Subtype.val_injective.comp (Equiv.injective _), fun k => ⟨?_, fun hk => ?_⟩⟩
  · rintro ⟨j, rfl⟩; exact ((Fintype.equivFin G).symm j).2
  · exact ⟨Fintype.equivFin G ⟨k, hk⟩, by simp⟩

/-- **All the hypotheses of `lem_pc_nuis_known_58a` hold together**, with those of clause (iii) and `𝒰_h = {|u| ≤ T_h}`: `d ≥ 1`, `β > d/2`,
`h_n = 1/(n+1)`, the design is all of `h_nℤ^d` in the unit ball. -/
theorem pc_nuis_known_witness_58a (hd : 1 ≤ d) {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    ∃ (C : ℝ) (N : ℕ → ℕ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)),
      let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      let D : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
      let H : Set (P3Vec 1) := Metric.closedBall 0 1
      let H' : Set (P3Vec 1) := Metric.ball 0 2
      let f₀ : P3Vec 1 → (Fin d → ℝ) → ℝ := fun θ ω => Real.exp (witL_w58a d β 0 θ ω)
      AssHi_56a (witL_w58a d β) witTh_w58a H H' 0 (fun _ => (d : ℝ) / 2) d (2 ^ ((d : ℝ) / 2)) ∧
      (∀ e ∈ H, AssAB_56a witTh_w58a (fun θ ω => Real.exp (witL_w58a d β e θ ω)) (fun _ => (d : ℝ) / 2) (Real.exp (-2)) C β) ∧
      (∀ θ ∈ witTh_w58a, ∀ e ∈ H', Measurable (fun ω => Real.exp (witL_w58a d β e θ ω)) ∧
        ∀ ω, Real.exp (witL_w58a d β e θ (-ω)) = Real.exp (witL_w58a d β e θ ω)) ∧
      (0 : P3Vec 1) ∈ witTh_w58a ∧ (∀ n, 0 < h n) ∧ (∀ n, h n ≤ 1) ∧ Tendsto h atTop (𝓝 0) ∧ (∀ n, Function.Injective (m n)) ∧
      Bornology.IsBounded D ∧ 0 < (volume (closure D)).toReal ∧
      (∀ n k, (∃ j, m n j = k) ↔ h n • (zE k : EuclideanSpace ℝ (Fin d)) ∈ D) ∧
      (∃ C₁, ∀ n (j : Fin 1), ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) ((d : ℝ) / 2) ω ^ 2 ≤ C₁ * infoK_58a D f₀ 0 (h n) j) ∧
      (∀ᶠ n in atTop, ∀ u ∈ {u : Fin 1 → ℝ | ‖(WithLp.toLp 2 u : P3Vec 1)‖ ≤ ThG (deltaK_58a D f₀ 0 h) h n},
        ptK_58a 0 (deltaK_58a D f₀ 0 h n) u ∈ witTh_w58a) ∧
      IsCompact H ∧ Convex ℝ H ∧ H ⊆ H' ∧
      (∀ θ ∈ witTh_w58a, ∀ e ∈ H', ∀ ω, ‖fderiv ℝ (fderiv ℝ (fun e => witL_w58a d β e θ ω)) e‖ ≤
        2 ^ ((d : ℝ) / 2) * Partials19b.wEnv d ω) ∧
      (∀ θ e ω, 0 < fderiv ℝ (fun e => witL_w58a d β e θ ω) e (EuclideanSpace.single 0 1)) := by
  obtain ⟨C, hC⟩ := witAB_w58a (d := d) hβ
  have hh : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hh1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose N m hm hmem using fun n => witGrid_w58a d (hh n)
  have hD0 : 0 < (volume (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))).toReal := by
    refine ENNReal.toReal_pos ?_ (Metric.isBounded_ball.closure.measure_lt_top).ne
    exact ((Metric.measure_ball_pos volume _ one_pos).trans_le (measure_mono subset_closure)).ne'
  have hΘ := (witHi_w58a hd β).Θ_open
  have h0Θ : (0 : P3Vec 1) ∈ witTh_w58a := by simp [witTh_w58a]
  have hG : ∃ C₁, ∀ (n : ℕ) (j : Fin 1), ∫ ω in gridCube (d := d) (1 / ((n : ℝ) + 1)) 0, mEnv (1 / ((n : ℝ) + 1)) ((d : ℝ) / 2) ω ^ 2 ≤
      C₁ * infoK_58a (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun θ ω => Real.exp (witL_w58a d β 0 θ ω)) 0 (1 / ((n : ℝ) + 1)) j := by
    obtain ⟨C₁, h1⟩ := witG_w58a hβ hD0
    exact ⟨C₁, fun n j => h1 _ (hh n) (hh1 n) j⟩
  refine ⟨C, N, m, witHi_w58a hd β, fun e he => ?_, fun θ _ e _ => ⟨?_, fun ω => ?_⟩, h0Θ, hh, hh1, tendsto_one_div_add_atTop_nhds_zero_nat, hm,
    Metric.isBounded_ball, hD0, hmem, hG, ?_, isCompact_closedBall _ _, convex_closedBall _ _, Metric.closedBall_subset_ball (by norm_num),
    fun θ _ e _ ω => witL_fderiv2_w58a β θ e ω, fun θ e ω => ?_⟩
  · simp only [exp_witL_w58a]; exact hC e he
  · simp only [exp_witL_w58a]
    exact ((((contDiff_const.mul (contDiff_env_w58a _)).add (contDiff_const.mul (contDiff_env_w58a _))).exp).mul
      (contDiff_env_w58a β)).continuous.measurable
  · simp only [witL_w58a, nsq_neg]
  · exact knownSets_local_58a hΘ h0Θ (γ := fun _ => (d : ℝ) / 2) (fun _ => ⟨by positivity, le_rfl⟩) hd hh hh1
      tendsto_one_div_add_atTop_nhds_zero_nat hG
  · rw [(witL_fderiv_w58a β θ e ω).fderiv]
    have : 0 < (1 + nsq ω) ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos (by linarith [nsq_nonneg ω]) _
    simpa using this

/-- **`lem:pc-nuis`, smoothness known, applied to the witness**: clauses (i), (ii) and (iii) hold for it, `K = H`. -/
theorem lem_pc_nuis_known_applied_58a (hd : 1 ≤ d) {β : ℝ} (hβ : (d : ℝ) < 2 * β) :
    ∃ (C : ℝ) (N : ℕ → ℕ) (m : ∀ n, Fin (N n) → (Fin d → ℤ)),
      let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      let Δ := deltaK_58a (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun θ ω => Real.exp (witL_w58a d β 0 θ ω)) (0 : P3Vec 1) h
      let 𝒰 : ℕ → Set (Fin 1 → ℝ) := fun n => {u | ‖(WithLp.toLp 2 u : P3Vec 1)‖ ≤ ThG Δ h n}
      (∀ n k, (∃ j, m n j = k) ↔ h n • (zE k : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ∃ (A c' : ℝ) (T : NuisSeq_58a N h m (fun n u e ω => witL_w58a d β e (ptK_58a 0 (Δ n) u) ω)
        (fun n => {u | ptK_58a 0 (Δ n) u ∈ witTh_w58a}) (Metric.closedBall 0 1) (Metric.ball 0 2) (0 : P3Vec 1) (fun _ => (d : ℝ) / 2)
        (fun _ => 0) d Δ A (fun e ω => Real.exp (witL_w58a d β e 0 ω)) c' C (2 * β)) (Cb C₁₀ : ℝ),
        ∀ C₁, C₁₀ ≤ C₁ → Whitens_58a T 𝒰 C₁ ∧ ClauseI_58a T 𝒰 (Metric.closedBall 0 1) Cb C₁ ∧ (∃ C₂, BaseB_58a T C₁ C₂) ∧
          ClauseIII_58a T 𝒰 (Metric.closedBall 0 1) Cb C₁ := by
  obtain ⟨C, N, m, hH, hAB, hdens, hθ₀, hh, hh1, h0, hm, hD, hD0, hgrid, hG, hU, hKc, hKv, hKH', h2, -⟩ := pc_nuis_known_witness_58a hd hβ
  obtain ⟨A, c', T, Cb, C₁₀, hT⟩ := lem_pc_nuis_known_58a hH hAB hdens hθ₀ hd hh hh1 h0 hm hD hD0
    (fun n j => (hgrid n _).1 ⟨j, rfl⟩) hG hU hKc hKv hKH'
  refine ⟨C, N, m, hgrid, A, c', T, Cb, C₁₀, fun C₁ hC₁ => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hT C₁ hC₁
  exact ⟨a1, a2, a3, a4 subset_rfl h2⟩

end MLEJets.Bridge
