import MLEJets.GammaSAssEFG
import GaussianLean.Lattice.SymSValue

/-!
# Assumptions E–F: from the Euclidean to the sup-norm form of `lem:symS`

Paper: `supp/part3.tex`, Section `sec:unknown` (Assumptions `ass:E`, `ass:F`, Lemma `lem:symS`).
`AssE`/`AssF` (`MLEJets.Partials19b`) are stated with the Euclidean norm `|ω|` (`eNorm`, `wEnv`), while the
folding lemmas of `GaussianLean` (`symS_beta`, `symS_theta`, `symS_*_value`) use the sup norm `‖ω‖` of `Fin d → ℝ`.
* `norm_le_eNorm`, `eNorm_le_sqrt_mul_norm`: `‖ω‖ ≤ |ω| ≤ √d‖ω‖`;
* `wEnvE_le_wEnv`: `(1+|ω|)^{-γ} ≤ (1+‖ω‖)^{-γ}` (`γ ≥ 0`);
* `abs_log_nsq_sub_le`: `|log(1+|ω|²) - 2log(1+‖ω‖)| ≤ log 2 + log(d+1)`;
* `assF_beta_sup`, `assF_theta_sup`: Assumption F(i) at any `x ∈ U` in the sup-norm form of `lem:symS`;
* `assE_sup`: the two-sided bound of Assumption E in the sup norm (constants `c(√d+1)^{-2β₀}`, `C`).
-/

namespace MLEJets.Partials19b

open Real

variable {d p : ℕ}

lemma norm_le_eNorm (ω : Fin d → ℝ) : ‖ω‖ ≤ eNorm ω := by
  refine (pi_norm_le_iff_of_nonneg (eNorm_nonneg ω)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ω j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i))

lemma eNorm_le_sqrt_mul_norm (ω : Fin d → ℝ) : eNorm ω ≤ √d * ‖ω‖ := by
  unfold eNorm
  rw [← Real.sqrt_sq (norm_nonneg ω), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  unfold nsq
  calc ∑ i, ω i ^ 2 ≤ ∑ _i : Fin d, ‖ω‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm ω i) 2
    _ = d * ‖ω‖ ^ 2 := by simp

lemma wEnvE_le_wEnv {γ : ℝ} (hγ : 0 ≤ γ) (ω : Fin d → ℝ) : wEnv γ ω ≤ GaussianLean.wEnv γ ω := by
  unfold wEnv GaussianLean.wEnv
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_eNorm ω]) (by linarith)

lemma abs_log_nsq_sub_le (ω : Fin d → ℝ) :
    |Real.log (1 + nsq ω) - 2 * Real.log (1 + ‖ω‖)| ≤ Real.log 2 + Real.log (d + 1) := by
  set a := ‖ω‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg ω
  have he := norm_le_eNorm ω
  have he2 := eNorm_le_sqrt_mul_norm ω
  have hsq : nsq ω = eNorm ω ^ 2 := (eNorm_sq ω).symm
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hld : 0 ≤ Real.log (d + 1) := Real.log_nonneg (by linarith)
  have e2 : 2 * Real.log (1 + a) = Real.log ((1 + a) ^ 2) := by rw [Real.log_pow]; norm_num
  have hp1 : 0 < 1 + nsq ω := by linarith [nsq_nonneg ω]
  have hp2 : 0 < (1 + a) ^ 2 := by positivity
  rw [e2, ← Real.log_div hp1.ne' hp2.ne', abs_le]
  constructor
  · -- `(1+a)² ≤ 2(1+|ω|²)`
    have : (1 + a) ^ 2 / 2 ≤ 1 + nsq ω := by
      rw [hsq]; nlinarith [sq_nonneg (1 - a), mul_le_mul he he ha0 (eNorm_nonneg ω)]
    have h1 : Real.log ((1 + a) ^ 2 / 2) ≤ Real.log (1 + nsq ω) := Real.log_le_log (by positivity) this
    rw [Real.log_div hp2.ne' (by norm_num)] at h1
    rw [Real.log_div hp1.ne' hp2.ne']
    linarith
  · -- `1+|ω|² ≤ (d+1)(1+a)²`
    have hsd : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0
    have : 1 + nsq ω ≤ (d + 1) * (1 + a) ^ 2 := by
      rw [hsq]
      have h3 : eNorm ω ^ 2 ≤ d * a ^ 2 := by
        calc eNorm ω ^ 2 ≤ (√d * a) ^ 2 := pow_le_pow_left₀ (eNorm_nonneg ω) he2 2
          _ = d * a ^ 2 := by rw [mul_pow, hsd]
      nlinarith [sq_nonneg a, mul_nonneg hd0 ha0]
    have h1 := Real.log_le_log hp1 this
    rw [Real.log_mul (by positivity) hp2.ne'] at h1
    rw [Real.log_div hp1.ne' hp2.ne']
    linarith

/-- Assumption F(i), `β` part, in the sup-norm form of `symS_beta`: `|b + 2log(1+‖η‖)| ≤ C + log 2 + log(d+1)`. -/
lemma assF_beta_sup {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) : ∃ Cb, 0 ≤ Cb ∧ ∀ x ∈ U, ∀ η,
      |pd L x eBe η + 2 * Real.log (1 + ‖η‖)| ≤ Cb := by
  obtain ⟨C, hC⟩ := hF.first
  refine ⟨|C| + Real.log 2 + Real.log (d + 1), ?_, fun x hx η => ?_⟩
  · have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    positivity
  have h1 := (hC x hx η).2
  have h2 := abs_log_nsq_sub_le η
  have e : pd L x eBe η + 2 * Real.log (1 + ‖η‖) =
      (pd L x eBe η + Real.log (1 + nsq η)) - (Real.log (1 + nsq η) - 2 * Real.log (1 + ‖η‖)) := by ring
  rw [e]
  calc _ ≤ |pd L x eBe η + Real.log (1 + nsq η)| + |Real.log (1 + nsq η) - 2 * Real.log (1 + ‖η‖)| :=
        abs_sub _ _
    _ ≤ |C| + (Real.log 2 + Real.log (d + 1)) := add_le_add (h1.trans (le_abs_self C)) h2
    _ = _ := by ring

/-- Assumption F(i), `θ_j` part, in the sup-norm form of `symS_theta`: `|∂_{θ_j} log f| ≤ C w_{γ_j}` (sup norm). -/
lemma assF_theta_sup {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) : ∃ A, 0 ≤ A ∧ ∀ x ∈ U, ∀ j η,
      |pd L x (eTh j) η| ≤ A * GaussianLean.wEnv (γ j) η := by
  obtain ⟨C, hC⟩ := hF.first
  refine ⟨|C|, abs_nonneg C, fun x hx j η => ?_⟩
  calc |pd L x (eTh j) η| ≤ C * wEnv (γ j) η := (hC x hx η).1 j
    _ ≤ |C| * wEnv (γ j) η := mul_le_mul_of_nonneg_right (le_abs_self C) (wEnv_nonneg _ _)
    _ ≤ |C| * GaussianLean.wEnv (γ j) η :=
        mul_le_mul_of_nonneg_left (wEnvE_le_wEnv (hF.order j).1 η) (abs_nonneg C)

/-- Assumption E in the sup norm: `c(√d+1)^{-2β₀}(1+‖ω‖)^{-2β₀} ≤ f_{ϑ₀} ≤ C(1+‖ω‖)^{-2β₀}`. -/
lemma assE_sup {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} (hE : AssE L x₀ U) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * x₀.2.2)) ≤ Real.exp (L x₀ ω) ∧
      Real.exp (L x₀ ω) ≤ C * (1 + ‖ω‖) ^ (-(2 * x₀.2.2)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := hE.bounds
  have hβ : 0 ≤ x₀.2.2 := le_trans (by positivity) hE.decay.le
  have hs : 0 < √(d : ℝ) + 1 := by positivity
  refine ⟨c * (√d + 1) ^ (-(2 * x₀.2.2)), C, mul_pos hc (rpow_pos_of_pos hs _), hC, fun ω => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (hb ω).1
    have hn := norm_nonneg ω
    have h1 : 1 + eNorm ω ≤ (√d + 1) * (1 + ‖ω‖) := by
      nlinarith [eNorm_le_sqrt_mul_norm ω, Real.sqrt_nonneg (d : ℝ)]
    have h2 : ((√d + 1) * (1 + ‖ω‖)) ^ (-2 * x₀.2.2) ≤ (1 + eNorm ω) ^ (-2 * x₀.2.2) :=
      rpow_le_rpow_of_nonpos (by linarith [eNorm_nonneg ω]) h1 (by linarith)
    rw [mul_rpow hs.le (by positivity)] at h2
    rw [mul_assoc, neg_mul]
    exact mul_le_mul_of_nonneg_left (by rwa [neg_mul] at h2) hc.le
  · refine (hb ω).2.trans ?_
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [norm_le_eNorm ω]) (by linarith)) hC.le

end MLEJets.Partials19b
