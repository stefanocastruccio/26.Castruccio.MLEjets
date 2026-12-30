import MLEJets.NlBetaQuWitnessGram
import MLEJets.Bridge.P1CorVerifyDUnknown
import MLEJets.Bridge.P1CorVerifyDPaperWitness

/-!
# `cor_verify_d_paper_unknown` is not vacuous

A family with the smoothness as a coordinate, in `d = 1`: `q = 2` (`τ`, `β`), no nuisance,
`log f_{τ,β}(ω) = τ − b(β)log(1+ω²)` with the link `b(β) = ¾ + ¼e^{4(β−1)}` (`b(1) = 1`, `b' (1) = 1`, `b > ½`, so
that `f` is integrable for every `β`, as `NlBetaFamily` asks local domination at every parameter), truth
`(τ₀, β₀) = (0, 1)` (`f₀ = (1+ω²)^{-1}`). Design: the centred grid `(j+½)/n`, `j < n`, of `[0,1]`
(`cubePt 1 n`, `Kₙ = n + 1`), fill distance `≤ n^{-1}`, points `n^{-1}` apart; centring `Lₙ = log n` (`= (1/d)log n`).

Every hypothesis of `NlBetaFamily.cor_verify_d_paper_unknown` is discharged; `ass:nlbeta`(ii) is
`gram_log_centred` (the Gram matrix of `1` and `σ_K = 2log K − log(1+ω²)`); `ass:nlnondeg` and the power bounds are
vacuous (no further jet coordinate).

* `wfam`: the family; **`cor_verify_d_paper_unknown_witness`**: the conclusion of `cor_verify_d_paper_unknown`
  (Assumption `ass:info` with unknown smoothness) for it.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta.Witness

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1 MLEJets.Part1Lower
  GaussianLean.Skeleton

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The link `b(β) = ¾ + ¼e^{4(β−1)}`. -/
def bL (β : ℝ) : ℝ := 3 / 4 + Real.exp (4 * (β - 1)) / 4

lemma hasDerivAt_bL (β : ℝ) : HasDerivAt bL (Real.exp (4 * (β - 1))) β := by
  have h1 : HasDerivAt (fun x : ℝ => 4 * (x - 1)) 4 β := by
    simpa using ((hasDerivAt_id β).sub_const 1).const_mul 4
  have h := (h1.exp.div_const 4).const_add (3 / 4)
  show HasDerivAt (fun x => 3 / 4 + Real.exp (4 * (x - 1)) / 4) _ β
  convert h using 1
  ring

lemma bL_ge (β : ℝ) : 3 / 4 ≤ bL β := by
  unfold bL; have := Real.exp_pos (4 * (β - 1)); linarith

lemma bL_one : bL 1 = 1 := by simp [bL]; norm_num

/-- `log f_{τ,β}(ω) = τ − b(β)log(1+|ω|²)`. -/
def wℓ (θ : Fin 2 → ℝ) (_η : P2Vec 0) (ω : E1) : ℝ := θ 0 - bL (θ 1) * Real.log (1 + ‖ω‖ ^ 2)

/-- Its parameter gradient. -/
def wDℓ (θ : Fin 2 → ℝ) (_η : P2Vec 0) (ω : E1) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 - (Real.exp (4 * (θ 1 - 1)) * Real.log (1 + ‖ω‖ ^ 2)) • ContinuousLinearMap.proj 1

lemma wDℓ_apply (θ : Fin 2 → ℝ) (η : P2Vec 0) (ω : E1) (v : Fin 2 → ℝ) :
    wDℓ θ η ω v = v 0 - Real.exp (4 * (θ 1 - 1)) * Real.log (1 + ‖ω‖ ^ 2) * v 1 := by
  simp [wDℓ]

lemma wd1 (θ : Fin 2 → ℝ) (η : P2Vec 0) (ω : E1) : HasFDerivAt (fun t => wℓ t η ω) (wDℓ θ η ω) θ := by
  have h0 : HasFDerivAt (fun t : Fin 2 → ℝ => t 0) (ContinuousLinearMap.proj 0) θ :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 θ
  have h1 : HasFDerivAt (fun t : Fin 2 → ℝ => t 1) (ContinuousLinearMap.proj 1) θ :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 θ
  have h2 := ((hasDerivAt_bL (θ 1)).comp_hasFDerivAt θ h1).mul_const (Real.log (1 + ‖ω‖ ^ 2))
  have h := h0.sub h2
  convert h using 1
  · funext v; simp [wℓ]
  · ext v; simp [wDℓ]; ring

lemma log_pos_arg (ω : E1) : 0 < 1 + ‖ω‖ ^ 2 := by positivity

lemma wℓ_cont (θ : Fin 2 → ℝ) (η : P2Vec 0) : Continuous (wℓ θ η) := by
  unfold wℓ
  have hne : ∀ ω : E1, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => (log_pos_arg ω).ne'
  fun_prop (disch := exact hne _)

lemma logsq_cont : Continuous fun ω : E1 => Real.log (1 + ‖ω‖ ^ 2) := by
  have hne : ∀ ω : E1, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => (log_pos_arg ω).ne'
  fun_prop (disch := exact hne _)

lemma f0_eq (ω : E1) : Real.exp (wℓ ![0, 1] 0 ω) = (1 + ‖ω‖ ^ 2)⁻¹ := by
  simp only [wℓ, Matrix.cons_val_zero, Matrix.cons_val_one, bL_one, one_mul, zero_sub]
  rw [Real.exp_neg, Real.exp_log (log_pos_arg ω)]

lemma rpow_neg_two (ω : E1) : (1 + ‖ω‖) ^ (-(2 * (1 : ℝ))) = ((1 + ‖ω‖) ^ 2)⁻¹ := by
  rw [show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]

set_option maxHeartbeats 1000000 in
/-- **The witness family.** -/
def wfam : NlBetaFamily 2 0 1 where
  ℓ := wℓ
  Dℓ := wDℓ
  ϑ0 := ![0, 1]
  η0 := 0
  iτ := 0
  iβ := 1
  τβ := by decide
  β0 := 1
  β0_eq := rfl
  dim_lt := by norm_num
  d1 := wd1
  meas θ η := (wℓ_cont θ η).measurable
  measD θ η a := by
    simp_rw [wDℓ_apply]
    exact (measurable_const.sub ((measurable_const.mul logsq_cont.measurable).mul measurable_const))
  even θ η ω := by simp [wℓ]
  c0 := 1
  C0 := 2
  c0_pos := one_pos
  lo ω := by
    rw [f0_eq, rpow_neg_two, one_mul]
    exact inv_anti₀ (log_pos_arg ω) (by nlinarith [norm_nonneg ω])
  hi ω := by
    rw [f0_eq, rpow_neg_two]
    have h1 : 0 < (1 + ‖ω‖) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1, ← div_eq_inv_mul, div_le_iff₀ (log_pos_arg ω)]
    nlinarith [sq_nonneg (1 - ‖ω‖)]
  score_τ θ η ω := by simp [wDℓ_apply]
  Cβ := Real.log 2
  score_β ω := by
    rw [wDℓ_apply]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, sub_self, mul_zero, Real.exp_zero, one_mul,
      Pi.single_apply, ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), ite_true, mul_one, zero_sub]
    obtain ⟨l1, l2⟩ := log_sq_bounds (d := 1) ω
    rw [abs_le]; constructor <;> linarith
  locDom θ η := by
    refine ⟨1, one_pos, 2 * Real.exp (|θ 0| + 1) + 2 * Real.exp (4 * (|θ 1| + 1)) + 1, 3 / 2, by norm_num,
      fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht0 : |t 0 - θ 0| < 1 := by
        have := (dist_le_pi_dist t θ 0).trans_lt (mem_ball.1 ht); rwa [Real.dist_eq] at this
      have ht1 : |t 1 - θ 1| < 1 := by
        have := (dist_le_pi_dist t θ 1).trans_lt (mem_ball.1 ht); rwa [Real.dist_eq] at this
      set A := 1 + ‖ω‖ ^ 2
      set B := 1 + ‖ω‖
      have hA : 0 < A := log_pos_arg ω
      have hB : 0 < B := by positivity
      have hL0 : 0 ≤ Real.log A := Real.log_nonneg (by simp only [A]; nlinarith [norm_nonneg ω])
      have hBA : B ^ 2 ≤ 2 * A := by simp only [A, B]; nlinarith [sq_nonneg (1 - ‖ω‖)]
      have h1 : B ^ (3 / 2 : ℝ) ≤ 2 * A ^ (3 / 4 : ℝ) := by
        have e : B ^ (3 / 2 : ℝ) = (B ^ 2) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]; norm_num
        rw [e]
        have h2 := Real.rpow_le_rpow (by positivity) hBA (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [Real.mul_rpow (by norm_num) hA.le] at h2
        have h3 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show (3 / 4 : ℝ) ≤ 1 by norm_num)
          simpa using this
        have h4 : 0 ≤ A ^ (3 / 4 : ℝ) := by positivity
        nlinarith
      have h5 : A ^ (-(3 / 4 : ℝ)) ≤ 2 * B ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le]
        have hp : 0 < B ^ (3 / 2 : ℝ) := by positivity
        rw [show 2 * (B ^ (3 / 2 : ℝ))⁻¹ = (B ^ (3 / 2 : ℝ) / 2)⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) (by linarith)
      have h6 : Real.exp (-(3 / 4) * Real.log A) = A ^ (-(3 / 4 : ℝ)) := by
        rw [Real.rpow_def_of_pos hA]; ring_nf
      have h7 : wℓ t η ω ≤ (|θ 0| + 1) + -(3 / 4) * Real.log A := by
        have hb := bL_ge (t 1)
        have : t 0 ≤ |θ 0| + 1 := by
          have := (abs_lt.1 ht0).2; have := le_abs_self (θ 0); linarith
        simp only [wℓ]
        nlinarith [mul_le_mul_of_nonneg_right hb hL0]
      have h8 : Real.exp (wℓ t η ω) ≤ Real.exp (|θ 0| + 1) * (2 * B ^ (-(3 / 2 : ℝ))) := by
        calc Real.exp (wℓ t η ω) ≤ Real.exp ((|θ 0| + 1) + -(3 / 4) * Real.log A) := Real.exp_le_exp.2 h7
          _ = Real.exp (|θ 0| + 1) * A ^ (-(3 / 4 : ℝ)) := by rw [Real.exp_add, h6]
          _ ≤ _ := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
      refine h8.trans ?_
      have hp : 0 ≤ B ^ (-(3 / 2 : ℝ)) := by positivity
      have : Real.exp (|θ 0| + 1) * (2 * B ^ (-(3 / 2 : ℝ))) =
          (2 * Real.exp (|θ 0| + 1)) * B ^ (-(3 / 2 : ℝ)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by have := Real.exp_pos (4 * (|θ 1| + 1)); linarith) hp
    · have hl0 : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
      have hK1 : 1 ≤ 2 * Real.exp (|θ 0| + 1) + 2 * Real.exp (4 * (|θ 1| + 1)) + 1 := by
        have := Real.exp_pos (|θ 0| + 1); have := Real.exp_pos (4 * (|θ 1| + 1)); linarith
      have hK0 : 0 ≤ 2 * Real.exp (|θ 0| + 1) + 2 * Real.exp (4 * (|θ 1| + 1)) + 1 := by linarith
      have hv0 : wDℓ t η ω (Pi.single 0 1) = 1 := by rw [wDℓ_apply]; simp
      have hv1 : wDℓ t η ω (Pi.single 1 1) = -(Real.exp (4 * (t 1 - 1)) * Real.log (1 + ‖ω‖ ^ 2)) := by
        rw [wDℓ_apply]; simp
      fin_cases a
      · show |wDℓ t η ω (Pi.single 0 1)| ≤ _
        rw [hv0, abs_one]
        nlinarith
      · have ht1 : |t 1 - θ 1| < 1 := by
          have := (dist_le_pi_dist t θ 1).trans_lt (mem_ball.1 ht); rwa [Real.dist_eq] at this
        show |wDℓ t η ω (Pi.single 1 1)| ≤ _
        rw [hv1, abs_neg]
        have hL0 : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by nlinarith [norm_nonneg ω])
        obtain ⟨-, l2⟩ := log_sq_bounds (d := 1) ω
        have he : Real.exp (4 * (t 1 - 1)) ≤ Real.exp (4 * (|θ 1| + 1)) := Real.exp_le_exp.2 (by
          have := (abs_lt.1 ht1).2; have := le_abs_self (θ 1); linarith)
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hL0)]
        calc Real.exp (4 * (t 1 - 1)) * Real.log (1 + ‖ω‖ ^ 2) ≤ Real.exp (4 * (|θ 1| + 1)) *
              (2 * Real.log (1 + ‖ω‖)) := mul_le_mul he l2 hL0 (Real.exp_pos _).le
          _ ≤ _ := by nlinarith [Real.exp_pos (|θ 0| + 1), Real.exp_pos (4 * (|θ 1| + 1))]

lemma wfam_ℓ0 : (fun ω => wfam.ℓ wfam.ϑ0 wfam.η0 ω) = fun ω : E1 => -(2 / 2) * Real.log (1 + ‖ω‖ ^ 2) := by
  funext ω
  show wℓ ![0, 1] 0 ω = _
  simp [wℓ, bL_one]

lemma hasFDerivAt_logsq (ω : E1) :
    HasFDerivAt (fun ω : E1 => -(2 / 2) * Real.log (1 + ‖ω‖ ^ 2)) (MLEJets.Bridge.smLωE (d := 1) 2 ω) ω := by
  have h1 : HasFDerivAt (fun ω : E1 => ‖ω‖ ^ 2) (2 • innerSL ℝ ω) ω := by
    simpa using (hasFDerivAt_id ω).norm_sq
  exact ((h1.const_add 1).log (log_pos_arg ω).ne').const_mul (-(2 / 2))

lemma w_hLd : ∀ ω : E1, ω ≠ 0 → HasFDerivAt (fun ω => wfam.ℓ wfam.ϑ0 wfam.η0 ω)
    (MLEJets.Bridge.smLωE (d := 1) 2 ω) ω := fun ω _ => by
  rw [wfam_ℓ0]; exact hasFDerivAt_logsq ω

lemma w_hLb : ∀ ω : E1, ω ≠ 0 → ‖MLEJets.Bridge.smLωE (d := 1) 2 ω‖ ≤ 4 * wP 1 ω := fun ω _ => by
  have := MLEJets.Bridge.smLωE_norm (d := 1) (s := 2) (by norm_num) ω
  linarith

lemma w_sc0 (ω : E1) : wfam.sc 0 ω = 1 := by
  show wDℓ ![0, 1] 0 ω (Pi.single 0 1) = 1
  rw [wDℓ_apply]; simp

lemma w_sc1 : wfam.sc 1 = fun ω : E1 => -(2 / 2) * Real.log (1 + ‖ω‖ ^ 2) := by
  funext ω
  show wDℓ ![0, 1] 0 ω (Pi.single 1 1) = _
  rw [wDℓ_apply]; simp

lemma w_hsdiff : ∀ b, Differentiable ℝ (wfam.sc b) := by
  intro b
  fin_cases b
  · show Differentiable ℝ (wfam.sc 0)
    have : wfam.sc 0 = fun _ => 1 := funext w_sc0
    rw [this]; exact differentiable_const _
  · show Differentiable ℝ (wfam.sc 1)
    rw [w_sc1]
    exact fun ω => (hasFDerivAt_logsq ω).differentiableAt

lemma w_iτ : wfam.iτ = 0 := rfl
lemma w_iβ : wfam.iβ = 1 := rfl

lemma w_vac {b : Fin 2} (h0 : b ≠ wfam.iτ) (h1 : b ≠ wfam.iβ) : False := by
  rw [w_iτ] at h0; rw [w_iβ] at h1
  fin_cases b <;> simp_all

lemma w_hβgrad : ∀ ω : E1, ‖fderiv ℝ (wfam.sc wfam.iβ) ω‖ ≤ 4 * (1 + ‖ω‖)⁻¹ := fun ω => by
  rw [w_iβ, w_sc1, (hasFDerivAt_logsq ω).fderiv]
  have := MLEJets.Bridge.smLωE_norm (d := 1) (s := 2) (by norm_num) ω
  have hw : wP 1 ω = (1 + ‖ω‖)⁻¹ := by simp [wP, Real.rpow_neg_one]
  rw [hw] at this; linarith

lemma w_sigK (K : ℝ) (ω : E1) : wfam.sigK K 0 ω = 1 ∧ wfam.sigK K 1 ω = sigLog (d := 1) K ω := by
  constructor
  · simp only [NlBetaFamily.sigK, w_sc0, w_iβ]; simp
  · simp only [NlBetaFamily.sigK, w_sc1, w_iβ, sigLog, ite_true]; ring

lemma w_hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin 2 → ℝ,
    lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E1), wfam.sigK K' b ω ^ 2 ≤
      ∫ ω in (closedAnnulus 1 K' : Set E1), (∑ b, w b * wfam.sigK K' b ω) ^ 2 := by
  obtain ⟨lam, hlam, H⟩ := gram_log_centred (d := 1) le_rfl
  refine ⟨lam, hlam, ?_⟩
  filter_upwards [H] with K hK w
  have e1 : ∀ b : Fin 2, ∫ ω in (closedAnnulus 1 K : Set E1), wfam.sigK K b ω ^ 2 =
      ∫ ω in (closedAnnulus 1 K : Set E1), (if b = 0 then (1 : ℝ) ^ 2 else sigLog (d := 1) K ω ^ 2) := by
    intro b; congr 1; funext ω
    fin_cases b
    · simp [(w_sigK K ω).1]
    · simp [(w_sigK K ω).2]
  have e2 : ∀ ω : E1, ∑ b, w b * wfam.sigK K b ω = w 0 * 1 + w 1 * sigLog (d := 1) K ω := fun ω => by
    rw [Fin.sum_univ_two, (w_sigK K ω).1, (w_sigK K ω).2]
  simp_rw [e2]
  rw [Fin.sum_univ_two, e1 0, e1 1]
  simpa using hK (w 0) (w 1)

lemma w_hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ wfam.iτ → b ≠ wfam.iβ →
    cb * bSqP 1 ((fun _ : Fin 2 => (0 : ℝ)) b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E1), wfam.sc b ω ^ 2 :=
  ⟨1, one_pos, Eventually.of_forall fun K b h0 h1 => (w_vac h0 h1).elim⟩

/-! ### The design: the centred grid of `[0,1]` -/

lemma cubeM_one (m : ℕ) : cubeM 1 m = m :=
  le_antisymm (by simpa using cubeM_pow_le (d := 1) one_pos m)
    (Nat.le_findGreatest le_rfl (by simp))

lemma cubePt1_coord {m : ℕ} (j : Fin m) : cubePt 1 m j 0 = ((j : ℝ) + 1 / 2) / m := by
  have h : (j : ℕ) < cubeM 1 m ^ 1 := by rw [cubeM_one, pow_one]; exact j.2
  rw [cubePt_grid j h]
  have hv := congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨j, h⟩ : Fin (cubeM 1 m ^ 1)))
  rw [finFunctionFinEquiv_apply] at hv
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, pow_zero, mul_one,
    Finset.sum_singleton] at hv
  have hm : ((cubeM 1 m : ℕ) : ℝ) = m := by rw [cubeM_one]
  rw [hm]
  congr 2
  exact_mod_cast hv

lemma cubePt1_sep (n : ℕ) (j k : Fin (n + 1)) (hjk : j ≠ k) :
    1 * (((n + 1 : ℕ) : ℕ) : ℝ) ^ (-(1 / ((1 : ℕ) : ℝ))) ≤ dist (cubePt 1 (n + 1) j) (cubePt 1 (n + 1) k) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq (dist_nonneg), Real.dist_eq, cubePt1_coord,
    cubePt1_coord]
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have e1 : (((n + 1 : ℕ) : ℕ) : ℝ) ^ (-(1 / ((1 : ℕ) : ℝ))) = 1 / ((n + 1 : ℕ) : ℝ) := by
    simp [Real.rpow_neg_one]
  have e2 : ((j : ℝ) + 1 / 2) / ((n + 1 : ℕ) : ℝ) - ((k : ℝ) + 1 / 2) / ((n + 1 : ℕ) : ℝ) =
      ((j : ℝ) - k) / ((n + 1 : ℕ) : ℝ) := by ring
  rw [e1, e2, abs_div, abs_of_pos hm, one_mul]
  apply div_le_div_of_nonneg_right _ hm.le
  have : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne this with h | h
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

lemma w_hL (n : ℕ) : |Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) - Real.log (((fun n : ℕ => n + 1) n : ℕ) : ℝ) /
    ((1 : ℕ) : ℝ)| ≤ 0 := by simp

lemma w_hK : Tendsto (fun n : ℕ => (((fun n : ℕ => n + 1) n : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-- **`cor_verify_d_paper_unknown` is not vacuous**: all its hypotheses hold for `wfam` (`log f = τ − b(β)log(1+ω²)`,
`d = 1`) on the centred grid of `[0,1]` with `Kₙ = n + 1` points, `Lₙ = log Kₙ`; the statement is its conclusion
there (Assumption `ass:info` with unknown smoothness, `ass:nlbeta`(ii) by `gram_log_centred`). -/
theorem cor_verify_d_paper_unknown_witness :
    type_of% (wfam.cor_verify_d_paper_unknown le_rfl (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
      (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))
      (MLEJets.Bridge.smLωE (d := 1) 2) (by norm_num : (0 : ℝ) ≤ 4) w_hLd w_hLb (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩) w_hsdiff (Ce := 0) (fun b h0 h1 => (w_vac h0 h1).elim)
      (Cg := 4) (fun b h0 h1 => (w_vac h0 h1).elim) w_hβgrad w_hgr w_hbl (unitCube_bounded (d := 1))
      (fun n j => cubePt_mem j) (MLEJets.Bridge.unitCube_interior_nonempty (d := 1)) w_hK
      (MLEJets.Bridge.cubePt_fill_succ (d := 1) one_pos) (by norm_num : (0 : ℝ) < 1)
      (fun n j k hjk => cubePt1_sep n j k hjk) w_hL) :=
  wfam.cor_verify_d_paper_unknown le_rfl (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
      (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))
      (MLEJets.Bridge.smLωE (d := 1) 2) (by norm_num : (0 : ℝ) ≤ 4) w_hLd w_hLb (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩) w_hsdiff (Ce := 0) (fun b h0 h1 => (w_vac h0 h1).elim)
      (Cg := 4) (fun b h0 h1 => (w_vac h0 h1).elim) w_hβgrad w_hgr w_hbl (unitCube_bounded (d := 1))
      (fun n j => cubePt_mem j) (MLEJets.Bridge.unitCube_interior_nonempty (d := 1)) w_hK
      (MLEJets.Bridge.cubePt_fill_succ (d := 1) one_pos) (by norm_num : (0 : ℝ) < 1)
      (fun n j k hjk => cubePt1_sep n j k hjk) w_hL

end MLEJets.NlBeta.Witness
