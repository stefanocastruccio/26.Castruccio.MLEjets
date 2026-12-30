import MLEJets.Bridge.P1CorVerifyDQumlePaper
import MLEJets.Bridge.P1CorVerifyDUnknownWitness

/-!
# The near region of `prop:qumle` is not vacuous

A `d = 1` family with the smoothness as a coordinate, `q = 2` (`τ`, `β`), no nuisance,
`log f_{τ,β}(ω) = τ − b(β)log(1+ω²)`, with a **`C¹` link that is the identity near `β₀ = 1`**:
`b(β) = β` for `β ≥ 7/8`, `b(β) = ¾ + ⅛e^{8β−7}` below (`b ≥ ¾ > ½`, so `f` is integrable at every parameter as
`NlBetaFamily` asks; `0 < b' ≤ 1`). Near the truth it is the Matérn-type family `τ − βlog(1+ω²)`, for which
`ass:F`(i)–(ii) hold on a neighbourhood of `ϑ₀` (the link of the 51g witness `wfam`, `b' (β) = e^{4(β−1)}`, satisfies
`|∂_βℓ + 2log(1+|ω|)| ≤ C` only at `β = 1`, so it cannot serve here). At the truth `w2fam` coincides with `wfam`,
so every hypothesis of `cor_verify_d_paper_unknown` is discharged as for `wfam` (same design: the centred grid of
`[0,1]`, `Kₙ = n + 1`, `Lₙ = log Kₙ`).

* `b2`, `hasDerivAt_b2`: the link and its derivative (one-sided derivatives at `7/8`);
* `w2fam`; `w2_QuNearF`, `w2_QuNearF2`: `ass:F`(i)–(ii) on `Θ_c = ball(ϑ₀, 1/16)`, `H = {0}`;
* **`nlbetaN_near_paper_witness`**: the conclusion of `nlbetaN_near_paper` (near region of `prop:qumle`, (P),
  (F1)–(F5), (E), (N), (B)) for `w2fam` on this design, `Θ_n = ball(ϑ₀, 1/32)`, `C₀ = 1`, `sqrtWhitening`.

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

/-- The link: `b(β) = β` for `β ≥ 7/8`, `b(β) = ¾ + ⅛e^{8β−7}` below. -/
def b2 (β : ℝ) : ℝ := if 7 / 8 ≤ β then β else 3 / 4 + Real.exp (8 * β - 7) / 8

/-- Its derivative: `1` for `β ≥ 7/8`, `e^{8β−7}` below. -/
def b2' (β : ℝ) : ℝ := if 7 / 8 ≤ β then 1 else Real.exp (8 * β - 7)

lemma hasDerivAt_b2low (β : ℝ) :
    HasDerivAt (fun x : ℝ => 3 / 4 + Real.exp (8 * x - 7) / 8) (Real.exp (8 * β - 7)) β := by
  have h1 : HasDerivAt (fun x : ℝ => 8 * x - 7) 8 β := by
    simpa using ((hasDerivAt_id β).const_mul 8).sub_const 7
  have h := (h1.exp.div_const 8).const_add (3 / 4)
  convert h using 1
  ring

lemma hasDerivAt_b2 (β : ℝ) : HasDerivAt b2 (b2' β) β := by
  rcases lt_trichotomy β (7 / 8) with h | h | h
  · have hev : (fun x : ℝ => 3 / 4 + Real.exp (8 * x - 7) / 8) =ᶠ[𝓝 β] b2 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp only [b2, ite_eq_right (not_le.2 (show x < 7 / 8 from hx))]
    have := (hasDerivAt_b2low β).congr_of_eventuallyEq hev.symm
    simpa [b2', ite_eq_right (not_le.2 h)] using this
  · subst h
    have hR : HasDerivWithinAt b2 1 (Ici (7 / 8)) (7 / 8) := by
      have := (hasDerivAt_id (7 / 8 : ℝ)).hasDerivWithinAt (s := Ici (7 / 8))
      refine this.congr (fun x hx => ?_) ?_
      · simp only [b2, ite_eq_left (show (7 / 8 : ℝ) ≤ x from hx), id]
      · simp [b2]
    have hL : HasDerivWithinAt b2 1 (Iic (7 / 8)) (7 / 8) := by
      have := (hasDerivAt_b2low (7 / 8 : ℝ)).hasDerivWithinAt (s := Iic (7 / 8))
      have e : Real.exp (8 * (7 / 8 : ℝ) - 7) = 1 := by norm_num
      rw [e] at this
      refine this.congr (fun x hx => ?_) ?_
      · by_cases hx' : (7 / 8 : ℝ) ≤ x
        · have : x = 7 / 8 := le_antisymm hx hx'
          subst this
          simp only [b2, ite_eq_left le_rfl]; norm_num
        · simp only [b2, ite_eq_right hx']
      · simp only [b2, ite_eq_left le_rfl]; norm_num
    have := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa [b2'] using this
  · have hev : (fun x : ℝ => x) =ᶠ[𝓝 β] b2 := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp only [b2, ite_eq_left (le_of_lt (show 7 / 8 < x from hx))]
    have := (hasDerivAt_id β).congr_of_eventuallyEq hev.symm
    simpa [b2', ite_eq_left (le_of_lt h)] using this

lemma b2_ge (β : ℝ) : 3 / 4 ≤ b2 β := by
  unfold b2; split_ifs with h
  · linarith
  · have := Real.exp_pos (8 * β - 7); linarith

lemma b2'_pos (β : ℝ) : 0 < b2' β := by
  unfold b2'; split_ifs
  · exact one_pos
  · exact Real.exp_pos _

lemma b2'_le (β : ℝ) : b2' β ≤ 1 := by
  unfold b2'; split_ifs with h
  · exact le_rfl
  · rw [Real.exp_le_one_iff]; push Not at h; linarith

lemma b2_one : b2 1 = 1 := by simp [b2]; norm_num

lemma b2'_one : b2' 1 = 1 := by simp [b2']; norm_num

/-- `log f_{τ,β}(ω) = τ − b(β)log(1+|ω|²)`. -/
def w2ℓ (θ : Fin 2 → ℝ) (_η : P2Vec 0) (ω : E1) : ℝ := θ 0 - b2 (θ 1) * Real.log (1 + ‖ω‖ ^ 2)

/-- Its parameter gradient. -/
def w2Dℓ (θ : Fin 2 → ℝ) (_η : P2Vec 0) (ω : E1) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 - (b2' (θ 1) * Real.log (1 + ‖ω‖ ^ 2)) • ContinuousLinearMap.proj 1

lemma w2Dℓ_apply (θ : Fin 2 → ℝ) (η : P2Vec 0) (ω : E1) (v : Fin 2 → ℝ) :
    w2Dℓ θ η ω v = v 0 - b2' (θ 1) * Real.log (1 + ‖ω‖ ^ 2) * v 1 := by
  simp [w2Dℓ]

lemma w2d1 (θ : Fin 2 → ℝ) (η : P2Vec 0) (ω : E1) : HasFDerivAt (fun t => w2ℓ t η ω) (w2Dℓ θ η ω) θ := by
  have h0 : HasFDerivAt (fun t : Fin 2 → ℝ => t 0) (ContinuousLinearMap.proj 0) θ :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 θ
  have h1 : HasFDerivAt (fun t : Fin 2 → ℝ => t 1) (ContinuousLinearMap.proj 1) θ :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 θ
  have h2 := ((hasDerivAt_b2 (θ 1)).comp_hasFDerivAt θ h1).mul_const (Real.log (1 + ‖ω‖ ^ 2))
  have h := h0.sub h2
  convert h using 1
  · funext v; simp [w2ℓ]
  · ext v; simp [w2Dℓ]; ring

lemma w2ℓ_cont (θ : Fin 2 → ℝ) (η : P2Vec 0) : Continuous (w2ℓ θ η) := by
  unfold w2ℓ
  have hne : ∀ ω : E1, 1 + ‖ω‖ ^ 2 ≠ 0 := fun ω => (log_pos_arg ω).ne'
  fun_prop (disch := exact hne _)

lemma f0_eq2 (ω : E1) : Real.exp (w2ℓ ![0, 1] 0 ω) = (1 + ‖ω‖ ^ 2)⁻¹ := by
  simp only [w2ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, b2_one, one_mul, zero_sub]
  rw [Real.exp_neg, Real.exp_log (log_pos_arg ω)]

set_option maxHeartbeats 1000000 in
/-- **The witness family.** -/
def w2fam : NlBetaFamily 2 0 1 where
  ℓ := w2ℓ
  Dℓ := w2Dℓ
  ϑ0 := ![0, 1]
  η0 := 0
  iτ := 0
  iβ := 1
  τβ := by decide
  β0 := 1
  β0_eq := rfl
  dim_lt := by norm_num
  d1 := w2d1
  meas θ η := (w2ℓ_cont θ η).measurable
  measD θ η a := by
    simp_rw [w2Dℓ_apply]
    exact (measurable_const.sub ((measurable_const.mul logsq_cont.measurable).mul measurable_const))
  even θ η ω := by simp [w2ℓ]
  c0 := 1
  C0 := 2
  c0_pos := one_pos
  lo ω := by
    rw [f0_eq2, rpow_neg_two, one_mul]
    exact inv_anti₀ (log_pos_arg ω) (by nlinarith [norm_nonneg ω])
  hi ω := by
    rw [f0_eq2, rpow_neg_two]
    have h1 : 0 < (1 + ‖ω‖) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h1, ← div_eq_inv_mul, div_le_iff₀ (log_pos_arg ω)]
    nlinarith [sq_nonneg (1 - ‖ω‖)]
  score_τ θ η ω := by simp [w2Dℓ_apply]
  Cβ := Real.log 2
  score_β ω := by
    rw [w2Dℓ_apply]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, b2'_one, one_mul,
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
      have h7 : w2ℓ t η ω ≤ (|θ 0| + 1) + -(3 / 4) * Real.log A := by
        have hb := b2_ge (t 1)
        have : t 0 ≤ |θ 0| + 1 := by
          have := (abs_lt.1 ht0).2; have := le_abs_self (θ 0); linarith
        simp only [w2ℓ]
        nlinarith [mul_le_mul_of_nonneg_right hb hL0]
      have h8 : Real.exp (w2ℓ t η ω) ≤ Real.exp (|θ 0| + 1) * (2 * B ^ (-(3 / 2 : ℝ))) := by
        calc Real.exp (w2ℓ t η ω) ≤ Real.exp ((|θ 0| + 1) + -(3 / 4) * Real.log A) := Real.exp_le_exp.2 h7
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
      have hv0 : w2Dℓ t η ω (Pi.single 0 1) = 1 := by rw [w2Dℓ_apply]; simp
      have hv1 : w2Dℓ t η ω (Pi.single 1 1) = -(b2' (t 1) * Real.log (1 + ‖ω‖ ^ 2)) := by
        rw [w2Dℓ_apply]; simp
      fin_cases a
      · show |w2Dℓ t η ω (Pi.single 0 1)| ≤ _
        rw [hv0, abs_one]
        nlinarith
      · have ht1 : |t 1 - θ 1| < 1 := by
          have := (dist_le_pi_dist t θ 1).trans_lt (mem_ball.1 ht); rwa [Real.dist_eq] at this
        show |w2Dℓ t η ω (Pi.single 1 1)| ≤ _
        rw [hv1, abs_neg]
        have hL0 : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by nlinarith [norm_nonneg ω])
        obtain ⟨-, l2⟩ := log_sq_bounds (d := 1) ω
        have he : b2' (t 1) ≤ Real.exp (4 * (|θ 1| + 1)) :=
          (b2'_le _).trans (Real.one_le_exp (by positivity))
        rw [abs_of_nonneg (mul_nonneg (b2'_pos _).le hL0)]
        calc b2' (t 1) * Real.log (1 + ‖ω‖ ^ 2) ≤ Real.exp (4 * (|θ 1| + 1)) *
              (2 * Real.log (1 + ‖ω‖)) := mul_le_mul he l2 hL0 (Real.exp_pos _).le
          _ ≤ _ := by nlinarith [Real.exp_pos (|θ 0| + 1), Real.exp_pos (4 * (|θ 1| + 1))]

lemma w2fam_ℓ0 : (fun ω => w2fam.ℓ w2fam.ϑ0 w2fam.η0 ω) = fun ω : E1 => -(2 / 2) * Real.log (1 + ‖ω‖ ^ 2) := by
  funext ω
  show w2ℓ ![0, 1] 0 ω = _
  simp [w2ℓ, b2_one]

lemma w2_hLd : ∀ ω : E1, ω ≠ 0 → HasFDerivAt (fun ω => w2fam.ℓ w2fam.ϑ0 w2fam.η0 ω)
    (MLEJets.Bridge.smLωE (d := 1) 2 ω) ω := fun ω _ => by
  rw [w2fam_ℓ0]; exact hasFDerivAt_logsq ω

lemma w2_hLb : ∀ ω : E1, ω ≠ 0 → ‖MLEJets.Bridge.smLωE (d := 1) 2 ω‖ ≤ 4 * wP 1 ω := fun ω _ => by
  have := MLEJets.Bridge.smLωE_norm (d := 1) (s := 2) (by norm_num) ω
  linarith

lemma w2_sc0 (ω : E1) : w2fam.sc 0 ω = 1 := by
  show w2Dℓ ![0, 1] 0 ω (Pi.single 0 1) = 1
  rw [w2Dℓ_apply]; simp

lemma w2_sc1 : w2fam.sc 1 = fun ω : E1 => -(2 / 2) * Real.log (1 + ‖ω‖ ^ 2) := by
  funext ω
  show w2Dℓ ![0, 1] 0 ω (Pi.single 1 1) = _
  rw [w2Dℓ_apply]; simp [b2'_one]

lemma w2_hsdiff : ∀ b, Differentiable ℝ (w2fam.sc b) := by
  intro b
  fin_cases b
  · show Differentiable ℝ (w2fam.sc 0)
    have : w2fam.sc 0 = fun _ => 1 := funext w2_sc0
    rw [this]; exact differentiable_const _
  · show Differentiable ℝ (w2fam.sc 1)
    rw [w2_sc1]
    exact fun ω => (hasFDerivAt_logsq ω).differentiableAt

lemma w2_iτ : w2fam.iτ = 0 := rfl
lemma w2_iβ : w2fam.iβ = 1 := rfl

lemma w2_vac {b : Fin 2} (h0 : b ≠ w2fam.iτ) (h1 : b ≠ w2fam.iβ) : False := by
  rw [w2_iτ] at h0; rw [w2_iβ] at h1
  fin_cases b <;> simp_all

lemma w2_hβgrad : ∀ ω : E1, ‖fderiv ℝ (w2fam.sc w2fam.iβ) ω‖ ≤ 4 * (1 + ‖ω‖)⁻¹ := fun ω => by
  rw [w2_iβ, w2_sc1, (hasFDerivAt_logsq ω).fderiv]
  have := MLEJets.Bridge.smLωE_norm (d := 1) (s := 2) (by norm_num) ω
  have hw : wP 1 ω = (1 + ‖ω‖)⁻¹ := by simp [wP, Real.rpow_neg_one]
  rw [hw] at this; linarith

lemma w2_sigK (K : ℝ) (ω : E1) : w2fam.sigK K 0 ω = 1 ∧ w2fam.sigK K 1 ω = sigLog (d := 1) K ω := by
  constructor
  · simp only [NlBetaFamily.sigK, w2_sc0, w2_iβ]; simp
  · simp only [NlBetaFamily.sigK, w2_sc1, w2_iβ, sigLog, ite_true]; ring

lemma w2_hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin 2 → ℝ,
    lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E1), w2fam.sigK K' b ω ^ 2 ≤
      ∫ ω in (closedAnnulus 1 K' : Set E1), (∑ b, w b * w2fam.sigK K' b ω) ^ 2 := by
  obtain ⟨lam, hlam, H⟩ := gram_log_centred (d := 1) le_rfl
  refine ⟨lam, hlam, ?_⟩
  filter_upwards [H] with K hK w
  have e1 : ∀ b : Fin 2, ∫ ω in (closedAnnulus 1 K : Set E1), w2fam.sigK K b ω ^ 2 =
      ∫ ω in (closedAnnulus 1 K : Set E1), (if b = 0 then (1 : ℝ) ^ 2 else sigLog (d := 1) K ω ^ 2) := by
    intro b; congr 1; funext ω
    fin_cases b
    · simp [(w2_sigK K ω).1]
    · simp [(w2_sigK K ω).2]
  have e2 : ∀ ω : E1, ∑ b, w b * w2fam.sigK K b ω = w 0 * 1 + w 1 * sigLog (d := 1) K ω := fun ω => by
    rw [Fin.sum_univ_two, (w2_sigK K ω).1, (w2_sigK K ω).2]
  simp_rw [e2]
  rw [Fin.sum_univ_two, e1 0, e1 1]
  simpa using hK (w 0) (w 1)

lemma w2_hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ w2fam.iτ → b ≠ w2fam.iβ →
    cb * bSqP 1 ((fun _ : Fin 2 => (0 : ℝ)) b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E1), w2fam.sc b ω ^ 2 :=
  ⟨1, one_pos, Eventually.of_forall fun K b h0 h1 => (w2_vac h0 h1).elim⟩


/-! ### `ass:F`(i)–(ii) near the truth, and the near region -/

/-- The raw set `Θ_c = ball(ϑ₀, 1/16)`. -/
def Θcw : Set (Fin 2 → ℝ) := ball ![0, 1] (1 / 16)

/-- The near raw set `Θ_n = ball(ϑ₀, 1/32)`. -/
def Θnw : Set (Fin 2 → ℝ) := ball ![0, 1] (1 / 32)

lemma Θcw_beta {θ : Fin 2 → ℝ} (hθ : θ ∈ Θcw) : 7 / 8 < θ 1 := by
  have h := (dist_le_pi_dist θ ![0, 1] 1).trans_lt (mem_ball.1 hθ)
  rw [Real.dist_eq] at h
  have e : (![0, 1] : Fin 2 → ℝ) 1 = 1 := rfl
  rw [e] at h
  have := (abs_lt.1 h).1
  linarith

lemma b2'_near {θ : Fin 2 → ℝ} (hθ : 7 / 8 < θ 1) : b2' (θ 1) = 1 := by
  simp only [b2', ite_eq_left hθ.le]

lemma w2_QuNearF : w2fam.QuNearF Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (1 / 8) (Real.log 2) 0 where
  conv := convex_ball _ _
  mem0 := mem_ball_self (by norm_num)
  bdd θ hθ := by
    have h : ∀ a, |θ a - (![0, 1] : Fin 2 → ℝ) a| < 1 / 16 := fun a => by
      have := (dist_le_pi_dist θ ![0, 1] a).trans_lt (mem_ball.1 hθ)
      rwa [Real.dist_eq] at this
    show ∑ a, |θ a - (![0, 1] : Fin 2 → ℝ) a| ≤ 1 / 8
    rw [Fin.sum_univ_two]
    linarith [h 0, h 1]
  w0 j ω := by simp [wP]
  w1 j ω := by simp [wP]
  Fβ θ hθ η hη ω := by
    show |w2Dℓ θ η ω (Pi.single 1 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Real.log 2
    rw [w2Dℓ_apply, b2'_near (Θcw_beta hθ)]
    simp only [Pi.single_apply, ite_eq_right (show (0 : Fin 2) ≠ 1 by decide), ite_true, mul_one, one_mul, zero_sub]
    obtain ⟨l1, l2⟩ := log_sq_bounds (d := 1) ω
    rw [abs_le]; constructor <;> linarith
  Fj θ hθ η hη j h0 h1 ω := (w2_vac h0 h1).elim
  nuis η hη ω := by
    rw [mem_singleton_iff] at hη; subst hη
    show |w2ℓ ![0, 1] 0 ω - w2ℓ ![0, 1] 0 ω| ≤ 0
    simp
  η0mem := rfl

lemma w2_QuNearF2 : w2fam.QuNearF2 Θcw {0} (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) (Real.log 2)
    (fun _ _ _ _ => 0) where
  D2 θ hθ η hη ω a := by
    have hopen : IsOpen {t : Fin 2 → ℝ | 7 / 8 < t 1} := isOpen_lt continuous_const (continuous_apply 1)
    have hev : (fun t : Fin 2 → ℝ => w2fam.Dℓ t η ω (Pi.single a 1)) =ᶠ[𝓝 θ]
        fun _ => (Pi.single a 1 : Fin 2 → ℝ) 0 - Real.log (1 + ‖ω‖ ^ 2) * (Pi.single a 1 : Fin 2 → ℝ) 1 := by
      filter_upwards [hopen.mem_nhds (Θcw_beta hθ)] with t ht
      show w2Dℓ t η ω (Pi.single a 1) = _
      rw [w2Dℓ_apply, b2'_near ht, one_mul]
    exact (hasFDerivAt_const _ θ).congr_of_eventuallyEq hev
  F2 θ hθ η hη ω a b := by
    have e0 : ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (Pi.single b 1)) = 0 := rfl
    show |(0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (Pi.single b 1)| ≤ _
    rw [e0, abs_zero]
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hw0 : ∀ (j : Fin 2) (ω : E1), 0 ≤ (fun j => wP ((fun _ : Fin 2 => (0 : ℝ)) j)) j ω :=
      fun j ω => by simp [wP]
    exact mul_nonneg h2 (mul_nonneg (w2fam.menv2_nonneg _ hw0 a ω) (w2fam.menv2_nonneg _ hw0 b ω))

lemma Θnw_margin : ∀ θ ∈ Θnw, ball θ (1 / 32) ⊆ Θcw := fun θ hθ =>
  ball_subset_ball' (by have := (mem_ball.1 hθ).le; linarith)

/-- **The near region of `prop:qumle` is not vacuous**: all hypotheses of `NlBetaFamily.nlbetaN_near_paper` hold for
`w2fam` (`log f = τ − b(β)log(1+ω²)`, `b(β) = β` near `β₀ = 1`, `d = 1`) on the centred grid of `[0,1]` with
`Kₙ = n + 1`, `Lₙ = log Kₙ`, `Θ_c = ball(ϑ₀,1/16)`, `Θ_n = ball(ϑ₀,1/32)`, `H = H₁ = {0}`, `C₀ = 1`, the square-root
whitening; the statement is the conclusion there: (P), (F1)–(F5), (E), (N), (B) of the near region. -/
theorem nlbetaN_near_paper_witness :
    type_of% (w2fam.nlbetaN_near_paper le_rfl (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
      (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))
      (MLEJets.Bridge.smLωE (d := 1) 2) (by norm_num : (0 : ℝ) ≤ 4) w2_hLd w2_hLb (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩) w2_hsdiff (Ce := 0) (fun b h0 h1 => (w2_vac h0 h1).elim)
      (Cg := 4) (fun b h0 h1 => (w2_vac h0 h1).elim) w2_hβgrad w2_hgr w2_hbl (unitCube_bounded (d := 1))
      (fun n j => cubePt_mem j) (MLEJets.Bridge.unitCube_interior_nonempty (d := 1)) w_hK
      (MLEJets.Bridge.cubePt_fill_succ (d := 1) one_pos) (by norm_num : (0 : ℝ) < 1)
      (fun n j k hjk => cubePt1_sep n j k hjk) w_hL (fun n => Nat.le_add_left 1 n) w2_QuNearF w2_QuNearF2
      (by norm_num : (0 : ℝ) < 1 / 32) (subset_refl Θnw) Θnw_margin one_pos isCompact_singleton
      (convex_singleton _) (by rw [intrinsicInterior_singleton]; exact singleton_nonempty _) (subset_refl _)
      isClosed_singleton (singleton_nonempty _)
      ((w2fam.p1CovC (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
        (fun n => cubePt 1 (n + 1)) (w2fam.ΔP (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
          (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1)))).sqrtWhitening
        (fun n => cubePt_injective one_pos (n + 1)))
      (fun _ _ => 0) (fun _ _ => 0)) :=
  w2fam.nlbetaN_near_paper le_rfl (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
      (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1))
      (MLEJets.Bridge.smLωE (d := 1) 2) (by norm_num : (0 : ℝ) ≤ 4) w2_hLd w2_hLb (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩) w2_hsdiff (Ce := 0) (fun b h0 h1 => (w2_vac h0 h1).elim)
      (Cg := 4) (fun b h0 h1 => (w2_vac h0 h1).elim) w2_hβgrad w2_hgr w2_hbl (unitCube_bounded (d := 1))
      (fun n j => cubePt_mem j) (MLEJets.Bridge.unitCube_interior_nonempty (d := 1)) w_hK
      (MLEJets.Bridge.cubePt_fill_succ (d := 1) one_pos) (by norm_num : (0 : ℝ) < 1)
      (fun n j k hjk => cubePt1_sep n j k hjk) w_hL (fun n => Nat.le_add_left 1 n) w2_QuNearF w2_QuNearF2
      (by norm_num : (0 : ℝ) < 1 / 32) (subset_refl Θnw) Θnw_margin one_pos isCompact_singleton
      (convex_singleton _) (by rw [intrinsicInterior_singleton]; exact singleton_nonempty _) (subset_refl _)
      isClosed_singleton (singleton_nonempty _)
      ((w2fam.p1CovC (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) (fun n => n + 1)
        (fun n => cubePt 1 (n + 1)) (w2fam.ΔP (fun n => Real.log ((n + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))
          (fun n => n + 1) (fun n => cubePt 1 (n + 1)) (fun n => cubePt_injective one_pos (n + 1)))).sqrtWhitening
        (fun n => cubePt_injective one_pos (n + 1)))
      (fun _ _ => 0) (fun _ _ => 0)

end MLEJets.NlBeta.Witness
