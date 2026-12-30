import MLEJets.Bridge.P1CorVerifyGridMain
import MLEJets.Bridge.P1MainWitness
import MLEJets.Bridge.MaternGridWitness

/-!
# `cor:verify`(c) on grids: a smooth witness

Paper: `supp/part1.tex`, Corollary `cor:verify`(c) (l.243-262).

* `smℓ`, `smFamily`, `smLocal`: `log f_{τ,η}(ω) = τ + ηw_{γ'}(ω) − (s/2)log(1+|ω|²)` (`q = 1`, `τ₀ = η₀ = 0`). At
  the truth `f₀ = (1+|ω|²)^{-s/2}` is smooth at `0`, unlike `(1+|ω|)^{-s}`, so it satisfies the `ω`-gradient bound
  of `cor_verify_c_info`.
* `smLocal_hfω`: the gradient bound `|∇f₀| ≤ A(1+|ω|)⁻¹f₀`.
* **`cor_verify_c_witness`**: on the full grid `G_h = hℤ^d ∩ [0,1]^d`, `h = 1/(n+1)`, every hypothesis of
  `P1ScoreLocal'.cor_verify_c_main1b` holds, with `ass:ident` derived (`identAss_ret`, scale coordinate) and
  `Γ = 1`; hence `ass:info`, `ass:ident` and the maximum-likelihood clause of `thm:main1`(b).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real Matrix GaussianLean GaussianLean.Skeleton.LK Metric
open GaussianLean.Skeleton GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `log f_{τ,η}(ω) = τ + ηw_{γ'}(ω) − (s/2)log(1+|ω|²)`. -/
noncomputable def smℓ (s γ' : ℝ) (θ : Fin 1 → ℝ) (η : ℝ) (ω : E) : ℝ :=
  θ 0 + η * wN γ' ‖ω‖ - s / 2 * Real.log (1 + ‖ω‖ ^ 2)

lemma exp_smℓ_zero (s γ' : ℝ) (ω : E) :
    Real.exp (smℓ s γ' 0 0 ω) = (Real.sqrt (1 + ‖ω‖ ^ 2)) ^ (-s) := by
  rw [Real.rpow_def_of_pos (Real.sqrt_pos.2 (by positivity)), Real.log_sqrt (by positivity)]
  simp only [smℓ]; congr 1; simp; ring

lemma sqrt_one_add_sq_le (r : ℝ) (hr : 0 ≤ r) : Real.sqrt (1 + r ^ 2) ≤ 1 + r := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

lemma half_le_sqrt_one_add_sq (r : ℝ) (hr : 0 ≤ r) : (1 + r) / 2 ≤ Real.sqrt (1 + r ^ 2) := by
  rw [Real.le_sqrt (by linarith) (by positivity)]; nlinarith [sq_nonneg (1 - r)]

lemma smℓ_lo (s γ' : ℝ) (hs : 0 ≤ s) (ω : E) : 1 * (1 + ‖ω‖) ^ (-s) ≤ Real.exp (smℓ s γ' 0 0 ω) := by
  rw [exp_smℓ_zero, one_mul]
  exact Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (by positivity)) (sqrt_one_add_sq_le _ (norm_nonneg _))
    (by linarith)

lemma smℓ_hi (s γ' : ℝ) (hs : 0 ≤ s) (ω : E) :
    Real.exp (smℓ s γ' 0 0 ω) ≤ (2 : ℝ) ^ s * (1 + ‖ω‖) ^ (-s) := by
  rw [exp_smℓ_zero]
  have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (half_le_sqrt_one_add_sq _ (norm_nonneg ω))
    (by linarith : -s ≤ 0)
  refine h1.trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

lemma smℓ_split (s γ' : ℝ) (t : Fin 1 → ℝ) (η : ℝ) (ω : E) :
    smℓ s γ' t η ω = (t 0 + η * wN γ' ‖ω‖) + smℓ s γ' 0 0 ω := by
  simp only [smℓ, Pi.zero_apply]; ring

/-- **The smooth witness family** (any `d`, `s > d`, `2γ' > d`; `τ₀ = 0`, `η₀ = 0`, `U`, `H'` the closed unit
balls). -/
noncomputable def smFamily (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ') :
    P1ScoreFamily 1 ℝ d where
  ℓ := smℓ s γ'
  Dℓ _ _ _ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0
  D2ℓ _ _ _ _ := 0
  Dηℓ _ _ ω := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (wN γ' ‖ω‖)
  DηDℓ _ _ _ _ := 0
  θ0 := 0
  η0 := 0
  s := s
  γ := 0
  γ' := γ'
  U := closedBall 0 1
  H' := closedBall 0 1
  Cℓ := 1
  RU := 1
  RH := 1
  s_gt := hs
  γ_nonneg _ := le_rfl
  γ'_gt := hγ'
  U_convex := convex_closedBall _ _
  H'_convex := convex_closedBall _ _
  θ0_mem := mem_closedBall_self zero_le_one
  η0_mem := mem_closedBall_self zero_le_one
  U_bd θ h := by simpa [dist_eq_norm] using h
  H'_bd η h := by simpa [dist_eq_norm] using h
  Cℓ_nonneg := zero_le_one
  d1 θ η ω := by
    have e : (fun t : Fin 1 → ℝ => smℓ s γ' t η ω) = fun t =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0 t +
          (η * wN γ' ‖ω‖ - s / 2 * Real.log (1 + ‖ω‖ ^ 2)) := by
      funext t; simp [smℓ]; ring
    rw [e]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.add_const _
  d2 a θ η ω := hasFDerivAt_const _ _
  dη θ _ η _ ω := by
    have e : (fun e : ℝ => smℓ s γ' θ e ω) = fun e =>
        (θ 0 - s / 2 * Real.log (1 + ‖ω‖ ^ 2)) + e * wN γ' ‖ω‖ := by
      funext e; simp [smℓ]; ring
    rw [e]
    have := ((hasDerivAt_id η).mul_const (wN γ' ‖ω‖)).const_add (θ 0 - s / 2 * Real.log (1 + ‖ω‖ ^ 2))
    refine this.hasFDerivAt.congr_fderiv ?_
    ext; simp
  dηd a θ _ η _ ω := hasFDerivAt_const _ _
  meas θ η := by
    unfold smℓ
    exact (measurable_const.add (measurable_const.mul (measurable_wN γ'))).sub
      (measurable_const.mul (Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2))))
  measD θ η a := measurable_const
  even θ η ω := by simp [smℓ]
  c0 := 1
  C0 := 2 ^ s
  c0_pos := one_pos
  lo ω := smℓ_lo s γ' ((Nat.cast_nonneg d).trans hs.le) ω
  hi ω := smℓ_hi s γ' ((Nat.cast_nonneg d).trans hs.le) ω
  b1 θ _ η _ a ω := by
    rw [Subsingleton.elim a 0]; simp [wN]
  b2 θ _ η _ a b ω := by
    have : |((0 : (Fin 1 → ℝ) →L[ℝ] ℝ) (Pi.single b 1))| = 0 := by simp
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
    have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
    have h2s : 1 ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs0
    refine ⟨1, one_pos, max (Real.exp (‖θ‖ + 1 + |η|)) 1 * 2 ^ s, fun t ht ω => ⟨?_, fun a => ?_⟩⟩
    · have ht' : ‖t‖ ≤ ‖θ‖ + 1 := by
        have := norm_le_norm_add_norm_sub' t θ
        rw [Metric.mem_ball, dist_eq_norm] at ht; linarith
      have h0 : |t 0| ≤ ‖θ‖ + 1 := by
        have := norm_le_pi_norm t 0; rw [Real.norm_eq_abs] at this; linarith
      have w2 := wN_nonneg γ' ‖ω‖
      have hγ'0 : 0 ≤ γ' := by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
      have w2' := wN_le_one hγ'0 ‖ω‖
      have hb : t 0 + η * wN γ' ‖ω‖ ≤ ‖θ‖ + 1 + |η| := by
        have a2 : η * wN γ' ‖ω‖ ≤ |η| := by
          calc η * wN γ' ‖ω‖ ≤ |η| * wN γ' ‖ω‖ := mul_le_mul_of_nonneg_right (le_abs_self _) w2
            _ ≤ |η| * 1 := mul_le_mul_of_nonneg_left w2' (abs_nonneg _)
            _ = |η| := mul_one _
        linarith [le_abs_self (t 0)]
      rw [smℓ_split, Real.exp_add]
      have e1 : Real.exp (t 0 + η * wN γ' ‖ω‖) ≤ max (Real.exp (‖θ‖ + 1 + |η|)) 1 :=
        (Real.exp_le_exp.2 hb).trans (le_max_left _ _)
      have e2 := smℓ_hi s γ' hs0 ω
      calc Real.exp (t 0 + η * wN γ' ‖ω‖) * Real.exp (smℓ s γ' 0 0 ω)
          ≤ max (Real.exp (‖θ‖ + 1 + |η|)) 1 * ((2 : ℝ) ^ s * (1 + ‖ω‖) ^ (-s)) :=
            mul_le_mul e1 e2 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · rw [Subsingleton.elim a 0]
      have : (1 : ℝ) ≤ max (Real.exp (‖θ‖ + 1 + |η|)) 1 * 2 ^ s :=
        one_le_mul_of_one_le_of_one_le (le_max_right _ _) h2s
      refine le_trans ?_ this
      simp

/-- The smooth witness restricted to the open unit balls (a `P1ScoreLocal'`). -/
noncomputable def smLocal (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ') : P1ScoreLocal' 1 ℝ d :=
  (smFamily s γ' hs hγ').toLocal' (ball 0 1) (ball 0 1)
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩
    ⟨isOpen_ball, convex_ball _ _, mem_ball_self one_pos, ball_subset_closedBall⟩

/-- **`ass:score`(a), `C²` clause, for `smLocal`** (`ℓ` affine in `(τ,η)`). -/
lemma smLocal_scoreC2 (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ') :
    (smLocal s γ' hs hγ').ScoreC2 := by
  intro ω
  refine ContDiff.contDiffOn ?_
  simp only [smLocal, P1ScoreFamily.toLocal', smFamily, smℓ]
  fun_prop

/-! ### The gradient bound for `f₀ = (1+|ω|²)^{-s/2}` -/

lemma smF_hasFDerivAt (s γ' : ℝ) (ω : E) :
    HasFDerivAt (fun ω : E => Real.exp (smℓ s γ' 0 0 ω))
      (Real.exp (smℓ s γ' 0 0 ω) • ((-(s / 2)) • ((1 + ‖ω‖ ^ 2)⁻¹ • (2 • innerSL ℝ ω)))) ω := by
  have e : (fun ω : E => Real.exp (smℓ s γ' 0 0 ω)) =
      fun ω : E => Real.exp (-(s / 2) * Real.log (1 + ‖ω‖ ^ 2)) := by
    funext ω; simp only [smℓ, Pi.zero_apply]; congr 1; ring
  have e2 : smℓ s γ' 0 0 ω = -(s / 2) * Real.log (1 + ‖ω‖ ^ 2) := by simp only [smℓ, Pi.zero_apply]; ring
  rw [e, e2]
  have h1 : HasFDerivAt (fun ω : E => ‖ω‖ ^ 2) (2 • innerSL ℝ ω) ω := by
    simpa using (hasFDerivAt_id ω).norm_sq
  have h2 := ((h1.const_add 1).log (by positivity)).const_mul (-(s / 2))
  have h3 := h2.exp
  simpa using h3

lemma smF_deriv_norm (s γ' : ℝ) (hs : 0 ≤ s) (ω : E) :
    ‖Real.exp (smℓ s γ' 0 0 ω) • ((-(s / 2)) • ((1 + ‖ω‖ ^ 2)⁻¹ • (2 • innerSL ℝ ω)))‖ ≤
      2 * s * (1 + ‖ω‖)⁻¹ * Real.exp (smℓ s γ' 0 0 ω) := by
  rw [norm_smul, norm_smul, norm_smul, two_smul, ← two_smul ℝ (innerSL ℝ ω), norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ s / 2), abs_of_pos (by positivity : (0 : ℝ) < (1 + ‖ω‖ ^ 2)⁻¹)]
  have hF := Real.exp_pos (smℓ s γ' 0 0 ω)
  set r := ‖ω‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have key : (1 + r ^ 2)⁻¹ * (|(2 : ℝ)| * r) ≤ 4 * (1 + r)⁻¹ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [inv_mul_le_iff₀ (by positivity)]
    rw [show (1 + r ^ 2) * (4 * (1 + r)⁻¹) = 4 * (1 + r ^ 2) / (1 + r) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc Real.exp (smℓ s γ' 0 0 ω) * (s / 2 * ((1 + r ^ 2)⁻¹ * (|(2 : ℝ)| * r)))
      ≤ Real.exp (smℓ s γ' 0 0 ω) * (s / 2 * (4 * (1 + r)⁻¹)) := by gcongr
    _ = 2 * s * (1 + r)⁻¹ * Real.exp (smℓ s γ' 0 0 ω) := by ring

/-! ### The witness on the full grid of `[0,1]^d` -/

/-- `Nₙ = (n+2)^d`, the number of points of `hℤ^d ∩ [0,1]^d`, `h = 1/(n+1)`. -/
def gN (d n : ℕ) : ℕ := gridK d n + 1

/-- The mesh `h = 1/(n+1)`. -/
noncomputable def gh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The full grid design `x_j = h m_j` of `[0,1]^d`. -/
noncomputable def gx (d n : ℕ) (j : Fin (gN d n)) : EuclideanSpace ℝ (Fin d) := gh n • zE (gridM d n j)

lemma gh_pos (n : ℕ) : 0 < gh n := by unfold gh; positivity

lemma gh_le_one (n : ℕ) : gh n ≤ 1 := by
  unfold gh; rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

lemma gx_inj (n : ℕ) : Function.Injective (gx d n) := fun i j hij =>
  gridM_injective n (smul_zE_injective (gh_pos n).ne' (by simpa only [gx] using hij))

lemma gN_eq (n : ℕ) : gN d n = (n + 2) ^ d := by
  unfold gN; rw [gridK_succ, gridIdx, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  congr 1

lemma gN_tendsto (hd : 1 ≤ d) : Tendsto (gN d) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  rw [gN_eq]
  calc n ≤ n + 2 := by omega
    _ ≤ (n + 2) ^ d := Nat.le_self_pow (by omega) _

variable (s γ' : ℝ) (hs : (d : ℝ) < s) (hγ' : (d : ℝ) < 2 * γ')

lemma smΘ_U : wΘ ⊆ (smLocal s γ' hs hγ').U := closedBall_subset_ball (by norm_num)
lemma smΘ_nhds : wΘ ∈ 𝓝 (smLocal s γ' hs hγ').θ0 := closedBall_mem_nhds _ (by norm_num)

lemma sm_unit (ω : E) :
    (smLocal s γ' hs hγ').Dℓ (smLocal s γ' hs hγ').θ0 (smLocal s γ' hs hγ').η0 ω (Pi.single 0 1) = 1 := by
  show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (Pi.single 0 1) = 1; simp

lemma sm_scale : ∀ θ ∈ wΘ, ∀ ω : E, (smLocal s γ' hs hγ').ℓ θ (smLocal s γ' hs hγ').η0 ω =
    (θ 0 - (smLocal s γ' hs hγ').θ0 0) + (smLocal s γ' hs hγ').ℓ (smLocal s γ' hs hγ').θ0
      (smLocal s γ' hs hγ').η0 ω := fun θ _ ω => by
  show smℓ s γ' θ 0 ω = (θ 0 - 0) + smℓ s γ' 0 0 ω
  rw [smℓ_split]; simp

lemma smΘ_T : ∀ θ ∈ wΘ, |θ 0 - (smLocal s γ' hs hγ').θ0 0| ≤ 1 / 2 := fun θ hθ => by
  have h := (norm_le_pi_norm θ 0).trans (mem_closedBall_zero_iff.1 hθ)
  have h0 : (smLocal s γ' hs hγ').θ0 0 = 0 := rfl
  rw [h0, sub_zero]; simpa [Real.norm_eq_abs] using h

lemma smΘ_W : wΘ ⊆ (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal (smLocal (d := d) s γ' hs hγ')) wΘ_compact
    wΘ_convex (smΘ_U s γ' hs hγ') (mem_of_mem_nhds (smΘ_nhds s γ' hs hγ'))).W := fun θ hθ => by
  obtain ⟨ε, hε, h⟩ := P1ScoreLocal.retΘ_margin (P1ScoreLocal'.toLocal (smLocal (d := d) s γ' hs hγ'))
    wΘ_compact wΘ_convex (smΘ_U s γ' hs hγ') (mem_of_mem_nhds (smΘ_nhds s γ' hs hγ'))
  exact h θ hθ θ (by simpa using hε)

lemma smH_HR : wH ⊆ (smLocal (d := d) s γ' hs hγ').toLocal.HR 1 := fun η hη =>
  have h : η ∈ ball (0 : ℝ) 1 := closedBall_subset_ball (by norm_num) hη
  ⟨h, h⟩

lemma sm_f0L : (smLocal (d := d) s γ' hs hγ').f0L = fun v => Real.exp (smℓ s γ' 0 0 (WithLp.toLp 2 v : E)) :=
  rfl

lemma sm_g0L (a : Fin 1) : (smLocal (d := d) s γ' hs hγ').g0L a = (smLocal (d := d) s γ' hs hγ').f0L := by
  funext v
  rw [Subsingleton.elim a 0]
  unfold P1ScoreLocal'.g0L
  rw [sm_unit, one_mul]

/-- The derivative of `f₀` in coordinates `ℝ^d`. -/
noncomputable def smF' (v : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  (Real.exp (smℓ s γ' 0 0 (WithLp.toLp 2 v : E)) • ((-(s / 2)) • ((1 + ‖(WithLp.toLp 2 v : E)‖ ^ 2)⁻¹ •
    (2 • innerSL ℝ (WithLp.toLp 2 v : E))))).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap

lemma sm_hfω (v : Fin d → ℝ) : HasFDerivAt (smLocal (d := d) s γ' hs hγ').f0L (smF' s γ' v) v := by
  rw [sm_f0L]
  set T : (Fin d → ℝ) →L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have := (smF_hasFDerivAt s γ' (WithLp.toLp 2 v : E)).comp v T.hasFDerivAt
  exact this

lemma sm_hfω' (v : Fin d → ℝ) : ‖smF' s γ' v‖ ≤ 2 * s * max 1 √d * (1 + ‖(WithLp.toLp 2 v : E)‖)⁻¹ *
    (smLocal (d := d) s γ' hs hγ').f0L v := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  set T : (Fin d → ℝ) →L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap
  have hT : ∀ x, T x = WithLp.toLp 2 x := fun x => rfl
  have hTn : ‖T‖ ≤ max 1 √d := T.opNorm_le_bound (by positivity) fun x => by
    rw [hT]; exact (norm_toLp_le_sqrt x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [sm_f0L]
  unfold smF'
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := smF_deriv_norm s γ' hs0 (WithLp.toLp 2 v : E)
  calc _ ≤ (2 * s * (1 + ‖(WithLp.toLp 2 v : E)‖)⁻¹ * Real.exp (smℓ s γ' 0 0 (WithLp.toLp 2 v : E))) * max 1 √d :=
        mul_le_mul h1 hTn (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma sm_f0L_pos (v : Fin d → ℝ) : 0 < (smLocal (d := d) s γ' hs hγ').f0L v := Real.exp_pos _

lemma sm_f0L_hi (v : Fin d → ℝ) : (smLocal (d := d) s γ' hs hγ').f0L v ≤ 2 ^ s * (1 + ‖v‖) ^ (-s) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  rw [sm_f0L]
  refine (smℓ_hi s γ' hs0 _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : ‖v‖ ≤ ‖(WithLp.toLp 2 v : E)‖ := by simpa using MLEJets.PcLower.norm_ofLp_le (WithLp.toLp 2 v : E)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

lemma sm_p3Sym (n : ℕ) (a : Fin 1) (ω : Fin d → ℝ) :
    p3Sym gh (smLocal (d := d) s γ' hs hγ').f0L (smLocal (d := d) s γ' hs hγ').g0L n a ω = 1 := by
  unfold p3Sym
  rw [sm_g0L]
  exact div_self (foldSum_pos_of_pos (sm_f0L_pos s γ' hs hγ') (sm_f0L_hi s γ' hs hγ') hs (gh_pos n) ω).ne'

lemma sm_whJL (cD : ℝ) (n : ℕ) (a b : Fin 1) :
    (smLocal (d := d) s γ' hs hγ').whJL cD gh n a b = cD / 2 * ∫ _ in gridCube (d := d) (gh n) 0, (1 : ℝ) := by
  unfold P1ScoreLocal'.whJL
  simp only [sm_p3Sym, mul_one]

lemma gridCube_int_pos (n : ℕ) : 0 < ∫ _ in gridCube (d := d) (gh n) 0, (1 : ℝ) := by
  have hr : 0 ≤ (1 - 0) * π / gh n := by have := gh_pos n; positivity
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_gridCube hr]
  have := gh_pos n; positivity

/-- **`cor:verify`(c) on a concrete grid: every hypothesis holds.** For `f_{τ,η} = e^τ e^{ηw_{γ'}}(1+|ω|²)^{-s/2}`
(`smLocal`, `q = 1`, `s > d`, `2γ' > d`, `τ₀ = η₀ = 0`), `Θ = [-1/2,1/2]`, `H = [-1/2,1/2]`, `R = 1`, the full grid
`hℤ^d ∩ [0,1]^d`, `h = 1/(n+1)` (`(n+2)^d` points), every hypothesis of `P1ScoreLocal'.cor_verify_c_main1b` holds
(the `ω`-gradient bounds with `A = 2s max(1,√d)`, `γ = 0 ≤ d/2`, Assumption C with `C = 2/c_D`, the Whittle limit with
`Γ = 1`), and `ass:ident` holds with the Gaussian divergence (`identAss_ret`). Conclusions: `ass:info`, `ass:ident`
and the maximum-likelihood clause of `thm:main1`(b). -/
theorem cor_verify_c_witness [Nontrivial (EuclideanSpace ℝ (Fin d))] (hd : 1 ≤ d) :
    let P := smLocal (d := d) s γ' hs hγ'
    let Pe := (P1ScoreLocal.retΘ P.toLocal wΘ_compact wΘ_convex (smΘ_U s γ' hs hγ')
      (mem_of_mem_nhds (smΘ_nhds s γ' hs hγ'))).extend 1 one_pos
    let M := P1ScoreFamily.model Pe (gN d) (gx d) gx_inj wΘ (cubeD d)
      (P1ScoreFamily.fieldO Pe (gN d) (gx d) gx_inj (cubeD d)) (P1ScoreFamily.trG Pe (gN d) (gx d) gx_inj)
      (P1ScoreFamily.klG Pe (gN d) (gx d) gx_inj) (P1ScoreFamily.klM' Pe (gN d) (gx d) gx_inj)
    InfoAss M ∧ IdentAss M wH ∧
    (∀ H₁ ∈ ({{(0 : ℝ)}, wH} : Set (Set ℝ)), ∀ S : ∀ n, EuclideanSpace ℝ (Fin (gN d n)) → (Fin 1 → ℝ) × ℝ,
      MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H₁ S →
      ConvP (Pb M.E M.E.η₀) (fun n ω => ‖(S n ω).1 - (M.E.Γ n M.E.η₀)⁻¹ *ᵥ M.E.Z n M.E.η₀ ω‖) ∧
      ∀ η ∈ wH, ExpandsUnder M.E (fun n ω => (S n ω).1) η η ∧ AttainsAt M.E (fun n ω => (S n ω).1) η) := by
  intro P Pe M
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  set cD := (volume (closure (cubeD d))).toReal / (2 * π) ^ d with hcD
  have hcD0 : 0 < cD := div_pos cubeD_vol_pos (by positivity)
  have hid : IdentAss M wH := P.identAss_ret _ one_pos gx_inj (sm_unit s γ' hs hγ') (fun n => Nat.le_add_left 1 _)
    (smΘ_W s γ' hs hγ') (sm_scale s γ' hs hγ') (smΘ_T s γ' hs hγ') (smH_HR s γ' hs hγ') (isCompact_closedBall _ _)
    (convex_closedBall _ _) wH_zero wH_int
  have hγ0 : ∀ a, P.γ a = 0 := fun a => rfl
  have hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (gh n) 0, mEnv (gh n) (P.γ a) ω ^ 2 ≤ C * P.whJL cD gh n a a := by
    refine ⟨2 / cD, fun n a => le_of_eq ?_⟩
    rw [sm_whJL]
    have e : (fun ω : Fin d → ℝ => mEnv (gh n) (P.γ a) ω ^ 2) = fun _ => (1 : ℝ) := by
      funext ω; rw [hγ0, mEnv, neg_zero, Real.rpow_zero, one_pow]
    rw [e]; field_simp
  have hW : ∀ a b, Tendsto (fun n => P.whJL cD gh n a a ^ (-(1 : ℝ) / 2) * P.whJL cD gh n a b *
      P.whJL cD gh n b b ^ (-(1 : ℝ) / 2)) atTop (𝓝 ((1 : Matrix (Fin 1) (Fin 1) ℝ) a b)) := by
    intro a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.one_apply_eq]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [P1ScoreFamily.rpow_half_mul_self_mul]
    rw [sm_whJL]; exact mul_pos (by positivity) (gridCube_int_pos n)
  have hmain := P.cor_verify_c_main1b one_pos hd cubeD_isClosed.measurableSet cubeD_bounded cubeD_vol_pos
    cubeD_frontier (gN d) gh (gridM d) gh_pos gh_le_one gridM_injective (fun n k => gridParams_hgrid n k)
    (x := gx d) gx_inj (fun n => rfl) (fun n => Nat.le_add_left 1 _) (gN_tendsto hd) wΘ_compact wΘ_convex
    (smΘ_U s γ' hs hγ') (smΘ_nhds s γ' hs hγ') (smLocal_scoreC2 s γ' hs hγ') (f' := smF' s γ')
    (Aω := 2 * s * max 1 √d) (by positivity) (sm_hfω s γ' hs hγ') (sm_hfω' s γ' hs hγ') (g' := fun _ => smF' s γ')
    (fun a v _ => by rw [sm_g0L]; exact sm_hfω s γ' hs hγ' v)
    (fun a v _ => by
      rw [hγ0, neg_zero, Real.rpow_zero, mul_one]; exact sm_hfω' s γ' hs hγ' v)
    (gridParams_h0 (d := d)) (fun a => by rw [hγ0]; simp) hcD hC1 Matrix.PosDef.one hW hid
    (fun η hη => closedBall_subset_ball (by norm_num) hη) (fun η hη => closedBall_subset_ball (by norm_num) hη)
    wH_zero
  exact ⟨hmain.1, hid, hmain.2⟩

end MLEJets.Bridge
