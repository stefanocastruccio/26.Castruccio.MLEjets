import MLEJets.MaternDesignsF

/-!
# The Matérn family in every dimension `d`

The objects of `MaternWitness` (there `d = 4`) for an arbitrary dimension `d`, with `f₀ = (α+|ω|²)^{-β}`,
`d/2 < β`, `f_u = e^{u₁}(αe^{u₀/α}+|ω|²)^{-β}`:

* `maternScoreD`, `maternFamD`, `maternP1D`, `maternGD`, `maternDrED` and the derivative lemmas
  (`maternGD_diff`, `maternGD_line0`, `maternGD_line1`, `maternDrED_zero`: `DrE(0) = s`).
* `maternDrED_logScore`: `|∂_{u_a} log f_u| ≤ max(1, β/α)` on every line `u = te_a` (`ass:score`(a)).
* `maternAssEllipD` (`ass:ellip`), `maternAssScoreRegjetD` (`ass:score`(a) at the truth and `ass:regjet`, with
  `γ = (2, 0)`, `A = (β², 1)`). In `d ≥ 5` the range coordinate has intermediate order `0 < 2 < d/2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Part1Lower

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.R1
open scoped InnerProductSpace

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- The Matérn score symbols in dimension `d`: `s_0 = -β/(α+|ω|²)`, `s_τ = 1`. -/
def maternScoreD (d : ℕ) (α β : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ :=
  ![fun ω => -β / (α + ‖ω‖ ^ 2), fun _ => 1]

lemma maternScoreD_one (α β : ℝ) (ω : Ed) : maternScoreD d α β 1 ω = 1 := rfl

lemma maternScoreD_measurable (α β : ℝ) (b : Fin 2) : Measurable (maternScoreD d α β b) := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · show Measurable fun ω : Ed => -β / (α + ‖ω‖ ^ 2)
    fun_prop
  · exact measurable_const

/-- The Matérn spectral family in dimension `d`: `e^{u₁}(α e^{u₀/α} + |ω|²)^{-β}`. -/
def maternFamD (d : ℕ) (α β : ℝ) (u : Fin 2 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (u 1) * maternDens (α * Real.exp (u 0 / α)) β ω

lemma maternFamD_zero (α β : ℝ) : maternFamD d α β 0 = maternDens α β := by
  funext ω; simp [maternFamD]

lemma maternFamD_pos {α : ℝ} (hα : 0 < α) (β : ℝ) (u : Fin 2 → ℝ) (ω : Ed) : 0 < maternFamD d α β u ω :=
  mul_pos (Real.exp_pos _) (maternDens_pos (by positivity) _ _)

/-- **The Matérn Part 1 covariance data in dimension `d`** (`N = ℝ` unused). -/
def maternP1D {α β : ℝ} (hα : 0 < α) (hβ : (d : ℝ) / 2 < β) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → Ed) :
    Bridge.P1CovData 2 ℝ d where
  K := K
  x := x
  η0 := 0
  F _ u _ := maternFamD d α β u
  f0 := maternDens α β
  F_zero _ := maternFamD_zero α β
  f0_pos := maternDens_pos hα β
  f0_meas := (maternDens_continuous hα β).measurable
  F_int _ u _ := (maternDens_integrable (α := α * Real.exp (u 0 / α)) (by positivity)
    (by linarith)).const_mul _
  F_meas _ u _ := (maternDens_continuous (α := α * Real.exp (u 0 / α)) (by positivity) β).measurable.const_mul _

/-- `r_u(ω) = f_u(ω)/f₀(ω) − 1`. -/
def maternGD (d : ℕ) (α β : ℝ) (ω : EuclideanSpace ℝ (Fin d)) (v : Fin 2 → ℝ) : ℝ :=
  maternFamD d α β v ω / maternDens α β ω - 1

/-- The derivative symbols `DrE(u)(ω) = ∂_u r_u(ω)`. -/
def maternDrED (d : ℕ) (α β : ℝ) : ℕ → (Fin 2 → ℝ) → ℝ → EuclideanSpace ℝ (Fin d) → ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  fun _ u _ ω => fderiv ℝ (maternGD d α β ω) u

lemma maternGD_diff {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : Ed) : Differentiable ℝ (maternGD d α β ω) := by
  intro v
  have hb : 0 < α * Real.exp (v 0 / α) + ‖ω‖ ^ 2 := by positivity
  unfold maternGD maternFamD maternDens
  fun_prop (disch := exact Or.inl hb.ne')

lemma maternDrED_line {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : Ed) (a : Fin 2) (t : ℝ) {D : ℝ}
    (hD : HasDerivAt (fun s : ℝ => maternGD d α β ω (s • Pi.single a 1)) D t) :
    fderiv ℝ (maternGD d α β ω) (t • Pi.single a 1) (Pi.single a 1) = D := by
  have h1 := (maternGD_diff hα β ω (t • Pi.single a 1)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const (Pi.single a (1 : ℝ) : Fin 2 → ℝ))
  simp only [id, one_smul] at h1
  exact h1.unique hD

lemma maternGD_line0 {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : Ed) (t : ℝ) :
    HasDerivAt (fun s : ℝ => maternGD d α β ω (s • Pi.single 0 1))
      (Real.exp (t / α) * (-β) * (α * Real.exp (t / α) + ‖ω‖ ^ 2) ^ (-β - 1) / maternDens α β ω) t := by
  have hh : HasDerivAt (fun s : ℝ => α * Real.exp (s / α) + ‖ω‖ ^ 2) (Real.exp (t / α)) t := by
    have := (((hasDerivAt_id t).div_const α).exp.const_mul α).add_const (‖ω‖ ^ 2)
    simp only [id] at this
    convert this using 1
    field_simp
  have hp := hh.rpow_const (p := -β) (Or.inl (by positivity))
  have hq := (hp.div_const (maternDens α β ω)).sub_const 1
  convert hq using 1
  · funext s
    simp [maternGD, maternFamD, maternDens]

lemma maternGD_line1 {α : ℝ} (hα : 0 < α) (β : ℝ) (ω : Ed) (t : ℝ) :
    HasDerivAt (fun s : ℝ => maternGD d α β ω (s • Pi.single 1 1)) (Real.exp t) t := by
  have hf := maternDens_pos (d := d) hα β ω
  convert (Real.hasDerivAt_exp t).sub_const 1 using 1
  funext s
  simp [maternGD, maternFamD, hf.ne']

lemma maternDrED_zero {α : ℝ} (hα : 0 < α) (β : ℝ) (n : ℕ) (η : ℝ) (b : Fin 2) (ω : Ed) :
    maternDrED d α β n 0 η ω (Pi.single b 1) = maternScoreD d α β b ω := by
  have hf := maternDens_pos (d := d) hα β ω
  have e0 : (0 : Fin 2 → ℝ) = (0 : ℝ) • Pi.single b 1 := by simp
  simp only [maternDrED]
  rw [e0]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · rw [maternDrED_line hα β ω 0 0 (maternGD_line0 hα β ω 0)]
    have hx : 0 < α + ‖ω‖ ^ 2 := by positivity
    simp only [zero_div, Real.exp_zero, mul_one, one_mul, maternDens] at hf ⊢
    rw [Real.rpow_sub hx, Real.rpow_one]
    show -β * ((α + ‖ω‖ ^ 2) ^ (-β) / (α + ‖ω‖ ^ 2)) / (α + ‖ω‖ ^ 2) ^ (-β) = -β / (α + ‖ω‖ ^ 2)
    field_simp
  · rw [maternDrED_line hα β ω 1 0 (maternGD_line1 hα β ω 0)]
    simp [maternScoreD]

/-- **`ass:score`(a) on the lines `u = te_a`**: `|∂_{u_a} r_u| f₀ = |∂_{u_a} f_u| ≤ max(1, β/α) f_u`, i.e.
`|∂_{u_a} log f_u| ≤ max(1, β/α)`, for every `t`. -/
lemma maternDrED_logScore {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : 0 ≤ β) (a : Fin 2) (t : ℝ) (ω : Ed) :
    |fderiv ℝ (maternGD d α β ω) (t • Pi.single a 1) (Pi.single a 1)| * maternDens α β ω ≤
      max 1 (β / α) * maternFamD d α β (t • Pi.single a 1) ω := by
  have hf := maternDens_pos (d := d) hα β ω
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [maternDrED_line hα β ω 0 t (maternGD_line0 hα β ω t)]
    set r := ‖ω‖ ^ 2
    have hr : 0 ≤ r := by positivity
    have hP : 0 < α * Real.exp (t / α) + r := by positivity
    have hF : maternFamD d α β (t • Pi.single 0 1) ω = (α * Real.exp (t / α) + r) ^ (-β) := by
      simp [maternFamD, maternDens, r]
    rw [hF, abs_div, abs_of_pos hf, div_mul_cancel₀ _ hf.ne', abs_mul, abs_mul, abs_neg,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hβ, abs_of_pos (Real.rpow_pos_of_pos hP _),
      Real.rpow_sub_one hP.ne']
    have hQ := Real.rpow_pos_of_pos hP (-β)
    have hle : Real.exp (t / α) / (α * Real.exp (t / α) + r) ≤ 1 / α := by
      rw [div_le_div_iff₀ hP hα]; nlinarith [Real.exp_pos (t / α)]
    calc Real.exp (t / α) * β * ((α * Real.exp (t / α) + r) ^ (-β) / (α * Real.exp (t / α) + r))
        = β * (Real.exp (t / α) / (α * Real.exp (t / α) + r)) * (α * Real.exp (t / α) + r) ^ (-β) := by ring
      _ ≤ β * (1 / α) * (α * Real.exp (t / α) + r) ^ (-β) := by gcongr
      _ = β / α * (α * Real.exp (t / α) + r) ^ (-β) := by ring
      _ ≤ max 1 (β / α) * (α * Real.exp (t / α) + r) ^ (-β) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le
  · rw [maternDrED_line hα β ω 1 t (maternGD_line1 hα β ω t), abs_of_pos (Real.exp_pos _)]
    have hF : maternFamD d α β (t • Pi.single 1 1) ω = Real.exp t * maternDens α β ω := by
      simp [maternFamD]
    rw [hF, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _)) hf.le

/-- `ass:ellip` for the Matérn density in dimension `d`. -/
lemma maternAssEllipD {α β : ℝ} (hα : 0 < α) (hβ : (d : ℝ) / 2 < β) : AssEllipP d (maternDens α β) β where
  beta := hβ
  even := maternDens_even α β
  cont := maternDens_continuous hα β
  bounds := (maternBoundaryDensity (d := d) hα (by linarith)).bounds

lemma maternScoreD_diff {α : ℝ} (hα : 0 < α) (β : ℝ) (a : Fin 2) : Differentiable ℝ (maternScoreD d α β a) := by
  fin_cases a
  · show Differentiable ℝ fun ω : Ed => -β / (α + ‖ω‖ ^ 2)
    intro ω
    have h := (matern_hasDerivAt hα β (‖ω‖ ^ 2) (by positivity)).comp_hasFDerivAt ω
      (hasStrictFDerivAt_norm_sq ω).hasFDerivAt
    exact h.differentiableAt
  · exact differentiable_const _

set_option maxHeartbeats 1000000 in
lemma maternScoreD_grad {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ C, ∀ a ω, ‖fderiv ℝ (maternScoreD d α β a) ω‖ ≤ C * wP ((![2, 0] : Fin 2 → ℝ) a + 1) ω := by
  set m := min α 1
  have hm : 0 < m := lt_min hα one_pos
  refine ⟨8 * β / m ^ 2, fun a ω => ?_⟩
  fin_cases a
  · show ‖fderiv ℝ (fun ω : Ed => -β / (α + ‖ω‖ ^ 2)) ω‖ ≤ _ * wP (![(2 : ℝ), 0] 0 + 1) ω
    set t := ‖ω‖
    set u := α + t ^ 2
    have hu : 0 < u := by positivity
    have hg := matern_hasDerivAt hα β (t ^ 2) (by positivity)
    have hN := (hasStrictFDerivAt_norm_sq ω).hasFDerivAt
    have hcomp := hg.comp_hasFDerivAt ω hN
    have hf : (fun ω : Ed => -β / (α + ‖ω‖ ^ 2)) = (fun x : ℝ => -β / (α + x)) ∘ fun x => ‖x‖ ^ 2 := rfl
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
  · show ‖fderiv ℝ (fun _ : Ed => (1 : ℝ)) ω‖ ≤ _
    rw [fderiv_const_apply, norm_zero]
    unfold wP; positivity

lemma maternScoreD_asymp0 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ η > 0, ∃ R : ℝ, ∀ ω : Ed, R ≤ ‖ω‖ → |‖ω‖ ^ 4 * (-β / (α + ‖ω‖ ^ 2)) ^ 2 - β ^ 2| ≤ η := by
  intro η hη
  refine ⟨Real.sqrt (2 * β ^ 2 * α / η), fun ω hω => ?_⟩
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

set_option maxHeartbeats 1000000 in
/-- `ass:score`(a) at the truth and `ass:regjet` for the Matérn family in dimension `d`: `γ = (2, 0)`,
`A = (β², 1)`. -/
lemma maternAssScoreRegjetD {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    AssScoreRegjet d 2 (maternDens α β) (maternScoreD d α β) ![2, 0] ![β ^ 2, 1] where
  γ_nonneg := fun a => by fin_cases a <;> simp
  env := by
    refine ⟨max (β * (2 * max 1 (1 / α))) 1, fun a ω => ?_⟩
    fin_cases a
    · show |-β / (α + ‖ω‖ ^ 2)| ≤ _ * wP 2 ω
      rw [abs_div, abs_neg, abs_of_pos hβ, abs_of_pos (by positivity), div_eq_mul_one_div]
      calc β * (1 / (α + ‖ω‖ ^ 2)) ≤ β * (2 * max 1 (1 / α) * wP 2 ω) :=
            mul_le_mul_of_nonneg_left (inv_add_sq_le_wP2 hα le_rfl ω) hβ.le
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wP; positivity)
    · show |(1 : ℝ)| ≤ _ * wP 0 ω
      simp only [wP, neg_zero, Real.rpow_zero, mul_one, abs_one]
      exact le_max_right _ _
  diff := maternScoreD_diff hα β
  grad := by
    obtain ⟨C, hC⟩ := maternScoreD_grad (d := d) hα hβ
    exact ⟨C, fun a ω => (hC a ω).trans_eq (by rw [wP_mul_wP_one])⟩
  f_diff := maternDens_differentiable hα β
  logGrad := ⟨_, fun ω k => maternDens_logGrad hα le_rfl hβ.le ω k⟩
  A_pos := fun a => by
    fin_cases a
    · exact pow_pos hβ 2
    · norm_num
  asymp := fun a η hη => by
    fin_cases a
    · obtain ⟨R, hR⟩ := maternScoreD_asymp0 (d := d) hα hβ η hη
      refine ⟨R, fun ω hω => ?_⟩
      have h := hR ω hω
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact h
    · refine ⟨0, fun ω _ => ?_⟩
      simp [maternScoreD_one, hη.le]

end MLEJets.Part1Lower
