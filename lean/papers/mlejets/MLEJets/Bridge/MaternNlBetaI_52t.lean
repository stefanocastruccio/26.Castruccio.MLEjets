import MLEJets.Bridge.MaternNlBetaIII_52t

/-!
# `ass:nlbeta`(i) for the Matérn `(τ, a, β)` family in every dimension

Paper: `supp/part2.tex` l.546–549 (`ass:nlbeta`(i)): on `Θ' × H'`, the two-sided bound
`c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`, `ass:F` on `Θ'` (log-score bounds, second derivatives), and
`|∇_ω log f| ≤ C(1+|ω|)^{-1}`. For Matérn with the range a jet coordinate (`d ≥ 4`) the coordinates are
`ϑ = (τ, a, β)`, `log f = τ − β log(a+|ω|²)`, and the range score has order `γ_a = 2` (`|∂_a log f| ≤ Cw_2`).

On any parameter set with `a ∈ [a_l, a_u]`, `a_l > 0`, `β ∈ [β_l, β_u]`, `β_l ≥ 0`, `τ ∈ [τ_l, τ_u]` (the paper's `Θ'`
is a bounded neighbourhood of the compact box; the statements hold on any such bounded set):

* `mDℓ`, **`hasFDerivAt_mEll`**: the score `Dℓ(v) = v_τ − v_β log(a+|ω|²) − v_a β/(a+|ω|²)`;
  `mDℓ_tau`, `mDℓ_beta`, `mDℓ_a` (`∂_τ = 1`, `∂_β = −log(a+|ω|²)`, `∂_a = −β/(a+|ω|²)`);
* `mD2ℓ`, **`hasFDerivAt_mDℓ`**: the second derivative (the `D2` field of `NlBetaAss_52m`), and
  **`matern_F2_52t`**: `|∂_a∂_a| ≤ Cw_2w_2`, `|∂_a∂_β|, |∂_β∂_a| ≤ Cw_2`, `∂_β∂_β = 0` (fields `F2jk`, `F2jβ`, `F2ββ`);
* **`matern_F1_52t`**: `|∂_β log f + log(1+|ω|²)| ≤ C`, `|∂_a log f| ≤ Cw_2` (fields `Fβ`, `Fj`);
* **`matern_twoSided_52t`**: `c(1+|ω|)^{-2β} ≤ e^{log f} ≤ C(1+|ω|)^{-2β}` (field `twoSided`);
* **`matern_gradω_52t`**: `log f` is differentiable in `ω` with `‖∇_ω log f‖ ≤ C(1+|ω|)^{-1}` (field `gradω`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge.MaternNlBetaR52t

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The coordinate projection `v ↦ vᵢ`. -/
def pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

@[simp] lemma pr_apply (i : Fin 3) (v : Fin 3 → ℝ) : pr i v = v i := rfl

/-- The score of the Matérn log density in `ϑ = (τ, a, β)`. -/
def mDℓ (θ : Fin 3 → ℝ) (ω : E) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  pr 0 - Real.log (θ 1 + ‖ω‖ ^ 2) • pr 2 - (θ 2 / (θ 1 + ‖ω‖ ^ 2)) • pr 1

lemma mDℓ_apply (θ : Fin 3 → ℝ) (ω : E) (v : Fin 3 → ℝ) :
    mDℓ θ ω v = v 0 - Real.log (θ 1 + ‖ω‖ ^ 2) * v 2 - θ 2 / (θ 1 + ‖ω‖ ^ 2) * v 1 := by
  simp [mDℓ]

theorem hasFDerivAt_mEll {θ : Fin 3 → ℝ} {ω : E} (hθ : 0 < θ 1 + ‖ω‖ ^ 2) :
    HasFDerivAt (fun t => mEll t ω) (mDℓ θ ω) θ := by
  have h0 : HasFDerivAt (fun t : Fin 3 → ℝ => t 0) (pr 0) θ := hasFDerivAt_apply 0 θ
  have h1 : HasFDerivAt (fun t : Fin 3 → ℝ => t 1 + ‖ω‖ ^ 2) (pr 1) θ :=
    (hasFDerivAt_apply 1 θ).add_const _
  have hl := h1.log hθ.ne'
  have h2 : HasFDerivAt (fun t : Fin 3 → ℝ => t 2) (pr 2) θ := hasFDerivAt_apply 2 θ
  have hm := h2.mul hl
  refine (h0.sub hm).congr_fderiv ?_
  ext v
  simp only [mDℓ_apply]
  simp
  field_simp
  ring

lemma mDℓ_tau (θ : Fin 3 → ℝ) (ω : E) : mDℓ θ ω (Pi.single 0 1) = 1 := by
  simp [mDℓ_apply]

lemma mDℓ_beta (θ : Fin 3 → ℝ) (ω : E) : mDℓ θ ω (Pi.single 2 1) = -Real.log (θ 1 + ‖ω‖ ^ 2) := by
  simp [mDℓ_apply]

lemma mDℓ_a (θ : Fin 3 → ℝ) (ω : E) : mDℓ θ ω (Pi.single 1 1) = -θ 2 / (θ 1 + ‖ω‖ ^ 2) := by
  simp [mDℓ_apply]; ring

/-- The second derivative: `D(∂_τ) = 0`, `D(∂_a)(v) = −v_β/(a+|ω|²) + βv_a/(a+|ω|²)²`,
`D(∂_β)(v) = −v_a/(a+|ω|²)`. -/
def mD2ℓ (θ : Fin 3 → ℝ) (ω : E) (a : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  if a = 0 then 0
  else if a = 2 then -(θ 1 + ‖ω‖ ^ 2)⁻¹ • pr 1
  else -(θ 1 + ‖ω‖ ^ 2)⁻¹ • pr 2 + (θ 2 / (θ 1 + ‖ω‖ ^ 2) ^ 2) • pr 1

theorem hasFDerivAt_mDℓ {θ : Fin 3 → ℝ} {ω : E} (hθ : 0 < θ 1 + ‖ω‖ ^ 2) (a : Fin 3) :
    HasFDerivAt (fun t => mDℓ t ω (Pi.single a 1)) (mD2ℓ θ ω a) θ := by
  have h1 : HasFDerivAt (fun t : Fin 3 → ℝ => t 1 + ‖ω‖ ^ 2) (pr 1) θ :=
    (hasFDerivAt_apply 1 θ).add_const _
  fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, mDℓ_tau, mD2ℓ, ↓reduceIte]
    exact hasFDerivAt_const 1 θ
  · have hfun : (fun t : Fin 3 → ℝ => mDℓ t ω (Pi.single 1 1)) = fun t => -t 2 * (t 1 + ‖ω‖ ^ 2)⁻¹ :=
      funext fun t => by simp only [mDℓ_a]; ring
    simp only [Fin.mk_one, Fin.isValue] at hfun ⊢
    rw [hfun]
    have h2 : HasFDerivAt (fun t : Fin 3 → ℝ => -t 2) (-pr 2) θ :=
      (hasFDerivAt_apply 2 θ).neg
    have hinv : HasFDerivAt (fun t : Fin 3 → ℝ => (t 1 + ‖ω‖ ^ 2)⁻¹) ((-((θ 1 + ‖ω‖ ^ 2) ^ 2)⁻¹) • pr 1) θ :=
      (hasDerivAt_inv hθ.ne').comp_hasFDerivAt θ h1
    have hd := h2.mul hinv
    refine hd.congr_fderiv ?_
    ext v
    simp [mD2ℓ]
    field_simp
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, mDℓ_beta, mD2ℓ, Fin.reduceEq, ↓reduceIte]
    have hl := (h1.log hθ.ne').neg
    refine hl.congr_fderiv ?_
    ext v
    simp

/-- `1/(a+|ω|²) ≤ 2(1 + 1/a_l)·w_2(ω)` for `a ≥ a_l > 0`. -/
lemma inv_le_wP2 {al a : ℝ} (hal : 0 < al) (ha : al ≤ a) (ω : E) :
    1 / (a + ‖ω‖ ^ 2) ≤ 2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω := by
  have hw : GaussianLean.R1.wP 2 ω = 1 / (1 + ‖ω‖) ^ 2 := by
    unfold GaussianLean.R1.wP
    rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [hw]
  have hρ := norm_nonneg ω
  have ha0 : 0 < a := hal.trans_le ha
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 + ‖ω‖) ^ 2 ≤ 2 * (1 + ‖ω‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖ω‖)]
  have h2 : 1 + ‖ω‖ ^ 2 ≤ (1 + 1 / al) * (a + ‖ω‖ ^ 2) := by
    have : 1 ≤ a / al := by rw [le_div_iff₀ hal]; linarith
    have e : (1 + 1 / al) * (a + ‖ω‖ ^ 2) = a + ‖ω‖ ^ 2 + a / al + ‖ω‖ ^ 2 / al := by ring
    rw [e]
    have : 0 ≤ ‖ω‖ ^ 2 / al := by positivity
    nlinarith
  nlinarith

/-- **`ass:F`(ii) for Matérn**: the second-derivative bounds on the parameter set. -/
theorem matern_F2_52t {al B : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (ha : al ≤ θ 1) (hB : |θ 2| ≤ B) (ω : E) :
    |mD2ℓ θ ω 1 (Pi.single 1 1)| ≤
        (B + 1) * (2 * (1 + 1 / al)) ^ 2 * (GaussianLean.R1.wP 2 ω * GaussianLean.R1.wP 2 ω) ∧
      |mD2ℓ θ ω 1 (Pi.single 2 1)| ≤ 2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω ∧
      |mD2ℓ θ ω 2 (Pi.single 1 1)| ≤ 2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω ∧
      mD2ℓ θ ω 2 (Pi.single 2 1) = 0 ∧ mD2ℓ θ ω 0 = 0 := by
  have hθ : 0 < θ 1 + ‖ω‖ ^ 2 := by have := hal.trans_le ha; positivity
  have hinv := inv_le_wP2 hal ha ω
  have hinv0 : 0 ≤ 1 / (θ 1 + ‖ω‖ ^ 2) := by positivity
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e1 : mD2ℓ θ ω 1 (Pi.single 1 1) = θ 2 / (θ 1 + ‖ω‖ ^ 2) ^ 2 := by
      simp [mD2ℓ]
    rw [e1, abs_div, abs_of_pos (by positivity : (0:ℝ) < (θ 1 + ‖ω‖ ^ 2) ^ 2)]
    have e : |θ 2| / (θ 1 + ‖ω‖ ^ 2) ^ 2 = |θ 2| * (1 / (θ 1 + ‖ω‖ ^ 2)) ^ 2 := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [e]
    have hsq : (1 / (θ 1 + ‖ω‖ ^ 2)) ^ 2 ≤ (2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω) ^ 2 :=
      pow_le_pow_left₀ hinv0 hinv 2
    calc |θ 2| * (1 / (θ 1 + ‖ω‖ ^ 2)) ^ 2 ≤ (B + 1) * (2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω) ^ 2 :=
          mul_le_mul (by linarith) hsq (sq_nonneg _) (by linarith)
      _ = _ := by ring
  · have e1 : mD2ℓ θ ω 1 (Pi.single 2 1) = -(θ 1 + ‖ω‖ ^ 2)⁻¹ := by
      simp [mD2ℓ]
    rw [e1, abs_neg, abs_inv, abs_of_pos hθ, ← one_div]; exact hinv
  · have e1 : mD2ℓ θ ω 2 (Pi.single 1 1) = -(θ 1 + ‖ω‖ ^ 2)⁻¹ := by
      simp [mD2ℓ]
    rw [e1, abs_neg, abs_inv, abs_of_pos hθ, ← one_div]; exact hinv
  · simp [mD2ℓ]
  · simp [mD2ℓ]

/-- **`ass:F`(i) for Matérn**: `|∂_β log f + log(1+|ω|²)| ≤ |1−a|/min(1,a_l)` and `|∂_a log f| ≤ Cw_2`. -/
theorem matern_F1_52t {al B : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (ha : al ≤ θ 1) (hB : |θ 2| ≤ B) (ω : E) :
    |mDℓ θ ω (Pi.single 2 1) + Real.log (1 + ‖ω‖ ^ 2)| ≤ |1 - θ 1| / min 1 al ∧
      |mDℓ θ ω (Pi.single 1 1)| ≤ B * (2 * (1 + 1 / al)) * GaussianLean.R1.wP 2 ω := by
  have hθ : 0 < θ 1 + ‖ω‖ ^ 2 := by have := hal.trans_le ha; positivity
  constructor
  · rw [mDℓ_beta, show -Real.log (θ 1 + ‖ω‖ ^ 2) + Real.log (1 + ‖ω‖ ^ 2) =
      Real.log (1 + ‖ω‖ ^ 2) - Real.log (θ 1 + ‖ω‖ ^ 2) by ring]
    have hm : 0 < min 1 al := lt_min one_pos hal
    have := abs_log_sub_le hm (u := 1 + ‖ω‖ ^ 2) (v := θ 1 + ‖ω‖ ^ 2)
      (by have := min_le_left 1 al; nlinarith [sq_nonneg ‖ω‖])
      (by have := min_le_right 1 al; nlinarith [sq_nonneg ‖ω‖])
    rwa [show 1 + ‖ω‖ ^ 2 - (θ 1 + ‖ω‖ ^ 2) = 1 - θ 1 by ring] at this
  · rw [mDℓ_a, abs_div, abs_neg, abs_of_pos hθ]
    have hinv := inv_le_wP2 hal ha ω
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
    calc |θ 2| / (θ 1 + ‖ω‖ ^ 2) = |θ 2| * (1 / (θ 1 + ‖ω‖ ^ 2)) := by ring
      _ ≤ B * (2 * (1 + 1 / al) * GaussianLean.R1.wP 2 ω) :=
          mul_le_mul hB hinv (by positivity) hB0
      _ = _ := by ring

/-- **The two-sided bound for Matérn**: with `a ∈ [a_l, a_u]`, `β ∈ [0, β_u]`, `τ ∈ [τ_l, τ_u]`,
`e^{τ_l}max(a_u,1)^{-β_u}(1+|ω|)^{-2β} ≤ e^{log f} ≤ e^{τ_u}(2/min(a_l,1))^{β_u}(1+|ω|)^{-2β}`. -/
theorem matern_twoSided_52t {al au βu τl τu : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (ha : al ≤ θ 1) (hau : θ 1 ≤ au)
    (hβ : 0 ≤ θ 2) (hβu : θ 2 ≤ βu) (hτl : τl ≤ θ 0) (hτu : θ 0 ≤ τu) (ω : E) :
    Real.exp τl * max au 1 ^ (-βu) * (1 + ‖ω‖) ^ (-(2 * θ 2)) ≤ Real.exp (mEll θ ω) ∧
      Real.exp (mEll θ ω) ≤ Real.exp τu * (2 / min al 1) ^ βu * (1 + ‖ω‖) ^ (-(2 * θ 2)) := by
  have ha0 : 0 < θ 1 := hal.trans_le ha
  have hexp : Real.exp (mEll θ ω) = Real.exp (θ 0) * (θ 1 + ‖ω‖ ^ 2) ^ (-θ 2) := by
    have hX : 0 < θ 1 + ‖ω‖ ^ 2 := by positivity
    simp only [mEll]
    rw [Real.exp_sub, Real.rpow_def_of_pos hX, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
  set ρ := ‖ω‖
  have hρ : 0 ≤ ρ := norm_nonneg ω
  have hX : 0 < θ 1 + ρ ^ 2 := by positivity
  have hY : 0 < 1 + ρ := by positivity
  have hpow : (1 + ρ) ^ (-(2 * θ 2)) = ((1 + ρ) ^ 2) ^ (-θ 2) := by
    rw [show -(2 * θ 2) = 2 * (-θ 2) by ring, Real.rpow_mul hY.le]; norm_cast
  rw [hexp, hpow]
  have hM : 0 < max au 1 := lt_max_of_lt_right one_pos
  have hm : 0 < min al 1 := lt_min hal one_pos
  -- `X = a + ρ²` against `Y = (1+ρ)²`
  have hXY1 : θ 1 + ρ ^ 2 ≤ max au 1 * (1 + ρ) ^ 2 := by
    have := le_max_left au 1; have := le_max_right au 1; nlinarith
  have hXY2 : min al 1 / 2 * (1 + ρ) ^ 2 ≤ θ 1 + ρ ^ 2 := by
    have h1 := min_le_left al 1; have h2 := min_le_right al 1
    nlinarith [sq_nonneg (1 - ρ)]
  have hYp : 0 < (1 + ρ) ^ 2 := by positivity
  constructor
  · -- lower bound
    have l1 : (max au 1 * (1 + ρ) ^ 2) ^ (-θ 2) ≤ (θ 1 + ρ ^ 2) ^ (-θ 2) :=
      Real.rpow_le_rpow_of_nonpos hX hXY1 (by linarith)
    rw [Real.mul_rpow hM.le hYp.le] at l1
    have l2 : max au 1 ^ (-βu) ≤ max au 1 ^ (-θ 2) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_right au 1) (by linarith)
    have l3 : Real.exp τl ≤ Real.exp (θ 0) := Real.exp_le_exp.2 hτl
    have p1 : 0 ≤ ((1 + ρ) ^ 2) ^ (-θ 2) := by positivity
    calc Real.exp τl * max au 1 ^ (-βu) * ((1 + ρ) ^ 2) ^ (-θ 2)
        ≤ Real.exp (θ 0) * max au 1 ^ (-θ 2) * ((1 + ρ) ^ 2) ^ (-θ 2) := by gcongr
      _ = Real.exp (θ 0) * (max au 1 ^ (-θ 2) * ((1 + ρ) ^ 2) ^ (-θ 2)) := by ring
      _ ≤ Real.exp (θ 0) * (θ 1 + ρ ^ 2) ^ (-θ 2) := by gcongr
  · -- upper bound
    have u1 : (θ 1 + ρ ^ 2) ^ (-θ 2) ≤ (min al 1 / 2 * (1 + ρ) ^ 2) ^ (-θ 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hXY2 (by linarith)
    rw [Real.mul_rpow (by positivity) hYp.le] at u1
    have u2 : (min al 1 / 2) ^ (-θ 2) ≤ (2 / min al 1) ^ βu := by
      rw [show (min al 1 / 2) ^ (-θ 2) = (2 / min al 1) ^ θ 2 by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]]
      have h21 : 1 ≤ 2 / min al 1 := by
        rw [le_div_iff₀ hm]; have := min_le_right al 1; linarith
      exact Real.rpow_le_rpow_of_exponent_le h21 hβu
    have u3 : Real.exp (θ 0) ≤ Real.exp τu := Real.exp_le_exp.2 hτu
    have p1 : 0 ≤ ((1 + ρ) ^ 2) ^ (-θ 2) := by positivity
    calc Real.exp (θ 0) * (θ 1 + ρ ^ 2) ^ (-θ 2)
        ≤ Real.exp (θ 0) * ((min al 1 / 2) ^ (-θ 2) * ((1 + ρ) ^ 2) ^ (-θ 2)) := by gcongr
      _ ≤ Real.exp τu * ((2 / min al 1) ^ βu * ((1 + ρ) ^ 2) ^ (-θ 2)) := by gcongr
      _ = _ := by ring

/-- **`|∇_ω log f| ≤ C(1+|ω|)^{-1}` for Matérn**, `C = 2|β|(2 + 1/a_l)`. -/
theorem matern_gradω_52t {al : ℝ} (hal : 0 < al) {θ : Fin 3 → ℝ} (ha : al ≤ θ 1) (ω : E) :
    ∃ G : E →L[ℝ] ℝ, HasFDerivAt (mEll θ) G ω ∧ ‖G‖ ≤ 2 * |θ 2| * (2 + 1 / al) * (1 + ‖ω‖)⁻¹ := by
  have ha0 : 0 < θ 1 := hal.trans_le ha
  have hX : 0 < θ 1 + ‖ω‖ ^ 2 := by positivity
  have hn : HasFDerivAt (fun x : E => θ 1 + ‖x‖ ^ 2) (2 • innerSL ℝ ω) ω :=
    (hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_add _
  have hl := (hn.log hX.ne').const_mul (θ 2)
  have hf := hl.const_sub (θ 0)
  have hY : 0 < 1 + ‖ω‖ := by positivity
  have hρ := norm_nonneg ω
  have key : ‖ω‖ * (1 + ‖ω‖) ≤ (2 + 1 / al) * (θ 1 + ‖ω‖ ^ 2) := by
    have h1 : ‖ω‖ ≤ (1 + ‖ω‖ ^ 2) := by nlinarith [sq_nonneg (‖ω‖ - 1)]
    have h3 : 1 ≤ θ 1 / al := by rw [le_div_iff₀ hal]; linarith
    have e : (2 + 1 / al) * (θ 1 + ‖ω‖ ^ 2) = 2 * θ 1 + 2 * ‖ω‖ ^ 2 + θ 1 / al + ‖ω‖ ^ 2 / al := by ring
    rw [e]
    have : 0 ≤ ‖ω‖ ^ 2 / al := by positivity
    nlinarith
  have hfrac : ‖ω‖ / (θ 1 + ‖ω‖ ^ 2) ≤ (2 + 1 / al) * (1 + ‖ω‖)⁻¹ := by
    rw [div_le_iff₀ hX, ← div_eq_mul_inv, mul_comm, ← mul_div_assoc, le_div_iff₀ hY]
    linarith
  refine ⟨_, hf, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  simp
  rw [abs_of_pos hX]
  have hi := abs_real_inner_le_norm ω v
  have hfrac' : ‖ω‖ * (θ 1 + ‖ω‖ ^ 2)⁻¹ ≤ (2 + al⁻¹) * (1 + ‖ω‖)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]; exact hfrac
  calc |θ 2| * ((θ 1 + ‖ω‖ ^ 2)⁻¹ * (2 * |inner ℝ ω v|))
      ≤ |θ 2| * ((θ 1 + ‖ω‖ ^ 2)⁻¹ * (2 * (‖ω‖ * ‖v‖))) := by gcongr
    _ = 2 * |θ 2| * (‖ω‖ * (θ 1 + ‖ω‖ ^ 2)⁻¹) * ‖v‖ := by ring
    _ ≤ 2 * |θ 2| * ((2 + al⁻¹) * (1 + ‖ω‖)⁻¹) * ‖v‖ := by gcongr
    _ = _ := by ring

end MLEJets.Bridge.MaternNlBetaR52t
