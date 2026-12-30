import MLEJets.Bridge.GridCompanion5bMatern
import MLEJets.Bridge.CorMaternD4Unknown_51q
import MLEJets.GridTaper.CompanionMaternJ1

/-!
# `cor:matern`(b), `d = 4`, `ν` unknown, companion 5(b) pilot: the `J = 1` Matérn basis and `RegC2`

First piece of gap R3 (the spectral-moment pilot of companion Theorem 5(b) for the `(τ, a, β)` jet). With the range
`a` a jet coordinate, the companion basis is the `J = 1`, `β`-dependent family about a reference range `a_r > 0`:
`b_j(ω; β') = (a_r + |ω|²)^{-(β'+j)}`, `j = 0, 1`, direction functions `e_j ≡ 1`, `ℓ_j ≡ 0`; the truth is
`f(ω) = e^{τ₀}(a₀ + |ω|²)^{-β₀}` (`centFC_matLN_eq`).

* `mB1`, `mE1`, `mEll1`: the basis family, directions and log-correction (`J = 1`).
* `iteratedDeriv_mB1`: `∂^r_β b_j(ω; β') = (-log(a_r+|ω|²))^r b_j(ω; β')`.
* `mB1_smooth_beta`: the `smooth_beta` field of `AssD` for this basis.
* **`assC_mB1`**: Assumption `ass:C` for this basis at every `β' ≥ 0` (`γ = (0, 2)`, `γR = 4`; the `AssD.assC`
  field), generalising `MaternParams.assC_bJ1` (the case `β' = p`, `a_r = α_r²`).
* **`regC2_matern_d4`**: the companion's regularity hypothesis `RegC2` for this basis and the Matérn truth, any `d`,
  any `a_r, a₀ > 0`, any `𝓑 = (lo, hi)`.

The remaining inputs of `grid_paper_F_unknown_companion5b_U_51m` for this basis (`GridModelPaperEv` at the true `β₀`,
from `MaternParams.gridModel_matern_J1`; the other fields of `AssD` (`assC_unif`, `deriv_bdd`, `deriv_symbol`, ...);
`LinkOK5b` for the `(τ, a, β)` link) are not done here.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternC5bD4

open MaternC5b MLEJets.Bridge.MaternD4U GaussianLean.MaternKernel

variable {d : ℕ}

/-- The `J = 1` Matérn basis family about the reference range `a_r`: `b_j(ω; β') = (a_r + |ω|²)^{-(β'+j)}`. -/
def mB1 (ar : ℝ) : ℝ → Fin (1 + 1) → Freq d → ℝ := fun β' j ω => (ar + ‖ω‖ ^ 2) ^ (-(β' + (j : ℝ)))

/-- The direction functions `e_j ≡ 1`. -/
def mE1 : ℝ → Fin (1 + 1) → Freq d → ℝ := fun _ _ _ => 1

/-- `ℓ_j ≡ 0`. -/
def mEll1 : ℝ → Fin (1 + 1) → Freq d → ℝ := fun _ _ _ => 0

/-- The truth density of the `(τ, a, β)` jet: `f(ω) = e^{τ₀}(a₀ + |ω|²)^{-β₀}`. -/
lemma centFC_matLN_eq {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀) (ω : Freq d) :
    centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) ω = Real.exp τ₀ * (a₀ + ‖ω‖ ^ 2) ^ (-β₀) := by
  simp only [centFC, matLN, matL, matX0, nsq_ofLp]
  rw [Real.rpow_def_of_pos (base_pos ha ω), ← Real.exp_add]
  congr 1; ring

/-- `β' ↦ (a_r + |ω|²)^{-(β'+j)}` has `r`-th derivative `(-log(a_r + |ω|²))^r (a_r + |ω|²)^{-(β'+j)}`. -/
lemma iteratedDeriv_mB1 {ar : ℝ} (har : 0 < ar) (r : ℕ) (j : Fin (1 + 1)) (ω : Freq d) (β' : ℝ) :
    iteratedDeriv r (fun β'' => mB1 ar β'' j ω) β' =
      (-Real.log (ar + ‖ω‖ ^ 2)) ^ r * (ar + ‖ω‖ ^ 2) ^ (-(β' + (j : ℝ))) := by
  have e : (fun β'' => mB1 ar β'' j ω) =
      fun s => Real.exp (-Real.log (ar + ‖ω‖ ^ 2) * (j : ℝ)) * Real.exp (-Real.log (ar + ‖ω‖ ^ 2) * s) := by
    funext s
    simp only [mB1]
    rw [Real.rpow_def_of_pos (base_pos har ω), ← Real.exp_add]; congr 1; ring
  rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  rw [Real.rpow_def_of_pos (base_pos har ω)]
  rw [show Real.log (ar + ‖ω‖ ^ 2) * -(β' + (j : ℝ)) =
    -Real.log (ar + ‖ω‖ ^ 2) * (j : ℝ) + -Real.log (ar + ‖ω‖ ^ 2) * β' by ring, Real.exp_add]
  ring

/-- **`RegC2` for the `J = 1` Matérn basis and the `(τ, a, β)` truth density** (any `𝓑`, any `a_r, a₀ > 0`). -/
theorem regC2_matern_d4 {τ₀ a₀ β₀ ar : ℝ} (ha : 0 < a₀) (har : 0 < ar) (lo hi : ℝ) :
    C5b.RegC2 (mB1 (d := d) ar) mE1 (centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) lo hi where
  e_C2 _ _ _ := by
    show ContDiffOn ℝ 2 (fun _ => (1 : ℝ)) _
    exact contDiffOn_const
  b_C2 β' _ j := by
    show ContDiffOn ℝ 2 (fun ω : Freq d => (ar + ‖ω‖ ^ 2) ^ (-(β' + (j : ℝ)))) _
    exact ((contDiff_base _).rpow_const_of_ne fun ω => (base_pos har ω).ne').contDiffOn
  f_C2 := by
    have e : centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀) =
        fun ω => Real.exp τ₀ * (a₀ + ‖ω‖ ^ 2) ^ (-β₀) := by
      funext ω; exact centFC_matLN_eq ha ω
    rw [e]
    exact (contDiff_const.mul ((contDiff_base _).rpow_const_of_ne fun ω => (base_pos ha ω).ne')).contDiffOn
  dbeta_C2 β' _ r _ j := by
    have e : (fun ω : Freq d => iteratedDeriv r (fun β'' => mB1 ar β'' j ω) β') =
        fun ω => (-Real.log (ar + ‖ω‖ ^ 2)) ^ r * (ar + ‖ω‖ ^ 2) ^ (-(β' + (j : ℝ))) := by
      funext ω; exact iteratedDeriv_mB1 har r j ω β'
    rw [e]
    exact ((((contDiff_base _).log fun ω => (base_pos har ω).ne').neg.pow r).mul
      ((contDiff_base _).rpow_const_of_ne fun ω => (base_pos har ω).ne')).contDiffOn

/-- `β' ↦ b_j(ω; β')` is smooth (the `smooth_beta` field of `AssD`, any `𝓑`). -/
lemma mB1_smooth_beta {ar : ℝ} (har : 0 < ar) (lo hi : ℝ) (j : Fin (1 + 1)) (ω : Freq d) :
    ContDiffOn ℝ 3 (fun β' => mB1 ar β' j ω) (Set.Ioo lo hi) := by
  have e : (fun β'' => mB1 ar β'' j ω) =
      fun s => Real.exp (-Real.log (ar + ‖ω‖ ^ 2) * (j : ℝ)) * Real.exp (-Real.log (ar + ‖ω‖ ^ 2) * s) := by
    funext s
    simp only [mB1]
    rw [Real.rpow_def_of_pos (base_pos har ω), ← Real.exp_add]; congr 1; ring
  rw [e]
  exact (contDiff_const.mul (contDiff_const.mul contDiff_id).exp).contDiffOn

/-! ### Assumption `ass:C` for the `J = 1` basis at every `β'` -/

/-- The exponent shifts `γ = (0, 2)` of the `J = 1` basis. -/
def mG1 : Fin (1 + 1) → ℝ := fun j => 2 * ((j : ℕ) : ℝ)

/-- The triangular change of basis `T = [[1, -β'a_r], [0, 1]]`. -/
def mT1 (ar β' : ℝ) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ := !![1, -(β' * ar); 0, 1]

lemma mB1_sub_jet0 {ar β' : ℝ} (y : Freq d) (hy : y ≠ 0) :
    mB1 ar β' 0 y - ∑ i, mT1 ar β' 0 i * jetTerm (mE1 β' i) (2 * β' + mG1 i) y = mwR 2 β' ar (0 + ‖y‖ ^ 2) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, mT1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, jetTerm, mE1, mG1, mB1, mwR, mwc,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero, zero_add,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, mul_zero, one_mul, mul_one, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, div_one, MLEJets.Bridge.MaternGrid.MaternParams.sq_rpow_norm, Fin.isValue]
  ring_nf

lemma mB1_sub_jet1 {ar β' : ℝ} (y : Freq d) (hy : y ≠ 0) :
    mB1 ar β' 1 y - ∑ i, mT1 ar β' 1 i * jetTerm (mE1 β' i) (2 * β' + mG1 i) y =
      mwR 1 (β' + 1) ar (0 + ‖y‖ ^ 2) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, mT1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, jetTerm, mE1, mG1, mB1, mwR, mwc,
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ, Finset.prod_range_zero, zero_add,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, mul_zero, one_mul, mul_one, pow_zero,
    pow_one, Nat.factorial_zero, Nat.factorial_one, div_one, MLEJets.Bridge.MaternGrid.MaternParams.sq_rpow_norm, zero_mul, Fin.isValue]
  ring_nf

/-- **Assumption `ass:C` for the `J = 1` Matérn basis at every `β' ≥ 0`** (`γ = (0, 2)`, `γR = 4`): the
`AssD.assC` field of the companion for the `(τ, a, β)` jet (as `assC_bJ1`, which is the case `β' = p`). -/
theorem assC_mB1 (hd : 0 < d) {ar β' : ℝ} (har : 0 < ar) (hβ' : 0 ≤ β') :
    AssC (mB1 (d := d) ar β') (mE1 β') β' mG1 4 where
  meas j := by
    refine Continuous.measurable ?_
    exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ω => Or.inl (base_pos har ω).ne'
  bdd := ⟨ar ^ (-(β' + 0)) + ar ^ (-(β' + 1)), fun j ω => by
    have hb : 0 < mB1 (d := d) ar β' j ω := Real.rpow_pos_of_pos (base_pos har ω) _
    rw [abs_of_pos hb]
    have h0 : (0 : ℝ) < ar ^ (-(β' + 0)) := by positivity
    have h1 : (0 : ℝ) < ar ^ (-(β' + 1)) := by positivity
    have hle : mB1 (d := d) ar β' j ω ≤ ar ^ (-(β' + ((j : ℕ) : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos har (by nlinarith [norm_nonneg ω])
        (by have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    fin_cases j
    · simp only [Fin.zero_eta, Fin.val_zero, Nat.cast_zero] at hle ⊢; linarith
    · simp only [Fin.mk_one, Fin.val_one, Nat.cast_one] at hle ⊢; linarith⟩
  even j ω := by simp only [mB1, norm_neg]
  b0_asymp := by
    set a' := Real.sqrt ar
    have ha : 0 < a' := Real.sqrt_pos.2 har
    have hsq : a' ^ 2 = ar := Real.sq_sqrt har.le
    refine ⟨max (a' ^ 2) 1 ^ (-β'), (min (a' ^ 2) 1 / 2) ^ (-β'),
      Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _, fun ω => ?_⟩
    have e : mB1 (d := d) ar β' 0 ω = maternKernel β' a' (WithLp.ofLp ω) := by
      simp only [mB1, maternKernel, MaternKernel.sq_eq_norm, WithLp.toLp_ofLp, Fin.val_zero, Nat.cast_zero,
        add_zero, hsq, Fin.isValue]
    rw [e]
    have hlo := maternKernel_lo (d := d) hβ' ha (le_of_eq (abs_of_pos ha).symm)
      (le_of_eq (abs_of_pos ha)) (WithLp.ofLp ω)
    have hhi := maternKernel_hi (d := d) hβ' ha (le_of_eq (abs_of_pos ha).symm) (WithLp.ofLp ω)
    simp only [WithLp.toLp_ofLp] at hlo hhi
    exact ⟨hlo, hhi⟩
  e_cont _ := continuousOn_const
  e_even _ _ := rfl
  e_ne _ := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, one_ne_zero⟩
  e0_pos _ _ := one_pos
  expansion := by
    refine ⟨mT1 ar β', 3 * mwK 2 β' ar + 3 * mwK 1 (β' + 1) ar, fun j => ?_, fun i j h => ?_, ?_⟩
    · fin_cases j <;> simp [mT1]
    · fin_cases i <;> fin_cases j <;> simp_all [mT1, Fin.lt_def]
    intro j k hk ω hω
    have hK2 := mwK_nonneg 2 hβ' ar
    have hK1 := mwK_nonneg 1 (by linarith : (0 : ℝ) ≤ β' + 1) ar
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * β' + 4) - (k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    fin_cases j
    · have H := mwR_symbol (V := Freq d) 2 (s := β') (S := β') (A := ar) (B := 0) (R₀ := 1)
        hβ' le_rfl le_rfl (by positivity) le_rfl (by linarith) (mB1_sub_jet0) k hk ω hω
      have e : -(2 * β' + 2 * ((2 : ℕ) : ℝ)) - (k : ℝ) = -(2 * β' + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith
    · have H := mwR_symbol (V := Freq d) 1 (s := β' + 1) (S := β' + 1) (A := ar) (B := 0) (R₀ := 1)
        (by linarith) le_rfl le_rfl (by positivity) le_rfl (by linarith) (mB1_sub_jet1) k hk ω hω
      have e : -(2 * (β' + 1) + 2 * ((1 : ℕ) : ℝ)) - (k : ℝ) = -(2 * β' + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith

end MaternC5bD4

end MLEJets.Bridge
