import MLEJets.Bridge.GridCompanion5bLink
import MLEJets.Bridge.GridCompanionPilotJ
import GaussianLean.PowerTerms.LogPowerSymbols

/-!
# Companion conditions of Theorem 5(b) for the Matérn truth density (`J = 0`)

Concrete basis family `b₀(ω; β') = (a₀ + |ω|²)^{-β'}` (`mB a₀`), direction function `e₀ ≡ 1` (`mE`),
`ℓ₀ ≡ 0` (`mEll`; `∂_β b₀ = -log(a₀ + |ω|²) b₀ = {-2 log|ω| + 0} b₀ + e_{0,1}`), estimand `μ₀ = e^{τ₀}`,
`γ₀ = 0`, `γR = 2`, `𝓑 = (d/2, hi)`. The basis is normalised (`κ = 0`): `τ₀ = log μ₀`.
-/

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b

noncomputable section

namespace MLEJets.Bridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternC5b

open MLEJets.Bridge.MaternNuisD3 MLEJets.Bridge.MaternGrid GaussianLean.MaternKernel GaussianLean.Poisson

variable {d : ℕ}

/-- The Matérn basis family `b₀(ω; β') = (a + |ω|²)^{-β'}`. -/
def mB (a : ℝ) : ℝ → Fin (0 + 1) → Freq d → ℝ := fun β' _ ω => (a + ‖ω‖ ^ 2) ^ (-β')

/-- The direction function `e₀ ≡ 1`. -/
def mE : ℝ → Fin (0 + 1) → Freq d → ℝ := fun _ _ _ => 1

/-- `ℓ₀ ≡ 0`. -/
def mEll : ℝ → Fin (0 + 1) → Freq d → ℝ := fun _ _ _ => 0

lemma nsq_ofLp (ω : Freq d) : nsq (WithLp.ofLp ω) = ‖ω‖ ^ 2 := by
  have := MaternKernel.sq_eq_norm (d := d) (WithLp.ofLp ω)
  simp only [WithLp.toLp_ofLp] at this
  exact this

lemma base_pos {a : ℝ} (ha : 0 < a) (ω : Freq d) : 0 < a + ‖ω‖ ^ 2 := by positivity

lemma contDiff_base (a : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (fun ω : Freq d => a + ‖ω‖ ^ 2) :=
  contDiff_const.add (contDiff_norm_sq ℝ)

/-- The truth density is `e^{τ₀} b₀(·; β₀)`. -/
lemma centFC_nL_eq {τ₀ β₀ : ℝ} (η0 : P3Vec 1) (ha : 0 < η0.ofLp 0) (ω : Freq d) :
    centFC (nL (d := d)) η0 (nX0 τ₀ β₀) ω = Real.exp τ₀ * mB (η0.ofLp 0) β₀ 0 ω := by
  simp only [centFC, nL, nX0, mB, nsq_ofLp]
  rw [Real.rpow_def_of_pos (base_pos ha ω), ← Real.exp_add]
  congr 1; ring

/-- `β' ↦ (a + |ω|²)^{-β'}` has `r`-th derivative `(-log(a + |ω|²))^r (a + |ω|²)^{-β'}`. -/
lemma iteratedDeriv_mB {a : ℝ} (ha : 0 < a) (r : ℕ) (ω : Freq d) (β' : ℝ) :
    iteratedDeriv r (fun β'' => mB a β'' 0 ω) β' =
      (-Real.log (a + ‖ω‖ ^ 2)) ^ r * (a + ‖ω‖ ^ 2) ^ (-β') := by
  have e : (fun β'' => mB a β'' 0 ω) = fun s => Real.exp (-Real.log (a + ‖ω‖ ^ 2) * s) := by
    funext s
    simp only [mB]
    rw [Real.rpow_def_of_pos (base_pos ha ω)]; congr 1; ring
  rw [e, iteratedDeriv_exp_const_mul]
  dsimp only
  rw [Real.rpow_def_of_pos (base_pos ha ω)]; congr 2; ring

/-! ### `RegC2` -/

/-- **`RegC2` for the Matérn basis family and truth density** (any `𝓑`). -/
theorem regC2_matern {τ₀ β₀ : ℝ} (η0 : P3Vec 1) (ha : 0 < η0.ofLp 0) (lo hi : ℝ) :
    C5b.RegC2 (mB (d := d) (η0.ofLp 0)) mE (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) lo hi where
  e_C2 _ _ _ := by
    show ContDiffOn ℝ 2 (fun _ => (1 : ℝ)) _
    exact contDiffOn_const
  b_C2 β' _ j := by
    show ContDiffOn ℝ 2 (fun ω : Freq d => (η0.ofLp 0 + ‖ω‖ ^ 2) ^ (-β')) _
    exact ((contDiff_base _).rpow_const_of_ne fun ω => (base_pos ha ω).ne').contDiffOn
  f_C2 := by
    have e : centFC (nL (d := d)) η0 (nX0 τ₀ β₀) =
        fun ω => Real.exp τ₀ * (η0.ofLp 0 + ‖ω‖ ^ 2) ^ (-β₀) := by
      funext ω; rw [centFC_nL_eq η0 ha]; rfl
    rw [e]
    exact (contDiff_const.mul ((contDiff_base _).rpow_const_of_ne fun ω => (base_pos ha ω).ne')).contDiffOn
  dbeta_C2 β' _ r _ j := by
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    have e : (fun ω : Freq d => iteratedDeriv r (fun β'' => mB (η0.ofLp 0) β'' 0 ω) β') =
        fun ω => (-Real.log (η0.ofLp 0 + ‖ω‖ ^ 2)) ^ r * (η0.ofLp 0 + ‖ω‖ ^ 2) ^ (-β') := by
      funext ω; exact iteratedDeriv_mB ha r ω β'
    rw [e]
    exact ((((contDiff_base _).log fun ω => (base_pos ha ω).ne').neg.pow r).mul
      ((contDiff_base _).rpow_const_of_ne fun ω => (base_pos ha ω).ne')).contDiffOn


/-! ### `GridModelPaper` at the true `β₀` (reusing `slM_companion_model`) -/

section model

variable {τ₀ β₀ : ℝ} {c η0 : P3Vec 1} {ρ ρ' : ℝ}
  (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0)
  (hη0 : η0 ∈ Metric.closedBall c ρ) (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin d → ℤ))
  (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (hm : ∀ n, Function.Injective (m n))

lemma slP_pw : (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).pw = β₀ := by
  show β₀ - d / 2 + d / 2 = β₀; ring

lemma slP_bM : (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).bM = mB (η0.ofLp 0) β₀ := by
  funext j ω
  rw [MaternParams.bM_eq, slP_pw]
  have e : (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).α0 ^ 2 = η0.ofLp 0 := by
    show (sqrtPt η0).ofLp 0 ^ 2 = _
    simp [sqrtPt, Real.sq_sqrt (pos_of_mem_H hρ hc hη0).le]
  rw [e]; rfl

lemma slP_μM : (slP (τ₀ := τ₀) hβ hρ hc hη0 N h m hh hh1 hm).μM = fun _ => Real.exp τ₀ := by
  funext j
  show Real.exp ((slOf (nX0 τ₀ β₀)).ofLp 0) = _
  rw [slOf_nX0_coord]

lemma slM_fC_eq : (slM (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm).fC = centFC (nL (d := d)) η0 (nX0 τ₀ β₀) := by
  rw [slM_fC]
  funext ω
  rw [MaternParams.fC_eq, slP_μM, slP_bM, centFC_nL_eq η0 (pos_of_mem_H hρ hc hη0)]

include hd3 hβ hρ hc hη0 hh hh1 hm in
/-- **`GridModelPaper` at the true `β₀`** for the Matérn truth density `e^{τ₀}(a₀ + |ω|²)^{-β₀}` with the basis
`mB a₀ β₀`, on the grid design `gridDes`, `1 ≤ d ≤ 3` (from `slM_companion_model`). -/
theorem gridModel_mB (hd : 1 ≤ d) (htend : Tendsto h atTop (𝓝 0)) {Dd : Set (Freq d)}
    (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {L K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) :
    GridModelPaper (C5b.withBasis (gridDes h N m L K₀ cc χ (mB (η0.ofLp 0) β₀)) (mB (η0.ofLp 0) β₀))
      (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) (fun _ => Real.exp τ₀) (mE β₀) β₀ (fun _ => 0) 2 := by
  have M := slM_companion_model (τ₀ := τ₀) hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hL hK₀ hc0 hc1 hχs
    hχc hcube hχD hχ0
  rw [slP_bM, slM_fC_eq, slP_μM, slP_pw] at M
  exact M

end model

/-! ### `AssD`: the fields proved here -/

section assD

variable {c η0 : P3Vec 1} {ρ ρ' : ℝ}

/-- Assumption 3 for `b₀(·; β')`, every `β' > d/2` (from `assC_bM` for the slice parameters at `β'`). -/
theorem assC_mB (hd : 0 < d) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) {β' : ℝ}
    (hβ' : (d : ℝ) < 2 * β') : AssC (mB (d := d) (η0.ofLp 0) β') (mE β') β' (fun _ => 0) 2 := by
  have H := (slP (τ₀ := 0) hβ' hρ hc hη0 (fun _ => 0) (fun _ => 1) (fun _ => Fin.elim0) (fun _ => one_pos)
    (fun _ => le_rfl) (fun _ a => Fin.elim0 a)).assC_bM hd
  have e1 := slP_bM (τ₀ := 0) hβ' hρ hc hη0 (fun _ => 0) (fun _ => 1) (fun _ => Fin.elim0) (fun _ => one_pos)
    (fun _ => le_rfl) (fun _ a => Fin.elim0 a)
  have e2 := slP_pw (τ₀ := 0) hβ' hρ hc hη0 (fun _ => 0) (fun _ => 1) (fun _ => Fin.elim0) (fun _ => one_pos)
    (fun _ => le_rfl) (fun _ a => Fin.elim0 a)
  rw [e1, e2] at H
  exact H

lemma dirExt_mEll (β' : ℝ) (j : Fin (0 + 1)) : C5b.dirExt (mEll (d := d) β' j) = fun _ => 0 := rfl

lemma ell_C2_mB (β' : ℝ) (j : Fin (0 + 1)) :
    ContDiffOn ℝ 2 (C5b.dirExt (mEll (d := d) β' j)) {ω | ω ≠ 0} := by
  rw [dirExt_mEll]; exact contDiffOn_const

lemma ell_unif_mB (β' : ℝ) (j : Fin (0 + 1)) (a : ℕ) (y : Freq d) :
    ‖iteratedFDeriv ℝ a (C5b.dirExt (mEll (d := d) β' j)) y‖ ≤ 0 := by
  rw [dirExt_mEll]
  rcases a with _ | a
  · rw [norm_iteratedFDeriv_zero]; simp
  · rw [iteratedFDeriv_succ_const]; simp

lemma smooth_beta_mB {a : ℝ} (ha : 0 < a) (j : Fin (0 + 1)) (ω : Freq d) (lo hi : ℝ) :
    ContDiffOn ℝ 3 (fun β' => mB a β' j ω) (Set.Ioo lo hi) :=
  (contDiff_const.rpow contDiff_neg fun _ => (base_pos ha ω).ne').contDiffOn


/-- The slice Matérn parameters at smoothness `β'` (dummy design). -/
noncomputable abbrev Pβ (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) {β' : ℝ}
    (hβ' : (d : ℝ) < 2 * β') : MaternParams d :=
  slP (τ₀ := 0) hβ' hρ hc hη0 (fun _ => 0) (fun _ => 1) (fun _ => Fin.elim0) (fun _ => one_pos)
    (fun _ => le_rfl) (fun _ a => Fin.elim0 a)

lemma Pβ_bM (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) {β' : ℝ}
    (hβ' : (d : ℝ) < 2 * β') : (Pβ hρ hc hη0 hβ').bM = mB (η0.ofLp 0) β' :=
  slP_bM (τ₀ := 0) hβ' hρ hc hη0 _ _ _ _ _ _

lemma Pβ_pw (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) {β' : ℝ}
    (hβ' : (d : ℝ) < 2 * β') : (Pβ hρ hc hη0 hβ').pw = β' :=
  slP_pw (τ₀ := 0) hβ' hρ hc hη0 _ _ _ _ _ _

lemma Pβ_α0 (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) {β' : ℝ}
    (hβ' : (d : ℝ) < 2 * β') : (Pβ hρ hc hη0 hβ').α0 ^ 2 = η0.ofLp 0 := by
  show (sqrtPt η0).ofLp 0 ^ 2 = _
  simp [sqrtPt, Real.sq_sqrt (pos_of_mem_H hρ hc hη0).le]

/-- **`AssD.assC_unif` for the Matérn basis**: the constants of Assumption 3 are uniform for `β' ∈ (d/2, hi)`
(the remainder constant is the library `3 mwK(1, hi, a₀)` of `mwR_symbol`, monotone in the exponent). -/
theorem assC_unif_mB (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ M c₁ c₂ C : ℝ, 0 < c₁ ∧ ∀ β' ∈ K,
      (∀ j ω, |mB (d := d) (η0.ofLp 0) β' j ω| ≤ M) ∧
      (∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β')) ≤ mB (d := d) (η0.ofLp 0) β' 0 ω ∧
        mB (d := d) (η0.ofLp 0) β' 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β'))) ∧
      (∀ i, ∀ y ∈ Metric.sphere (0 : Freq d) 1, |mE β' i y| ≤ M) ∧
      (∀ y ∈ Metric.sphere (0 : Freq d) 1, c₁ ≤ mE β' 0 y) ∧
      ∃ T : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ, (∀ j, T j j = 1) ∧ (∀ i j, i < j → T j i = 0) ∧
        ∀ j, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
          ‖iteratedFDeriv ℝ k (fun ω => mB (d := d) (η0.ofLp 0) β' j ω -
            ∑ i, T j i * jetTerm (mE β' i) (2 * β' + (fun _ => (0 : ℝ)) i) ω) ω‖ ≤
            C * ‖ω‖ ^ (-(2 * β' + 2) - k) := by
  intro K hK _
  have ha : 0 < η0.ofLp 0 := pos_of_mem_H hρ hc hη0
  set a := η0.ofLp 0 with ha_def
  refine ⟨max 1 (a ^ (-hi)), max a 1 ^ (-hi), (min a 1 / 2) ^ (-hi), 3 * GaussianLean.mwK 1 hi a,
    Real.rpow_pos_of_pos (by positivity) _, fun β' hβ' => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hβd : (d : ℝ) < 2 * β' := by linarith
  have hβ0 : 0 ≤ β' := by linarith
  refine ⟨fun j ω => ?_, fun ω => ?_, fun i y _ => ?_, fun y _ => ?_, 1, fun j => Matrix.one_apply_eq j,
    fun i j h => ?_, fun j k hk ω hω => ?_⟩
  · show |(a + ‖ω‖ ^ 2) ^ (-β')| ≤ _
    have hx := base_pos ha ω
    rw [abs_of_pos (Real.rpow_pos_of_pos hx _)]
    by_cases h1x : 1 ≤ a + ‖ω‖ ^ 2
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)).trans (le_max_left _ _)
    · push Not at h1x
      refine (Real.rpow_le_rpow_of_exponent_ge hx h1x.le (by linarith : -hi ≤ -β')).trans ?_
      refine (Real.rpow_le_rpow_of_nonpos ha (by nlinarith [norm_nonneg ω]) (by linarith)).trans
        (le_max_right _ _)
  · have lo := (Pβ hρ hc hη0 hβd).bM_lo 0 ω
    have hi' := (Pβ hρ hc hη0 hβd).bM_hi 0 ω
    rw [Pβ_bM, Pβ_pw, Pβ_α0] at lo hi'
    have ht : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β')) := Real.rpow_nonneg (by positivity) _
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ ht) lo
      exact Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (by linarith)
    · refine hi'.trans (mul_le_mul_of_nonneg_right ?_ ht)
      have hm0 : 0 < min a 1 / 2 := by positivity
      exact Real.rpow_le_rpow_of_exponent_ge hm0 (by linarith [min_le_right a 1]) (by linarith)
  · show |(1 : ℝ)| ≤ _
    rw [abs_one]; exact le_max_left _ _
  · show _ ≤ (1 : ℝ)
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith)
  · exact absurd h (by rw [Fin.lt_def]; have := i.isLt; have := j.isLt; omega)
  · have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst hj
    have hF : ∀ y : Freq d, y ≠ 0 →
        (fun ω => mB (d := d) a β' 0 ω - ∑ i, (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 i *
          jetTerm (mE β' i) (2 * β' + (fun _ => (0 : ℝ)) i) ω) y = GaussianLean.mwR 1 β' a (0 + ‖y‖ ^ 2) := by
      intro y hy
      have := (Pβ hρ hc hη0 hβd).bM_sub_jet y hy
      rw [Pβ_bM, Pβ_pw, Pβ_α0] at this
      exact this
    have H := GaussianLean.mwR_symbol (V := Freq d) 1 (s := β') (S := hi) (A := a) (B := 0) (R₀ := 1)
      hβ0 h2.le le_rfl (by linarith) le_rfl (by linarith) hF k hk ω hω
    convert H using 3
    push_cast; ring


/-- `|log x|^r x^{-β'} ≤ 343` for `x ≥ 1`, `r ≤ 3`, `β' ≥ 1/2`. -/
lemma abs_log_pow_mul_rpow_le {x β' : ℝ} (hx : 1 ≤ x) (hβ : 1 / 2 ≤ β') {r : ℕ} (hr : r ≤ 3) :
    |Real.log x| ^ r * x ^ (-β') ≤ 343 := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [abs_of_nonneg hl0]
  have hs : 1 ≤ x ^ ((1 : ℝ) / 6) := Real.one_le_rpow hx (by norm_num)
  have hl : Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
    have := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 6 by norm_num)
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  have h1 : Real.log x ^ r ≤ (1 + Real.log x) ^ 3 :=
    (pow_le_pow_left₀ hl0 (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr)
  have h2 : (1 + Real.log x) ^ 3 ≤ (7 * x ^ ((1 : ℝ) / 6)) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h3 : (7 * x ^ ((1 : ℝ) / 6)) ^ 3 = 343 * x ^ ((1 : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 6)), ← Real.rpow_mul hx0.le]; norm_num
  have h4 : x ^ (-β') ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h5 : x ^ ((1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hp : 0 ≤ x ^ (-β') := Real.rpow_nonneg hx0.le _
  calc Real.log x ^ r * x ^ (-β') ≤ 343 * x ^ ((1 : ℝ) / 2) * x ^ (-β') :=
        mul_le_mul_of_nonneg_right (h1.trans (h2.trans h3.le)) hp
    _ ≤ 343 * x ^ ((1 : ℝ) / 2) * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 343 := by rw [mul_assoc, h5, mul_one]

/-- **`AssD.deriv_bdd` for the Matérn basis** (`d ≥ 1`): `|∂^r_β b₀(ω; β')| ≤ C`, `r ≤ 3`, `β' ∈ (d/2, hi)`. -/
theorem deriv_bdd_mB (hd : 0 < d) {a : ℝ} (ha : 0 < a) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ j ω,
      |iteratedDeriv r (fun β'' => mB (d := d) a β'' j ω) β'| ≤ C := by
  intro K hK _
  refine ⟨343 + (1 + |Real.log a|) ^ 3 * max 1 (a ^ (-hi)), fun β' hβ' r hr j ω => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ : 1 / 2 ≤ β' := by linarith
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst hj
  rw [iteratedDeriv_mB ha]
  set g := a + ‖ω‖ ^ 2 with hg
  have hg0 : 0 < g := base_pos ha ω
  have hag : a ≤ g := by nlinarith [norm_nonneg ω]
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hg0 _)]
  have hM : 0 ≤ (1 + |Real.log a|) ^ 3 * max 1 (a ^ (-hi)) := by positivity
  by_cases h1g : 1 ≤ g
  · linarith [abs_log_pow_mul_rpow_le h1g hβ hr]
  · push Not at h1g
    have hl : |Real.log g| ≤ |Real.log a| := by
      rw [abs_of_nonpos (Real.log_nonpos hg0.le h1g.le),
        abs_of_nonpos (Real.log_nonpos ha.le (hag.trans h1g.le))]
      linarith [Real.log_le_log ha hag]
    have hp1 : |Real.log g| ^ r ≤ (1 + |Real.log a|) ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) r).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log a)]) hr)
    have hp2 : g ^ (-β') ≤ max 1 (a ^ (-hi)) :=
      (Real.rpow_le_rpow_of_exponent_ge hg0 h1g.le (by linarith : -hi ≤ -β')).trans
        ((Real.rpow_le_rpow_of_nonpos ha hag (by linarith)).trans (le_max_right _ _))
    have := mul_le_mul hp1 hp2 (Real.rpow_nonneg hg0.le _) (by positivity)
    linarith


/-- **`AssD.deriv_symbol` for the Matérn basis** (library `mw_logpow_symbol`, uniform for `0 ≤ β' ≤ hi`). -/
theorem deriv_symbol_mB {a : ℝ} (ha : 0 < a) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ k ≤ 2, ∀ j,
      ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k (fun ω => iteratedDeriv r (fun β'' => mB (d := d) a β'' j ω) β') ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + (fun _ => (0 : ℝ)) j) - k) * (1 + Real.log ‖ω‖) ^ r := by
  intro K hK _
  refine ⟨3 * (4 * (91 * (Real.log (a + 1) + 2) ^ 3) * GaussianLean.mwK 0 hi a),
    fun β' hβ' r hr k hk j ω hω => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hβ0 : 0 ≤ β' := by linarith
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst hj
  have H := GaussianLean.mw_logpow_symbol (V := Freq d) ha hβ0 h2.le r
    (F := fun ω => iteratedDeriv r (fun β'' => mB (d := d) a β'' 0 ω) β')
    (fun y _ => iteratedDeriv_mB ha r y β') k hk ω hω
  have e0 : -(2 * β' + (fun _ : Fin (0 + 1) => (0 : ℝ)) 0) - (k : ℝ) = -(2 * β') - k := by simp
  rw [e0]
  refine H.trans ?_
  have hK0 : 0 ≤ GaussianLean.mwK 0 hi a := GaussianLean.mwK_nonneg 0 (by linarith) a
  have hL1 : 1 ≤ Real.log (a + 1) + 2 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ a + 1)]
  have hr' : ((r : ℝ)) ≤ 3 := by exact_mod_cast hr
  have hc : (1 + 10 * (r : ℝ) ^ 2) * (Real.log (a + 1) + 2) ^ r ≤ 91 * (Real.log (a + 1) + 2) ^ 3 := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    apply mul_le_mul (by nlinarith) (pow_le_pow_right₀ hL1 hr) (by positivity) (by norm_num)
  have hw : 0 ≤ ‖ω‖ ^ (-(2 * β') - (k : ℝ)) * (1 + Real.log ‖ω‖) ^ r := by
    have := Real.log_nonneg hω
    positivity
  rw [mul_assoc, mul_assoc (3 * _)]
  refine mul_le_mul_of_nonneg_right ?_ hw
  gcongr

/-- **`AssD.log_expansion` for the Matérn basis** (`ℓ₀ = 0`; library `mw_ejone_symbol`). -/
theorem log_expansion_mB {a : ℝ} (ha : 0 < a) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ k ≤ 2, ∀ j,
      ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k (fun ω => deriv (fun β'' => mB (d := d) a β'' j ω) β' -
            (-2 * Real.log ‖ω‖ + C5b.dirExt (mEll β' j) ω) * mB (d := d) a β' j ω) ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + (fun _ => (0 : ℝ)) j) - 2 - k) * (1 + Real.log ‖ω‖) := by
  intro K hK _
  refine ⟨3 * (4 * (6 * a) * GaussianLean.mwK 0 hi a), fun β' hβ' k hk j ω hω => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hβ0 : 0 ≤ β' := by linarith
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst hj
  have hF : ∀ y : Freq d, y ≠ 0 →
      (fun ω => deriv (fun β'' => mB (d := d) a β'' 0 ω) β' -
        (-2 * Real.log ‖ω‖ + C5b.dirExt (mEll β' 0) ω) * mB (d := d) a β' 0 ω) y =
      (-Real.log (a + ‖y‖ ^ 2) + 2 * Real.log ‖y‖) * (a + ‖y‖ ^ 2) ^ (-β') := by
    intro y _
    have e := iteratedDeriv_mB ha 1 y β'
    rw [iteratedDeriv_one] at e
    show deriv (fun β'' => mB (d := d) a β'' 0 y) β' -
      (-2 * Real.log ‖y‖ + C5b.dirExt (mEll β' 0) y) * mB (d := d) a β' 0 y = _
    rw [e, dirExt_mEll]
    simp only [pow_one, mB]
    ring
  have H := GaussianLean.mw_ejone_symbol (V := Freq d) ha hβ0 h2.le hF k hk ω hω
  have hK0 : 0 ≤ GaussianLean.mwK 0 hi a := GaussianLean.mwK_nonneg 0 (by linarith) a
  have hl : 1 ≤ 1 + Real.log ‖ω‖ := by linarith [Real.log_nonneg hω]
  refine H.trans ?_
  simp only [add_zero]
  have : 0 ≤ 3 * (4 * (6 * a) * GaussianLean.mwK 0 hi a) * ‖ω‖ ^ (-(2 * β') - 2 - (k : ℝ)) := by positivity
  nlinarith

/-- **`AssD` (Assumption 4) for the Matérn basis family** `b₀(·; β') = (a₀ + |ω|²)^{-β'}` on `𝓑 = (d/2, hi)`,
`e₀ ≡ 1`, `ℓ₀ ≡ 0`, `γ₀ = 0`, `γR = 2`, any `hi > β₀`, `d ≥ 1`. -/
theorem assD_mB (hd : 0 < d) (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) {β₀ hi : ℝ}
    (hβ : (d : ℝ) < 2 * β₀) (hhi : β₀ < hi) :
    C5b.AssD (mB (d := d) (η0.ofLp 0)) mE mEll ((d : ℝ) / 2) hi β₀ (fun _ => 0) 2 where
  mem := ⟨by linarith, hhi⟩
  assC β' hβ' := assC_mB hd hρ hc hη0 (by linarith [hβ'.1])
  assC_unif := assC_unif_mB hρ hc hη0
  ell_C2 β' _ j := ell_C2_mB β' j
  ell_even _ _ _ := rfl
  ell_unif K _ _ := ⟨0, fun β' _ j a _ y _ => ell_unif_mB β' j a y⟩
  smooth_beta j ω := smooth_beta_mB (pos_of_mem_H hρ hc hη0) j ω _ _
  deriv_bdd := deriv_bdd_mB hd (pos_of_mem_H hρ hc hη0)
  deriv_symbol := deriv_symbol_mB (pos_of_mem_H hρ hc hη0)
  log_expansion := log_expansion_mB (pos_of_mem_H hρ hc hη0)

end assD

/-! ### The Matérn corollary with `RegC2`, `GridModelPaper`, `μ₀ > 0`, `τ₀ = log μ₀ + κ(β₀)` discharged -/

section corollary

open GaussianLean.L2Compression GaussianLean.Poisson

local notation "EE" => EuclideanSpace ℝ (Fin d)

variable {τ₀ β₀ : ℝ} {c η0 ηs : P3Vec 1} {ρ ρ' : ℝ}

/-- **Main-text `thm:grid`(c)(b), Matérn `(τ, β)` jet, companion pilot, concrete basis**: the corollary
`grid_paper_F_unknown_companion5b_matern` with the basis family `b₀(·; β') = (a₀ + |ω|²)^{-β'}` (`a₀ = η₀`),
`e₀ ≡ 1`, `ℓ₀ ≡ 0`, `μ₀ = e^{τ₀}`, `κ = 0`, `γ₀ = 0`, `γR = 2`, `𝓑 = (d/2, hi)`; `RegC2`, `GridModelPaper` at `β₀`,
`AssD`, `μ₀ > 0`, `τ₀ = log μ₀ + κ(β₀)` and the Lipschitz property of `κ` are discharged (the taper `χ` is any
smooth compactly supported `χ` in `D` and in a cube of side `Lc`, `χ(0) ≠ 0`). Remaining: `Thm5b'`, the atoms `A`
and the tuning range of `η`. -/
theorem grid_paper_F_unknown_companion5b_matern_mB (hd : 1 ≤ d) (hd3 : d ≤ 3) (hβ : (d : ℝ) < 2 * β₀)
    (hρ : ρ < ρ') (hc : ρ' < c.ofLp 0) (hη0 : η0 ∈ Metric.closedBall c ρ) (hηs : ηs ∈ Metric.closedBall c ρ)
    (N : ℕ → ℕ) (noise : Option (Fin (0 + 2))) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set EE} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (A : P3Atoms (0 + 2) 1 (centNuisCov (nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0) (nU_isOpen β₀) (nU_convex β₀)
      (nX0_mem τ₀ β₀) N (centDelta Dd (nL ηs) (nX0 τ₀ β₀) h) noise h m
      (centDelta_pos ((nassHS (τ₀ := τ₀) hd3 hβ hρ hc hη0).F ηs hηs) hd hh hh1 hDd0
        (nhG_seq hd (pos_of_mem_H hρ hc hηs) hβ hDd0 hh hh1 htend)) hh hh1 hm).toCovData.N)
    {Lc K₀ cc : ℝ} {χ : Freq d → ℝ} (hL : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) {hi : ℝ}
    (h5 : C5b.Thm5b' (gridDes h N m Lc K₀ cc χ (mB (η0.ofLp 0) β₀)) (mB (η0.ofLp 0)) mE mEll
      (centFC (nL (d := d)) η0 (nX0 τ₀ β₀)) (fun _ => Real.exp τ₀) β₀ (fun _ => 0) 2 ((d : ℝ) / 2) hi)
    (hhi : β₀ < hi)
    {η : ℝ} (hη1 : (d : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - d / (4 * min (C5b.gam1 (fun _ : Fin (0 + 1) => (0 : ℝ)) 2) 2))) :
    type_of% (fun Ihat T =>
      grid_paper_F_unknown_companion5b_matern hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm htend hDm hDd hDd0
        hDf hgrid A h5 (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (gridModel_mB hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hL hK₀ hc0 hc1 hχs hχc hcube hχD hχ0)
        (assD_mB (by omega) hρ hc hη0 hβ hhi) hη1 hη2 (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩ Ihat T) :=
  fun Ihat T =>
    grid_paper_F_unknown_companion5b_matern hd hd3 hβ hρ hc hη0 hηs N noise h m hh hh1 hm htend hDm hDd hDd0
        hDf hgrid A h5 (regC2_matern η0 (pos_of_mem_H hρ hc hη0) _ _)
        (gridModel_mB hd3 hβ hρ hc hη0 N h m hh hh1 hm hd htend hgrid hL hK₀ hc0 hc1 hχs hχc hcube hχD hχ0)
        (assD_mB (by omega) hρ hc hη0 hβ hhi) hη1 hη2 (Real.exp_pos τ₀) (κ := fun _ => 0) (by simp)
        ⟨0, 1, one_pos, fun _ _ => by simp⟩ Ihat T

end corollary

end MaternC5b

end MLEJets.Bridge
