import MLEJets.Bridge.CorMaternC5bD4Reg_52a

/-!
# `cor:matern`(b), `d = 4`, `ν` unknown, 5(b) pilot: Assumption `ass:D` for the `J = 1` Matérn basis

Gap R3, piece (ii): Assumption 4 (`C5b.AssD`) for the `J = 1`, `β`-dependent basis family
`b_j(ω; β') = (a_r + |ω|²)^{-(β'+j)}`, `j = 0, 1` (`MaternC5bD4.mB1`), `e_j ≡ 1`, `ℓ_j ≡ 0`, `γ = (0, 2)`, `γR = 4`,
on `𝓑 = (d/2, hi)`, any `hi > β₀ > d/2`, any reference range `a_r > 0`, `d ≥ 1`.

* `assC_unif_mB1_52k`: the constants of `ass:C` are uniform on compacts of `𝓑` (`T = [[1, -β'a_r], [0, 1]]`, the
  remainder constant `3mwK(2, hi, a_r) + 3mwK(1, hi+1, a_r)` of `mwR_symbol`).
* `deriv_bdd_mB1_52k`, `deriv_symbol_mB1_52k`, `log_expansion_mB1_52k`: the `β`-derivative bounds (library
  `mw_logpow_symbol`, `mw_ejone_symbol`, exponent `β' + j`).
* **`assD_mB1_52k`**: `C5b.AssD (mB1 a_r) mE1 mEll1 (d/2) hi β₀ mG1 4`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MaternC5bD4R52k

open MaternC5b MaternC5bD4 GaussianLean.MaternKernel

variable {d : ℕ}

lemma mB1_apply {ar β' : ℝ} (j : Fin (1 + 1)) (ω : Freq d) :
    mB1 (d := d) ar β' j ω = (ar + ‖ω‖ ^ 2) ^ (-(β' + ((j : ℕ) : ℝ))) := rfl

lemma dirExt_mEll1 (β' : ℝ) (j : Fin (1 + 1)) : C5b.dirExt (mEll1 (d := d) β' j) = fun _ => 0 := rfl

/-- `g^{-s} ≤ max 1 (a^{-S})` for `g ≥ a > 0`, `0 ≤ s ≤ S`. -/
lemma rpow_neg_le_max {a g s S : ℝ} (ha : 0 < a) (hag : a ≤ g) (hs : 0 ≤ s) (hS : s ≤ S) :
    g ^ (-s) ≤ max 1 (a ^ (-S)) := by
  have hg0 : 0 < g := lt_of_lt_of_le ha hag
  by_cases h1g : 1 ≤ g
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h1g (by linarith)).trans (le_max_left _ _)
  · push Not at h1g
    exact (Real.rpow_le_rpow_of_exponent_ge hg0 h1g.le (by linarith : -S ≤ -s)).trans
      ((Real.rpow_le_rpow_of_nonpos ha hag (by linarith)).trans (le_max_right _ _))

lemma j_cast_le_one (j : Fin (1 + 1)) : ((j : ℕ) : ℝ) ≤ 1 := by
  have : (j : ℕ) ≤ 1 := Nat.lt_succ_iff.1 j.isLt
  exact_mod_cast this

/-- **`AssD.assC_unif` for the `J = 1` basis**: uniform constants of `ass:C` on compacts of `(d/2, hi)`. -/
theorem assC_unif_mB1_52k {ar : ℝ} (har : 0 < ar) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ M c₁ c₂ C : ℝ, 0 < c₁ ∧ ∀ β' ∈ K,
      (∀ j ω, |mB1 (d := d) ar β' j ω| ≤ M) ∧
      (∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β')) ≤ mB1 (d := d) ar β' 0 ω ∧
        mB1 (d := d) ar β' 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β'))) ∧
      (∀ i, ∀ y ∈ Metric.sphere (0 : Freq d) 1, |mE1 β' i y| ≤ M) ∧
      (∀ y ∈ Metric.sphere (0 : Freq d) 1, c₁ ≤ mE1 β' 0 y) ∧
      ∃ T : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ, (∀ j, T j j = 1) ∧ (∀ i j, i < j → T j i = 0) ∧
        ∀ j, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
          ‖iteratedFDeriv ℝ k (fun ω => mB1 (d := d) ar β' j ω -
            ∑ i, T j i * jetTerm (mE1 β' i) (2 * β' + mG1 i) ω) ω‖ ≤
            C * ‖ω‖ ^ (-(2 * β' + 4) - k) := by
  intro K hK _
  set a' := Real.sqrt ar
  have ha' : 0 < a' := Real.sqrt_pos.2 har
  have hsq : a' ^ 2 = ar := Real.sq_sqrt har.le
  refine ⟨max 1 (ar ^ (-(hi + 1))), max ar 1 ^ (-hi), (min ar 1 / 2) ^ (-hi),
    3 * mwK 2 hi ar + 3 * mwK 1 (hi + 1) ar, Real.rpow_pos_of_pos (by positivity) _, fun β' hβ' => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hβ0 : 0 ≤ β' := by linarith
  refine ⟨fun j ω => ?_, fun ω => ?_, fun i y _ => ?_, fun y _ => ?_, mT1 ar β', fun j => ?_,
    fun i j h => ?_, fun j k hk ω hω => ?_⟩
  · rw [mB1_apply]
    have hx := base_pos har ω
    rw [abs_of_pos (Real.rpow_pos_of_pos hx _)]
    have := j_cast_le_one j
    exact rpow_neg_le_max har (by nlinarith [norm_nonneg ω]) (by positivity) (by linarith)
  · have e : mB1 (d := d) ar β' 0 ω = maternKernel β' a' (WithLp.ofLp ω) := by
      simp only [mB1, maternKernel, MaternKernel.sq_eq_norm, WithLp.toLp_ofLp, Fin.val_zero, Nat.cast_zero,
        add_zero, hsq, Fin.isValue]
    rw [e]
    have hlo := maternKernel_lo (d := d) hβ0 ha' (le_of_eq (abs_of_pos ha').symm)
      (le_of_eq (abs_of_pos ha')) (WithLp.ofLp ω)
    have hhi := maternKernel_hi (d := d) hβ0 ha' (le_of_eq (abs_of_pos ha').symm) (WithLp.ofLp ω)
    simp only [WithLp.toLp_ofLp, hsq] at hlo hhi
    have ht : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β')) := Real.rpow_nonneg (by positivity) _
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ ht) hlo
      exact Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (by linarith)
    · refine hhi.trans (mul_le_mul_of_nonneg_right ?_ ht)
      have hm0 : 0 < min ar 1 / 2 := by positivity
      exact Real.rpow_le_rpow_of_exponent_ge hm0 (by linarith [min_le_right ar 1]) (by linarith)
  · show |(1 : ℝ)| ≤ _
    rw [abs_one]; exact le_max_left _ _
  · show _ ≤ (1 : ℝ)
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by linarith)
  · fin_cases j <;> simp [mT1]
  · fin_cases i <;> fin_cases j <;> simp_all [mT1, Fin.lt_def]
  · have hK2 := mwK_nonneg 2 (by linarith : (0 : ℝ) ≤ hi) ar
    have hK1 := mwK_nonneg 1 (by linarith : (0 : ℝ) ≤ hi + 1) ar
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * β' + 4) - (k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    fin_cases j
    · have H := mwR_symbol (V := Freq d) 2 (s := β') (S := hi) (A := ar) (B := 0) (R₀ := 1)
        hβ0 h2.le le_rfl (by positivity) le_rfl (by linarith) (mB1_sub_jet0) k hk ω hω
      have e : -(2 * β' + 2 * ((2 : ℕ) : ℝ)) - (k : ℝ) = -(2 * β' + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith
    · have H := mwR_symbol (V := Freq d) 1 (s := β' + 1) (S := hi + 1) (A := ar) (B := 0) (R₀ := 1)
        (by linarith) (by linarith) le_rfl (by positivity) le_rfl (by linarith) (mB1_sub_jet1) k hk ω hω
      have e : -(2 * (β' + 1) + 2 * ((1 : ℕ) : ℝ)) - (k : ℝ) = -(2 * β' + 4) - k := by push_cast; ring
      rw [e] at H
      refine H.trans ?_
      nlinarith

/-- **`AssD.deriv_bdd` for the `J = 1` basis** (`d ≥ 1`). -/
theorem deriv_bdd_mB1_52k (hd : 0 < d) {ar : ℝ} (har : 0 < ar) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ j ω,
      |iteratedDeriv r (fun β'' => mB1 (d := d) ar β'' j ω) β'| ≤ C := by
  intro K hK _
  refine ⟨343 + (1 + |Real.log ar|) ^ 3 * max 1 (ar ^ (-(hi + 1))), fun β' hβ' r hr j ω => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj1 := j_cast_le_one j
  have hβ : 1 / 2 ≤ β' + ((j : ℕ) : ℝ) := by linarith
  rw [iteratedDeriv_mB1 har]
  set g := ar + ‖ω‖ ^ 2 with hg
  have hg0 : 0 < g := base_pos har ω
  have hag : ar ≤ g := by nlinarith [norm_nonneg ω]
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hg0 _)]
  have hM : 0 ≤ (1 + |Real.log ar|) ^ 3 * max 1 (ar ^ (-(hi + 1))) := by positivity
  by_cases h1g : 1 ≤ g
  · linarith [abs_log_pow_mul_rpow_le h1g hβ hr]
  · push Not at h1g
    have hl : |Real.log g| ≤ |Real.log ar| := by
      rw [abs_of_nonpos (Real.log_nonpos hg0.le h1g.le),
        abs_of_nonpos (Real.log_nonpos har.le (hag.trans h1g.le))]
      linarith [Real.log_le_log har hag]
    have hp1 : |Real.log g| ^ r ≤ (1 + |Real.log ar|) ^ 3 :=
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) r).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log ar)]) hr)
    have hp2 : g ^ (-(β' + ((j : ℕ) : ℝ))) ≤ max 1 (ar ^ (-(hi + 1))) :=
      rpow_neg_le_max har hag (by linarith) (by linarith)
    have := mul_le_mul hp1 hp2 (Real.rpow_nonneg hg0.le _) (by positivity)
    linarith

/-- **`AssD.deriv_symbol` for the `J = 1` basis** (library `mw_logpow_symbol`, exponent `β' + j ≤ hi + 1`). -/
theorem deriv_symbol_mB1_52k {ar : ℝ} (har : 0 < ar) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ r ≤ 3, ∀ k ≤ 2, ∀ j,
      ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k (fun ω => iteratedDeriv r (fun β'' => mB1 (d := d) ar β'' j ω) β') ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + mG1 j) - k) * (1 + Real.log ‖ω‖) ^ r := by
  intro K hK _
  refine ⟨3 * (4 * (91 * (Real.log (ar + 1) + 2) ^ 3) * GaussianLean.mwK 0 (hi + 1) ar),
    fun β' hβ' r hr k hk j ω hω => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj1 := j_cast_le_one j
  have hβ0 : 0 ≤ β' + ((j : ℕ) : ℝ) := by linarith
  have H := GaussianLean.mw_logpow_symbol (V := Freq d) har hβ0 (by linarith : β' + ((j : ℕ) : ℝ) ≤ hi + 1) r
    (F := fun ω => iteratedDeriv r (fun β'' => mB1 (d := d) ar β'' j ω) β')
    (fun y _ => iteratedDeriv_mB1 har r j y β') k hk ω hω
  have e0 : -(2 * β' + mG1 j) - (k : ℝ) = -(2 * (β' + ((j : ℕ) : ℝ))) - k := by simp only [mG1]; ring
  rw [e0]
  refine H.trans ?_
  have hK0 : 0 ≤ GaussianLean.mwK 0 (hi + 1) ar := GaussianLean.mwK_nonneg 0 (by linarith) ar
  have hL1 : 1 ≤ Real.log (ar + 1) + 2 := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ ar + 1)]
  have hr' : ((r : ℝ)) ≤ 3 := by exact_mod_cast hr
  have hc : (1 + 10 * (r : ℝ) ^ 2) * (Real.log (ar + 1) + 2) ^ r ≤ 91 * (Real.log (ar + 1) + 2) ^ 3 := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    apply mul_le_mul (by nlinarith) (pow_le_pow_right₀ hL1 hr) (by positivity) (by norm_num)
  have hw : 0 ≤ ‖ω‖ ^ (-(2 * (β' + ((j : ℕ) : ℝ))) - (k : ℝ)) * (1 + Real.log ‖ω‖) ^ r := by
    have := Real.log_nonneg hω
    positivity
  rw [mul_assoc, mul_assoc (3 * _)]
  refine mul_le_mul_of_nonneg_right ?_ hw
  gcongr

/-- **`AssD.log_expansion` for the `J = 1` basis** (`ℓ_j = 0`; library `mw_ejone_symbol`). -/
theorem log_expansion_mB1_52k {ar : ℝ} (har : 0 < ar) {hi : ℝ} :
    ∀ K ⊆ Set.Ioo ((d : ℝ) / 2) hi, IsCompact K → ∃ C : ℝ, ∀ β' ∈ K, ∀ k ≤ 2, ∀ j,
      ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k (fun ω => deriv (fun β'' => mB1 (d := d) ar β'' j ω) β' -
            (-2 * Real.log ‖ω‖ + C5b.dirExt (mEll1 β' j) ω) * mB1 (d := d) ar β' j ω) ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + mG1 j) - 2 - k) * (1 + Real.log ‖ω‖) := by
  intro K hK _
  refine ⟨3 * (4 * (6 * ar) * GaussianLean.mwK 0 (hi + 1) ar), fun β' hβ' k hk j ω hω => ?_⟩
  obtain ⟨h1, h2⟩ := hK hβ'
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj1 := j_cast_le_one j
  have hβ0 : 0 ≤ β' + ((j : ℕ) : ℝ) := by linarith
  have hF : ∀ y : Freq d, y ≠ 0 →
      (fun ω => deriv (fun β'' => mB1 (d := d) ar β'' j ω) β' -
        (-2 * Real.log ‖ω‖ + C5b.dirExt (mEll1 β' j) ω) * mB1 (d := d) ar β' j ω) y =
      (-Real.log (ar + ‖y‖ ^ 2) + 2 * Real.log ‖y‖) * (ar + ‖y‖ ^ 2) ^ (-(β' + ((j : ℕ) : ℝ))) := by
    intro y _
    have e := iteratedDeriv_mB1 har 1 j y β'
    rw [iteratedDeriv_one] at e
    show deriv (fun β'' => mB1 (d := d) ar β'' j y) β' -
      (-2 * Real.log ‖y‖ + C5b.dirExt (mEll1 β' j) y) * mB1 (d := d) ar β' j y = _
    rw [e, dirExt_mEll1]
    simp only [pow_one, mB1]
    ring
  have H := GaussianLean.mw_ejone_symbol (V := Freq d) har hβ0 (by linarith : β' + ((j : ℕ) : ℝ) ≤ hi + 1)
    hF k hk ω hω
  have hK0 : 0 ≤ GaussianLean.mwK 0 (hi + 1) ar := GaussianLean.mwK_nonneg 0 (by linarith) ar
  have hl : 1 ≤ 1 + Real.log ‖ω‖ := by linarith [Real.log_nonneg hω]
  have e0 : -(2 * β' + mG1 j) - 2 - (k : ℝ) = -(2 * (β' + ((j : ℕ) : ℝ))) - 2 - k := by simp only [mG1]; ring
  rw [e0]
  refine H.trans ?_
  have : 0 ≤ 3 * (4 * (6 * ar) * GaussianLean.mwK 0 (hi + 1) ar) *
      ‖ω‖ ^ (-(2 * (β' + ((j : ℕ) : ℝ))) - 2 - (k : ℝ)) := by positivity
  nlinarith

/-- **Assumption `ass:D` (Assumption 4) for the `J = 1` Matérn basis family** `b_j(·; β') = (a_r+|ω|²)^{-(β'+j)}`
on `𝓑 = (d/2, hi)`, `e_j ≡ 1`, `ℓ_j ≡ 0`, `γ = (0, 2)`, `γR = 4`, any `a_r > 0`, `d/2 < β₀ < hi`, `d ≥ 1`. -/
theorem assD_mB1_52k (hd : 0 < d) {ar β₀ hi : ℝ} (har : 0 < ar) (hβ : (d : ℝ) < 2 * β₀) (hhi : β₀ < hi) :
    C5b.AssD (mB1 (d := d) ar) mE1 mEll1 ((d : ℝ) / 2) hi β₀ mG1 4 where
  mem := ⟨by linarith, hhi⟩
  assC β' hβ' := assC_mB1 hd har (by have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
                                     linarith [hβ'.1])
  assC_unif := assC_unif_mB1_52k har
  ell_C2 β' _ j := by rw [dirExt_mEll1]; exact contDiffOn_const
  ell_even _ _ _ := rfl
  ell_unif K _ _ := ⟨0, fun β' _ j a _ y _ => by
    rw [dirExt_mEll1]
    rcases a with _ | a
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_succ_const]; simp⟩
  smooth_beta j ω := mB1_smooth_beta har _ _ j ω
  deriv_bdd := deriv_bdd_mB1_52k hd har
  deriv_symbol := deriv_symbol_mB1_52k har
  log_expansion := log_expansion_mB1_52k har

end MaternC5bD4R52k

end MLEJets.Bridge
