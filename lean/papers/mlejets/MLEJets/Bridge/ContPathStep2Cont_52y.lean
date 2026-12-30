import Mathlib
import MLEJets.Bridge.ContPathStep2Gen_52y

/-!
# Companion `thm:clt` (continuous path): the inputs of Step 2, items 2 and 4, for the genuine model

The hypotheses of the lattice lemmas `step2_conj_gen_52y`, `step2_symm_gen_52y` (`ContPathStep2Gen_52y`) for the
continuous-path regressors `a_j = B_j/B₀` (`contReg_52s`) and the correlations of the field:

* `sq_div_le_52y`, **`loc_q_52y`**: `|r_{kℓ}|² ≤ q(ℓ - k)`, `|p_{kℓ}|² ≤ q(k + ℓ)` with `q(m) = K²(1+|m|)^{-(d+1)}`
  summable (Lemma `lem:loc`, `spec_loc_bounds_52s`);
* `contReg_bdd_52y`, **`contReg_C1_52y`**: (C1) `|a_j(k)| ≤ C|k|^{-γ_j}` (from `B_upper`, `B0_lower`);
* **`regSlow_cont_52y`**: the slow variation `|a_j(k) - a_j(ℓ)| ≤ ε|k|^{-γ_j}` for `|ℓ - k| ≤ r`, `|k| ≥ ρ(ε, r)`
  (from (C1) expansion `eta_regressor_52s` and the relative continuity `relCont_homog_52s` of the profile);
* **`diag_rate_of_lt_52y`**: the lower rate `D_{N,jj} ≥ c(N+1)^{d-2γ_j}` for `2γ_j < d` (from Lemma `lem:G`,
  `gram_scaled_tendsto_52s`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Matrix Real Metric
open scoped Topology

namespace MLEJets.ContPathBridgeR52y

open GaussianLean GaussianLean.ContPathR52s

variable {d J : ℕ}

/-- `s ≤ Kx√(vw)`, `0 ≤ x ≤ 1` give `s²/(vw) ≤ K²x`. -/
lemma sq_div_le_52y {s v w K x : ℝ} (hv : 0 < v) (hw : 0 < w) (hs : 0 ≤ s) (h : s ≤ K * x * √(v * w))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : s ^ 2 / (v * w) ≤ K ^ 2 * x := by
  have hvw : 0 < v * w := mul_pos hv hw
  rw [div_le_iff₀ hvw]
  have h1 : s ^ 2 ≤ (K * x * √(v * w)) ^ 2 := pow_le_pow_left₀ hs h 2
  have h2 : (K * x * √(v * w)) ^ 2 = K ^ 2 * x ^ 2 * (v * w) := by
    rw [mul_pow, mul_pow, sq_sqrt hvw.le]
  have h3 : K ^ 2 * x ^ 2 * (v * w) ≤ K ^ 2 * x * (v * w) := by
    have : x ^ 2 ≤ x := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg K)
    nlinarith
  linarith

/-- **Lemma `lem:loc` in the form used by Step 2**: `0 ≤ |r_{kℓ}|² ≤ q(ℓ - k)`, `0 ≤ |p_{kℓ}|² ≤ q(k + ℓ)` with a
summable `q ≥ 0`. -/
theorem loc_q_52y {f χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
    {γ : Fin (J + 1) → ℝ} {γR : ℝ} (HD : ContBasisDecay_52s f b μ β γ γR)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ q : (Fin d → ℤ) → ℝ, (∀ m, 0 ≤ q m) ∧ Summable q ∧ ∀ k l : Fin d → ℤ,
      (0 ≤ specRSq_52s (sgL_52s f χ a) k l ∧ specRSq_52s (sgL_52s f χ a) k l ≤ q (l - k)) ∧
      (0 ≤ specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l ∧
        specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l ≤ q (k + l)) := by
  set Mx : ℝ := (d : ℝ) + 1
  have hMx0 : 0 ≤ Mx := by positivity
  obtain ⟨cf, Cf, hcf, hfb⟩ := HD.f_bounds
  have hs : 0 ≤ 2 * β := by linarith [HD.beta_nonneg]
  obtain ⟨Kc, hKc0, hKc⟩ := spec_loc_bounds_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hs HD.f_meas
    hχ hcs hχ0 (latticePt d a) hMx0
  have hv := specVar_pos_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) hs HD.f_meas hχ hcs hχ0
    (latticePt d a)
  refine ⟨fun m => Kc ^ 2 * (1 + ‖latticePt d a m‖) ^ (-Mx), fun m => by positivity,
    (summable_one_add_norm_lattice ha (by simp only [Mx]; linarith)).mul_left _, fun k l => ?_⟩
  have hx1 : ∀ m : Fin d → ℤ, (1 + ‖latticePt d a m‖) ^ (-Mx) ≤ 1 := fun m =>
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (latticePt d a m)]) (by linarith)
  have hvk := hv k
  have hvl := hv l
  refine ⟨⟨by unfold specRSq_52s; positivity, ?_⟩, ⟨by unfold specPSq_52s; positivity, ?_⟩⟩
  · have h := (hKc k l).1
    have e : ‖latticePt d a k - latticePt d a l‖ = ‖latticePt d a (l - k)‖ := by
      rw [norm_sub_rev, latticePt_sub]
    rw [e] at h
    exact sq_div_le_52y hvk hvl (norm_nonneg _) h (by positivity) (hx1 _)
  · have h := (hKc k l).2
    rw [latticePt_add] at h
    exact sq_div_le_52y hvk hvl (norm_nonneg _) h (by positivity) (hx1 _)

section Decay

variable {f χ : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The regressors are bounded. -/
theorem contReg_bdd_52y (HD : ContBasisDecay_52s f b μ β γ γR)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (a : ℝ) :
    ∃ A, ∀ k j, |contReg_52s b χ a k j| ≤ A := by
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨A₀, hA₀⟩ := HD.regressor_bdd hA hAc hχ0
  exact ⟨A₀, fun k j => hA₀ j _⟩

/-- **(C1)**: `|a_j(k)| ≤ C|k|^{-γ_j}`. -/
theorem contReg_C1_52y (HD : ContBasisDecay_52s f b μ β γ γR)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (a : ℝ) :
    ∃ C, ∀ k j, 0 < ‖latticePt d a k‖ → |contReg_52s b χ a k j| ≤ C * ‖latticePt d a k‖ ^ (-γ j) := by
  set A := paperFT fun t => (χ t : ℂ)
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨c, hc, hB0⟩ := HD.B0_lower hA hAc hχ0
  obtain ⟨C, hC⟩ := HD.B_upper hA hAc
  refine ⟨C / c, fun k j hk => ?_⟩
  set x := latticePt d a k
  have hp : 0 < (1 + ‖x‖) ^ (-(2 * β)) := rpow_pos_of_pos (by positivity) _
  have hB0p : 0 < locVar (b 0) A x := lt_of_lt_of_le (mul_pos hc hp) (hB0 x)
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC j x)
    have h2 : 0 < (1 + ‖x‖) ^ (-(2 * β + γ j)) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hγ := HD.gamma_nonneg j
  have hsplit : (1 + ‖x‖) ^ (-(2 * β + γ j)) = (1 + ‖x‖) ^ (-(2 * β)) * (1 + ‖x‖) ^ (-γ j) := by
    rw [← rpow_add (by positivity)]; ring_nf
  show |locVar (b j) A x / locVar (b 0) A x| ≤ C / c * ‖x‖ ^ (-γ j)
  rw [abs_div, abs_of_pos hB0p, div_le_iff₀ hB0p]
  calc |locVar (b j) A x| ≤ C * (1 + ‖x‖) ^ (-(2 * β + γ j)) := hC j x
    _ = C / c * (1 + ‖x‖) ^ (-γ j) * (c * (1 + ‖x‖) ^ (-(2 * β))) := by
        rw [hsplit]; field_simp
    _ ≤ C / c * ‖x‖ ^ (-γ j) * locVar (b 0) A x := by
        have h1 : 0 ≤ C / c := div_nonneg hC0 hc.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left (bracket_le_norm_52s hγ hk) h1) (hB0 x) (by positivity)
          (mul_nonneg h1 (rpow_nonneg (norm_nonneg _) _))

end Decay

section Value

variable {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The profile is the cut-off homogeneous term of `ẽ_j = e_j/e₀` away from the unit ball. -/
lemma profC_eq_homogCut_52y (j : Fin (J + 1)) {v : Freq d} (hv : 1 ≤ ‖v‖) :
    profC_52s e γ j v = homogCut_52s (fun y => e j y / e 0 y) (γ j) v := by
  simp only [profC_52s, homogCut_52s, hv, ite_true]

/-- `‖v‖ ≥ x/2 > 0` gives `‖v‖^{-γ} ≤ 2^γ x^{-γ}` (`γ ≥ 0`). -/
lemma rpow_neg_le_of_half_52y {x y γ : ℝ} (hx : 0 < x) (hy : x / 2 ≤ y) (hγ : 0 ≤ γ) :
    y ^ (-γ) ≤ 2 ^ γ * x ^ (-γ) := by
  have h1 : y ^ (-γ) ≤ (x / 2) ^ (-γ) := rpow_le_rpow_of_nonpos (by positivity) hy (by linarith)
  have h2 : (x / 2) ^ (-γ) = 2 ^ γ * x ^ (-γ) := by
    rw [div_rpow hx.le (by norm_num), rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  linarith

/-- **Slow variation of the continuous-path regressors** (consequence of (C1) and the relative continuity of the
profile). -/
theorem regSlow_cont_52y (HV : ContBasisValue_52s b e β γ γR) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) {L : ℝ} (hL : 0 < L) :
    RegSlowC_52y L (contReg_52s b χ (2 * π / L)) γ := by
  intro j ε hε r
  have ha : 0 < 2 * π / L := by positivity
  have hγ := HV.gamma_nonneg j
  obtain ⟨η, hηt, hη⟩ := eta_regressor_52s HV hχ hcs hχ0 ha j
  have hcont : ContinuousOn (fun y => e j y / e 0 y) (sphere (0 : Freq d) 1) :=
    (HV.e_cont j).div (HV.e_cont 0) fun y hy => (HV.e0_pos y hy).ne'
  obtain ⟨ε1, hε1, R1, hrel⟩ := relCont_homog_52s hcont hγ (ε / 3) (by positivity)
  set s : ℝ := 2 ^ γ j
  have hs1 : 1 ≤ s := one_le_rpow (by norm_num) hγ
  set δ0 := ε / (3 * s)
  have hδ0 : 0 < δ0 := by positivity
  have hev : ∀ᶠ m in cofinite, |η m| ≤ δ0 := by
    have := hηt.abs; rw [abs_zero] at this; exact this.eventually (ge_mem_nhds hδ0)
  obtain ⟨B, hB⟩ := ((Filter.eventually_cofinite.1 hev).image fun k => ‖freqPt L k‖).bddAbove
  set B' := max B 0
  have hηB : ∀ m : Fin d → ℤ, B' < ‖freqPt L m‖ → |η m| ≤ δ0 := fun m hm => by
    by_contra hc
    have := hB ⟨m, hc, rfl⟩
    linarith [le_max_left B 0]
  set r' := max r 0
  refine ⟨max (max (B' + r' + 1) (2 * r')) (max (max 2 R1) (r' / ε1)), fun k l hk hlk => ?_⟩
  set x := freqPt L k
  set y := freqPt L l
  have hk1 : B' + r' + 1 ≤ ‖x‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : 2 * r' ≤ ‖x‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3 : 2 ≤ ‖x‖ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hk
  have hk4 : R1 ≤ ‖x‖ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hk
  have hk5 : r' / ε1 ≤ ‖x‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hr'0 : 0 ≤ r' := le_max_right _ _
  have hx0 : 0 < ‖x‖ := by linarith
  have hdiff : y - x = freqPt L (l - k) := latticePt_sub _ _ _
  have hlk' : ‖y - x‖ ≤ r' := by rw [hdiff]; exact hlk.trans (le_max_left _ _)
  have hy1 : ‖x‖ - r' ≤ ‖y‖ := by
    have := norm_sub_norm_le x y
    rw [norm_sub_rev] at this
    linarith
  have hyB : B' < ‖y‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hyhalf : ‖x‖ / 2 ≤ ‖y‖ := by linarith
  -- the three pieces
  have e1 : |contReg_52s b χ (2 * π / L) k j - profC_52s e γ j x| ≤ ε / 3 * ‖x‖ ^ (-γ j) := by
    refine (hη k (norm_pos_iff.1 hx0)).trans ?_
    have h1 : |η k| ≤ δ0 := hηB k (by linarith)
    have h2 : δ0 ≤ ε / 3 := by
      simp only [δ0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have e3 : |profC_52s e γ j y - contReg_52s b χ (2 * π / L) l j| ≤ ε / 3 * ‖x‖ ^ (-γ j) := by
    rw [abs_sub_comm]
    refine (hη l (norm_pos_iff.1 hy0)).trans ?_
    have h1 : |η l| ≤ δ0 := hηB l hyB
    have h2 : ‖y‖ ^ (-γ j) ≤ s * ‖x‖ ^ (-γ j) := rpow_neg_le_of_half_52y hx0 hyhalf hγ
    calc |η l| * ‖y‖ ^ (-γ j) ≤ δ0 * (s * ‖x‖ ^ (-γ j)) :=
          mul_le_mul h1 h2 (by positivity) hδ0.le
      _ = ε / 3 * ‖x‖ ^ (-γ j) := by simp only [δ0]; field_simp
  have e2 : |profC_52s e γ j x - profC_52s e γ j y| ≤ ε / 3 * ‖x‖ ^ (-γ j) := by
    rw [profC_eq_homogCut_52y j (by linarith), profC_eq_homogCut_52y j (by linarith), abs_sub_comm]
    have hη' : ‖y - x‖ ≤ ε1 * ‖x‖ := by
      refine hlk'.trans ?_
      rw [div_le_iff₀ hε1] at hk5; linarith
    have := hrel x (y - x) hk4 hη'
    rw [add_sub_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_left (bracket_le_norm_52s hγ hx0) (by positivity))
  calc |contReg_52s b χ (2 * π / L) k j - contReg_52s b χ (2 * π / L) l j|
      = |(contReg_52s b χ (2 * π / L) k j - profC_52s e γ j x) + (profC_52s e γ j x - profC_52s e γ j y) +
          (profC_52s e γ j y - contReg_52s b χ (2 * π / L) l j)| := by ring_nf
    _ ≤ |contReg_52s b χ (2 * π / L) k j - profC_52s e γ j x| + |profC_52s e γ j x - profC_52s e γ j y| +
          |profC_52s e γ j y - contReg_52s b χ (2 * π / L) l j| := abs_add_three _ _ _
    _ ≤ ε / 3 * ‖x‖ ^ (-γ j) + ε / 3 * ‖x‖ ^ (-γ j) + ε / 3 * ‖x‖ ^ (-γ j) := by gcongr
    _ = ε * ‖x‖ ^ (-γ j) := by ring

/-- **Lower rate of `D_{N,jj}` for `2γ_j < d`**: `D_{N,jj} ≥ c(N+1)^{d-2γ_j}` (Lemma `lem:G`). -/
theorem diag_rate_of_lt_52y (HV : ContBasisValue_52s b e β γ γR) (he_even : ∀ j y, e j (-y) = e j y)
    {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    (j : Fin (J + 1)) (hj : γ j < d / 2) (hne : ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0) :
    ∃ c > 0, ∀ᶠ N : ℕ in atTop, c * envRate d (γ j) ((N : ℝ) + 1) ≤
      gramDiag (freqSet d L K₀ ((N : ℝ) + 1)) (contReg_52s b χ (2 * π / L)) j := by
  have hs := (gram_scaled_tendsto_52s HV he_even hχ hcs hχ0 hd hL hK j j (by linarith)).congr fun N => by
    rw [gramOn_apply_diag]
  set c := (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profC_52s e γ j u * profC_52s e γ j u) / 2
  have hc : 0 < c := by
    have := integral_profC_sq_pos_52s HV he_even hd j (by linarith) hne
    positivity
  have h2 : 2 * γ j < d := by linarith
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hs.eventually (lt_mem_nhds (half_lt_self hc))] with N hN
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  have hp : 0 < ((N : ℝ) + 1) ^ ((d : ℝ) - (γ j + γ j)) := rpow_pos_of_pos hN1 _
  rw [inv_rpow hN1.le, inv_mul_eq_div, lt_div_iff₀ hp] at hN
  simp only [envRate, h2, ite_true]
  rw [show (d : ℝ) - 2 * γ j = (d : ℝ) - (γ j + γ j) by ring]
  exact hN.le

end Value

end MLEJets.ContPathBridgeR52y
