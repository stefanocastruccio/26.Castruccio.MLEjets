import MLEJets.GridTaper.Companion5bRiemannB2
/-!
# Companion Theorem 5(b): the interior cross entries of `H̃^e_N → G_{e,c}`

`normGramE_cross_tendsto`: for `γ_i < d/2`, `(H̃^e_N)_{iβ} → (G_{e,c})_{iβ}` (Riemann sums with the log weight,
`app:gridbeta`), from `gram_scaled_cross`, `gram_scaled_ll`, the 5(a) diagonal `gram_scaled_tendsto` and the change of
variables `u = cπ v`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- Change of variables for the `(i, β)` profile product. -/
lemma integral_prof_profB (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (i : Fin (J + 1)) :
    ∫ u in closedBall (0 : Freq d) 1, GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u * profB D eβ ℓ μ β u =
      ((D.c * π) ^ d)⁻¹ * ((D.c * π) ^ γ i * μ 0 *
        ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG (eβ β) β γ i u * PhiB (eβ β 0) (ℓ β 0) β D.c u) := by
  have hr : 0 < D.c * π := mul_pos Mo.design.c_pos Real.pi_pos
  have e1 : ∫ u in closedBall (0 : Freq d) 1,
      GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u * profB D eβ ℓ μ β u =
      ∫ u in closedBall (0 : Freq d) 1, ((D.c * π) ^ γ i * μ 0) *
        (fun w => PhiG (eβ β) β γ i w * PhiB (eβ β 0) (ℓ β 0) β D.c w) ((D.c * π) • u) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun u hu => ?_
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    simp only [GridModelPaper.prof, profB, profS_of_le hu1]
    change (D.c * π) ^ γ i * PhiG (eβ β) β γ i ((D.c * π) • u) *
      (μ 0 * PhiB (eβ β 0) (ℓ β 0) β D.c ((D.c * π) • u)) = _
    ring
  rw [e1, integral_const_mul, Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
    (fun w => PhiG (eβ β) β γ i w * PhiB (eβ β 0) (ℓ β 0) β D.c w) _ hr,
    smul_closedBall _ _ zero_le_one, smul_zero, finrank_euclideanSpace_fin, Real.norm_of_nonneg hr.le, mul_one,
    smul_eq_mul]
  ring

/-- Change of variables for `∫ F_β²`. -/
lemma integral_profB_sq (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    ∫ u in closedBall (0 : Freq d) 1, profB D eβ ℓ μ β u * profB D eβ ℓ μ β u =
      ((D.c * π) ^ d)⁻¹ * (μ 0 * μ 0 *
        ∫ u in closedBall (0 : Freq d) (D.c * π), PhiB (eβ β 0) (ℓ β 0) β D.c u * PhiB (eβ β 0) (ℓ β 0) β D.c u) := by
  have hr : 0 < D.c * π := mul_pos Mo.design.c_pos Real.pi_pos
  have e1 : ∫ u in closedBall (0 : Freq d) 1, profB D eβ ℓ μ β u * profB D eβ ℓ μ β u =
      ∫ u in closedBall (0 : Freq d) 1, (μ 0 * μ 0) *
        (fun w => PhiB (eβ β 0) (ℓ β 0) β D.c w * PhiB (eβ β 0) (ℓ β 0) β D.c w) ((D.c * π) • u) := by
    refine setIntegral_congr_fun measurableSet_closedBall fun u hu => ?_
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    simp only [profB, profS_of_le hu1]
    ring
  rw [e1, integral_const_mul, Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
    (fun w => PhiB (eβ β 0) (ℓ β 0) β D.c w * PhiB (eβ β 0) (ℓ β 0) β D.c w) _ hr,
    smul_closedBall _ _ zero_le_one, smul_zero, finrank_euclideanSpace_fin, Real.norm_of_nonneg hr.le, mul_one,
    smul_eq_mul]
  ring

/-- **The interior cross entries**: `(H̃^e_N)_{iβ} → (G_{e,c})_{iβ}` for `γ_i < d/2`. -/
theorem normGramE_cross_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (i : Fin (J + 1)) (hi : γ i < d / 2) :
    Tendsto (fun N => normGram (D.K N) (aE D bβ N μ β) i.castSucc (Fin.last _)) atTop
      (𝓝 (gridGec (eβ β) (ℓ β 0) β γ D.c i.castSucc (Fin.last _))) := by
  have H : GcHyp (eβ β) β γ D.c := Mo.gcHyp
  have hℓ := A.ell_continuousOn 0
  have hr : 0 < D.c * π := H.r_pos
  have hμ : 0 < μ 0 := Mo.density.mu0_pos
  have hlt : γ i + γ i < d := by linarith
  have hκ : 0 < (D.L / (2 * π)) ^ d := pow_pos (div_pos Mo.design.L_pos (by positivity)) _
  have h₁₁ : Tendsto (fun N => (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (γ i + γ i)) *
      gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1,
        GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u *
          GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u) / 2)) :=
    (Mo.gram_scaled_tendsto i i hlt).congr fun N => by
      rw [gramDiag_aE_castSucc, ← gramOn_apply_diag]; rfl
  have h₂₂ := gram_scaled_ll R Mo A
  have h₁₂ := gram_scaled_cross R Mo A i
  have I11 := H.integral_Phi_sq_pos i hlt
  have I22 : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π),
      PhiB (eβ β 0) (ℓ β 0) β D.c u * PhiB (eβ β 0) (ℓ β 0) β D.c u := by
    have h := integral_PhiB_sq_pos H hℓ Mo.gamma_zero
    simpa [sq] using h
  have hc₁ : 0 < (D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1,
      GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u *
        GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u) / 2 := by
    rw [Mo.integral_prof i i]
    have hr' : 0 < (withBasis D (bβ β)).c * π := hr
    have h1 : 0 < ((withBasis D (bβ β)).c * π) ^ γ i := Real.rpow_pos_of_pos hr _
    exact div_pos (mul_pos hκ (mul_pos (inv_pos.2 (pow_pos hr' _)) (mul_pos (mul_pos h1 h1) I11))) two_pos
  have hc₂ : 0 < (D.L / (2 * π)) ^ d *
      (∫ u in closedBall (0 : Freq d) 1, profB D eβ ℓ μ β u * profB D eβ ℓ μ β u) / 2 := by
    rw [integral_profB_sq Mo]
    exact div_pos (mul_pos hκ (mul_pos (inv_pos.2 (pow_pos hr _)) (mul_pos (mul_pos hμ hμ) I22))) two_pos
  have h := ratio_tendsto (h := fun N => (D.c * π / D.h N)⁻¹)
    (fun N => inv_pos.2 (div_pos hr (Mo.design.h_pos N))) h₁₂ h₁₁ h₂₂ hc₁ hc₂
    (fun N => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hlim : (D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1,
        GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u * profB D eβ ℓ μ β u) / 2 /
      √((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1,
          GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u *
            GridModelPaper.prof (withBasis D (bβ β)) (eβ β) β γ i u) / 2 *
        ((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profB D eβ ℓ μ β u * profB D eβ ℓ μ β u) / 2)) =
      gridGec (eβ β) (ℓ β 0) β γ D.c i.castSucc (Fin.last _) := by
    have hb : ¬ bdry (d := d) γ i.castSucc := by rw [bdry_castSucc]; exact hi.ne
    have hb' := bdry_last (d := d) γ
    simp only [gridGec, hb, hb', or_self, ite_false, PhiE_castSucc, PhiE_last]
    rw [integral_prof_profB Mo i, Mo.integral_prof i i, integral_profB_sq Mo]
    have hcw : (withBasis D (bβ β)).c = D.c := rfl
    simp only [hcw]
    have hk' : 0 < (D.L / (2 * π)) ^ d * ((D.c * π) ^ d)⁻¹ / 2 := by positivity
    have e := ratio_alg (I12 := ∫ u in closedBall (0 : Freq d) (D.c * π),
      PhiG (eβ β) β γ i u * PhiB (eβ β 0) (ℓ β 0) β D.c u) hk' (Real.rpow_pos_of_pos hr (γ i)) hμ I11.le I22.le
    simp only [sq]
    rw [← e]
    congr 1
    · ring
    · congr 1; ring
  rw [hlim] at h
  refine h.congr fun N => ?_
  rw [normGram_apply']

end Microergodic.C5b
