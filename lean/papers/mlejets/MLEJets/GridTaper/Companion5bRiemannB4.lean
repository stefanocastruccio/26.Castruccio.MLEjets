import MLEJets.GridTaper.Companion5bRiemannB3
/-!
# Companion Theorem 5(b): `H̃^e_N → G_{e,c}` (`LamRegRest.normGram_tendsto`)

The remaining entries: boundary cross entries (`γ_i = d/2`: `∑ a^h_iλ^h_N = O(R^{d/2})`, `D^e_{N,ββ} ≍ R^d`,
`D_{N,ii} → ∞`), the `ββ` entry (`= 1`), the `μμ` block (Theorem 5(a)), and symmetry. `normGramE_tendsto` assembles
the full limit.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Boundary cross entries**: `(H̃^e_N)_{iβ} → 0` for `γ_i = d/2`. -/
theorem normGramE_cross_bdry (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (i : Fin (J + 1)) (hi : γ i = d / 2) :
    Tendsto (fun N => normGram (D.K N) (aE D bβ N μ β) i.castSucc (Fin.last _)) atTop (𝓝 0) := by
  have H : GcHyp (eβ β) β γ D.c := Mo.gcHyp
  have hr : 0 < D.c * π := H.r_pos
  have hμ : 0 < μ 0 := Mo.density.mu0_pos
  have hκ : 0 < (D.L / (2 * π)) ^ d := pow_pos (div_pos Mo.design.L_pos (by positivity)) _
  have h₁₂ := gram_scaled_cross R Mo A i
  have h₂₂ := gram_scaled_ll R Mo A
  have I22 : 0 < ∫ u in closedBall (0 : Freq d) (D.c * π),
      PhiB (eβ β 0) (ℓ β 0) β D.c u * PhiB (eβ β 0) (ℓ β 0) β D.c u := by
    have h := integral_PhiB_sq_pos H (A.ell_continuousOn 0) Mo.gamma_zero
    simpa [sq] using h
  set c₂₂ := (D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, profB D eβ ℓ μ β u * profB D eβ ℓ μ β u) / 2
  have hc₂ : 0 < c₂₂ := by
    simp only [c₂₂]; rw [integral_profB_sq Mo]
    exact div_pos (mul_pos hκ (mul_pos (inv_pos.2 (pow_pos hr _)) (mul_pos (mul_pos hμ hμ) I22))) two_pos
  have hD11 : Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) atTop atTop :=
    (Mo.pgramInputs.diag_tendsto i).congr fun N => (gramDiag_aE_castSucc D bβ μ β N i).symm
  have hden : Tendsto (fun N => Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) i.castSucc) *
      Real.sqrt ((D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (0 + 0)) * gramDiag (D.K N) (aE D bβ N μ β) (Fin.last _)))
      atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp hD11).atTop_mul_pos (Real.sqrt_pos.2 hc₂) ((Real.continuous_sqrt.tendsto _).comp h₂₂)
  have hlim := h₁₂.div_atTop hden
  refine hlim.congr' ?_
  filter_upwards [hD11.eventually_gt_atTop 0] with N hN
  have hRN : 0 < (D.c * π / D.h N)⁻¹ := inv_pos.2 (div_pos hr (Mo.design.h_pos N))
  rw [normGram_apply', hi]
  have hs : Real.sqrt ((D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (0 + 0))) = (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (d / 2 + 0)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hRN.le]; ring_nf
  have hpos : 0 < (D.c * π / D.h N)⁻¹ ^ ((d : ℝ) - (d / 2 + 0)) := Real.rpow_pos_of_pos hRN _
  rw [Real.sqrt_mul (Real.rpow_nonneg hRN.le _), hs]
  field_simp
  have hhN : 0 < D.h N := Mo.design.h_pos N
  rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos (div_pos hhN hr) _).ne']

/-- **`H̃^e_N → G_{e,c}`** (`LamRegRest.normGram_tendsto`). -/
theorem normGramE_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    Tendsto (fun N => normGram (D.K N) (aE D bβ N μ β)) atTop (𝓝 (gridGec (eβ β) (ℓ β 0) β γ D.c)) := by
  have H : GcHyp (eβ β) β γ D.c := Mo.gcHyp
  have P0 := Mo.pgramInputs
  have hdiag := gramDiag_aE_last_tendsto R Mo A
  -- the cross entries `(i, β)`
  have hcross : ∀ i : Fin (J + 1), Tendsto (fun N => normGram (D.K N) (aE D bβ N μ β) i.castSucc (Fin.last _))
      atTop (𝓝 (gridGec (eβ β) (ℓ β 0) β γ D.c i.castSucc (Fin.last _))) := by
    intro i
    by_cases hi : γ i < d / 2
    · exact normGramE_cross_tendsto R Mo A i hi
    · have hi' : γ i = d / 2 := le_antisymm (Mo.gamma_le i) (not_lt.1 hi)
      rw [gridGec_bdry_last _ _ _ _ _ i hi']
      exact normGramE_cross_bdry R Mo A i hi'
  have hsymmN : ∀ N (a b : Fin (J + 2)), normGram (D.K N) (aE D bβ N μ β) a b =
      normGram (D.K N) (aE D bβ N μ β) b a := by
    intro N a b
    rw [normGram_apply', normGram_apply', gramOn_apply', gramOn_apply']
    congr 1
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · ring
  have hsymmG : ∀ a b : Fin (J + 2), gridGec (eβ β) (ℓ β 0) β γ D.c a b = gridGec (eβ β) (ℓ β 0) β γ D.c b a := by
    intro a b
    simp only [gridGec]
    by_cases h : bdry (d := d) γ a ∨ bdry (d := d) γ b
    · have h' : bdry (d := d) γ b ∨ bdry (d := d) γ a := h.symm
      rw [ite_eq_left h, ite_eq_left h']
      by_cases hab : a = b
      · subst hab; rfl
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
    · have h' : ¬ (bdry (d := d) γ b ∨ bdry (d := d) γ a) := fun h'' => h h''.symm
      rw [ite_eq_right h, ite_eq_right h']
      congr 1
      · exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
      · rw [mul_comm]
  have hll : Tendsto (fun N => normGram (D.K N) (aE D bβ N μ β) (Fin.last _) (Fin.last _)) atTop
      (𝓝 (gridGec (eβ β) (ℓ β 0) β γ D.c (Fin.last _) (Fin.last _))) := by
    have hpos := integral_PhiB_sq_pos H (A.ell_continuousOn 0) Mo.gamma_zero
    rw [gridGec_last_last _ _ _ _ _ hpos.ne']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdiag.eventually_gt_atTop 0] with N hN
    exact (normGram_diag _ _ _ hN).symm
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases hll (fun j => ?_) b
    rw [hsymmG]
    exact (hcross j).congr fun N => hsymmN N _ _
  · refine Fin.lastCases (hcross i) (fun j => ?_) b
    rw [gridGec_castSucc Mo.d_pos]
    have h := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 P0.normGram_tendsto i) j)
    refine h.congr fun N => ?_
    rw [normGram_apply', normGram_apply', gramOn_apply', gramOn_apply', gramDiag_aE_castSucc,
      gramDiag_aE_castSucc]
    simp only [aE_castSucc]
    rfl

end Microergodic.C5b
