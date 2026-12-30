import MLEJets.GridTaper.ClosedformWhittleLog
import MLEJets.GridTaper.ClosedformA2
import GaussianLean.Lattice.FoldingEuclid

/-!
# `cor:closedform` (a2), general linear jet model: the Whittle side

Paper: `sections/part1.tex:96` (`cor:closedform`(a), "the coefficient of the boundary order whenever the spectral
density depends linearly on its coefficients") and its proof (`supp/part3.tex`), which compares the estimator
with the Whittle information `Ĩ_{h,jj} = |D|/(2(2π)^d)∫_{C_h}s_j²`, `s_j = (b_j)_h/f_h` (for `f = ∑μ_j b_j`,
`∂f/∂μ_j = b_j`).

* `foldE`, `whSym`, `whCell`, `whInfo`: the Whittle-side model built from a `GridDesign` (`b_j = D.b j`):
  aliases `ω + (2π/h)q`, `q ∈ ℤ^d`; the cell `C_h = [-π/h, π/h]^d` in `Freq d`; `bnd_N = Ĩ_{h,jj}⁻¹`.
* `shellI_wJ`: `shellI (ẽ_j²/μ₀²) 1 2 = A_j/μ₀²` (`A_j = shellA e j`, scale `t = 2`).
* **`integral_whSym_sq_div_log`**: `∫_{C_h}s_j² / log(1/h) → A_j/(log 2 · μ₀²)` — the continuous analogue of
  `gramDiag_div_log_tendsto` — from the two symbol facts of the paper's proof: `|ω|^d s_j²` (and `s_j²`)
  bounded on `C_h`, and `s_j² = |ω|^{-d}ẽ_j(ω̂)²/μ₀² {1+o(1)}` in the window `r ≤ |ω| ≤ ρ/h`
  (`ShellCont.tendsto_integral_sq_div_log`; the cell vs the band costs `O(1)` there).
* **`hW_whittle`**: the input `hW` of `ClosedformA2.closedform_a2_general` for `bnd_N = Ĩ_{h,jj}⁻¹`.
* **`closedform_a2_whittle`**: (a2) for any `GridModelPaper`, Whittle bound: `bnd_N/var_N → eff_tap ≤ 1`,
  `< 1` for a non-flat taper.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set MLEJets.ShellCont

namespace MLEJets.ClosedformA2W

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- Folding over the aliases `ω + (2π/h)q`, `q ∈ ℤ^d`: `g_h(ω) = ∑_q g(ω + 2πq/h)`. -/
noncomputable def foldE (h : ℝ) (g : Freq d → ℝ) (ω : Freq d) : ℝ :=
  ∑' q : Fin d → ℤ, g (ω + (2 * π / h) • GaussianLean.Poisson.zE q)

/-- The Whittle score symbol of `μ_j` in the linear jet model: `s_j = (b_j)_h / f_h`. -/
noncomputable def whSym (D : GridDesign d J) (f : Freq d → ℝ) (j : Fin (J + 1)) (N : ℕ) (ω : Freq d) : ℝ :=
  foldE (D.h N) (D.b j) ω / foldE (D.h N) f ω

/-- The cell `C_h = [-π/h, π/h]^d`. -/
def whCell (h : ℝ) : Set (Freq d) := {ω | ‖WithLp.ofLp ω‖ ≤ π / h}

/-- The Whittle information `Ĩ_{h,jj} = V/(2(2π)^d) ∫_{C_h} s_j²` (`V = |D|`). -/
noncomputable def whInfo (D : GridDesign d J) (f : Freq d → ℝ) (V : ℝ) (j : Fin (J + 1)) (N : ℕ) : ℝ :=
  V / (2 * (2 * π) ^ d) * ∫ ω in whCell (D.h N), whSym D f j N ω ^ 2

/-- The angular weight `ẽ_j²/μ₀²`. -/
noncomputable def wJ (e : Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) : Freq d → ℝ :=
  fun y => Microergodic.eDir e j y ^ 2 / μ 0 ^ 2

lemma measurableSet_whCell (h : ℝ) : MeasurableSet (whCell (d := d) h) :=
  (isClosed_le ((PiLp.continuous_ofLp 2 _).norm) continuous_const).measurableSet

lemma closedBall_subset_whCell {h : ℝ} : closedBall (0 : Freq d) (π / h) ⊆ whCell h := fun ω hω => by
  have := GaussianLean.Poisson.norm_le_norm_toLp (ι := Fin d) (WithLp.ofLp ω)
  simp only [WithLp.toLp_ofLp] at this
  exact this.trans (by simpa using hω)

lemma whCell_subset_closedBall {h : ℝ} : whCell h ⊆ closedBall (0 : Freq d) (√d * π / h) := fun ω hω => by
  have := GaussianLean.norm_toLp_le_sqrt (d := d) (WithLp.ofLp ω)
  simp only [WithLp.toLp_ofLp] at this
  rw [mem_closedBall_zero_iff, mul_div_assoc]
  exact this.trans (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))

/-- `shellA` in the shell-integral form: `shellI (ẽ_j²/μ₀²) 1 2 = A_j/μ₀²`. -/
theorem shellI_wJ (j : Fin (J + 1)) :
    shellI (wJ e μ j) 1 2 = MLEJets.ClosedformA2.shellA e j / μ 0 ^ 2 := by
  have h2 := shellI_scale (wJ e μ j) (by norm_num : (0 : ℝ) < 2) (1 / 2) 1
  norm_num at h2
  rw [h2, MLEJets.ClosedformA2.shellA, shellI, ← integral_div]
  have hset : ann (d := d) (1 / 2) 1 = closedBall (0 : Freq d) 1 ∩ {u | 1 / 2 < ‖u‖} := by
    ext u; simp [ann, and_comm]
  have hind : ∀ u : Freq d, ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) *
      Microergodic.eDir e j (‖u‖⁻¹ • u) ^ 2) / μ 0 ^ 2 =
      Set.indicator {u : Freq d | 1 / 2 < ‖u‖} (fun u => homK (wJ e μ j) u) u := by
    intro u
    simp only [Set.indicator_apply, mem_ofPred_eq, homK, wJ]
    split_ifs <;> ring
  simp_rw [hind]
  rw [setIntegral_indicator (measurableSet_lt measurable_const measurable_norm), ← hset]

/-- The weight `ẽ_j²/μ₀²` is continuous on directions and bounded on the sphere. -/
lemma wJ_props (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) :
    ContinuousOn (fun x : Freq d => wJ e μ j (‖x‖⁻¹ • x)) {0}ᶜ ∧
      ∃ B, ∀ y ∈ sphere (0 : Freq d) 1, |wJ e μ j y| ≤ B := by
  have hc : ContinuousOn (wJ e μ j) (sphere 0 1) := by
    unfold wJ Microergodic.eDir
    exact ((((M.basis.e_cont j).div (M.basis.e_cont 0) fun y hy => (M.basis.e0_pos y hy).ne').pow 2).div_const _)
  refine ⟨?_, ?_⟩
  · have hn : ContinuousOn (fun x : Freq d => ‖x‖⁻¹ • x) {0}ᶜ :=
      (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_id
    exact hc.comp hn fun x hx => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  · obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn hc
    exact ⟨B, fun y hy => by simpa [Real.norm_eq_abs] using hB y hy⟩

/-- **The Whittle log constant**: `∫_{C_h}s_j² / log(1/h) → A_j/(log 2 · μ₀²)`. -/
theorem integral_whSym_sq_div_log (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1))
    (hsm : ∀ N, AEStronglyMeasurable (whSym D f j N) (volume.restrict (whCell (D.h N))))
    (hbd : ∃ K, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N),
      whSym D f j N ω ^ 2 ≤ K ∧ (1 ≤ ‖ω‖ → whSym D f j N ω ^ 2 ≤ K * ‖ω‖ ^ (-(d : ℝ))))
    (happ : ∀ ε > 0, ∃ r ≥ 1, ∃ ρ > 0, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N), r ≤ ‖ω‖ → ‖ω‖ ≤ ρ / D.h N →
      |whSym D f j N ω ^ 2 - ‖ω‖ ^ (-(d : ℝ)) * (Microergodic.eDir e j (‖ω‖⁻¹ • ω) ^ 2 / μ 0 ^ 2)| ≤
        ε * ‖ω‖ ^ (-(d : ℝ))) :
    Tendsto (fun N => (∫ ω in whCell (D.h N), whSym D f j N ω ^ 2) / Real.log (1 / D.h N)) atTop
      (𝓝 (MLEJets.ClosedformA2.shellA e j / (Real.log 2 * μ 0 ^ 2))) := by
  obtain ⟨hwc, B, hB⟩ := wJ_props M j
  have hint : ∀ a b, 0 < a → IntegrableOn (homK (wJ e μ j)) (ann (d := d) a b) :=
    fun a b ha => integrableOn_homK_sphere hwc hB ha
  have hw0 : ∀ x, 0 ≤ wJ e μ j x := fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have H := tendsto_integral_sq_div_log hint hw0 M.design.h_pos M.design.h_tendsto
    (C := fun N => whCell (D.h N)) (fun N => measurableSet_whCell _) Real.pi_pos
    (fun N => closedBall_subset_whCell) (fun N => whCell_subset_closedBall) hsm hbd happ
  rw [shellI_wJ, div_div, mul_comm (μ 0 ^ 2)] at H
  exact H

/-- **`hW` for the Whittle bound** `bnd_N = Ĩ_{h,jj}⁻¹` of a general linear jet model. -/
theorem hW_whittle (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (V : ℝ)
    (hsm : ∀ N, AEStronglyMeasurable (whSym D f j N) (volume.restrict (whCell (D.h N))))
    (hbd : ∃ K, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N),
      whSym D f j N ω ^ 2 ≤ K ∧ (1 ≤ ‖ω‖ → whSym D f j N ω ^ 2 ≤ K * ‖ω‖ ^ (-(d : ℝ))))
    (happ : ∀ ε > 0, ∃ r ≥ 1, ∃ ρ > 0, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N), r ≤ ‖ω‖ → ‖ω‖ ≤ ρ / D.h N →
      |whSym D f j N ω ^ 2 - ‖ω‖ ^ (-(d : ℝ)) * (Microergodic.eDir e j (‖ω‖⁻¹ • ω) ^ 2 / μ 0 ^ 2)| ≤
        ε * ‖ω‖ ^ (-(d : ℝ))) :
    Tendsto (fun N => ((whInfo D f V j N)⁻¹)⁻¹ / Real.log (1 / D.h N)) atTop
      (𝓝 (V / (2 * (2 * π) ^ d) * (MLEJets.ClosedformA2.shellA e j / Real.log 2) / μ 0 ^ 2)) := by
  have H := (integral_whSym_sq_div_log M j hsm hbd happ).const_mul (V / (2 * (2 * π) ^ d))
  have hval : V / (2 * (2 * π) ^ d) * (MLEJets.ClosedformA2.shellA e j / (Real.log 2 * μ 0 ^ 2)) =
      V / (2 * (2 * π) ^ d) * (MLEJets.ClosedformA2.shellA e j / Real.log 2) / μ 0 ^ 2 := by
    rw [div_mul_eq_div_div]; ring
  rw [hval] at H
  refine H.congr fun N => ?_
  rw [inv_inv, whInfo, mul_div_assoc]

/-- **`cor:closedform` (a2), general linear jet model, Whittle bound**: for any `GridModelPaper`, boundary
coordinate `j`, the bound `bnd_N = Ĩ_{h,jj}⁻¹` (`V = |D|`) satisfies `bnd_N/var_N → eff_tap`, `eff_tap ≤ 1`,
`< 1` for a non-flat taper, given the two symbol facts of the paper's proof. -/
theorem closedform_a2_whittle (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤)
    (hsm : ∀ N, AEStronglyMeasurable (whSym D f j N) (volume.restrict (whCell (D.h N))))
    (hbd : ∃ K, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N),
      whSym D f j N ω ^ 2 ≤ K ∧ (1 ≤ ‖ω‖ → whSym D f j N ω ^ 2 ≤ K * ‖ω‖ ^ (-(d : ℝ))))
    (happ : ∀ ε > 0, ∃ r ≥ 1, ∃ ρ > 0, ∀ᶠ N in atTop, ∀ ω ∈ whCell (D.h N), r ≤ ‖ω‖ → ‖ω‖ ≤ ρ / D.h N →
      |whSym D f j N ω ^ 2 - ‖ω‖ ^ (-(d : ℝ)) * (Microergodic.eDir e j (‖ω‖⁻¹ • ω) ^ 2 / μ 0 ^ 2)| ≤
        ε * ‖ω‖ ^ (-(d : ℝ))) :
    Tendsto (fun N => (whInfo D f (volume.real Dd) j N)⁻¹ /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)) atTop
        (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd)) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), D.χ x ^ 2 = (∫ y, D.χ y ^ 2) / volume.real Dd) →
      MLEJets.TaperEff.effTap volume D.χ Dd < 1) :=
  MLEJets.ClosedformA2.closedform_a2_general M j hj hχD hχ0 hD hDf
    (hW_whittle M j (volume.real Dd) hsm hbd happ)

end MLEJets.ClosedformA2W
