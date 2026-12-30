import MLEJets.GridTaper.CompanionBoundarySharpGram
import MLEJets.GridTaper.CompanionBoundaryJ
import MLEJets.GridTaper.ClosedformBMatern

/-!
# `cor:closedform` (a2): the coefficient of the boundary order, general companion model

For any companion model `M : GridModelPaper D f μ e β γ γR` and a coordinate `j` of the boundary order
(`γ_j = d/2`), the spectral-moment estimator `μ̂_j` has (Theorem 5(a), `thm_grid_a_J_full`) asymptotic variance
`var_N = μ₀²κ_χ(G_c⁻¹)_jj/D_{N,jj}` with `(G_c⁻¹)_jj = 1` (`gridGc_inv_apply_self`) and
`D_{N,jj}/log(1/h) → (L/2π)^d A_j/(2 log 2)` (`gramDiag_div_log_tendsto`), where
`A_j = ∫_{1/2<|u|≤1}|u|^{-d} ẽ_j(û)² du` (`= log 2 · ∫_{S^{d-1}} ẽ_j²`). The proof of the paper (`supp/part3.tex`,
proof of `cor:closedform`(a)) compares with the Whittle information `Ĩ_{h,jj} = |D|/(2(2π)^d)∫_{C_h}s_j²`, whose
log constant is `|D|/(2(2π)^d) · A_j/(log 2) / μ₀²` (`s_j = a_j/μ₀{1+o(1)}`, `|ω|^d s_j²` bounded, cell vs band
`O(1)`).

* **`closedform_a2_general`**: if the bound `bnd_N` satisfies `bnd_N⁻¹/log(1/h) → |D|A_j/(2(2π)^d log 2 μ₀²)`
  (input `hW`, the Whittle-side log constant; for the Matérn range in `d = 4` it is `J11_sharp_paper`), then
  `bnd_N/var_N → eff_tap`, `eff_tap ≤ 1`, `< 1` for a non-flat taper. Everything on the estimator side
  (variance, `(G_c⁻¹)_jj = 1`, sharp log constant of `D_{N,jj}`, `A_j > 0`, `κ_χ = L^d/(|D|eff_tap)`) is proved
  from the model.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric

namespace MLEJets.ClosedformA2

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The shell constant `A_j = ∫_{1/2<|u|≤1}|u|^{-d} ẽ_j(û)²`. -/
noncomputable def shellA (e : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) : ℝ :=
  ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-(d : ℝ)) * ((if 1 / 2 < ‖u‖ then 1 else 0) * eDir e j (‖u‖⁻¹ • u) ^ 2)

/-- `A_j > 0` (from `D_{N,jj} ≥ c log(1/h)`). -/
theorem shellA_pos (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2) :
    0 < shellA e j := by
  obtain ⟨c, hc, hlow⟩ := M.diag_rate_boundary j hj
  have hlim := M.gramDiag_div_log_tendsto j hj
  have hlog : ∀ᶠ N in atTop, 0 < Real.log (1 / D.h N) := by
    filter_upwards [M.design.h_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
    exact Real.log_pos (by rw [lt_div_iff₀ (M.design.h_pos N)]; linarith)
  have hge : c ≤ ((D.L / (2 * π)) ^ d * shellA e j) / (2 * Real.log 2) :=
    ge_of_tendsto hlim (by
      filter_upwards [hlow, hlog] with N hN hl
      rw [le_div_iff₀ hl]; linarith)
  have hL := M.design.L_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 < (D.L / (2 * π)) ^ d * shellA e j := by
    have := lt_of_lt_of_le hc hge
    rwa [lt_div_iff₀ (by positivity), zero_mul] at this
  exact pos_of_mul_pos_right h1 (by positivity)

/-- **`cor:closedform` (a2)**, general companion model, boundary coordinate `j`. -/
theorem closedform_a2_general (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) {bnd : ℕ → ℝ}
    (hW : Tendsto (fun N => (bnd N)⁻¹ / Real.log (1 / D.h N)) atTop
      (𝓝 (volume.real Dd / (2 * (2 * π) ^ d) * (shellA e j / Real.log 2) / μ 0 ^ 2))) :
    Tendsto (fun N => bnd N / (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j /
        gramDiag (D.K N) (D.a N) j)) atTop (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd)) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), D.χ x ^ 2 = (∫ y, D.χ y ^ 2) / volume.real Dd) →
      MLEJets.TaperEff.effTap volume D.χ Dd < 1) := by
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ :=
    MLEJets.ClosedformBMatern.taper_facts_d M.design.chi_smooth M.design.chi_compact hχD hχ0 hDf
  refine ⟨?_, MLEJets.TaperEff.effTap_le_one hD hDf hV i2 i4 hoff,
    fun hflat => MLEJets.ClosedformSmall.effTap_lt_one hD hDf hV i2 i4 hoff hflat⟩
  have hinv : IsUnit (gridGc e β γ D.c).det := isUnit_iff_ne_zero.2 M.gram_posDef.det_pos.ne'
  have hG := MLEJets.ClosedformSmall.gridGc_inv_apply_self e β γ D.c hj hinv
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap D.χ D.L Dd hV hp2 hp4
  have hμ0 : μ 0 ≠ 0 := M.density.mu0_pos.ne'
  have hA := shellA_pos M j hj
  have hL := M.design.L_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heff : 0 < MLEJets.TaperEff.effTap volume D.χ Dd := by
    unfold MLEJets.TaperEff.effTap; positivity
  set eff := MLEJets.TaperEff.effTap volume D.χ Dd
  have hlim : Tendsto (fun N => gramDiag (D.K N) (D.a N) j / Real.log (1 / D.h N)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * shellA e j / (2 * Real.log 2))) := M.gramDiag_div_log_tendsto j hj
  set w := volume.real Dd / (2 * (2 * π) ^ d) * (shellA e j / Real.log 2) / μ 0 ^ 2
  have hw : w ≠ 0 := by simp only [w]; positivity
  have H := (hlim.div hW hw).div_const (μ 0 ^ 2 * kappaChi D.χ D.L)
  have hval : (D.L / (2 * π)) ^ d * shellA e j / (2 * Real.log 2) / w / (μ 0 ^ 2 * kappaChi D.χ D.L) = eff := by
    simp only [w]
    rw [hκ, div_pow, mul_pow]
    field_simp
  rw [hval] at H
  refine H.congr' ?_
  have hlog : ∀ᶠ N in atTop, 0 < Real.log (1 / D.h N) := by
    filter_upwards [M.design.h_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
    exact Real.log_pos (by rw [lt_div_iff₀ (M.design.h_pos N)]; linarith)
  filter_upwards [hlog] with N hl
  show gramDiag (D.K N) (D.a N) j / Real.log (1 / D.h N) / ((bnd N)⁻¹ / Real.log (1 / D.h N)) /
    (μ 0 ^ 2 * kappaChi D.χ D.L) = _
  rw [hG, mul_one]
  have hk : kappaChi D.χ D.L ≠ 0 := by rw [hκ]; positivity
  by_cases hb : bnd N = 0
  · simp [hb]
  by_cases hg : gramDiag (D.K N) (D.a N) j = 0
  · simp [hg]
  field_simp

end MLEJets.ClosedformA2
