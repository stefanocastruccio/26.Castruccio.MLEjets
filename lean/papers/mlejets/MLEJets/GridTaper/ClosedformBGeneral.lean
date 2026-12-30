import MLEJets.GridTaper.ClosedformBMatern

/-!
# `cor:closedform` (b) for any companion model with one basis function (leading term only)

When the leading coefficient is the only jet coordinate, its score symbol in `τ = log μ₀` is `s_τ ≡ 1`, so the
Whittle bound is `μ₀² J_{h,ττ}⁻¹` with `J_{h,ττ} = (c_D/2)∫_{C_h} 1` (`jTauTau_eq_cell`), for every family.
**`closedform_b_general`**: for any `M : GridModelPaper D f μ e β γ γR` with `J = 0` (any `γ₀`),
`μ₀² J_{h,ττ}⁻¹ / (μ₀²κ_χ(G_c⁻¹)₀₀/D_{N,00}) → eff_tap · eff_freq < 1`.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric

namespace MLEJets.ClosedformBMatern

theorem closedform_b_general {d : ℕ} {D : GridDesign d 0} {f : Freq d → ℝ} {μ : Fin 1 → ℝ}
    {e : Fin 1 → Freq d → ℝ} {β : ℝ} {γ : Fin 1 → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) :
    Tendsto (fun n => (μ 0 ^ 2 * (MLEJets.ClosedformBBound.jTauTau (volume.real Dd) (D.h n) d)⁻¹) /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ 0 0 / gramDiag (D.K n) (D.a n) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d))) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd *
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) < 1 := by
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := taper_facts_d M.design.chi_smooth M.design.chi_compact hχD hχ0 hDf
  have hd0 : 0 < d := M.d_pos
  have hinv : IsUnit (gridGc e β γ D.c).det := isUnit_iff_ne_zero.2 M.gram_posDef.det_pos.ne'
  have hμ : μ 0 ≠ 0 := M.density.mu0_pos.ne'
  have ha : ∀ n, ∀ k ∈ Microergodic.freqSet d D.L D.K₀ (D.c * π / D.h n), D.a n k 0 = 1 :=
    fun n k _ => by rw [M.a_eq_one_J0 n k]
  have hlim := closedform_b_limit_var_J0 hd0 M.design.L_pos M.design.K0_pos M.design.c_pos hμ M.design.h_pos
    M.design.h_tendsto D.χ Dd hV hp2 hp4 e β γ hinv (fun n => D.a n) ha
  have hfreq := effFreq_lt_one hd0 M.design.c_pos M.design.c_lt_one
  have hle := MLEJets.TaperEff.effTap_le_one hD hDf hV i2 i4 hoff
  refine ⟨(hlim.congr fun n => ?_).trans (by rw [mul_div_assoc]), ?_⟩
  · rw [MLEJets.ClosedformBBound.mu0_bound_eq _ _ _ _ hV (M.design.h_pos n)]
    rfl
  · calc _ ≤ 1 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) := by
          have := M.design.c_pos
          gcongr
      _ < 1 := by rw [one_mul]; exact hfreq

end MLEJets.ClosedformBMatern
