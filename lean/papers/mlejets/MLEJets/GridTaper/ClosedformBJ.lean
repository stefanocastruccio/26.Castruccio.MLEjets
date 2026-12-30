import MLEJets.GridTaper.ClosedformBGeneral
import MLEJets.GridTaper.ClosedformA2Decouple
import GaussianLean.Matrices.InverseDiagLimit

/-!
# `cor:closedform` (b) for the leading term with `J ≥ 1`: the exact efficiency factor

Main text `sections/part1.tex:97` states (b) "for the leading term" without restriction; the proof
(`supp/part3.tex:978`, proof of `cor:closedform`, paragraph (b)) assumes that the leading coefficient is the only jet
coordinate. With other jet coordinates `μ_j`, `γ_j < d/2`, the cross entries of the normalized Whittle
information over the cell `C_h` are of order one, and so are those of the companion's `G_c` over the ball
`{|u| ≤ cπ}`. Writing `Ĩ_h = whMat` (coordinates `μ`, other coordinates estimated) and `Δ_hĨ_hΔ_h → Γ`:

* **`closedform_b_J`**: `(Ĩ_h⁻¹)₀₀ / (μ₀²κ_χ(G_c⁻¹)₀₀/D_{N,00}) → eff_tap · eff_freq · (Γ⁻¹)₀₀/(G_c⁻¹)₀₀`.
  `Γ` is the normalized Gram matrix of the folded symbols `|u|^{-γ_j} g_j(u)` over the cube `[-π,π]^d`,
  `G_c` that of the same functions over the ball of radius `cπ`; the two differ in general (`d ≥ 2`), so the
  factor `eff_tap · eff_freq` of the paper holds only when `(Γ⁻¹)₀₀ = (G_c⁻¹)₀₀`.
* **`closedform_b_J_boundary`**: if every other coordinate is of the boundary order (`γ_j = d/2`, `j ≠ 0`, e.g.
  the Matérn model in `d = 4`), both inverse entries equal one and the efficiency is `eff_tap · eff_freq`.

Inputs beyond `GridModelPaper`: `ass:C` for the Whittle matrix (`WhGrowth`, `Δ_hĨ_hΔ_h → Γ` positive definite,
as in `closedform_a2_general_whittle_inv`) and the leading-entry asymptotics `μ₀² Ĩ_{h,00} / J_{h,ττ} → 1`
(score `μ₀ s₀ = 1 + o(1)` on the cell; with `J = 0` the paper takes `s_τ ≡ 1`). This last input is derived for every
`GridModelPaper` in `ClosedformBJLead.whMat00_tendsto`, which also gives the versions without it
(`closedform_b_J'`, `closedform_b_J_boundary'`, with the companion CLT).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric
open GaussianLean.DecoupledInverse

namespace MLEJets.ClosedformBJ

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The leading regressor is `a^h_0 ≡ 1`, for any `J`. -/
lemma a_zero_eq_one (M : GridModelPaper D f μ e β γ γR) (N : ℕ) (k : Fin d → ℤ) : D.a N k 0 = 1 :=
  div_self (M.positivity.B0_pos N k).ne'

/-- A diagonal entry of a positive definite `G_c` is one. -/
lemma gridGc_diag_eq_one (c : ℝ) (hpd : (gridGc e β γ c).PosDef) (j : Fin (J + 1)) :
    gridGc e β γ c j j = 1 := by
  by_cases h : γ j = d / 2
  · simp [gridGc, h]
  set I := ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(2 * γ j)) * gDir e β γ j u ^ 2
  have hI : 0 ≤ I := setIntegral_nonneg_of_ae_restrict (by
    refine Eventually.of_forall fun u => ?_
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
  have e1 : (∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(γ j + γ j)) * gDir e β γ j u * gDir e β γ j u)
      = I := by
    simp only [I]
    congr 1; ext u; rw [show γ j + γ j = 2 * γ j by ring]; ring
  have hG : gridGc e β γ c j j = I / I := by
    have : gridGc e β γ c j j = (∫ u in closedBall (0 : Freq d) (c * π),
        ‖u‖ ^ (-(γ j + γ j)) * gDir e β γ j u * gDir e β γ j u) / Real.sqrt (I * I) := by
      simp only [gridGc, h, or_self, ite_false]
      rfl
    rw [this, e1, Real.sqrt_mul_self hI]
  rcases hI.lt_or_eq with hp | hz
  · rw [hG]; exact div_self hp.ne'
  · have := hpd.diag_pos (i := j)
    rw [hG, ← hz, div_zero] at this
    exact absurd this (lt_irrefl 0)

/-- **`cor:closedform` (b), leading term, any `J`**: with the other coordinates estimated, the efficiency of the
spectral moment estimator of `μ₀` is `eff_tap · eff_freq · (Γ⁻¹)₀₀/(G_c⁻¹)₀₀`. -/
theorem closedform_b_J (M : GridModelPaper D f μ e β γ γR)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hDf : volume Dd ≠ ⊤)
    (hG : MLEJets.ClosedformA2W.WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (MLEJets.ClosedformA2W.whMat D f (volume.real Dd) N)) atTop (𝓝 Γ))
    (hΓpd : Γ.PosDef)
    (h00 : Tendsto (fun N => μ 0 ^ 2 * MLEJets.ClosedformA2W.whMat D f (volume.real Dd) N 0 0 /
      MLEJets.ClosedformBBound.jTauTau (volume.real Dd) (D.h N) d) atTop (𝓝 1)) :
    Tendsto (fun N => (MLEJets.ClosedformA2W.whMat D f (volume.real Dd) N)⁻¹ 0 0 /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ 0 0 / gramDiag (D.K N) (D.a N) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) *
        (Γ⁻¹ 0 0 / (gridGc e β γ D.c)⁻¹ 0 0))) := by
  obtain ⟨-, -, -, hp2, hp4, hV⟩ := MLEJets.ClosedformBMatern.taper_facts_d M.design.chi_smooth
    M.design.chi_compact hχD hχ0 hDf
  have hd0 : 0 < d := M.d_pos
  have hμ : μ 0 ≠ 0 := M.density.mu0_pos.ne'
  set W := fun N => MLEJets.ClosedformA2W.whMat D f (volume.real Dd) N
  have hX := tendsto_inv_apply_mul (MLEJets.ClosedformA2W.whGrowth_pos M hG) hΓ hΓpd.det_pos.ne' 0
  have hL := MLEJets.BallCount.closedform_b_limit hd0 M.design.L_pos M.design.K0_pos M.design.c_pos hμ
    M.design.h_pos M.design.h_tendsto D.χ Dd hV hp2 hp4
  have hg : (gridGc e β γ D.c)⁻¹ 0 0 ≠ 0 := (inv_diag_pos M.gram_posDef 0).ne'
  have hlim := ((hX.div h00 one_ne_zero).mul hL).div_const ((gridGc e β γ D.c)⁻¹ 0 0)
  rw [div_one] at hlim
  refine (hlim.congr' ?_).trans (le_of_eq (by congr 1; ring))
  filter_upwards [MLEJets.ClosedformA2W.whGrowth_pos M hG] with N hN
  have hw : W N 0 0 ≠ 0 := (hN 0).ne'
  have hh := M.design.h_pos N
  have hjt : MLEJets.ClosedformBBound.jTauTau (volume.real Dd) (D.h N) d ≠ 0 := by
    unfold MLEJets.ClosedformBBound.jTauTau; positivity
  rw [MLEJets.ClosedformBVar.gramDiag_eq_card (D.K N) (D.a N) 0 fun k _ => a_zero_eq_one M N k]
  have hb := MLEJets.ClosedformBBound.mu0_bound_eq (volume.real Dd) (D.h N) (μ 0) d hV hh
  rw [← hb]
  simp only [W, GridDesign.K] at hw ⊢
  have hκ : kappaChi D.χ D.L ≠ 0 := by
    have := M.design.L_pos
    unfold kappaChi; positivity
  simp only [Pi.div_apply, div_div_eq_mul_div]
  field_simp

/-- `Γ₀₀ = 1` for the limit of the normalized Whittle matrix. -/
lemma gamma_diag_eq_one (M : GridModelPaper D f μ e β γ γR) {V : ℝ}
    (hG : MLEJets.ClosedformA2W.WhGrowth D f γ V) {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (MLEJets.ClosedformA2W.whMat D f V N)) atTop (𝓝 Γ)) (j : Fin (J + 1)) :
    Γ j j = 1 := by
  have h1 : Tendsto (fun N => normalize (MLEJets.ClosedformA2W.whMat D f V N) j j) atTop (𝓝 (Γ j j)) :=
    (hΓ.apply_nhds j).apply_nhds j
  have h2 : Tendsto (fun N => normalize (MLEJets.ClosedformA2W.whMat D f V N) j j) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((MLEJets.ClosedformA2W.whGrowth_pos M hG).mono fun N hN =>
      (normalize_apply_self _ (hN j)).symm)
  exact tendsto_nhds_unique h1 h2

/-- **`cor:closedform` (b), leading term, every other coordinate of the boundary order** (e.g. Matérn `d = 4`):
`(Γ⁻¹)₀₀ = (G_c⁻¹)₀₀ = 1`, and the efficiency is `eff_tap · eff_freq` as the paper states. -/
theorem closedform_b_J_boundary (M : GridModelPaper D f μ e β γ γR) (hbd : ∀ b : Fin (J + 1), b ≠ 0 → γ b = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : D.χ 0 ≠ 0) (hDf : volume Dd ≠ ⊤)
    (hG : MLEJets.ClosedformA2W.WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (MLEJets.ClosedformA2W.whMat D f (volume.real Dd) N)) atTop (𝓝 Γ))
    (hΓpd : Γ.PosDef)
    (h00 : Tendsto (fun N => μ 0 ^ 2 * MLEJets.ClosedformA2W.whMat D f (volume.real Dd) N 0 0 /
      MLEJets.ClosedformBBound.jTauTau (volume.real Dd) (D.h N) d) atTop (𝓝 1)) :
    Tendsto (fun N => (MLEJets.ClosedformA2W.whMat D f (volume.real Dd) N)⁻¹ 0 0 /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ 0 0 / gramDiag (D.K N) (D.a N) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d))) := by
  have hΓ0 : Γ⁻¹ 0 0 = 1 := by
    refine inv_apply_self_of_posDef_col hΓpd 0 (gamma_diag_eq_one M hG hΓ 0) fun b hb => ?_
    have h0b : Γ 0 b = 0 := MLEJets.ClosedformA2W.whMat_gamma_col M hG hΓ (hbd b hb) 0 (Ne.symm hb)
    have := hΓpd.isHermitian.apply 0 b
    simp only [star_trivial] at this
    rw [this, h0b]
  have hG0 : (gridGc e β γ D.c)⁻¹ 0 0 = 1 := by
    refine inv_apply_self_of_posDef_col M.gram_posDef 0 (gridGc_diag_eq_one D.c M.gram_posDef 0) fun b hb => ?_
    simp [gridGc, hbd b hb, hb]
  have h := closedform_b_J M hχD hχ0 hDf hG hΓ hΓpd h00
  rw [hΓ0, hG0, div_one, mul_one] at h
  rw [hG0]
  simpa only [mul_one] using h

end MLEJets.ClosedformBJ
