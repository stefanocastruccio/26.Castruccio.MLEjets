import MLEJets.Bridge.P1CorVerifyAPaper
import MLEJets.Bridge.PdGramInf_58n
import GaussianLean.Eigenvalues.SubPencilSum
import GaussianLean.Eigenvalues.Ostrowski
import AsymptoticStats.ContrastTraces
import MLEJets.Bridge.ChristTwoSided_58d
import MLEJets.Bridge.LemPcSymbPaper_56a
import MLEJets.Bridge.GridUnif_58b
import GaussianLean.Tapers.NoiseComponents
import GaussianLean.Lattice.Bathtub
import GaussianLean.Lattice.LogEnvelopeIntegrals
import GaussianLean.Tapers.CloseRates
import GaussianLean.Traces.WaveCoords
import MLEJets.Bridge.NuisClauses_58a
import MLEJets.GridTaper.ClosedformBundleAllSharpCLT
import MLEJets.GridTaper.ClosedformBJLead
import MLEJets.GridTaper.ClosedformA1Ev_53z
import MLEJets.Bridge.ClausesA_58n
import MLEJets.Bridge.ClausesB_58n
import MLEJets.Bridge.GridThmGridPaperFinal_51m
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace RvM

section Taper
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set
variable {d : ℕ}

theorem taper_facts_x {d : ℕ} {χ : Freq d → ℝ} {Dd : Set (Freq d)} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχD : tsupport χ ⊆ Dd) (hχ0 : ∃ x, χ x ≠ 0) (hDf : volume Dd ≠ ⊤) :
    Integrable (fun x => χ x ^ 2) ∧ Integrable (fun x => χ x ^ 4) ∧ (∀ x ∉ Dd, χ x = 0) ∧
      0 < ∫ x, χ x ^ 2 ∧ 0 < ∫ x, χ x ^ 4 ∧ 0 < volume.real Dd := by
  obtain ⟨x₀, hχ0⟩ := hχ0
  have hc := hχs.continuous
  have hc2 : Continuous fun x => χ x ^ 2 := hc.pow 2
  have hc4 : Continuous fun x => χ x ^ 4 := hc.pow 4
  have hs2 : HasCompactSupport fun x => χ x ^ 2 := hχc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hs4 : HasCompactSupport fun x => χ x ^ 4 := hχc.comp_left (g := fun t : ℝ => t ^ 4) (by norm_num)
  have hoff : ∀ x ∉ Dd, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hχD h)
  have hp2 : 0 < ∫ x, χ x ^ 2 :=
    hc2.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs2 (fun x => by positivity) (x := x₀)
      (pow_ne_zero 2 hχ0)
  have hp4 : 0 < ∫ x, χ x ^ 4 :=
    hc4.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs4 (fun x => by positivity) (x := x₀)
      (pow_ne_zero 4 hχ0)
  refine ⟨hc2.integrable_of_hasCompactSupport hs2, hc4.integrable_of_hasCompactSupport hs4, hoff, hp2, hp4, ?_⟩
  have e2 : ∫ x in Dd, χ x ^ 2 = ∫ x, χ x ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hoff x hx]
  rcases (measureReal_nonneg (μ := volume) (s := Dd)).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 : volume Dd = 0 := by
      rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h
      exact h.resolve_right hDf
    rw [← e2, Measure.restrict_eq_zero.2 h0, integral_zero_measure] at hp2
    exact lt_irrefl _ hp2


theorem not_flat_x (hd : 0 < d) {χ : Freq d → ℝ} (hc : Continuous χ) (hcs : HasCompactSupport χ)
    {D : Set (Freq d)} (hχD : tsupport χ ⊆ D) (hχ0 : ∃ x, χ x ≠ 0) (k : ℝ) :
    ¬ ∀ᵐ x ∂(volume.restrict D), χ x ^ 2 = k := by
  obtain ⟨x₀, hχ0⟩ := hχ0
  intro h
  have := nontrivial_freq' hd
  set c := χ x₀ ^ 2
  have hc0 : 0 < c := by positivity
  -- a zero of `χ`
  obtain ⟨y, hy⟩ : ∃ y, y ∉ tsupport χ := by
    by_contra hall; push Not at hall
    exact hcs.isCompact.ne_univ (eq_univ_of_forall hall)
  have hy0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hsq : Continuous fun x => χ x ^ 2 := hc.pow 2
  -- `χ²` takes the value `c/2`
  obtain ⟨x0, hx0⟩ : ∃ x0, χ x0 ^ 2 = c / 2 := by
    have := intermediate_value_univ y x₀ hsq (show c / 2 ∈ Icc (χ y ^ 2) (χ x₀ ^ 2) by
      rw [hy0]; constructor <;> simp only [c] <;> nlinarith)
    exact this
  have hsub : ∀ x, 0 < χ x ^ 2 → x ∈ D := fun x hx =>
    hχD (subset_tsupport _ (fun h0 => by rw [h0] at hx; simp at hx))
  -- the two open sets
  obtain ⟨x1, hx1, hk1⟩ := exists_of_ae_restrict_open (P := fun x => χ x ^ 2 = k)
    (V := {x | 3 * c / 4 < χ x ^ 2}) (isOpen_lt continuous_const hsq) ⟨x₀, by simp only [mem_ofPred_eq]; linarith⟩
    (fun x hx => hsub x (by simp only [mem_ofPred_eq] at hx; linarith)) h
  obtain ⟨x2, hx2, hk2⟩ := exists_of_ae_restrict_open (P := fun x => χ x ^ 2 = k)
    (V := {x | c / 4 < χ x ^ 2} ∩ {x | χ x ^ 2 < 3 * c / 4})
    ((isOpen_lt continuous_const hsq).inter (isOpen_lt hsq continuous_const))
    ⟨x0, by simp only [mem_inter_iff, mem_ofPred_eq, hx0]; constructor <;> linarith⟩
    (fun x hx => hsub x (by simp only [mem_inter_iff, mem_ofPred_eq] at hx; linarith [hx.1])) h
  simp only [mem_ofPred_eq, mem_inter_iff] at hx1 hx2 hk1 hk2
  linarith [hx2.2]


end Taper

section Closed

open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson
open GaussianLean.DecoupledInverse MLEJets.ClosedformA2W MLEJets.ClosedformA2 MLEJets.ClosedformBJ ProbabilityTheory AsymptoticStats

variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

theorem closedform_a2_general_x (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) {bnd : ℕ → ℝ}
    (hW : Tendsto (fun N => (bnd N)⁻¹ / Real.log (1 / D.h N)) atTop
      (𝓝 (volume.real Dd / (2 * (2 * π) ^ d) * (shellA e j / Real.log 2) / μ 0 ^ 2))) :
    Tendsto (fun N => bnd N / (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j /
        gramDiag (D.K N) (D.a N) j)) atTop (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd)) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), D.χ x ^ 2 = (∫ y, D.χ y ^ 2) / volume.real Dd) →
      MLEJets.TaperEff.effTap volume D.χ Dd < 1) := by
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ :=
    taper_facts_x M.design.chi_smooth M.design.chi_compact hχD hχ0 hDf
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


theorem closedform_a2_whittle_x (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hD : MeasurableSet Dd)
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
  closedform_a2_general_x M j hj hχD hχ0 hD hDf
    (hW_whittle M j (volume.real Dd) hsm hbd happ)


theorem closedform_a2_general_whittle_x (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1)) (hj : γ j = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) :
    Tendsto (fun N => (whInfo D f (volume.real Dd) j N)⁻¹ /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)) atTop
        (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd)) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), D.χ x ^ 2 = (∫ y, D.χ y ^ 2) / volume.real Dd) →
      MLEJets.TaperEff.effTap volume D.χ Dd < 1) :=
  closedform_a2_whittle_x M j hj hχD hχ0 hD hDf (whSym_aesm M j) (whSym_hbd M j hj) (whSym_window M j hj)


theorem closedform_a2_general_whittle_inv_x (M : GridModelPaper D f μ e β γ γR) (j : Fin (J + 1))
    (hj : γ j = d / 2) {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) (hG : WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (whMat D f (volume.real Dd) N)) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef) :
    Tendsto (fun N => (whMat D f (volume.real Dd) N)⁻¹ j j /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)) atTop
        (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd)) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), D.χ x ^ 2 = (∫ y, D.χ y ^ 2) / volume.real Dd) →
      MLEJets.TaperEff.effTap volume D.χ Dd < 1) := by
  obtain ⟨H1, H2, H3⟩ := closedform_a2_general_whittle_x M j hj hχD hχ0 hD hDf
  refine ⟨?_, H2, H3⟩
  have h := (whMat_inv_mul_tendsto M hG hΓ hΓpd hj).mul H1
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [whGrowth_pos M hG] with N hN
  have hw : whInfo D f (volume.real Dd) j N ≠ 0 := by rw [← whMat_self]; exact (hN j).ne'
  field_simp


theorem closedform_b_J_x (M : GridModelPaper D f μ e β γ γR)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hDf : volume Dd ≠ ⊤)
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
  obtain ⟨-, -, -, hp2, hp4, hV⟩ := taper_facts_x M.design.chi_smooth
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


theorem closedform_b_J_boundary_x (M : GridModelPaper D f μ e β γ γR) (hbd : ∀ b : Fin (J + 1), b ≠ 0 → γ b = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hDf : volume Dd ≠ ⊤)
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
  have h := closedform_b_J_x M hχD hχ0 hDf hG hΓ hΓpd h00
  rw [hΓ0, hG0, div_one, mul_one] at h
  rw [hG0]
  simpa only [mul_one] using h


theorem closedform_b_Jp_x (M : GridModelPaper D f μ e β γ γR)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hDf : volume Dd ≠ ⊤)
    (hG : WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (whMat D f (volume.real Dd) N)) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' ∧
    Tendsto (fun N => (whMat D f (volume.real Dd) N)⁻¹ 0 0 /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ 0 0 / gramDiag (D.K N) (D.a N) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) *
        (Γ⁻¹ 0 0 / (gridGc e β γ D.c)⁻¹ 0 0))) := by
  obtain ⟨-, -, -, -, -, hV⟩ := taper_facts_x M.design.chi_smooth
    M.design.chi_compact hχD hχ0 hDf
  obtain ⟨hpd, hclt⟩ := thm_grid_a_J_full D f μ e β γ γR M ξ hξ hY
  exact ⟨hpd, hclt, closedform_b_J_x M hχD hχ0 hDf hG hΓ hΓpd (whMat00_tendsto M hV)⟩


theorem closedform_b_J_boundaryp_x (M : GridModelPaper D f μ e β γ γR)
    (hbd : ∀ b : Fin (J + 1), b ≠ 0 → γ b = d / 2)
    {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hG : WhGrowth D f γ (volume.real Dd))
    {Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hΓ : Tendsto (fun N => normalize (whMat D f (volume.real Dd) N)) atTop (𝓝 Γ)) (hΓpd : Γ.PosDef)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' ∧
    Tendsto (fun N => (whMat D f (volume.real Dd) N)⁻¹ 0 0 /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ 0 0 / gramDiag (D.K N) (D.a N) 0)) atTop
      (𝓝 (MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d))) ∧
    MLEJets.TaperEff.effTap volume D.χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) < 1 := by
  obtain ⟨i2, i4, hoff, -, -, hV⟩ := taper_facts_x M.design.chi_smooth
    M.design.chi_compact hχD hχ0 hDf
  obtain ⟨hpd, hclt⟩ := thm_grid_a_J_full D f μ e β γ γR M ξ hξ hY
  refine ⟨hpd, hclt, closedform_b_J_boundary_x M hbd hχD hχ0 hDf hG hΓ hΓpd (whMat00_tendsto M hV), ?_⟩
  have hfreq := MLEJets.ClosedformBMatern.effFreq_lt_one M.d_pos M.design.c_pos M.design.c_lt_one
  have hle := MLEJets.TaperEff.effTap_le_one hD hDf hV i2 i4 hoff
  calc _ ≤ 1 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d) := by
        have := M.design.c_pos
        gcongr
    _ < 1 := by rw [one_mul]; exact hfreq


end Closed

section Eff
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson MLEJets.ClosedformA2W RvKA
open Matrix MLEJets.ClosedformA2
variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
theorem closedform_eff_lt_one_x (M : GridModelPaper D f μ e β γ γR) {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hχ0 : ∃ x, D.χ x ≠ 0)
    (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤) :
    MLEJets.TaperEff.effTap volume D.χ Dd < 1 ∧ (∀ᶠ N in atTop, (whMat D f (volume.real Dd) N).PosDef) ∧ ∀ j,
      (∃ c > 0, ∀ᶠ N in atTop, c ≤ (whMat D f (volume.real Dd) N)⁻¹ j j /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)) ∧
      ∀ ρ > MLEJets.TaperEff.effTap volume D.χ Dd, ∀ᶠ N in atTop, (whMat D f (volume.real Dd) N)⁻¹ j j /
        (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j) ≤ ρ := by
  classical
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ :=
    taper_facts_x M.design.chi_smooth M.design.chi_compact hχD hχ0 hDf
  have hlt := MLEJets.ClosedformSmall.effTap_lt_one hD hDf hV i2 i4 hoff
    (not_flat_x M.d_pos M.design.chi_smooth.continuous M.design.chi_compact hχD hχ0 _)
  have heff : 0 < MLEJets.TaperEff.effTap volume D.χ Dd := by unfold MLEJets.TaperEff.effTap; positivity
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap D.χ D.L Dd hV hp2 hp4
  set V := volume.real Dd
  set eff := MLEJets.TaperEff.effTap volume D.χ Dd
  have hμ := M.density.mu0_pos
  have hL := M.design.L_pos
  have hGpd := M.gram_posDef
  set G := gridGc e β γ D.c
  set W := whMat D f V
  set dg := fun N j => gramDiag (D.K N) (D.a N) j
  set κ0 := V / (2 * (2 * π) ^ d)
  set c0 := V / (μ 0 ^ 2 * D.L ^ d)
  have hκ0 : 0 < κ0 := by positivity
  have hc0 : 0 < c0 := by positivity
  set I : Fin (J + 1) → Fin (J + 1) → ℝ := fun i k => ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG e β γ i u * PhiG e β γ k u
  set Q := (D.L / (2 * π)) ^ d / 2
  have hQ : 0 < Q := by positivity
  have hIpos : ∀ j, γ j < d / 2 → 0 < I j j := fun j hj => M.gcHyp.integral_Phi_sq_pos j (by linarith)
  have hlog : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    have : Tendsto (fun N => 1 / D.h N) atTop atTop := by
      simp only [one_div]; exact tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    exact Real.tendsto_log_atTop.comp this
  have hbd : ∀ j, ¬ γ j < d / 2 → γ j = d / 2 := fun j hj => le_antisymm (M.gamma_le j) (not_lt.1 hj)
  -- lower rates of `D`
  have hdI : ∀ j, γ j < d / 2 → ∃ c > 0, ∀ᶠ N in atTop, c * D.h N ^ (2 * γ j - d) ≤ dg N j := fun j hj => M.diag_rate_interior j hj
  have hdB : ∀ j, γ j = d / 2 → ∃ c > 0, ∀ᶠ N in atTop, c * Real.log (1 / D.h N) ≤ dg N j := fun j hj => by
    have hj0 : j ≠ 0 := fun h => by
      rw [h, M.gamma_zero] at hj; have : (0 : ℝ) < d := by exact_mod_cast M.d_pos
      linarith
    obtain ⟨c, hc, h⟩ := M.gridRegJ.diag_rate_pos j hj0
    exact ⟨c, hc, h.mono fun N hN => by simpa [hj] using hN⟩
  have hdpos : ∀ᶠ N in atTop, ∀ j, 0 < dg N j := eventually_all.2 fun j => by
    by_cases hj : γ j < d / 2
    · obtain ⟨c, hc, h⟩ := hdI j hj
      exact h.mono fun N hN => (mul_pos hc (Real.rpow_pos_of_pos (M.design.h_pos N) _)).trans_le hN
    · obtain ⟨c, hc, h⟩ := hdB j (hbd j hj)
      filter_upwards [h, hlog.eventually_gt_atTop 0] with N h1 h2
      exact (mul_pos hc h2).trans_le h1
  -- the normalised matrices
  set Mn : ℕ → Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun N i k => W N i k / (c0 * (√(dg N i) * √(dg N k)))
  set P : ℕ → Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun N i k =>
    if γ i < d / 2 ∧ γ k < d / 2 then κ0 * ballMat D f N i k / (c0 * (√(dg N i) * √(dg N k))) else Mn N i k
  have hMt : ∀ N, (Mn N)ᵀ = Mn N := fun N => by
    ext i k
    show whMat D f V N k i / (c0 * (√(dg N k) * √(dg N i))) = whMat D f V N i k / (c0 * (√(dg N i) * √(dg N k)))
    rw [whMat_comm V N k i, mul_comm (√(dg N k))]
  -- diagonal boundary entry
  have hbb : ∀ j, γ j = d / 2 → Tendsto (fun N => Mn N j j) atTop (𝓝 1) := fun j hj => by
    have h1 := (closedform_a2_general_whittle_x M j hj hχD hχ0 hD hDf).1
    have hinv : IsUnit (gridGc e β γ D.c).det := isUnit_iff_ne_zero.2 hGpd.det_pos.ne'
    have h2 := MLEJets.ClosedformSmall.gridGc_inv_apply_self e β γ D.c hj hinv
    have h3 := (h1.inv₀ heff.ne').mul_const eff
    rw [inv_mul_cancel₀ heff.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [hdpos] with N hN
    have hd := hN j
    simp only [Mn, W]
    rw [whMat_self, Real.mul_self_sqrt hd.le, h2, mul_one, hκ, inv_div]
    simp only [dg] at hd ⊢
    by_cases hw : whInfo D f V j N = 0
    · rw [show whInfo D f (volume.real Dd) j N = 0 from hw]; simp
    · have hw' : whInfo D f (volume.real Dd) j N ≠ 0 := hw
      show _ = whInfo D f (volume.real Dd) j N / _
      simp only [c0]
      field_simp
  -- cross entries
  have hcross : ∀ b k, γ b = d / 2 → γ k < d / 2 → Tendsto (fun N => Mn N b k) atTop (𝓝 0) := fun b k hb hk => by
    obtain ⟨C, hC⟩ := whMat_cross_le M V hb hk
    obtain ⟨cb, hcb, hbev⟩ := hdB b hb
    obtain ⟨ck, hck, hkev⟩ := hdI k hk
    have hlim : Tendsto (fun N => |C| / (c0 * (√cb * √ck)) * (√(Real.log (1 / D.h N)))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)).const_mul (|C| / (c0 * (√cb * √ck)))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, hbev, hkev, hlog.eventually_gt_atTop 0] with N h1 h2 h3 h4
    have hh := M.design.h_pos N
    set x := D.h N ^ (2 * γ k - d)
    have hx : 0 < x := Real.rpow_pos_of_pos hh _
    have hsx := Real.sqrt_pos.2 hx
    have hsl := Real.sqrt_pos.2 h4
    have hcb' := Real.sqrt_pos.2 hcb
    have hck' := Real.sqrt_pos.2 hck
    have h5 : √cb * √(Real.log (1 / D.h N)) ≤ √(dg N b) := by rw [← Real.sqrt_mul hcb.le]; exact Real.sqrt_le_sqrt h2
    have h6 : √ck * √x ≤ √(dg N k) := by rw [← Real.sqrt_mul hck.le]; exact Real.sqrt_le_sqrt h3
    have h7 : 0 < c0 * ((√cb * √(Real.log (1 / D.h N))) * (√ck * √x)) := by positivity
    simp only [Mn, W]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ c0 * (√(dg N b) * √(dg N k)))]
    calc _ ≤ (|C| * √x) / (c0 * ((√cb * √(Real.log (1 / D.h N))) * (√ck * √x))) := by
          refine div_le_div₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hsx.le)) h7 ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 (by positivity) (Real.sqrt_nonneg _)) hc0.le
      _ = _ := by field_simp
  have hPlim : ∀ i k, Tendsto (fun N => P N i k) atTop (𝓝 (G i k)) := fun i k => by
    by_cases hi : γ i < d / 2
    · by_cases hk : γ k < d / 2
      · simp only [P, hi, hk, and_self, ite_true]
        have a1 := ball_scaled M i k (by linarith)
        have a2 := diag_scaled M i hi
        have a3 := diag_scaled M k hk
        have a4 := (a1.const_mul κ0).div ((a2.sqrt.mul a3.sqrt).const_mul c0) (by
          have := hIpos i hi; have := hIpos k hk
          have p1 := Real.sqrt_pos.2 (mul_pos hQ (hIpos i hi)); have p2 := Real.sqrt_pos.2 (mul_pos hQ (hIpos k hk))
          exact (mul_pos hc0 (mul_pos p1 p2)).ne')
        have e1 : κ0 * ((μ 0 ^ 2)⁻¹ * I i k) / (c0 * (√(Q * I i i) * √(Q * I k k))) = G i k := by
          have p1 := Real.sqrt_pos.2 (hIpos i hi); have p2 := Real.sqrt_pos.2 (hIpos k hk)
          rw [show G i k = _ from M.gcHyp.gridGc_eq_of_lt i k hi hk, Real.sqrt_mul hQ.le, Real.sqrt_mul hQ.le,
            show √Q * √(I i i) * (√Q * √(I k k)) = (√Q * √Q) * (√(I i i) * √(I k k)) by ring, Real.mul_self_sqrt hQ.le,
            Real.sqrt_mul (hIpos i hi).le]
          have p3 : κ0 * (μ 0 ^ 2)⁻¹ = c0 * Q := by simp only [κ0, c0, Q]; rw [div_pow]; field_simp
          show κ0 * ((μ 0 ^ 2)⁻¹ * I i k) / (c0 * (Q * (√(I i i) * √(I k k)))) = I i k / (√(I i i) * √(I k k))
          rw [← mul_assoc, p3, ← mul_assoc c0 Q, mul_div_mul_left _ _ (mul_pos hc0 hQ).ne']
        rw [← e1]
        refine a4.congr fun N => ?_
        have hh := M.design.h_pos N
        have q1 : ∀ l, √(D.h N ^ ((d : ℝ) - (γ l + γ l)) * gramDiag (D.K N) (D.a N) l) = D.h N ^ ((d : ℝ) / 2 - γ l) * √(dg N l) := fun l => by
          rw [Real.sqrt_mul (Real.rpow_nonneg hh.le _)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
        have q2 : D.h N ^ ((d : ℝ) - (γ i + γ k)) = D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k) := by
          rw [← Real.rpow_add hh]; congr 1; ring
        show κ0 * (D.h N ^ ((d : ℝ) - (γ i + γ k)) * ballMat D f N i k) / (c0 * (√(D.h N ^ ((d : ℝ) - (γ i + γ i)) * gramDiag (D.K N) (D.a N) i) *
          √(D.h N ^ ((d : ℝ) - (γ k + γ k)) * gramDiag (D.K N) (D.a N) k))) = _
        rw [q1, q1, q2]
        have hz : D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k) ≠ 0 :=
          (mul_pos (Real.rpow_pos_of_pos hh _) (Real.rpow_pos_of_pos hh _)).ne'
        rw [show κ0 * (D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k) * ballMat D f N i k) =
            (D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k)) * (κ0 * ballMat D f N i k) by ring,
          show c0 * (D.h N ^ ((d : ℝ) / 2 - γ i) * √(dg N i) * (D.h N ^ ((d : ℝ) / 2 - γ k) * √(dg N k))) =
            (D.h N ^ ((d : ℝ) / 2 - γ i) * D.h N ^ ((d : ℝ) / 2 - γ k)) * (c0 * (√(dg N i) * √(dg N k))) by ring, mul_div_mul_left _ _ hz]
      · have hk' := hbd k hk
        have hne : i ≠ k := fun h => hk (h ▸ hi)
        have e1 : G i k = 0 := by simp [G, gridGc, hk', hne]
        simp only [P, hk, and_false, ite_false]
        rw [e1]
        refine (hcross k i hk' hi).congr fun N => ?_
        exact congrFun (congrFun (hMt N) i) k
    · have hi' := hbd i hi
      simp only [P, hi, false_and, ite_false]
      by_cases hik : i = k
      · subst hik
        have e1 : G i i = 1 := by simp [G, gridGc, hi']
        rw [e1]; exact hbb i hi'
      · have e1 : G i k = 0 := by simp [G, gridGc, hi', hik]
        have hk : γ k < d / 2 := by
          rcases lt_or_gt_of_ne hik with h | h
          · have := M.gamma_mono h; have := M.gamma_le k; linarith
          · have := M.gamma_mono h; linarith
        rw [e1]; exact hcross i k hi' hk
  -- `Mn - P` is a Gram matrix
  have hint : ∀ᶠ N in atTop, ∀ i k, IntegrableOn (fun ω => whSym D f i N ω * whSym D f k N ω) (whCell (D.h N)) := by
    choose K hK using fun l => whSym_abs_bound M l
    filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hN i k
    refine Measure.integrableOn_of_bounded (M := |K i| * |K k|) (MLEJets.ClosedformBJ.volume_whCell_lt_top _).ne
      (((measurable_whSym M i N).mul (measurable_whSym M k N)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_whCell _)] with ω hω
    have hb : ∀ l, |whSym D f l N ω| ≤ |K l| := fun l => by
      refine (hK l N hN ω hω).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [M.gamma_nonneg l]))
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb i) (hb k) (abs_nonneg _) (abs_nonneg _)
  have hMP : ∀ᶠ N in atTop, ∀ x, x ⬝ᵥ P N *ᵥ x ≤ x ⬝ᵥ Mn N *ᵥ x := by
    filter_upwards [hint, hdpos] with N hN hdN x
    have hsub : closedBall (0 : Freq d) (D.c * π / D.h N) ⊆ whCell (D.h N) :=
      (closedBall_subset_closedBall (div_le_div_of_nonneg_right (mul_le_of_le_one_left Real.pi_pos.le M.design.c_lt_one.le)
        (M.design.h_pos N).le)).trans closedBall_subset_whCell
    set R := whCell (D.h N) \ closedBall (0 : Freq d) (D.c * π / D.h N)
    set y : Fin (J + 1) → ℝ := fun i => if γ i < d / 2 then x i / √(dg N i) else 0
    have hsplit : ∀ i k, γ i < d / 2 → γ k < d / 2 → Mn N i k - P N i k =
        κ0 / c0 * (√(dg N i))⁻¹ * (√(dg N k))⁻¹ * ∫ ω in R, whSym D f i N ω * whSym D f k N ω := fun i k hi hk => by
      have h1 := setIntegral_sdiff measurableSet_closedBall (hN i k) hsub
      have e2 : P N i k = κ0 * ballMat D f N i k / (c0 * (√(dg N i) * √(dg N k))) := by simp only [P, hi, hk, and_self, ite_true]
      have e3 : Mn N i k = κ0 * (∫ ω in whCell (D.h N), whSym D f i N ω * whSym D f k N ω) / (c0 * (√(dg N i) * √(dg N k))) := rfl
      rw [e2, e3, show ∫ ω in R, whSym D f i N ω * whSym D f k N ω = _ from h1, ballMat]
      have s1 := (Real.sqrt_pos.2 (hdN i)).ne'; have s2 := (Real.sqrt_pos.2 (hdN k)).ne'
      generalize (∫ ω in whCell (D.h N), whSym D f i N ω * whSym D f k N ω) = A₁
      generalize (∫ ω in closedBall (0 : Freq d) (D.c * π / D.h N), whSym D f i N ω * whSym D f k N ω) = A₂
      generalize √(dg N i) = q₁ at s1 ⊢
      generalize √(dg N k) = q₂ at s2 ⊢
      clear_value κ0 c0
      field_simp
    have hzero : ∀ i k, ¬(γ i < d / 2 ∧ γ k < d / 2) → Mn N i k - P N i k = 0 := fun i k h => by
      simp only [P, h, ite_false, sub_self]
    have e1 : x ⬝ᵥ Mn N *ᵥ x - x ⬝ᵥ P N *ᵥ x = κ0 / c0 * ∫ ω in R, (∑ i, y i * whSym D f i N ω) ^ 2 := by
      have hNR : ∀ i k, IntegrableOn (fun ω => whSym D f i N ω * whSym D f k N ω) R := fun i k => (hN i k).mono_set sdiff_subset
      have e2 : ∀ ω, (∑ i, y i * whSym D f i N ω) ^ 2 = ∑ i, ∑ k, y i * y k * (whSym D f i N ω * whSym D f k N ω) := fun ω => by
        rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      simp only [e2]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hNR i k).const_mul _, quad_entry, quad_entry,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => (hNR i k).const_mul _, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, show x i * Mn N i k * x k - x i * P N i k * x k = x i * x k * (Mn N i k - P N i k) by ring]
      by_cases h : γ i < d / 2 ∧ γ k < d / 2
      · rw [hsplit i k h.1 h.2]; simp only [y, h.1, h.2, ite_true]; ring
      · rw [hzero i k h]
        have : y i * y k = 0 := by
          rcases not_and_or.1 h with h' | h' <;> simp [y, h']
        rw [this]; ring
    have h2 : 0 ≤ κ0 / c0 * ∫ ω in R, (∑ i, y i * whSym D f i N ω) ^ 2 :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    linarith
  have hkey : ∀ a : ℝ, 0 < a → a < 1 → ∀ᶠ N in atTop, (Mn N).PosDef ∧ ∀ j, (Mn N)⁻¹ j j ≤ a⁻¹ * G⁻¹ j j := fun a ha ha1 => by
    filter_upwards [quad_lower_ev hGpd hPlim ha1, hMP] with N h1 h2
    exact inv_diag_le hGpd (hMt N) ha fun x => (h1 x).trans (h2 x)
  -- back to `W`
  have hWM : ∀ᶠ N in atTop, W N = diagonal (fun i => √(dg N i)) * (c0 • Mn N) * diagonal (fun i => √(dg N i)) := by
    filter_upwards [hdpos] with N hN
    ext i k
    have := (Real.sqrt_pos.2 (hN i)).ne'; have := (Real.sqrt_pos.2 (hN k)).ne'
    rw [mul_diagonal, diagonal_mul, show (c0 • Mn N) i k = c0 * (W N i k / (c0 * (√(dg N i) * √(dg N k)))) from rfl]
    field_simp
  have hWpd : ∀ᶠ N in atTop, (W N).PosDef ∧ ∀ j, (W N)⁻¹ j j = (Mn N)⁻¹ j j / (c0 * dg N j) := by
    filter_upwards [hWM, hkey (1 / 2) (by norm_num) (by norm_num), hdpos] with N h1 h2 h3
    have hs : ∀ i, √(dg N i) ≠ 0 := fun i => (Real.sqrt_pos.2 (h3 i)).ne'
    set T := diagonal (fun i => √(dg N i))
    set T' := diagonal (fun i => (√(dg N i))⁻¹)
    have hTT : T * T' = 1 := by
      simp only [T, T', diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs i)
    have hu : IsUnit (Mn N).det := isUnit_iff_ne_zero.2 h2.1.det_pos.ne'
    have e1 : W N * (T' * (c0⁻¹ • (Mn N)⁻¹) * T') = 1 := by
      have hT'T : T' * T = 1 := mul_eq_one_comm.1 hTT
      rw [h1]
      calc T * (c0 • Mn N) * T * (T' * (c0⁻¹ • (Mn N)⁻¹) * T') = T * (c0 • Mn N) * (T * T') * (c0⁻¹ • (Mn N)⁻¹) * T' := by simp only [Matrix.mul_assoc]
        _ = T * ((c0 • Mn N) * (c0⁻¹ • (Mn N)⁻¹)) * T' := by rw [hTT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0.ne', one_smul, mul_nonsing_inv _ hu, Matrix.mul_one, hTT]
    refine ⟨?_, fun j => ?_⟩
    · have hinj : Function.Injective T.vecMul := by
        refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 ?_)
        exact isUnit_iff_ne_zero.2 (by simp only [T, det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hs i)
      have h4 := (h2.1.smul hc0).mul_mul_conjTranspose_same hinj
      rw [conjTranspose_eq_transpose_of_trivial, show Tᵀ = T from diagonal_transpose _, ← h1] at h4
      exact h4
    · rw [inv_eq_right_inv e1]
      rw [show (T' * (c0⁻¹ • (Mn N)⁻¹) * T') j j = (√(dg N j))⁻¹ * (c0⁻¹ * (Mn N)⁻¹ j j) * (√(dg N j))⁻¹ by
        simp only [T', mul_diagonal, diagonal_mul]; rfl]
      have h5 := Real.mul_self_sqrt (h3 j).le
      have hsj := hs j
      rw [← h5]; simp only [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
      field_simp
  have hratio : ∀ j, ∀ᶠ N in atTop, (W N)⁻¹ j j / (μ 0 ^ 2 * kappaChi D.χ D.L * G⁻¹ j j / gramDiag (D.K N) (D.a N) j) =
      eff * ((Mn N)⁻¹ j j / G⁻¹ j j) := fun j => by
    filter_upwards [hWpd, hdpos] with N h1 h2
    have hg : 0 < G⁻¹ j j := hGpd.inv.diag_pos
    have hdj : gramDiag (D.K N) (D.a N) j ≠ 0 := (h2 j).ne'
    rw [h1.2 j, hκ]
    simp only [c0, dg]
    field_simp
  refine ⟨hlt, hWpd.mono fun N h => h.1, fun j => ⟨?_, fun ρ hρ => ?_⟩⟩
  · -- `(Mn⁻¹)_jj ≥ 1/Mn_jj`, `Mn_jj` bounded
    have hg : 0 < G⁻¹ j j := hGpd.inv.diag_pos
    obtain ⟨C, hC0, hC⟩ : ∃ C > 0, ∀ᶠ N in atTop, Mn N j j ≤ C := by
      by_cases hj : γ j < d / 2
      · obtain ⟨K, hK⟩ := whSym_abs_bound M j
        obtain ⟨c, hc, hce⟩ := hdI j hj
        have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
        have hd0 : (0 : ℝ) < d := by exact_mod_cast M.d_pos
        have hrr : 0 < √(d : ℝ) * π := by positivity
        have hi1 : ∀ r : ℝ, IntegrableOn (fun u : Freq d => ‖u‖ ^ (-(2 * γ j))) (closedBall 0 r) volume := fun r =>
          (integrableOn_ball_of_norm_le_rpow (by rw [hfin]; exact M.d_pos) (C := 1) (α := 2 * γ j) (r := r + 1) (by rw [hfin]; linarith)
            (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (by positivity), one_mul])
            (measurable_norm.pow_const _).aestronglyMeasurable).mono_set (closedBall_subset_ball (by linarith))
        set A := ∫ u in closedBall (0 : Freq d) (√d * π), ‖u‖ ^ (-(2 * γ j))
        have hA : 0 ≤ A := integral_nonneg fun u => by positivity
        refine ⟨κ0 * (K ^ 2 * A) / (c0 * c) + 1, by positivity, ?_⟩
        filter_upwards [hce, hdpos, M.design.h_tendsto.eventually (ge_mem_nhds one_pos), hint] with N h1 h2 hN hiN
        have hh := M.design.h_pos N
        have hsc : ∫ ω in closedBall (0 : Freq d) (√d * π / D.h N), ‖ω‖ ^ (-(2 * γ j)) = D.h N ^ (2 * γ j - d) * A := by
          have h3 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Freq d)))
            (fun w : Freq d => ‖w‖ ^ (-(2 * γ j))) (closedBall (0 : Freq d) (√d * π)) (inv_pos.2 hh)
          rw [smul_closedBall _ _ hrr.le, smul_zero, hfin, Real.norm_of_nonneg (inv_pos.2 hh).le, inv_mul_eq_div, smul_eq_mul] at h3
          have h4 : ∫ u in closedBall (0 : Freq d) (√d * π), ‖(D.h N)⁻¹ • u‖ ^ (-(2 * γ j)) = D.h N ^ (2 * γ j) * A := by
            simp only [A]; rw [← integral_const_mul]; congr 1; funext u
            rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hh).le, Real.mul_rpow (inv_pos.2 hh).le (norm_nonneg _), Real.inv_rpow hh.le,
              Real.rpow_neg hh.le, inv_inv]
          rw [h4, inv_pow, inv_inv] at h3
          have hp : D.h N ^ d ≠ 0 := (pow_pos hh d).ne'
          rw [Real.rpow_sub hh, Real.rpow_natCast, div_mul_eq_mul_div, h3]; field_simp
        have hWle : W N j j ≤ κ0 * (K ^ 2 * (D.h N ^ (2 * γ j - d) * A)) := by
          simp only [W, whMat]
          refine mul_le_mul_of_nonneg_left ?_ hκ0.le
          rw [← hsc, ← integral_const_mul]
          have hae : ∀ᵐ ω ∂(volume.restrict (whCell (D.h N))), whSym D f j N ω * whSym D f j N ω ≤ K ^ 2 * ‖ω‖ ^ (-(2 * γ j)) := by
            filter_upwards [ae_restrict_mem (measurableSet_whCell _), ae_restrict_of_ae (ae_ne_zero_freq M.d_pos)] with ω hω hω0
            have hn := norm_pos_iff.2 hω0
            have h5 := hK N hN ω hω
            have h6 : (1 + ‖ω‖) ^ (-γ j) ≤ ‖ω‖ ^ (-γ j) := Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith [M.gamma_nonneg j])
            have h7 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h5) (Real.rpow_pos_of_pos (by positivity) _)
            have h8 := h5.trans (mul_le_mul_of_nonneg_left h6 h7)
            calc _ = |whSym D f j N ω| ^ 2 := by rw [sq_abs, sq]
              _ ≤ (K * ‖ω‖ ^ (-γ j)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h8 2
              _ = _ := by rw [mul_pow, ← Real.rpow_natCast (‖ω‖ ^ (-γ j)), ← Real.rpow_mul hn.le]; congr 2; push_cast; ring
          have hi2 : IntegrableOn (fun ω : Freq d => K ^ 2 * ‖ω‖ ^ (-(2 * γ j))) (closedBall 0 (√d * π / D.h N)) volume := (hi1 (√d * π / D.h N)).const_mul (K ^ 2)
          exact (integral_mono_ae (hiN j j) (hi2.mono_set whCell_subset_closedBall) hae).trans
            (setIntegral_mono_set hi2 (Eventually.of_forall fun ω => by positivity) (Eventually.of_forall whCell_subset_closedBall))
        have hx : 0 < D.h N ^ (2 * γ j - d) := Real.rpow_pos_of_pos hh _
        simp only [Mn]
        rw [Real.mul_self_sqrt (h2 j).le]
        calc W N j j / (c0 * dg N j) ≤ κ0 * (K ^ 2 * (D.h N ^ (2 * γ j - d) * A)) / (c0 * (c * D.h N ^ (2 * γ j - d))) :=
              div_le_div₀ (by positivity) hWle (by positivity) (mul_le_mul_of_nonneg_left h1 hc0.le)
          _ = κ0 * (K ^ 2 * A) / (c0 * c) := by field_simp
          _ ≤ _ := by linarith
      · exact ⟨2, by norm_num, (hbb j (hbd j hj)).eventually (ge_mem_nhds (by norm_num))⟩
    refine ⟨eff * (C⁻¹ / G⁻¹ j j), by positivity, ?_⟩
    filter_upwards [hratio j, hkey (1 / 2) (by norm_num) (by norm_num), hC] with N h1 h2 h3
    rw [h1]
    have h4 := quad_cauchy h2.1 j (Pi.single j 1)
    have h5 : (Pi.single j (1 : ℝ) : Fin (J + 1) → ℝ) ⬝ᵥ Mn N *ᵥ Pi.single j 1 = Mn N j j := by simp
    rw [h5] at h4
    simp only [Pi.single_eq_same, one_pow] at h4
    have h6 : 0 < (Mn N)⁻¹ j j := h2.1.inv.diag_pos
    have h7 : C⁻¹ ≤ (Mn N)⁻¹ j j := by
      rw [inv_le_iff_one_le_mul₀ hC0]; exact h4.trans (mul_le_mul_of_nonneg_left h3 h6.le)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h7 hg.le) heff.le
  · have hg : 0 < G⁻¹ j j := hGpd.inv.diag_pos
    have hρ0 : 0 < ρ := heff.trans hρ
    have ha : 0 < eff / ρ := by positivity
    have ha1 : eff / ρ < 1 := by rw [div_lt_one hρ0]; exact hρ
    filter_upwards [hratio j, hkey (eff / ρ) ha ha1] with N h1 h2
    rw [h1]
    calc eff * ((Mn N)⁻¹ j j / G⁻¹ j j) ≤ eff * ((eff / ρ)⁻¹ * G⁻¹ j j / G⁻¹ j j) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h2.2 j) hg.le) heff.le
      _ = ρ := by field_simp
end Eff

section Ev
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson
open GaussianLean.DecoupledInverse MLEJets.ClosedformA2W MLEJets.ClosedformA2 MLEJets.ClosedformBJ
variable {d J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- Bound divided by asymptotic variance, for `μ_j`. -/
def effRatio (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (V : ℝ)
    (j : Fin (J + 1)) (N : ℕ) : ℝ :=
  (whMat D f V N)⁻¹ j j / (μ 0 ^ 2 * kappaChi D.χ D.L * (gridGc e β γ D.c)⁻¹ j j / gramDiag (D.K N) (D.a N) j)

/-- **`cor:closedform`, smoothness known, every linear jet model, any taper `χ ≢ 0`** (the grid meets `{χ ≠ 0}` for small `h` only).
(1) every coordinate: same rate as maximum likelihood, efficiency below one; (2) boundary coordinate: the limit is `eff_tap < 1`; (3) leading
coordinate: `eff_tap·eff_freq·(Γ⁻¹)₀₀/(Γ_c⁻¹)₀₀`, and `eff_tap·eff_freq` if every other coordinate has the boundary order (or there is none). -/
theorem cor_closedform_known (M : GridModelPaperEv D f μ e β γ γR) {Dd : Set (Freq d)} (hχD : tsupport D.χ ⊆ Dd) (hD : MeasurableSet Dd)
    (hDf : volume Dd ≠ ⊤) :
    let eT := MLEJets.TaperEff.effTap volume D.χ Dd
    let eF := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (D.c * π) ^ d / (2 * π) ^ d
    let R := effRatio D f μ e β γ (volume.real Dd)
    eT < 1 ∧ (∀ j, (∃ c > 0, ∀ᶠ N in atTop, c ≤ R j N) ∧ ∀ ρ > eT, ∀ᶠ N in atTop, R j N ≤ ρ) ∧
    (WhGrowth D f γ (volume.real Dd) → ∀ Γ : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ,
      Tendsto (fun N => normalize (whMat D f (volume.real Dd) N)) atTop (𝓝 Γ) → Γ.PosDef →
      (∀ j, γ j = d / 2 → Tendsto (R j) atTop (𝓝 eT)) ∧
      Tendsto (R 0) atTop (𝓝 (eT * eF * (Γ⁻¹ 0 0 / (gridGc e β γ D.c)⁻¹ 0 0))) ∧
      ((∀ b : Fin (J + 1), b ≠ 0 → γ b = d / 2) → Tendsto (R 0) atTop (𝓝 (eT * eF)) ∧ eT * eF < 1)) := by
  intro eT eF R
  obtain ⟨N₀, Ms⟩ := M.exists_shift
  have hχ0 : ∃ x, (D.shift N₀).χ x ≠ 0 := by obtain ⟨m, hm⟩ := Ms.design.chi_hit 0; exact ⟨_, hm⟩
  have hRs : ∀ j N, effRatio (D.shift N₀) f μ e β γ (volume.real Dd) j N = R j (N + N₀) := fun j N => rfl
  have back : ∀ {p : ℕ → Prop}, (∀ᶠ N in atTop, p (N + N₀)) → ∀ᶠ N in atTop, p N := fun {p} h => by
    obtain ⟨a, ha⟩ := eventually_atTop.1 h
    exact eventually_atTop.2 ⟨a + N₀, fun b hb => by have := ha (b - N₀) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this⟩
  obtain ⟨h1, -, h2⟩ := closedform_eff_lt_one_x Ms hχD hχ0 hD hDf
  refine ⟨h1, fun j => ⟨?_, fun ρ hρ => back ((h2 j).2 ρ hρ)⟩, fun hG Γ hΓ hpd => ?_⟩
  · obtain ⟨c, hc, h⟩ := (h2 j).1
    exact ⟨c, hc, back h⟩
  have hGs : WhGrowth (D.shift N₀) f γ (volume.real Dd) := fun k => by
    obtain ⟨c, hc, h⟩ := hG k; exact ⟨c, hc, (tendsto_add_atTop_nat N₀).eventually h⟩
  have hΓs : Tendsto (fun N => normalize (whMat (D.shift N₀) f (volume.real Dd) N)) atTop (𝓝 Γ) := hΓ.comp (tendsto_add_atTop_nat N₀)
  obtain ⟨-, -, -, -, -, hV⟩ := taper_facts_x Ms.design.chi_smooth Ms.design.chi_compact hχD hχ0 hDf
  have tr : ∀ {j L}, Tendsto (effRatio (D.shift N₀) f μ e β γ (volume.real Dd) j) atTop (𝓝 L) → Tendsto (R j) atTop (𝓝 L) :=
    fun h => (tendsto_add_atTop_iff_nat N₀).1 h
  refine ⟨fun j hj => tr (closedform_a2_general_whittle_inv_x Ms j hj hχD hχ0 hD hDf hGs hΓs hpd).1,
    tr (closedform_b_J_x Ms hχD hχ0 hDf hGs hΓs hpd (whMat00_tendsto Ms hV)), fun hbd =>
    ⟨tr (closedform_b_J_boundary_x Ms hbd hχD hχ0 hDf hGs hΓs hpd (whMat00_tendsto Ms hV)), ?_⟩⟩
  have hfreq := MLEJets.ClosedformBMatern.effFreq_lt_one M.d_pos M.design.c_pos M.design.c_lt_one
  have hF0 : 0 ≤ eF := by have := M.design.c_pos; positivity
  calc eT * eF ≤ 1 * eF := mul_le_mul_of_nonneg_right h1.le hF0
    _ < 1 := by rw [one_mul]; exact hfreq
end Ev

section Matern
open Real MeasureTheory Filter Topology GaussianLean Microergodic Metric Set GaussianLean.Poisson MLEJets.Bridge MLEJets.Bridge.MaternGrid
/-- The Matérn leading term (`1 ≤ d ≤ 3`, `ν` known), any taper `χ ≢ 0`: `cor_closedform_known` applies. -/
theorem cor_closedform_matern_lead {d : ℕ} (P : MaternParams d) (hd : 1 ≤ d) (hd3 : d ≤ 3) {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : ∃ x, χ x ≠ 0) (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤) :
    type_of% (cor_closedform_known (P.gridModelEv_matern hd hd3 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD
      (by obtain ⟨x, hx⟩ := hχ0; exact eventually_chi_hit hχs.continuous hx P.hh hh0) hgrid) hχD hD hDf) := cor_closedform_known (P.gridModelEv_matern hd hd3 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD
      (by obtain ⟨x, hx⟩ := hχ0; exact eventually_chi_hit hχs.continuous hx P.hh hh0) hgrid) hχD hD hDf
/-- The Matérn model with the range as a coordinate, `d = 4`, `ν` known, any taper `χ ≢ 0`. -/
theorem cor_closedform_matern_d4 (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤) :
    type_of% (cor_closedform_known (P.gridModelEv_J1_53z hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hx₀ hgrid) hχD hD hDf) := cor_closedform_known (P.gridModelEv_J1_53z hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hx₀ hgrid) hχD hD hDf
end Matern
end RvM

section M2
namespace RvM

section Tau
open MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Taper
variable {d : ℕ}
/-- `lem:taper`(4), last clause: `τ'_{R,A} → 0` as `R → ∞`. -/
theorem tauT_tendsto {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (A : ℝ) : Tendsto (tauT χ A) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := tauT_le hχ A 1 zero_le_one
  have h1 : Tendsto (fun R : ℝ => C * (1 + R) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop one_pos).comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa using this.const_mul C
  exact squeeze_zero' (Eventually.of_forall fun R => tauT_nonneg χ A R) ((eventually_ge_atTop 0).mono h) h1
end Tau

section Close
open MeasureTheory Filter Topology GaussianLean GaussianLean.Taper
open scoped ENNReal
universe u
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma lprM_smul {ι : Type u} [Fintype ι] (t : ι → E) (w : ι → E → ℝ) (a : ℂ) (g : E → ℂ) (ω : E) :
    lprM t w (fun x => a * g x) ω = a * lprM t w g ω := by
  unfold lprM lprCoef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma angFT_smul (a : ℂ) (g : E → ℂ) (ω : E) : angFT (fun x => a * g x) ω = a * angFT g ω := by
  unfold angFT
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma lint_scale {F G : E → ℝ≥0∞} {b : ℝ} (hb : 0 < b) (h : ∀ ω, F ω = ENNReal.ofReal b * G ω) {R : ℝ}
    (hF : ∫⁻ ω, F ω ≤ ENNReal.ofReal R) : ∫⁻ ω, G ω ≤ ENNReal.ofReal (b⁻¹ * R) := by
  simp only [h] at hF
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hF
  have h0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  rw [ENNReal.ofReal_mul (inv_pos.2 hb).le, ENNReal.ofReal_inv_of_pos hb]
  calc ∫⁻ ω, G ω = (ENNReal.ofReal b)⁻¹ * (ENNReal.ofReal b * ∫⁻ ω, G ω) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr

/-- **`gd-lem:close`** for every taper: `gd_lem_close` without its normalisation `|χ| ≤ 1`, which the paper does not assume. -/
theorem gd_lem_close_all {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a0 L)
    {β cf Cf CW : ℝ} {m : ℕ} (hcf : 0 < cf) (hCf : 0 < Cf) (hd : 1 ≤ d) (hβ : (d : ℝ) < 2 * β)
    (hβm : 2 * β < 2 * (m : ℝ) + 2 + d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (K₁ : Set E) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      ∀ {K lam : ℝ}, 1 ≤ K → 2 ≤ lam → lam * K * h ≤ 1 →
      ∀ {f : E → ℝ}, Measurable f → (∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) →
        (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      (∀ γ : ℝ, 0 ≤ γ → 2 * γ ≤ d → ∀ k : E, ‖k‖ ≤ K →
        ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (modul k (cplx χ)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (closeEpsSq d C β h K lam m * ((1 + ‖k‖) ^ (-(2 * γ)) * f k))) ∧
      (∀ k : E, ‖k‖ ≤ K →
        ∫⁻ ω, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) *
            ‖lprM t u (modul k (cplx χ)) ω - angFT (modul k (cplx χ)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (Real.log (2 + lam * K) ^ 2 * closeEpsSq d C β h K lam m * f k)) ∧
      (∀ (S : Finset (Fin d → ℤ)), (∀ n ∈ S, ‖lat L n‖ ≤ K) → ∀ c : (Fin d → ℤ) → ℂ,
        ∫⁻ ω, ENNReal.ofReal (f ω) *
            ‖lprM t u (tvComb χ L S (tvCoef f χ L c)) ω - angFT (tvComb χ L S (tvCoef f χ L c)) ω‖ₑ ^ 2 ≤
          ENNReal.ofReal (closeEpsSq d C β h K lam m * ∑ n ∈ S, ‖c n‖ ^ 2)) := by
  obtain ⟨B0, hB0⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
  set B := max B0 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBp : 0 < B := by linarith
  have hBb : ∀ x, |χ x| ≤ B := fun x => (hB0 x).trans (le_max_left _ _)
  set χ' : E → ℝ := fun x => B⁻¹ * χ x
  have hχ' : IsTaper χ' := ⟨contDiff_const.mul hχ.smooth, hχ.compact.mul_left⟩
  have hsup' : ∀ x, χ' x ≠ 0 → χ x ≠ 0 := fun x hx h0 => hx (by simp [χ', h0])
  obtain ⟨C, hC, H⟩ := gd_lem_close hχ' (by obtain ⟨x, hx⟩ := hne; exact ⟨x, mul_ne_zero (inv_ne_zero hBp.ne') hx⟩)
    (fun x => by
      show |B⁻¹ * χ x| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hBp), inv_mul_le_iff₀ hBp, mul_one]; exact hBb x)
    a0 hL (fun x hx => hsupp (hsup' x hx)) (CW := CW) hcf hCf hd hβ hβm
  refine ⟨B ^ 2 * C, by positivity, fun {ι} _ t u K₁ h κ hw hχK {K lam} hK hlam hKh {f} hfm hflo hfhi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := H t u K₁ h κ hw (fun x hx => by simp [χ', hχK x hx]) hK hlam hKh hfm hflo hfhi
  have hmod : ∀ k : E, modul k (cplx χ') = fun x => ((B⁻¹ : ℝ) : ℂ) * modul k (cplx χ) x := fun k => by
    funext x; simp only [modul, cplx, χ']; push_cast; ring
  have hnorm : ∀ z : ℂ, ‖((B⁻¹ : ℝ) : ℂ) * z‖ₑ ^ 2 = ENNReal.ofReal ((B ^ 2)⁻¹) * ‖z‖ₑ ^ 2 := fun z => by
    rw [eNorm_mul, mul_pow]; congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hBp), ← ENNReal.ofReal_pow (inv_pos.2 hBp).le, inv_pow]
  have hdiff : ∀ k ω, ‖lprM t u (modul k (cplx χ')) ω - angFT (modul k (cplx χ')) ω‖ₑ ^ 2 =
      ENNReal.ofReal ((B ^ 2)⁻¹) * ‖lprM t u (modul k (cplx χ)) ω - angFT (modul k (cplx χ)) ω‖ₑ ^ 2 := fun k ω => by
    rw [hmod, lprM_smul, angFT_smul, ← mul_sub, hnorm]
  have hB2 : 0 < (B ^ 2)⁻¹ := by positivity
  have heps : closeEpsSq d (B ^ 2 * C) β h K lam m = B ^ 2 * closeEpsSq d C β h K lam m := by unfold closeEpsSq; ring
  have heps0 : 0 ≤ closeEpsSq d C β h K lam m := by
    unfold closeEpsSq
    have : 0 ≤ h := hw.h_nonneg
    positivity
  refine ⟨fun γ hγ hγd k hk => ?_, fun k hk => ?_, fun S hS c => ?_⟩
  · refine (lint_scale hB2 (fun ω => ?_) (h1 γ hγ hγd k hk)).trans (le_of_eq ?_)
    · rw [hdiff]; ring
    · rw [heps, inv_inv]; congr 1; ring
  · refine (lint_scale hB2 (fun ω => ?_) (h2 k hk)).trans (le_of_eq ?_)
    · rw [hdiff]; ring
    · rw [heps, inv_inv]; congr 1; ring
  · have hq : ∀ k, qnorm f (angFT (cplx χ')) k = (B⁻¹) ^ 2 * qnorm f (angFT (cplx χ)) k := fun k => by
      have hc : cplx χ' = fun x => ((B⁻¹ : ℝ) : ℂ) * cplx χ x := by funext x; simp only [cplx, χ']; push_cast; ring
      unfold qnorm
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hc, angFT_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hBp)]; ring
    have hcomb : tvComb χ' L S (tvCoef f χ' L c) = tvComb χ L S (tvCoef f χ L c) := by
      funext x
      simp only [tvComb, tvCoef, hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hBp).le, χ', Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hBc : ((B : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hBp.ne'
      push_cast
      by_cases hz : ((Real.sqrt (qnorm f (angFT (cplx χ)) (lat L n)) : ℝ) : ℂ) = 0
      · simp [hz]
      · field_simp
    have := h3 S hS c
    rw [hcomb] at this
    refine this.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    rw [heps]
    exact le_mul_of_one_le_left heps0 (one_le_pow₀ hB1)
end Close

section Score
open Matrix MeasureTheory GaussianLean GaussianLean.Density AsymptoticStats ProbabilityTheory
variable {n : ℕ}
/-- **`eq:lk-scorep`** in one statement: `Σ₀ = S²`, `Σ_p = S(I+E)S`, `∂_{u_a}Σ_p = SB_aS`, `Z = S⁻¹Y`, `W_a = (I+E)⁻¹B_a(I+E)⁻¹`. -/
theorem lk_scorep {S E Ba Bb : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hpos : (S * (1 + E) * S).PosDef) (hE : IsUnit (1 + E).det)
    (ha : Baᵀ = Ba) (hb : Bbᵀ = Bb) {Sig : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ : ℝ} (h0 : Sig t₀ = S * (1 + E) * S)
    (hd : HasDerivAt Sig (S * Ba * S) t₀) :
    let W := (1 + E)⁻¹ * Ba * (1 + E)⁻¹
    (∀ y : EuclideanSpace ℝ (Fin n), HasDerivAt (fun t => Real.log (mvGaussianPDFReal (Sig t) y / mvGaussianPDFReal (S * S) y))
      ((1 / 2) * ((S⁻¹ *ᵥ y.ofLp) ⬝ᵥ (W *ᵥ (S⁻¹ *ᵥ y.ofLp)) - W.trace) - (1 / 2) * (W * E).trace) t₀) ∧
    ∫ y, gaussScore (Sig t₀) (S * Ba * S) y * gaussScore (Sig t₀) (S * Bb * S) y ∂multivariateGaussian 0 (Sig t₀) =
      (1 / 2) * ((1 + E)⁻¹ * Ba * (1 + E)⁻¹ * Bb).trace := by
  intro W
  have hSt : Sᵀ = S := by simpa using hS.isHermitian.eq
  have hSu : IsUnit S.det := hS.det_pos.ne'.isUnit
  have hSS : (S * S).PosDef := by
    have := hS.posSemidef
    have h2 : (Sᴴ * S).PosDef := Matrix.PosDef.conjTranspose_mul_self S (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det S).2 hSu))
    rwa [hS.isHermitian.eq] at h2
  have hsy : ∀ B : Matrix (Fin n) (Fin n) ℝ, Bᵀ = B → (S * B * S)ᵀ = S * B * S := fun B hB => by
    rw [transpose_mul, transpose_mul, hB, hSt, Matrix.mul_assoc]
  constructor
  · intro y
    obtain ⟨c1, c2, -, c4⟩ := lk_score_coords S E Ba Bb hSu hSt y.ofLp
    have h := lk_quad_score hd (by rw [h0]; exact hpos) hSS y
    rw [h0] at h
    simp only at c1 c2 c4
    rw [c1, c4, c2, lk_score_trace E Ba hE] at h
    convert h using 1
    ring
  · obtain ⟨-, -, c3, -⟩ := lk_score_coords S E Ba Bb hSu hSt (0 : Fin n → ℝ)
    rw [h0, gaussScore_info hpos (hsy Ba ha) (hsy Bb hb)]
    rw [c3]
end Score

section Link
open Filter Topology MLEJets.Bridge MeasureTheory Microergodic GaussianLean GaussianLean.Skeleton
variable {q J r d : ℕ}

/-- The printed pilot condition (`sec:onestep`): `θ` a differentiable function of the basis coordinates on a convex neighbourhood `O` of the truth, and
`∑_k |∂θ_a/∂μ_k(μ')| r_{n,k} ≤ CΔ_{n,aa}` on `O`. Then coordinate errors `O(r_n)` give errors `O(Δ_n)` in `θ`. -/
theorem link_of_deriv {κ : Type*} [Fintype κ] [DecidableEq κ] {Δ : ℕ → Fin q → ℝ} (hΔ : ∀ n a, 0 < Δ n a) {ϑ0 : P3Vec q} {rt : ℕ → κ → ℝ}
    (hr0 : ∀ n k, 0 ≤ rt n k) (hr : ∀ k, Tendsto (fun n => rt n k) atTop (𝓝 0)) {x0 : κ → ℝ} {O : Set (κ → ℝ)} (hO : Convex ℝ O) (hO0 : O ∈ 𝓝 x0)
    {g : ℕ → (κ → ℝ) → P3Vec q} (hg0 : ∀ n, g n x0 = ϑ0) {G : ℕ → Fin q → (κ → ℝ) → (κ → ℝ) →L[ℝ] ℝ}
    (hG : ∀ n a, ∀ x ∈ O, HasFDerivAt (fun x => (g n x).ofLp a) (G n a x) x) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ a, ∀ x ∈ O, ∑ k, |G n a x (Pi.single k 1)| * rt n k ≤ C * Δ n a) :
    ∀ K : ℝ, ∃ K' : ℝ, ∀ᶠ n in atTop, ∀ x : κ → ℝ, (∀ k, |x k - x0 k| ≤ K * rt n k) → ‖scaledV Δ ϑ0 n (g n x)‖ ≤ K' := by
  intro K
  refine ⟨Real.sqrt (q * (|K| * C) ^ 2), ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO0
  have hsmall : ∀ᶠ n in atTop, ∀ k, |K| * rt n k < ε := by
    refine Filter.eventually_all.2 fun k => ?_
    have := (hr k).const_mul |K|
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  filter_upwards [hC, hsmall] with n hn hs x hx
  have hx' : ∀ k, |x k - x0 k| ≤ |K| * rt n k := fun k => (hx k).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (hr0 n k))
  have hxO : x ∈ O := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k; rw [Real.dist_eq]; exact (hx' k).trans_lt (hs k))
  have hx0O : x0 ∈ O := mem_of_mem_nhds hO0
  have key : ∀ a, |(g n x).ofLp a - ϑ0.ofLp a| ≤ |K| * C * Δ n a := fun a => by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x0 + t • (x - x0) ∈ O := fun t ht => hO.add_smul_sub_mem hx0O hxO ht
    have hdt : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => (g n (x0 + t • (x - x0))).ofLp a)
        (G n a (x0 + t • (x - x0)) (x - x0)) (Set.Icc 0 1) t := fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => x0 + t • (x - x0)) (x - x0) t := by
        simpa using ((hasDerivAt_id t).smul_const (x - x0)).const_add x0
      exact ((hG n a _ (hseg t ht)).comp_hasDerivAt t h1).hasDerivWithinAt
    have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖G n a (x0 + t • (x - x0)) (x - x0)‖ ≤ |K| * C * Δ n a := fun t ht => by
      set L := G n a (x0 + t • (x - x0))
      have e : L (x - x0) = ∑ k, (x k - x0 k) * L (Pi.single k 1) := by
        conv_lhs => rw [pi_eq_sum_univ' (x - x0)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, Pi.sub_apply]
      rw [e, Real.norm_eq_abs]
      calc |∑ k, (x k - x0 k) * L (Pi.single k 1)| ≤ ∑ k, |K| * (|L (Pi.single k 1)| * rt n k) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              calc _ ≤ (|K| * rt n k) * |L (Pi.single k 1)| := mul_le_mul_of_nonneg_right (hx' k) (abs_nonneg _)
                _ = _ := by ring)
        _ = |K| * ∑ k, |L (Pi.single k 1)| * rt n k := by rw [Finset.mul_sum]
        _ ≤ |K| * (C * Δ n a) := mul_le_mul_of_nonneg_left (hn a _ (hseg t (Set.Ico_subset_Icc_self ht))) (abs_nonneg _)
        _ = _ := by ring
    have := norm_image_sub_le_of_norm_deriv_le_segment' hdt hb 1 (Set.right_mem_Icc.2 zero_le_one)
    simpa [hg0 n, Real.norm_eq_abs] using this
  unfold scaledV
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ a, ‖(Δ n a)⁻¹ * ((g n x).ofLp a - ϑ0.ofLp a)‖ ^ 2 ≤ ∑ _a : Fin q, (|K| * C) ^ 2 := Finset.sum_le_sum fun a _ => by
        have hp := hΔ n a
        have : ‖(Δ n a)⁻¹ * ((g n x).ofLp a - ϑ0.ofLp a)‖ ≤ |K| * C := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
          linarith [key a]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = q * (|K| * C) ^ 2 := by simp

/-- `LinkOK5b` from the printed condition, `r_{n,k} = D_{N,kk}^{-1/2}`. -/
theorem linkOK5b_of_deriv {Δ : ℕ → Fin q → ℝ} (hΔ : ∀ n a, 0 < Δ n a) {ϑ0 : P3Vec q} {Dg : ℕ → Fin (J + 2) → ℝ} (hD : ∀ k, Tendsto (fun n => Dg n k) atTop atTop)
    {x0 : Fin (J + 2) → ℝ} {O : Set (Fin (J + 2) → ℝ)} (hO : Convex ℝ O) (hO0 : O ∈ 𝓝 x0) {g : ℕ → (Fin (J + 2) → ℝ) → P3Vec q}
    (hg0 : ∀ n, g n x0 = ϑ0) {G : ℕ → Fin q → (Fin (J + 2) → ℝ) → (Fin (J + 2) → ℝ) →L[ℝ] ℝ}
    (hG : ∀ n a, ∀ x ∈ O, HasFDerivAt (fun x => (g n x).ofLp a) (G n a x) x) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ a, ∀ x ∈ O, ∑ k, |G n a x (Pi.single k 1)| * (Real.sqrt (Dg n k))⁻¹ ≤ C * Δ n a) : LinkOK5b Δ ϑ0 Dg x0 g := by
  intro K
  obtain ⟨K', h⟩ := link_of_deriv hΔ (fun n k => inv_nonneg.2 (Real.sqrt_nonneg (Dg n k)))
    (fun k => ((Real.tendsto_sqrt_atTop.comp (hD k)).inv_tendsto_atTop)) hO hO0 hg0 hG hC K
  refine ⟨K', ?_⟩
  filter_upwards [h, Filter.eventually_all.2 fun k => (hD k).eventually_gt_atTop 0] with n hn hp x hx
  refine hn x fun k => ?_
  have hs := Real.sqrt_pos.2 (hp k)
  have := hx k
  rw [abs_mul, abs_of_pos hs] at this
  rw [← div_eq_mul_inv, le_div_iff₀ hs]; linarith

/-- `LinkOK` from the printed condition; `r_{n,k}` the rate of the spectral moment estimate `μ̃_k` (`h^{d/2-γ_k}`, or `(log 1/h)^{-1/2}` at the boundary). -/
theorem linkOK_of_deriv (M : P3FoldModelABH q r d) (h0 : Tendsto M.h atTop (𝓝 0)) {cD : ℝ} {μ γ : Fin (J + 1) → ℝ}
    {O : Set (Fin (J + 1) → ℝ)} (hO : Convex ℝ O) (hO0 : O ∈ 𝓝 μ) {g : (Fin (J + 1) → ℝ) → P3Vec q} (hg0 : g μ = M.ϑ0)
    {G : Fin q → (Fin (J + 1) → ℝ) → (Fin (J + 1) → ℝ) →L[ℝ] ℝ} (hG : ∀ a, ∀ x ∈ O, HasFDerivAt (fun x => (g x).ofLp a) (G a x) x) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ a, ∀ x ∈ O, ∑ k, |G a x (Pi.single k 1)| * ‖compRate d γ (M.h n) k‖ ≤ C * (M.toAB.withJNorm cD).Δ n a) :
    M.LinkOK cD μ γ g := by
  have hrate : ∀ k, Tendsto (fun n => ‖compRate d γ (M.h n) k‖) atTop (𝓝 0) := fun k => by
    rw [show (0 : ℝ) = ‖(0 : ℝ)‖ by simp]
    refine Tendsto.norm ?_
    unfold compRate
    split_ifs with hk
    · have := ((Real.continuous_rpow_const (sub_pos.2 hk).le).tendsto 0).comp h0
      rwa [Real.zero_rpow (sub_pos.2 hk).ne'] at this
    · have h1 : Tendsto (fun n => 1 / M.h n) atTop atTop := by
        simp only [one_div]
        exact (tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun n => M.hh n⟩ : Tendsto M.h atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
      exact (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp h1)).inv_tendsto_atTop
  exact link_of_deriv (κ := Fin (J + 1)) (Δ := (M.toAB.withJNorm cD).Δ) (fun n a => (M.toAB.withJNorm cD).Δ_pos n a) (ϑ0 := M.ϑ0)
    (fun n k => norm_nonneg _) hrate hO hO0 (g := fun _ => g) (fun _ => hg0) (G := fun _ => G) (fun _ => hG) hC
end Link
end RvM
end M2

