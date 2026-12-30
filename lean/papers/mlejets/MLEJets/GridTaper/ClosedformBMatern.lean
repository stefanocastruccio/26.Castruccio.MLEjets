import MLEJets.GridTaper.ClosedformBBound
import MLEJets.GridTaper.CompanionMaternJ0
import MLEJets.GridTaper.CompanionBoundaryJ
import MLEJets.GridTaper.CompanionJ0
import MLEJets.GridTaper.ClosedformABundle

/-!
# `cor:closedform` (b) on the Matérn grid model (leading term, `ν` known, `d ≤ 3`)

* `gridGc_J0_eq_one`: for one basis function (`J = 0`) an invertible `G_c` is `1`, whatever `γ₀`
  (`G_c = I/√(I·I)` with `I ≥ 0`); so `(G_c⁻¹)₀₀ = 1` without the hypothesis `γ₀ = d/2` of
  `ClosedformBVar.companion_var_eq` (which the leading term, `γ₀ = 0`, does not satisfy).
  `closedform_b_limit_var_J0`: `closedform_b_limit_var` without that hypothesis.
* `jTauTau_eq_cell`: `J_{h,ττ} = (c_D/2)∫_{C_h} s_τ²` with `s_τ ≡ 1`, `c_D = |D|/(2π)^d`, `C_h = [-π/h, π/h]^d`:
  the value used in `ClosedformBBound.jTauTau` is the cell integral, not a literal.
* `Jmat_eq_jTauTau`, `normD_sq_eq`: on the Matérn grid model (`MaternParams`, coordinate `ϑ = log(C_νφ) = τ`) the
  Whittle information of the ML theory (`P3FoldModelAB.Jmat`, used by `grid_paper_F_known` and `matern_grid_b`)
  is `jTauTau`, and the ML norming satisfies `Δ_h² = J_h⁻¹`.
* **`closedform_b_matern`**: for the Matérn grid model with `1 ≤ d ≤ 3`:
  1. Theorem 5(a) of the companion for the spectral-moment estimator `μ̂₀` of `μ₀ = e^{ϑ₀}` on the frequencies
     `K₀ ≤ |k| ≤ cπ/h` (`thm_grid_a_J_full`), with `(G_c⁻¹)₀₀ = 1` and `D_{N,00} = #𝒦_N`;
  2. `μ₀²Δ_h² / (μ₀²κ_χ(G_c⁻¹)₀₀/D_{N,00}) → eff_tap · eff_freq`, the numerator being the ML bound for `μ₀`
     (delta step `τ ↦ e^τ` from the ML norming of `ϑ = log(C_νφ)`);
  3. `eff_freq = |B(0,cπ)|/(2π)^d < 1` and `eff_tap · eff_freq < 1`.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic Metric
open GaussianLean.Poisson

namespace MLEJets.ClosedformBMatern

/-- **For `J = 0`, an invertible `G_c` is `1`** (any `γ₀`). -/
theorem gridGc_J0_eq_one {d : ℕ} (e : Fin 1 → Freq d → ℝ) (β : ℝ) (γ : Fin 1 → ℝ) (c : ℝ)
    (hinv : IsUnit (gridGc e β γ c).det) : gridGc e β γ c = 1 := by
  have h00 : gridGc e β γ c 0 0 = 1 := by
    by_cases h : γ 0 = d / 2
    · simp [gridGc, h]
    set I := ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(2 * γ 0)) * gDir e β γ 0 u ^ 2
    have hI : 0 ≤ I := setIntegral_nonneg_of_ae_restrict (by
      refine Eventually.of_forall fun u => ?_
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
    have e1 : (∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(γ 0 + γ 0)) * gDir e β γ 0 u * gDir e β γ 0 u)
        = I := by
      simp only [I]
      congr 1; ext u; rw [show γ 0 + γ 0 = 2 * γ 0 by ring]; ring
    have hG : gridGc e β γ c 0 0 = I / I := by
      have : gridGc e β γ c 0 0 = (∫ u in closedBall (0 : Freq d) (c * π),
          ‖u‖ ^ (-(γ 0 + γ 0)) * gDir e β γ 0 u * gDir e β γ 0 u) / Real.sqrt (I * I) := by
        simp only [gridGc, h, or_self, ite_false]
        rfl
      rw [this, e1, Real.sqrt_mul_self hI]
    rcases hI.lt_or_eq with hp | hz
    · rw [hG]; exact div_self hp.ne'
    · exfalso
      rw [Matrix.det_fin_one, hG, ← hz, div_zero] at hinv
      simp at hinv
  ext i j
  fin_cases i; fin_cases j
  simpa using h00

theorem gridGc_J0_inv {d : ℕ} (e : Fin 1 → Freq d → ℝ) (β : ℝ) (γ : Fin 1 → ℝ) (c : ℝ)
    (hinv : IsUnit (gridGc e β γ c).det) : (gridGc e β γ c)⁻¹ 0 0 = 1 := by
  rw [gridGc_J0_eq_one e β γ c hinv, inv_one]; rfl

/-- `closedform_b_limit_var` without `γ₀ = d/2`. -/
theorem closedform_b_limit_var_J0 {d : ℕ} (hd : 0 < d) {L K₀ c μ0 : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hc : 0 < c)
    (hμ : μ0 ≠ 0) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (χ : Freq d → ℝ) (D : Set (Freq d)) (hD0 : 0 < volume.real D)
    (h2 : 0 < ∫ x, χ x ^ 2) (h4 : 0 < ∫ x, χ x ^ 4)
    (e : Fin 1 → Freq d → ℝ) (β : ℝ) (γ : Fin 1 → ℝ)
    (hinv : IsUnit (gridGc e β γ c).det)
    (a : ℕ → (Fin d → ℤ) → Fin 1 → ℝ)
    (ha : ∀ n, ∀ k ∈ Microergodic.freqSet d L K₀ (c * π / h n), a n k 0 = 1) :
    Tendsto (fun n => (2 * μ0 ^ 2 * h n ^ d / volume.real D) /
        (μ0 ^ 2 * kappaChi χ L * (gridGc e β γ c)⁻¹ 0 0 /
          gramDiag (Microergodic.freqSet d L K₀ (c * π / h n)) (a n) 0)) atTop
      (𝓝 (TaperEff.effTap volume χ D * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d) /
        (2 * π) ^ d)) := by
  refine (MLEJets.BallCount.closedform_b_limit hd hL hK hc hμ hh hh0 χ D hD0 h2 h4).congr fun n => ?_
  rw [gridGc_J0_inv e β γ c hinv, mul_one, MLEJets.ClosedformBVar.gramDiag_eq_card _ (a n) 0 (ha n)]

/-- Taper facts from smoothness and compact support (any `d`). -/
theorem taper_facts_d {d : ℕ} {χ : Freq d → ℝ} {Dd : Set (Freq d)} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hDf : volume Dd ≠ ⊤) :
    Integrable (fun x => χ x ^ 2) ∧ Integrable (fun x => χ x ^ 4) ∧ (∀ x ∉ Dd, χ x = 0) ∧
      0 < ∫ x, χ x ^ 2 ∧ 0 < ∫ x, χ x ^ 4 ∧ 0 < volume.real Dd := by
  have hc := hχs.continuous
  have hc2 : Continuous fun x => χ x ^ 2 := hc.pow 2
  have hc4 : Continuous fun x => χ x ^ 4 := hc.pow 4
  have hs2 : HasCompactSupport fun x => χ x ^ 2 := hχc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hs4 : HasCompactSupport fun x => χ x ^ 4 := hχc.comp_left (g := fun t : ℝ => t ^ 4) (by norm_num)
  have hoff : ∀ x ∉ Dd, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hχD h)
  have hp2 : 0 < ∫ x, χ x ^ 2 :=
    hc2.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs2 (fun x => by positivity) (x := 0)
      (pow_ne_zero 2 hχ0)
  have hp4 : 0 < ∫ x, χ x ^ 4 :=
    hc4.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs4 (fun x => by positivity) (x := 0)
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

/-- **`J_{h,ττ}` is the cell integral of `s_τ² ≡ 1`**: `(c_D/2)∫_{C_h} 1 = |D|/(2(2π)^d)·(2π/h)^d`. -/
theorem jTauTau_eq_cell {d : ℕ} (Dv h : ℝ) (hh : 0 < h) :
    MLEJets.ClosedformBBound.jTauTau Dv h d =
      Dv / (2 * π) ^ d / 2 * ∫ ω in gridCube (d := d) h 0, (1 : ℝ) * 1 := by
  rw [mul_one, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, MLEJets.volume_gridCube_zero hh]
  unfold MLEJets.ClosedformBBound.jTauTau
  ring

/-- `eff_freq = |B(0,1)|(cπ)^d/(2π)^d < 1` for `0 < c < 1`, `d ≥ 1`. -/
theorem effFreq_lt_one {d : ℕ} (hd : 0 < d) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d / (2 * π) ^ d < 1 := by
  have h := MLEJets.ClosedformSmall.volume_closedBall_lt_cube hd hc0 hc1
  have hr : 0 ≤ c * π := by positivity
  rw [Measure.addHaar_closedBall volume 0 hr, finrank_euclideanSpace_fin] at h
  have hB : volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
  rw [div_lt_one (by positivity), measureReal_def]
  linarith [mul_comm ((c * π) ^ d) (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal]

end MLEJets.ClosedformBMatern

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

open MLEJets.ClosedformBBound MLEJets.ClosedformBMatern

variable {d : ℕ} (P : MaternParams d)

/-- The Whittle information of `ϑ = log(C_νφ)` in the ML theory is `jTauTau` (the cell integral of `s_τ² ≡ 1`). -/
theorem Jmat_eq_jTauTau (V : ℝ) (n : ℕ) :
    P.model.toAB.Jmat (V / (2 * π) ^ d) n 0 0 = jTauTau V (P.h n) d := by
  rw [P.Jmat_eq, jTauTau]
  ring

/-- The ML norming: `Δ_h² = J_h⁻¹`. -/
theorem normD_sq_eq {V : ℝ} (hV : 0 < V) (n : ℕ) :
    (P.model.toAB.withJNorm (V / (2 * π) ^ d)).Δ n 0 ^ 2 = (jTauTau V (P.h n) d)⁻¹ := by
  have hJ := P.Jmat_pos (cD := V / (2 * π) ^ d) (by positivity) n 0 0
  show P.model.toAB.normD (V / (2 * π) ^ d) n 0 ^ 2 = _
  unfold P3FoldModelAB.normD
  rw [ite_eq_left hJ, P.Jmat_eq_jTauTau]
  rw [P.Jmat_eq_jTauTau] at hJ
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]
  norm_num
  exact Real.rpow_neg_one _

variable {L K₀ c : ℝ} {χ : Freq d → ℝ} {Dd : Set (Freq d)}
  {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **`cor:closedform` (b), Matérn grid model, leading term, `ν` known, `1 ≤ d ≤ 3`** (see the module docstring). -/
theorem closedform_b_matern (hd : 1 ≤ d) (hd3 : d ≤ 3)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign L K₀ c χ P.bM).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign L K₀ c χ P.bM).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 1)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μM 0 ^ 2 * kappaChi χ L) •
      (gridGc (eM (d := d)) P.pw (fun _ => (0 : ℝ)) c)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((P.compDesign L K₀ c χ P.bM).K N) ((P.compDesign L K₀ c χ P.bM).a N))
        (WithLp.toLp 2 ((P.compDesign L K₀ c χ P.bM).est N (ξ N ω).ofLp) - WithLp.toLp 2 P.μM))
      atTop Y Pr P' ∧
    (gridGc (eM (d := d)) P.pw (fun _ => (0 : ℝ)) c)⁻¹ 0 0 = 1 ∧
    (∀ N, gramDiag ((P.compDesign L K₀ c χ P.bM).K N) ((P.compDesign L K₀ c χ P.bM).a N) 0 =
      ((P.compDesign L K₀ c χ P.bM).K N).card) ∧
    Tendsto (fun n => (P.μM 0 ^ 2 * (P.model.toAB.withJNorm (volume.real Dd / (2 * π) ^ d)).Δ n 0 ^ 2) /
        (P.μM 0 ^ 2 * kappaChi χ L * (gridGc (eM (d := d)) P.pw (fun _ => (0 : ℝ)) c)⁻¹ 0 0 /
          gramDiag ((P.compDesign L K₀ c χ P.bM).K n) ((P.compDesign L K₀ c χ P.bM).a n) 0)) atTop
      (𝓝 (TaperEff.effTap volume χ Dd *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d / (2 * π) ^ d))) ∧
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d / (2 * π) ^ d < 1 ∧
    TaperEff.effTap volume χ Dd *
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d / (2 * π) ^ d) < 1 := by
  have M := P.gridModel_matern hd hd3 hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  obtain ⟨hGpd, hclt⟩ := thm_grid_a_J_full _ _ _ _ _ _ _ M ξ hξ hY
  have hinv : IsUnit (gridGc (eM (d := d)) P.pw (fun _ => (0 : ℝ)) c).det := isUnit_iff_ne_zero.2 hGpd.det_pos.ne'
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := taper_facts_d hχs hχc hχD hχ0 hDf
  have hμ : P.μM 0 ≠ 0 := (exp_pos _).ne'
  have hd0 : 0 < d := by omega
  have ha : ∀ n, ∀ k ∈ Microergodic.freqSet d L K₀ (c * π / P.h n),
      (P.compDesign L K₀ c χ P.bM).a n k 0 = 1 := fun n k _ => by rw [M.a_eq_one_J0 n k]
  have hlim := closedform_b_limit_var_J0 hd0 hL hK₀ hc0 hμ P.hh hh0 χ Dd hV hp2 hp4 eM P.pw
    (fun _ => (0 : ℝ)) hinv (fun n => (P.compDesign L K₀ c χ P.bM).a n) ha
  have hfreq := effFreq_lt_one hd0 hc0 hc1
  have hle := TaperEff.effTap_le_one hD hDf hV i2 i4 hoff
  have heff : 0 < TaperEff.effTap volume χ Dd := by unfold TaperEff.effTap; positivity
  refine ⟨hclt, gridGc_J0_inv _ _ _ _ hinv,
    fun N => MLEJets.ClosedformBVar.gramDiag_eq_card _ _ 0 (ha N), ?_, hfreq, ?_⟩
  · refine (hlim.congr fun n => ?_).trans (by rw [mul_div_assoc])
    rw [P.normD_sq_eq hV n, MLEJets.ClosedformBBound.mu0_bound_eq _ _ _ _ hV (P.hh n)]
    rfl
  · calc _ ≤ 1 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (c * π) ^ d / (2 * π) ^ d) := by
          gcongr
      _ < 1 := by rw [one_mul]; exact hfreq

end MaternParams

end MLEJets.Bridge.MaternGrid
