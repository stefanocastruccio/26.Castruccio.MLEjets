import MLEJets.GridTaper.ClosedformCLT
import MLEJets.Bridge.P3ClosedformD4Lead
import MLEJets.GridTaper.TaperEff

/-!
# `cor:closedform` (a), Matérn range in `d = 4`: CLT, efficiency `eff_tap`, `eff_tap ≤ 1`, `< 1` if non-flat

For the actual estimator `α̂² = α_r² − μ̂₁/(β μ̂₀)` of Castruccio (2026) on the grid:

* **`closedform_a_d4_bundle`**:
  1. `√D_{N,11}(α̂² − α₀²) ⇒ N(0, κ_χ/β²)` (`closedform_a_d4_clt`), so its asymptotic variance is
     `var_N = (κ_χ/β²)/D_{N,11}`;
  2. `bound_N / var_N → eff_tap = (∫χ²)²/(|D|∫χ⁴)`, where `bound_N = Δ_{h,11}²(Γ⁻¹)₁₁` is the ML/minimax bound of the
     range in the paper's normalisation (`closedform_a_d4_matern`, `κ_χ = L⁴/(|D| eff_tap)` by `kappaChi_eq_effTap`);
     in particular the estimator has the same rate as ML (`var_N/bound_N → 1/eff_tap ∈ [1, ∞)`);
  3. `0 < eff_tap ≤ 1`, and `eff_tap < 1` unless `χ²` is a.e. constant on `D` (a flat taper).

Integrability and positivity of `∫χ²`, `∫χ⁴` are derived from `χ` smooth, compactly supported, `χ 0 ≠ 0`;
`D` is measurable with finite volume.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic
open GaussianLean.Poisson

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

variable (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
  {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Taper facts from smoothness and compact support. -/
theorem taper_facts (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχD : tsupport χ ⊆ Dd)
    (hχ0 : χ 0 ≠ 0) (hDf : volume Dd ≠ ⊤) :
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

/-- **`cor:closedform` (a), Matérn range, `d = 4`, bundled** (see the module docstring). `Q` is the paper's
range model (`RangeParams`, the bound side) and `P` the companion grid model, linked by the grid spacings and
`β = ν + d/2`. -/
theorem closedform_a_d4_bundle (Q : MaternRange.RangeParams 4) (hQh : ∀ n, Q.h n = P.h n) (hpw : Q.pw = P.pw)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (gridGc (eJ1 (d := 4)) P.pw γJ1 c)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P') ∧
    Tendsto (fun n => (Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 /
      (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
      atTop (𝓝 (TaperEff.effTap volume χ Dd)) ∧
    0 < TaperEff.effTap volume χ Dd ∧ TaperEff.effTap volume χ Dd ≤ 1 ∧
    ((¬ ∀ᵐ x ∂(volume.restrict Dd), χ x ^ 2 = (∫ y, χ y ^ 2) / volume.real Dd) →
      TaperEff.effTap volume χ Dd < 1) := by
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := taper_facts hχs hχc hχD hχ0 hDf
  have heff : 0 < TaperEff.effTap volume χ Dd := by unfold TaperEff.effTap; positivity
  have hκ := TaperEff.kappaChi_eq_effTap χ L Dd hV hp2 hp4
  have M := P.gridModel_matern_J1 (by norm_num) (by norm_num) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  have hQh0 : Tendsto Q.h atTop (𝓝 0) := hh0.congr fun n => (hQh n).symm
  have hlim := MaternRange.closedform_a_d4_matern Q P hQh hpw hV hc0 hc1 hQh0 heff one_pos hL hκ M
  refine ⟨P.closedform_a_d4_clt hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid ξ hξ hY, ?_, heff,
    TaperEff.effTap_le_one hD hDf hV i2 i4 hoff,
    fun hflat => MLEJets.ClosedformSmall.effTap_lt_one hD hDf hV i2 i4 hoff hflat⟩
  refine hlim.congr fun n => ?_
  congr 1
  ring

end MaternParams

end MLEJets.Bridge.MaternGrid
