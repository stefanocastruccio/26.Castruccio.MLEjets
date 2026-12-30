import MLEJets.GridTaper.CompanionBoundaryJ
import MLEJets.GridTaper.CompanionMaternJ1Pilot
import MLEJets.GridTaper.CompanionMaternJ1Lead
import MLEJets.GridTaper.ClosedformSmall
import AsymptoticStats.Rates.DeltaMethod
import GaussianLean.PeriodogramRegression.Normality

/-!
# CLT of the spectral-moment range estimator, Matérn `d = 4` (`cor:closedform` (a1))

The estimator of the paper (`cor:matern`, companion `main_aos_flat.tex`) is
`α̂² = α_r² − μ̂₁/(β μ̂₀)` (`MaternParams.pilot2 … .2`, `β = ν + d/2 = pw`), with `μ̂` the companion's gridded
estimator on the two-function Matérn design `compDesign1`. From Theorem 5(a) of the companion, proved for the model
(`thm_grid_a_J_full`, no hypothesis beyond the design), and the library delta method for diagonal rates
(`AsymptoticStats.delta_method_diagonal_gaussian`):

* **`closedform_a_d4_clt`**: `√D_{N,11} (α̂² − α₀²) ⇒ N(0, κ_χ/β²)`.

The rates: `D_{N,00} ≥ c h^{-4}` (`diag_rate_interior`), `D_{N,11}/log(1/h) → L⁴/(16π²)` (`gramDiag_J1_div_log_d4`),
so `D_{N,11}/D_{N,00} → 0` and only the `μ̂₁` coordinate contributes; its variance is
`(1/(βμ₀))² μ₀² κ_χ (G_c⁻¹)₁₁ = κ_χ/β²` (`gridGc_inv_apply_self`).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic
open GaussianLean.Poisson
open scoped RealInnerProductSpace

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

variable (P : MaternParams 4)

/-- The estimator map `x ↦ α_r² − x₁/(β x₀)` on `ℝ²`. -/
noncomputable def rangeMap (x : EuclideanSpace ℝ (Fin 2)) : ℝ := P.a' ^ 2 - x 1 / (P.pw * x 0)

/-- Its gradient at `μ`: `(μ₁/(βμ₀²), −1/(βμ₀))`. -/
noncomputable def rangeGrad (μ : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ 1 / (P.pw * μ 0 ^ 2), -(1 / (P.pw * μ 0))]

theorem hasGradientAt_rangeMap {μ : Fin 2 → ℝ} (hμ : μ 0 ≠ 0) :
    HasGradientAt P.rangeMap (P.rangeGrad μ) (WithLp.toLp 2 μ) := by
  have hp : P.pw ≠ 0 := P.pw_pos.ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => P.pw * x 0)
      (P.pw • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (WithLp.toLp 2 μ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul P.pw
  have hne : P.pw * (WithLp.toLp 2 μ : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by simpa using mul_ne_zero hp hμ
  have hinv := (hasFDerivAt_inv hne).comp (WithLp.toLp 2 μ) h0
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (WithLp.toLp 2 μ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hm := (h1.mul hinv).const_sub (P.a' ^ 2)
  refine hm.congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext x
    simp [rangeGrad, Fin.sum_univ_two, PiLp.inner_apply]
    field_simp
    ring
  · simp [rangeMap, div_eq_mul_inv]

theorem measurable_rangeMap : Measurable P.rangeMap := by
  unfold rangeMap
  have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  exact measurable_const.sub (h1.div (h0.const_mul _))

variable {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}

/-- `D_{N,11}/D_{N,00} → 0` on the Matérn `J = 1`, `d = 4` design. -/
theorem gramDiag_ratio_tendsto_zero
    (M : GridModelPaper (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4) :
    Tendsto (fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1 /
      gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 0) atTop (𝓝 0) := by
  have hγ0 : γJ1 (0 : Fin 2) < ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]
  obtain ⟨c0, hc0, hlow⟩ := M.diag_rate_interior 0 hγ0
  have hlead := P.gramDiag_J1_div_log_d4 M
  have hh0 : Tendsto P.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨M.design.h_tendsto, Eventually.of_forall fun N => P.hh N⟩
  -- `log(1/h) h⁴ → 0`
  have hlog : Tendsto (fun N => Real.log (1 / P.h N) * P.h N ^ (4 : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 4) (by norm_num)).comp hh0).neg
    rw [neg_zero] at this
    refine this.congr fun N => ?_
    simp [one_div, Real.log_inv]
  have hprod := (hlead.mul (hlog.div_const c0))
  rw [zero_div, mul_zero] at hprod
  refine squeeze_zero' ?_ ?_ hprod
  · exact Eventually.of_forall fun N => div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)
      (Finset.sum_nonneg fun k _ => sq_nonneg _)
  · filter_upwards [hlow, M.h_eventually_le (h₁ := 1 / 2) (by norm_num)] with N hN hN2
    have hh := P.hh N
    have hhN : P.h N ≤ 1 / 2 := hN2
    simp only [γJ1, Fin.isValue, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_ofNat] at hN
    have hpow : 0 < P.h N ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hh _
    have hg0 : 0 < gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 0 :=
      lt_of_lt_of_le (mul_pos hc0 hpow) hN
    have hlogpos : 0 < Real.log (1 / P.h N) := Real.log_pos (by rw [lt_div_iff₀ hh]; linarith)
    set g1 := gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1
    set g0 := gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 0
    have hg1 : 0 ≤ g1 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have e4 : P.h N ^ (4 : ℝ) * P.h N ^ (-(4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hh]; simp
    rw [div_le_iff₀ hg0]
    have key : g1 / Real.log (1 / P.h N) * (Real.log (1 / P.h N) * P.h N ^ (4 : ℝ) / c0) * (c0 * P.h N ^ (-(4 : ℝ)))
        = g1 := by
      field_simp
      rw [mul_assoc, e4, mul_one]
    calc g1 = _ := key.symm
      _ ≤ g1 / Real.log (1 / P.h N) * (Real.log (1 / P.h N) * P.h N ^ (4 : ℝ) / c0) * g0 :=
        mul_le_mul_of_nonneg_left hN (mul_nonneg (div_nonneg hg1 hlogpos.le)
          (div_nonneg (mul_nonneg hlogpos.le (Real.rpow_nonneg hh.le _)) hc0.le))

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **CLT of the spectral-moment range estimator, Matérn `d = 4`** (`cor:closedform` (a1)):
`√D_{N,11} (α̂² − α₀²) ⇒ N(0, κ_χ/β²)`, from the design hypotheses of the companion only. -/
theorem closedform_a_d4_clt
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχ0 : χ 0 ≠ 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (gridGc (eJ1 (d := 4)) P.pw γJ1 c)⁻¹)) P') :
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P' := by
  have M := P.gridModel_matern_J1 (by norm_num) (by norm_num) hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hχ0 hgrid
  obtain ⟨hGpd, hclt⟩ := thm_grid_a_J_full _ _ _ _ _ _ _ M ξ hξ hY
  have hμ0 : 0 < P.μJ1 0 := by simp only [μJ1, Matrix.cons_val_zero]; exact exp_pos _
  have hp := P.pw_pos
  have hγ0 : γJ1 (0 : Fin 2) < ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]
  have hγ1 : γJ1 (1 : Fin 2) = ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]; norm_num
  have hd1 : Tendsto (fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1)
      atTop atTop := M.gramDiag_boundary_tendsto 1 hγ1
  have hd0 : Tendsto (fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 0)
      atTop atTop := by
    obtain ⟨c0, hc0', hlow⟩ := M.diag_rate_interior 0 hγ0
    refine tendsto_atTop_mono' atTop hlow ?_
    have hh0' : Tendsto P.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
    have hinv : Tendsto (fun N => P.h N ^ (-(4 : ℝ))) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hh0'
    have e4 : (2 * γJ1 (0 : Fin 2) - ((4 : ℕ) : ℝ)) = -4 := by simp [γJ1]
    refine (hinv.const_mul_atTop hc0').congr fun N => ?_
    rw [e4]; rfl
  have hs : ∀ j : Fin 2, Tendsto (fun N =>
      Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1) /
      Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) j)) atTop
      (𝓝 (![0, 1] j)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have := (P.gramDiag_ratio_tendsto_zero M).sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr' ?_
      filter_upwards [hd0.eventually_gt_atTop 0] with N hN
      rw [Real.sqrt_div' _ hN.le]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hd1.eventually_gt_atTop 0] with N hN
      rw [div_self (Real.sqrt_pos.2 hN).ne']
      rfl
  have hS : ((P.μJ1 0 ^ 2 * kappaChi χ L) • (gridGc (eJ1 (d := 4)) P.pw γJ1 c)⁻¹).PosSemidef :=
    hGpd.inv.posSemidef.smul (mul_nonneg (sq_nonneg _) (kappaChi_nonneg χ hL.le))
  have hgm : ∀ N, AEMeasurable (fun ω => P.rangeMap
      (WithLp.toLp 2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp))) (Pr N) := by
    intro N
    refine P.measurable_rangeMap.comp_aemeasurable ?_
    exact ((PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp
      (PiLp.continuous_ofLp 2 _))).measurable.comp_aemeasurable (hξ N).aemeasurable
  have H := delta_method_diagonal_gaussian
    (θhat := fun N ω => WithLp.toLp 2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp))
    (θ := WithLp.toLp 2 P.μJ1) (P.hasGradientAt_rangeMap hμ0.ne')
    (d := fun N j => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) j)
    (Fin.forall_fin_two.2 ⟨hd0, hd1⟩) hs hS hY hclt hgm
  have e : ∀ N ω, (P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2 =
      P.rangeMap (WithLp.toLp 2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)) -
        P.rangeMap (WithLp.toLp 2 P.μJ1) := by
    intro N ω
    simp only [rangeMap, pilot2, P.range_eq_mu hp]
  simp_rw [e]
  refine ⟨_, H.1, ?_⟩
  convert H.2 using 3
  have hinv1 := MLEJets.ClosedformSmall.gridGc_inv_apply_self (eJ1 (d := 4)) P.pw γJ1 c hγ1
    (isUnit_iff_ne_zero.2 hGpd.det_pos.ne')
  have hμ0' := hμ0.ne'
  have hp' := hp.ne'
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, rangeGrad,
    Matrix.smul_apply, hinv1]
  field_simp

end MaternParams

end MLEJets.Bridge.MaternGrid
