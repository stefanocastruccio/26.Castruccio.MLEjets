import MLEJets.GridTaper.ClosedformBundleAllSharpCLT
import MLEJets.Bridge.GridChiEventually

/-!
# `cor:onestepmatern`(b) / `cor:closedform`(a1) with the taper nonzero at **some** point (review 53z, defect M2)

`closedform_all_sharp_clt`, clause (a1), assumed `χ 0 ≠ 0` with `tsupport χ ⊆ D`, which forces `0 ∈ D`. Here the
clause is re-proved under the companion's condition `χ x₀ ≠ 0` for some `x₀` (no `0 ∈ D`): the grid meets
`{χ ≠ 0}` only for large `N` (`eventually_chi_hit`), so the companion model holds eventually (`GridModelPaperEv`);
dropping the first `N₀` stages (`MaternParams.shift_53z`, `RangeParams.shift_53z`) gives the companion model, on
which the CLT and the sharp bound limit are proved, and both transfer back (they only see large `N`).

* `taper_facts_ev_53z`, `not_ae_sq_eq_const_ev_53z`: the taper facts with `χ x₀ ≠ 0`.
* `gridModelEv_J1_53z`: the two-function Matérn companion model, eventually.
* `closedform_a_d4_clt_M_53z`: the CLT `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)` from the companion model.
* **`closedform_a1_ev_53z`**: clause (a1) of `closedform_all_sharp_clt` with `∃ x₀, χ x₀ ≠ 0`: the CLT of the
  spectral-moment range estimator, `0 < eff(χ) < 1`, and (bound)/(variance) → `eff(χ)`, (variance)/(bound) →
  `1/eff(χ)` — the variance of the spectral-moment estimator is larger by the factor `1/eff(χ)`.

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic Metric Set
open GaussianLean.Poisson
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

/-- Taper facts from smoothness and compact support, with `χ x₀ ≠ 0` at some point. -/
theorem taper_facts_ev_53z {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)} (hχs : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχD : tsupport χ ⊆ Dd)
    {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) (hDf : volume Dd ≠ ⊤) :
    Integrable (fun x => χ x ^ 2) ∧ Integrable (fun x => χ x ^ 4) ∧ (∀ x ∉ Dd, χ x = 0) ∧
      0 < ∫ x, χ x ^ 2 ∧ 0 < ∫ x, χ x ^ 4 ∧ 0 < volume.real Dd := by
  have hc := hχs.continuous
  have hc2 : Continuous fun x => χ x ^ 2 := hc.pow 2
  have hc4 : Continuous fun x => χ x ^ 4 := hc.pow 4
  have hs2 : HasCompactSupport fun x => χ x ^ 2 := hχc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hs4 : HasCompactSupport fun x => χ x ^ 4 := hχc.comp_left (g := fun t : ℝ => t ^ 4) (by norm_num)
  have hoff : ∀ x ∉ Dd, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hχD h)
  have hp2 : 0 < ∫ x, χ x ^ 2 :=
    hc2.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs2 (fun x => by positivity) (x := x₀)
      (pow_ne_zero 2 hx₀)
  have hp4 : 0 < ∫ x, χ x ^ 4 :=
    hc4.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs4 (fun x => by positivity) (x := x₀)
      (pow_ne_zero 4 hx₀)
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

/-- **A taper is never flat**, with `χ x₀ ≠ 0` at some point. -/
theorem not_ae_sq_eq_const_ev_53z {d : ℕ} (hd : 0 < d) {χ : Freq d → ℝ} (hc : Continuous χ)
    (hcs : HasCompactSupport χ) {D : Set (Freq d)} (hχD : tsupport χ ⊆ D) {x₀ : Freq d} (hχ0 : χ x₀ ≠ 0)
    (k : ℝ) : ¬ ∀ᵐ x ∂(volume.restrict D), χ x ^ 2 = k := by
  intro h
  have := nontrivial_freq' hd
  set c := χ x₀ ^ 2
  have hc0 : 0 < c := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y ∉ tsupport χ := by
    by_contra hall; push Not at hall
    exact hcs.isCompact.ne_univ (eq_univ_of_forall hall)
  have hy0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hsq : Continuous fun x => χ x ^ 2 := hc.pow 2
  obtain ⟨x0, hx0⟩ : ∃ x0, χ x0 ^ 2 = c / 2 := by
    have := intermediate_value_univ y x₀ hsq (show c / 2 ∈ Icc (χ y ^ 2) (χ x₀ ^ 2) by
      rw [hy0]; constructor <;> simp only [c] <;> nlinarith)
    exact this
  have hsub : ∀ x, 0 < χ x ^ 2 → x ∈ D := fun x hx =>
    hχD (subset_tsupport _ (fun h0 => by rw [h0] at hx; simp at hx))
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

/-- The Matérn parameters with the first `N₀` stages dropped. -/
def shift_53z {d : ℕ} (P : MaternParams d) (N₀ : ℕ) : MaternParams d where
  ν := P.ν
  ν_pos := P.ν_pos
  ϑ0 := P.ϑ0
  η0 := P.η0
  c := P.c
  ρ := P.ρ
  ρ' := P.ρ'
  ρ_pos := P.ρ_pos
  ρ_lt := P.ρ_lt
  ρ'_lt := P.ρ'_lt
  η0_mem := P.η0_mem
  L := P.L
  R := P.R
  L_lt := P.L_lt
  lt_R := P.lt_R
  N := fun n => P.N (n + N₀)
  h := fun n => P.h (n + N₀)
  m := fun n => P.m (n + N₀)
  Δ := fun n => P.Δ (n + N₀)
  Δ_pos := fun n => P.Δ_pos (n + N₀)
  hh := fun n => P.hh (n + N₀)
  hh1 := fun n => P.hh1 (n + N₀)
  hm := fun n => P.hm (n + N₀)

/-- **The two-function Matérn companion model, with the taper hitting the grid only eventually.** -/
theorem gridModelEv_J1_53z (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k) :
    GridModelPaperEv (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4 where
  design :=
    { L_pos := hL
      K0_pos := hK₀
      c_pos := hc0
      c_lt_one := hc1
      h_pos := P.hh
      h_tendsto := hh0
      chi_smooth := hχs
      chi_compact := hχc
      chi_cube := hcube
      pts_inj := P.hm
      pts_cover := fun N m hm => by
        have h1 : gridPt (P.h N) m ∈ Dd := hχD (subset_tsupport _ hm)
        rw [gridPt, GaussianLean.latticePt_eq_smul_zE] at h1
        exact (hgrid N m).1 h1
      chi_hit_ev := eventually_chi_hit hχs.continuous hx₀ P.hh hh0 }
  basis := P.assC_bJ1 (by omega)
  density := P.assAB_fC1
  d_pos := by omega
  two_beta := by unfold pw; have := P.ν_pos; push_cast; linarith
  gamma_zero := by simp [γJ1]
  gamma_mono := fun i j h => by
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast h
    simp only [γJ1]; linarith
  gamma_le j := by
    have hj : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    simp only [γJ1]; push_cast; linarith
  gammaR := by norm_num

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **CLT of the spectral-moment range estimator, Matérn `d = 4`, from the companion model** (the proof of
`closedform_a_d4_clt` with the model as hypothesis). -/
theorem closedform_a_d4_clt_M_53z (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ}
    (hL : 0 < L) (hh0 : Tendsto P.h atTop (𝓝 0))
    (M : GridModelPaper (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4)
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

namespace MLEJets.Bridge.MaternRange

/-- The range parameters with the first `N₀` stages dropped. -/
def RangeParams.shift_53z {d : ℕ} (Q : RangeParams d) (N₀ : ℕ) : RangeParams d where
  ν := Q.ν
  ν_pos := Q.ν_pos
  ϑ0 := Q.ϑ0
  L1 := Q.L1
  R1 := Q.R1
  L2 := Q.L2
  R2 := Q.R2
  L2_pos := Q.L2_pos
  mem1 := Q.mem1
  mem2 := Q.mem2
  N := fun n => Q.N (n + N₀)
  h := fun n => Q.h (n + N₀)
  m := fun n => Q.m (n + N₀)
  Δ := fun n => Q.Δ (n + N₀)
  Δ_pos := fun n => Q.Δ_pos (n + N₀)
  hh := fun n => Q.hh (n + N₀)
  hh1 := fun n => Q.hh1 (n + N₀)
  hm := fun n => Q.hm (n + N₀)

end MLEJets.Bridge.MaternRange

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

/-- Convergence in distribution only sees large `N`. -/
theorem tendstoInDistribution_of_shift_53z {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (Pr N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ∀ N, Ω N → E} {W : Ω' → E} (N₀ : ℕ)
    (H : TendstoInDistribution (fun N => X (N + N₀)) atTop W (fun N => Pr (N + N₀)) P')
    (hX : ∀ N, AEMeasurable (X N) (Pr N)) :
    TendstoInDistribution X atTop W Pr P' :=
  ⟨hX, H.aemeasurable_limit, (tendsto_add_atTop_iff_nat
    (f := fun n => (((Pr n).map (X n)).toProbabilityMeasure : ProbabilityMeasure E)) N₀).1 H.tendsto⟩

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **`cor:closedform`(a1) / `cor:onestepmatern`(b), `ν` known, `d = 4`, for a taper nonzero at some point**
(review 53z, defect M2): clause (a1) of `closedform_all_sharp_clt` with `χ 0 ≠ 0` replaced by `∃ x₀, χ x₀ ≠ 0`
(no `0 ∈ D`): the spectral-moment range estimator `α̃² = α_r² − μ̃₁/(βμ̃₀)` satisfies
`√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`; `0 < eff(χ) < 1`; the ML bound over the spectral-moment variance tends to
`eff(χ)`, and the spectral-moment variance over the ML bound tends to `1/eff(χ)` ("larger by the factor
`1/eff(χ)`"). -/
theorem closedform_a1_ev_53z (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
    (Q : MaternRange.RangeParams 4) (hQh : ∀ n, Q.h n = P.h n) (hpw : Q.pw = P.pw)
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) (hχne : ∃ x₀, χ x₀ ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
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
    0 < MLEJets.TaperEff.effTap volume χ Dd ∧ MLEJets.TaperEff.effTap volume χ Dd < 1 ∧
      Tendsto (fun n => (Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 /
        (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
        atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) ∧
      Tendsto (fun n => (kappaChi χ L / P.pw ^ 2 /
          gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1) /
        ((Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1))
        atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹) := by
  obtain ⟨x₀, hx₀⟩ := hχne
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := taper_facts_ev_53z hχs hχc hχD hx₀ hDf
  have heff : 0 < MLEJets.TaperEff.effTap volume χ Dd := by unfold MLEJets.TaperEff.effTap; positivity
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap χ L Dd hV hp2 hp4
  have hnf := not_ae_sq_eq_const_ev_53z (by norm_num : 0 < 4) hχs.continuous hχc hχD hx₀
    ((∫ y, χ y ^ 2) / volume.real Dd)
  have hlt := MLEJets.ClosedformSmall.effTap_lt_one hD hDf hV i2 i4 hoff hnf
  obtain ⟨N₀, Ms⟩ := (gridModelEv_J1_53z P hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hx₀ hgrid).exists_shift
  have Ms' : GridModelPaper ((P.shift_53z N₀).compDesign1 L K₀ c χ) (P.shift_53z N₀).fC (P.shift_53z N₀).μJ1
      eJ1 (P.shift_53z N₀).pw γJ1 4 := Ms
  have hh0s : Tendsto (P.shift_53z N₀).h atTop (𝓝 0) := (tendsto_add_atTop_iff_nat (f := P.h) N₀).2 hh0
  -- the CLT
  obtain ⟨W, hW, hWlaw⟩ := closedform_a_d4_clt_M_53z (P.shift_53z N₀) (Pr := fun N => Pr (N + N₀)) hL hh0s Ms'
    (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀)) hY
  have hclt : TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
      ((P.compDesign1 L K₀ c χ).a N) 1) *
      ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)) atTop W Pr P' := by
    refine tendstoInDistribution_of_shift_53z N₀ hW fun N => ?_
    have hgm : AEMeasurable (fun ω => P.rangeMap
        (WithLp.toLp 2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp))) (Pr N) :=
      P.measurable_rangeMap.comp_aemeasurable (((PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp
        (PiLp.continuous_ofLp 2 _))).measurable.comp_aemeasurable (hξ N).aemeasurable)
    have e : (fun ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1) *
        ((P.pilot2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)).2 - P.α0 ^ 2)) =
        fun ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1) *
        (P.rangeMap (WithLp.toLp 2 ((P.compDesign1 L K₀ c χ).est N (ξ N ω).ofLp)) - P.α0 ^ 2) := by
      funext ω
      simp only [rangeMap, pilot2]
    rw [e]
    exact (hgm.sub_const (P.α0 ^ 2)).const_mul _
  -- the bound limit
  have hQh0 : Tendsto (Q.shift_53z N₀).h atTop (𝓝 0) :=
    hh0s.congr fun n => (hQh (n + N₀)).symm
  have hlim := MaternRange.closedform_a_d4_matern (Q.shift_53z N₀) (P.shift_53z N₀) (fun n => hQh (n + N₀))
    hpw hV hc0 hc1 hQh0 heff one_pos hL hκ Ms'
  have hlim' : Tendsto (fun n => (Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ n 1 ^ 2 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 /
      (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) := by
    refine (tendsto_add_atTop_iff_nat N₀).1 (hlim.congr fun n => ?_)
    show _ = (Q.model.withJNorm (volume.real Dd / (2 * π) ^ 4)).Δ (n + N₀) 1 ^ 2 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 /
      (kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K (n + N₀))
        ((P.compDesign1 L K₀ c χ).a (n + N₀)) 1)
    congr 1
    show _ = kappaChi χ L / P.pw ^ 2 / gramDiag ((P.compDesign1 L K₀ c χ).K (n + N₀))
        ((P.compDesign1 L K₀ c χ).a (n + N₀)) 1
    have hpw' : (P.shift_53z N₀).pw = P.pw := rfl
    rw [hpw']
    have hpp := P.pw_pos
    rcases eq_or_ne (gramDiag ((P.compDesign1 L K₀ c χ).K (n + N₀)) ((P.compDesign1 L K₀ c χ).a (n + N₀)) 1) 0
      with hg | hg
    · show 1 * kappaChi χ L / (1 * P.pw ^ 2 * gramDiag ((P.compDesign1 L K₀ c χ).K (n + N₀))
        ((P.compDesign1 L K₀ c χ).a (n + N₀)) 1) = _
      rw [hg]; simp
    · show 1 * kappaChi χ L / (1 * P.pw ^ 2 * gramDiag ((P.compDesign1 L K₀ c χ).K (n + N₀))
        ((P.compDesign1 L K₀ c χ).a (n + N₀)) 1) = _
      field_simp
  exact ⟨⟨W, hclt, hWlaw⟩, heff, hlt, hlim', (hlim'.inv₀ heff.ne').congr fun n => inv_div _ _⟩

end MaternParams

end MLEJets.Bridge.MaternGrid
