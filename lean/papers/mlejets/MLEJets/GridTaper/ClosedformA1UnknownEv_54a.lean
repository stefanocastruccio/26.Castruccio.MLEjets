import MLEJets.GridTaper.AssDMaternJ1
import MLEJets.GridTaper.ClosedformA1Ev_53z

/-!
# `cor:onestepmatern`(b) / `cor:boundsS`(a) with `ν` UNKNOWN: the spectral-moment range estimator with `β̃` plugged
# in has variance `1/eff(χ)` times the bound

With `ν` unknown the spectral moment estimator of the companion (Theorem 5(b)) fits the two-function Matérn family
`b_j(ω; β') = (α_r² + |ω|²)^{-(β'+j)}` together with `β` (one Gauss–Newton step `gnStep` from the gridded ratio
pilot), and the range estimator is the plug-in `α̃² = α_r² − μ̃₁/(β̃ μ̃₀)` (raw `μ̃₀`, `β̃` the companion's `β`
output; `μ̃₁` is computed with the plug-in basis at the pilot). The CLT of this estimator was proved in
`ClosedformA1Unknown.lean` / `AssDMaternJ1.lean` (`closedform_a1_d4_unknown_bundle'`) under `χ 0 ≠ 0` (which forces
`0 ∈ D`) and for the ratio window `η = 3/8`. Here:

* `closedform_a1_d4_unknown_M_54a`: the proof of `closedform_a1_d4_unknown` with the companion model as hypothesis.
* `closedform_a1_d4_unknown_ratio_M_54a`: with the companion's gridded ratio pilot for **any** window `η` of
  Theorem 5(b) (`d/(8β) < η < min(1/2, 1 − d/(4 min(γ₁,2)))`), `AssD` discharged (`assD_bJ1β`).
* **`closedform_a1_d4_unknown_ev_54a`**: for a taper nonzero at **some** point (`χ x₀ ≠ 0`, no `0 ∈ D`), the
  CLT `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`, `0 < eff(χ) < 1`, and, against the bound of `cor:onestepmatern`
  `16π²/(|D|β²log(1/h))` (the limit variance of the one step, `matern_d4_companion5b_alpha2_scalar_box_54a`),
  (variance)/(bound) `→ 1/eff(χ)` and (bound)/(variance) `→ eff(χ)`: with `ν` unknown the variance of the spectral
  moment estimator is larger by the factor `1/eff(χ)`. The route is the shift argument
  (`gridModelEv_J1_53z`, `shift_53z`, `tendstoInDistribution_of_shift_53z`).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic
open GaussianLean.Poisson
open scoped RealInnerProductSpace

set_option autoImplicit false

noncomputable section

namespace MLEJets.Bridge.MaternGrid

namespace MaternParams

section Main54a

variable (P : MaternParams 4) {L K₀ c : ℝ} {χ : Freq 4 → ℝ} {Dd : Set (Freq 4)}
  {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **`cor:closedform` (a1) with `ν` unknown, from the companion model**: the proof of `closedform_a1_d4_unknown`
with the model `GridModelPaper` as a hypothesis (instead of building it from `χ 0 ≠ 0`). -/
theorem closedform_a1_d4_unknown_M_54a
    (hL : 0 < L) (hc0 : 0 < c) (hh0 : Tendsto P.h atTop (𝓝 0))
    (M : GridModelPaper (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4)
    {ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {lo hi : ℝ}
    (A : Microergodic.C5b.AssD P.bJ1β (fun _ => eJ1) ℓ lo hi P.pw γJ1 4)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    (βt : (N : ℕ) → (Fin ((P.compDesign1 L K₀ c χ).n N) → ℝ) → ℝ) (hβm : ∀ N, Measurable (βt N))
    (hβr : IsLittleOP Pr atTop (fun N ω => βt N (ξ N ω).ofLp - P.pw)
      (Microergodic.C5b.pilotRateH (P.compDesign1 L K₀ c χ)))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c).PosDef ∧
    (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹ 1 1 = 1 ∧
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P' := by
  classical
  obtain ⟨hpd, hββ, hclt, -⟩ := P.thm5b'_bJ1β (P.compDesign1 L K₀ c χ) (eβ := fun _ => eJ1) (ℓ := ℓ) (f := P.fC) (μ := P.μJ1)
    (β := P.pw) (γ := γJ1) (γR := 4) (lo := lo) (hi := hi) (P.regC2_bJ1β lo hi) M A
  have hclt' := hclt Ω mΩ Pr ξ hξ βt hβm hβr Ω' mΩ' P' Y hY
  -- `(G_{e,c}⁻¹)₁₁ = 1`
  have hb : Microergodic.C5b.bdry (d := 4) γJ1 1 := by
    show γJ1 (1 : Fin 2) = ((4 : ℕ) : ℝ) / 2
    simp [γJ1]; norm_num
  have hinv : (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹ 1 1 = 1 := by
    refine GaussianLean.DecoupledInverse.inv_apply_self_of_posDef_col hpd 1 ?_ ?_
    · simp [Microergodic.C5b.gridGec, hb]
    · intro b hb'
      simp [Microergodic.C5b.gridGec, hb, hb']
  refine ⟨hpd, hinv, ?_⟩
  -- the rates
  set d3 : ℕ → Fin 3 → ℝ := fun N j => gramDiag ((P.compDesign1 L K₀ c χ).K N) (Microergodic.C5b.aE (P.compDesign1 L K₀ c χ) P.bJ1β N P.μJ1 P.pw) j
    with hd3
  have e0 : ∀ N, d3 N 0 = gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 0 := fun N =>
    gramDiag_aE_castSucc (P.compDesign1 L K₀ c χ) P.bJ1β N P.μJ1 P.pw 0
  have e1 : ∀ N, d3 N 1 = gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1 := fun N =>
    gramDiag_aE_castSucc (P.compDesign1 L K₀ c χ) P.bJ1β N P.μJ1 P.pw 1
  have hγ0 : γJ1 (0 : Fin 2) < ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]
  have hγ1 : γJ1 (1 : Fin 2) = ((4 : ℕ) : ℝ) / 2 := by simp [γJ1]; norm_num
  have hd1 : Tendsto (fun N => d3 N 1) atTop atTop := by
    simp only [e1]; exact M.gramDiag_boundary_tendsto 1 hγ1
  have hd0 : Tendsto (fun N => d3 N 0) atTop atTop := by
    simp only [e0]
    obtain ⟨c0, hc0', hlow⟩ := M.diag_rate_interior 0 hγ0
    refine tendsto_atTop_mono' atTop hlow ?_
    have hh0' : Tendsto P.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
    have hinv : Tendsto (fun N => P.h N ^ (-(4 : ℝ))) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hh0'
    have e4 : (2 * γJ1 (0 : Fin 2) - ((4 : ℕ) : ℝ)) = -4 := by simp [γJ1]
    refine (hinv.const_mul_atTop hc0').congr fun N => ?_
    rw [e4]; rfl
  have h10 : Tendsto (fun N => d3 N 1 / d3 N 0) atTop (𝓝 0) := by
    simp only [e0, e1]; exact P.gramDiag_ratio_tendsto_zero M
  -- lower bound for `D_{N,ββ}`
  set I := ∫ u in Metric.closedBall (0 : Freq 4) (c * π),
    (2 * Real.log (‖u‖ / (c * π)) - Microergodic.C5b.Lc (eJ1 (d := 4) 0) (ℓ P.pw 0) P.pw u) ^ 2 with hI
  have hμ0 : 0 < P.μJ1 0 := by simp only [μJ1, Matrix.cons_val_zero]; exact exp_pos _
  have hββ' : Tendsto (fun N => d3 N 2 / (P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I)) atTop (𝓝 1) :=
    hββ
  have hI0 : 0 ≤ I := setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun u _ => sq_nonneg _
  have hIpos : 0 < I := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    exfalso
    have hz : (fun N => d3 N 2 / (P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I)) = fun _ => 0 := by
      funext N; rw [← h]; simp
    rw [hz] at hββ'
    have := tendsto_nhds_unique hββ' tendsto_const_nhds
    norm_num at this
  set cb := P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π)) ^ 4 * I / 2 with hcb
  have hcbpos : 0 < cb := by rw [hcb]; positivity
  have hlow : ∀ᶠ N in atTop, cb ≤ d3 N 2 * P.h N ^ 4 := by
    filter_upwards [hββ'.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN
    have hh := P.hh N
    have hden : 0 < P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I := by positivity
    rw [lt_div_iff₀ hden] at hN
    have e : P.μJ1 0 ^ 2 * (1 / 2) * (L / (2 * π * P.h N)) ^ 4 * I * P.h N ^ 4 = 2 * cb := by
      rw [hcb]; field_simp
    nlinarith [pow_pos hh 4]
  obtain ⟨Cu, hCu, hup⟩ := M.diag_rate_boundary_upper 1 hγ1
  have hup' : ∀ᶠ N in atTop, 0 ≤ d3 N 1 ∧ d3 N 1 ≤ Cu * Real.log (1 / P.h N) := by
    filter_upwards [hup] with N hN
    rw [e1]; exact ⟨Finset.sum_nonneg fun k _ => sq_nonneg _, hN⟩
  -- `L_N = log(cπ/h)`
  set LN : ℕ → ℝ := fun N => Real.log (Microergodic.C5b.Nh (P.compDesign1 L K₀ c χ) N) with hLN
  have hLb : ∀ᶠ N in atTop, LN N ^ 2 ≤ 4 * Real.log (1 / P.h N) ^ 2 := by
    have hℓ : Tendsto (fun N => Real.log (1 / P.h N)) atTop atTop := by
      have h0' : Tendsto P.h atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
      have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0')
      exact this.congr fun N => by simp [one_div]
    filter_upwards [hℓ.eventually_ge_atTop |Real.log (c * π)|] with N hN
    have hh := P.hh N
    have e : LN N = Real.log (c * π) + Real.log (1 / P.h N) := by
      rw [hLN]
      show Real.log (c * π / P.h N) = _
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    rw [e]
    have h1 := abs_le.1 (le_refl |Real.log (c * π)|)
    have h2 := neg_abs_le (Real.log (c * π))
    have h3 := le_abs_self (Real.log (c * π))
    nlinarith
  obtain ⟨hd2, h12, hL1, hL2⟩ := rates_of_bounds (fun N => P.hh N) hh0 hcbpos hlow hup' hLb
  have hd : ∀ j, Tendsto (fun N => d3 N j) atTop atTop := by
    intro j; fin_cases j
    · exact hd0
    · exact hd1
    · exact hd2
  -- the delta method
  have hS : ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ℓ P.pw 0) P.pw γJ1 c)⁻¹).PosSemidef :=
    hpd.inv.posSemidef.smul (mul_nonneg (sq_nonneg _) (kappaChi_nonneg χ hL.le))
  have hB := P.measurable_Bh_bJ1β (P.compDesign1 L K₀ c χ)
  have hof : ∀ N, Measurable fun x : EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)) => x.ofLp := fun N =>
    (PiLp.continuous_ofLp 2 _).measurable
  have hθm : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (Microergodic.C5b.thetaHatC (P.compDesign1 L K₀ c χ) P.bJ1β N P.pw
      (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) : EuclideanSpace ℝ (Fin 3))) (Pr N) := fun N =>
    ((PiLp.continuous_toLp 2 _).measurable.comp ((Microergodic.C5b.thetaHatC_measurable (P.compDesign1 L K₀ c χ) P.bJ1β N P.pw
      (hB N)).comp (((hβm N).comp (hof N)).prodMk (hof N)))).comp_aemeasurable (hξ N).aemeasurable
  have hxm : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
      (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) : EuclideanSpace ℝ (Fin 3))) (Pr N) := fun N =>
    ((PiLp.continuous_toLp 2 _).measurable.comp ((Microergodic.C5b.gnStep_measurable (P.compDesign1 L K₀ c χ) P.bJ1β N
      (hB N)).comp (((hβm N).comp (hof N)).prodMk (hof N)))).comp_aemeasurable (hξ N).aemeasurable
  have hp := P.pw_pos
  have hθ0 : (WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw) : EuclideanSpace ℝ (Fin 3)) 0 = P.μJ1 0 := rfl
  have hθ1 : (WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw) : EuclideanSpace ℝ (Fin 3)) 1 = P.μJ1 1 := rfl
  have hθ2 : (WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw) : EuclideanSpace ℝ (Fin 3)) 2 = P.pw := rfl
  obtain ⟨W, hW, hWlaw⟩ := AsymptoticStats.Delta3.delta3_recentred (P.a' ^ 2)
    (θ := WithLp.toLp 2 (Microergodic.C5b.snoc P.μJ1 P.pw))
    (θc := fun N ω => WithLp.toLp 2 (Microergodic.C5b.thetaHatC (P.compDesign1 L K₀ c χ) P.bJ1β N P.pw
      (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
    (x := fun N ω => Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp)
    (d := d3) (L := LN) (by rw [hθ0]; exact hμ0.ne') (by rw [hθ2]; exact hp.ne') hd h10 h12 hL1 hL2 hS hY
    hclt' hθm hxm
    (fun N ω => by
      simp only [Microergodic.C5b.thetaHatC, Function.update_self, hθ2]; rfl)
    (fun N ω => by
      simp only [Microergodic.C5b.thetaHatC]
      rw [Function.update_of_ne (by decide)])
    (fun N ω => by
      simp only [Microergodic.C5b.thetaHatC]
      rw [Function.update_of_ne (by decide)])
  refine ⟨W, ?_, ?_⟩
  · convert hW using 1
    funext N ω
    rw [e1]
    simp only [AsymptoticStats.Delta3.ratio3, hθ0, hθ1, hθ2]
    rw [P.range_eq_mu hp]
    rfl
  · have hs0 : Microergodic.C5b.snoc P.μJ1 P.pw 0 = P.μJ1 0 := rfl
    have hs2 : Microergodic.C5b.snoc P.μJ1 P.pw 2 = P.pw := rfl
    convert hWlaw using 3
    simp only [hθ0, hθ2, Matrix.smul_apply, hinv, smul_eq_mul, mul_one, hs0, hs2]
    field_simp

/-- **(a1) with `ν` unknown, gridded ratio pilot with any admissible window `η`, from the companion model**
(`AssD` discharged by `assD_bJ1β`). -/
theorem closedform_a1_d4_unknown_ratio_M_54a
    (hL : 0 < L) (hc0 : 0 < c) (hh0 : Tendsto P.h atTop (𝓝 0))
    (M : GridModelPaper (P.compDesign1 L K₀ c χ) P.fC P.μJ1 eJ1 P.pw γJ1 4)
    {η : ℝ} (hη1 : ((4 : ℕ) : ℝ) / (8 * P.pw) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (Microergodic.C5b.gam1 γJ1 4) 2)))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ellJ1 P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P' := by
  have A := P.assD_bJ1β (by norm_num) (lt_add_one P.pw)
  obtain ⟨-, -, -, hpil⟩ := P.thm5b'_bJ1β (P.compDesign1 L K₀ c χ) (eβ := fun _ => eJ1) (ℓ := ellJ1)
    (f := P.fC) (μ := P.μJ1) (β := P.pw) (γ := γJ1) (γR := 4) (P.regC2_bJ1β _ _) M A
  exact (P.closedform_a1_d4_unknown_M_54a hL hc0 hh0 M A ξ hξ _
    (fun N => measurable_ratioPilot _ _ N) (hpil η hη1 hη2 Ω mΩ Pr ξ hξ) hY).2.2

/-- Measurability of the companion estimator from the gridded ratio pilot (general design and family). -/
theorem measurable_gnStep_ratio_54a {d J : ℕ} (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ)
    (N : ℕ) (hB : ∀ j m, Measurable fun β' => C5b.Bh D bβ N β' j m) (η : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) =>
      C5b.gnStep D bβ N (C5b.ratioPilot D η N x.ofLp) x.ofLp := by
  have hof : Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => x.ofLp := (PiLp.continuous_ofLp 2 _).measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => (C5b.ratioPilot D η N x.ofLp, x.ofLp) :=
    ((MLEJets.Bridge.measurable_ratioPilot D η N).comp hof).prodMk hof
  have h2 : Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => C5b.gnStep D bβ N z.1 z.2 :=
    C5b.gnStep_measurable D bβ N hB
  have hg : Measurable ((fun z : ℝ × (Fin (D.n N) → ℝ) => C5b.gnStep D bβ N z.1 z.2) ∘
      (fun x : EuclideanSpace ℝ (Fin (D.n N)) => (C5b.ratioPilot D η N x.ofLp, x.ofLp))) := h2.comp h1
  exact hg

set_option maxHeartbeats 3200000 in
/-- **`cor:onestepmatern`(b) / `cor:boundsS`(a), `ν` UNKNOWN, `d = 4`, for a taper nonzero at some point.** The
spectral moment range estimator with unknown smoothness, `α̃² = α_r² − μ̃₁/(β̃ μ̃₀)` (companion Theorem 5(b): one
Gauss–Newton step of `(μ, β)` with the plug-in basis, from the gridded ratio pilot with any admissible window `η`),
satisfies `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`; `0 < eff(χ) < 1`; and its asymptotic variance
`var_N = (κ_χ/β²)/D_{N,11}` against the bound `16π²/(|D|β²log(1/h))` of `cor:onestepmatern` (the limit variance of the
one-step estimator) satisfies `var_N/bound → 1/eff(χ)` and `bound/var_N → eff(χ)`: it is larger by the factor
`1/eff(χ)`. (`|D| = volume.real Dd`; the reference range `α_r = c − ρ'` is fixed by the ball `H`.) -/
theorem closedform_a1_d4_unknown_ev_54a
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {η : ℝ} (hη1 : ((4 : ℕ) : ℝ) / (8 * P.pw) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (Microergodic.C5b.gam1 γJ1 4) 2)))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ellJ1 P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ L / P.pw ^ 2).toNNReal) P') ∧
    0 < MLEJets.TaperEff.effTap volume χ Dd ∧ MLEJets.TaperEff.effTap volume χ Dd < 1 ∧
    Tendsto (fun n => (kappaChi χ L / P.pw ^ 2 /
        gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1) /
      (16 * π ^ 2 / (volume.real Dd * P.pw ^ 2 * Real.log (1 / P.h n))))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹) ∧
    Tendsto (fun n => (16 * π ^ 2 / (volume.real Dd * P.pw ^ 2 * Real.log (1 / P.h n))) /
      (kappaChi χ L / P.pw ^ 2 /
        gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) := by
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
  obtain ⟨W, hW, hWlaw⟩ := closedform_a1_d4_unknown_ratio_M_54a (P.shift_53z N₀) (Pr := fun N => Pr (N + N₀))
    hL hc0 hh0s Ms' hη1 hη2 (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀)) hY
  have hB := P.measurable_Bh_bJ1β (P.compDesign1 L K₀ c χ)
  have hclt : TendstoInDistribution (fun N ω => Real.sqrt (gramDiag ((P.compDesign1 L K₀ c χ).K N)
          ((P.compDesign1 L K₀ c χ).a N) 1) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' := by
    refine tendstoInDistribution_of_shift_53z N₀ hW fun N => ?_
    have hg := measurable_gnStep_ratio_54a (P.compDesign1 L K₀ c χ) P.bJ1β N (hB N) η
    have hs : Measurable fun v : Fin 3 → ℝ => P.a' ^ 2 - v 1 / (v 2 * v 0) - P.α0 ^ 2 :=
      ((measurable_const.sub ((measurable_pi_apply 1).div
        ((measurable_pi_apply 2).mul (measurable_pi_apply 0)))).sub measurable_const)
    exact ((hs.comp hg).comp_aemeasurable (hξ N).aemeasurable).const_mul _
  refine ⟨⟨W, hclt, hWlaw⟩, heff, hlt, ?_⟩
  -- the variance against the bound
  have t3 := gramDiag_J1_div_log_d4 (P.shift_53z N₀) Ms'
  have t3' : Tendsto (fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1 /
      Real.log (1 / P.h N)) atTop (𝓝 (L ^ 4 / (16 * π ^ 2))) :=
    (tendsto_add_atTop_iff_nat N₀).1 t3
  have hpi := Real.pi_pos
  have hL4 : 0 < L ^ 4 / (16 * π ^ 2) := by positivity
  set V := volume.real Dd
  set κ := kappaChi χ L
  set e := MLEJets.TaperEff.effTap volume χ Dd
  have hp := P.pw_pos
  have hℓ : Tendsto (fun N => Real.log (1 / P.h N)) atTop atTop := by
    have h0' : Tendsto P.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0')
    exact this.congr fun N => by simp [one_div]
  have hg := (t3'.inv₀ hL4.ne').const_mul (κ * V / (16 * π ^ 2))
  have hval : κ * V / (16 * π ^ 2) * (L ^ 4 / (16 * π ^ 2))⁻¹ = e⁻¹ := by
    rw [hκ]; field_simp
  rw [hval] at hg
  have h1 : Tendsto (fun n => (κ / P.pw ^ 2 /
        gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1) /
      (16 * π ^ 2 / (V * P.pw ^ 2 * Real.log (1 / P.h n)))) atTop (𝓝 e⁻¹) := by
    refine hg.congr' ?_
    filter_upwards [hℓ.eventually_gt_atTop 0, t3'.eventually (lt_mem_nhds hL4)] with n hl hq
    have hD11 : 0 < gramDiag ((P.compDesign1 L K₀ c χ).K n) ((P.compDesign1 L K₀ c χ).a n) 1 := by
      have := (lt_div_iff₀ hl).1 hq
      nlinarith
    field_simp
  refine ⟨h1, ?_⟩
  have h2 := h1.inv₀ (inv_pos.2 heff).ne'
  rw [inv_inv] at h2
  exact h2.congr fun n => inv_div _ _

/-- `|D|` of the one-step statements (`(volume (closure D)).toReal`) equals `volume.real D` when the frontier is
null (the one-step clauses assume `volume (frontier D) = 0`), so the bounds `16π²/(|D|β²log(1/h))` agree. -/
theorem volume_closure_toReal_eq_54a {Dd : Set (Freq 4)} (hDf : volume (frontier Dd) = 0) :
    (volume (closure Dd)).toReal = volume.real Dd := by
  rw [measure_closure_of_null_frontier hDf]; rfl

/-- Convergence in distribution is unchanged by changing finitely many terms (measurable replacements). -/
theorem tendstoInDistribution_congr_ev_54a {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (Pr N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X X' : ∀ N, Ω N → E} {W : Ω' → E} (H : TendstoInDistribution X atTop W Pr P')
    (hX' : ∀ N, AEMeasurable (X' N) (Pr N)) (h : ∀ᶠ N in atTop, X N = X' N) :
    TendstoInDistribution X' atTop W Pr P' :=
  ⟨hX', H.aemeasurable_limit, H.tendsto.congr' (h.mono fun N hN => by simp only [hN])⟩

set_option maxHeartbeats 3200000 in
/-- **`cor:onestepmatern`(b) / `cor:boundsS`(a), `ν` UNKNOWN, `d = 4`, in the paper's norming**: the spectral moment
range estimator with unknown smoothness (as in `closedform_a1_d4_unknown_ev_54a`) satisfies
`√log(1/h)(α̃² − α₀²) ⇒ N(0, 16π²/(|D|β²eff(χ)))` (`|D| = volume.real Dd`): its limit variance is that of the one-step
estimator, `16π²/(|D|β²)` (`matern_d4_companion5b_alpha2_scalar_box_54a`), times `1/eff(χ)`. -/
theorem closedform_a1_d4_unknown_log_54a
    (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1) (hh0 : Tendsto P.h atTop (𝓝 0))
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0) (hD : MeasurableSet Dd) (hDf : volume Dd ≠ ⊤)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {η : ℝ} (hη1 : ((4 : ℕ) : ℝ) / (8 * P.pw) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (Microergodic.C5b.gam1 γJ1 4) 2)))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((P.compDesign1 L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((P.compDesign1 L K₀ c χ).S P.fC N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((P.μJ1 0 ^ 2 * kappaChi χ L) •
      (Microergodic.C5b.gridGec (eJ1 (d := 4)) (ellJ1 P.pw 0) P.pw γJ1 c)⁻¹)) P') :
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (Real.log (1 / P.h N)) *
          ((P.a' ^ 2 - Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 1 /
            (Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 2 *
             Microergodic.C5b.gnStep (P.compDesign1 L K₀ c χ) P.bJ1β N
              (Microergodic.C5b.ratioPilot (P.compDesign1 L K₀ c χ) η N (ξ N ω).ofLp) (ξ N ω).ofLp 0))
            - P.α0 ^ 2)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0
        (16 * π ^ 2 / (volume.real Dd * P.pw ^ 2 * MLEJets.TaperEff.effTap volume χ Dd)).toNNReal) P' := by
  obtain ⟨⟨W, hclt, hWlaw⟩, heff, -, -, -⟩ := P.closedform_a1_d4_unknown_ev_54a hL hK₀ hc0 hc1 hh0 hχs hχc hcube
    hχD hx₀ hD hDf hgrid hη1 hη2 ξ hξ hY
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := taper_facts_ev_53z hχs hχc hχD hx₀ hDf
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap χ L Dd hV hp2 hp4
  obtain ⟨N₀, Ms⟩ := (gridModelEv_J1_53z P hL hK₀ hc0 hc1 hh0 hχs hχc hcube hχD hx₀ hgrid).exists_shift
  have Ms' : GridModelPaper ((P.shift_53z N₀).compDesign1 L K₀ c χ) (P.shift_53z N₀).fC (P.shift_53z N₀).μJ1
      eJ1 (P.shift_53z N₀).pw γJ1 4 := Ms
  have t3 := gramDiag_J1_div_log_d4 (P.shift_53z N₀) Ms'
  have t3' : Tendsto (fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1 /
      Real.log (1 / P.h N)) atTop (𝓝 (L ^ 4 / (16 * π ^ 2))) :=
    (tendsto_add_atTop_iff_nat N₀).1 t3
  have hpi := Real.pi_pos
  have hL4 : 0 < L ^ 4 / (16 * π ^ 2) := by positivity
  have hℓ : Tendsto (fun N => Real.log (1 / P.h N)) atTop atTop := by
    have h0' : Tendsto P.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall fun N => P.hh N⟩
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0')
    exact this.congr fun N => by simp [one_div]
  set D11 : ℕ → ℝ := fun N => gramDiag ((P.compDesign1 L K₀ c χ).K N) ((P.compDesign1 L K₀ c χ).a N) 1
    with hD11
  have hpos : ∀ᶠ N in atTop, 0 < Real.log (1 / P.h N) ∧ 0 < D11 N := by
    filter_upwards [hℓ.eventually_gt_atTop 0, t3'.eventually (lt_mem_nhds hL4)] with n hl hq
    exact ⟨hl, by have := (lt_div_iff₀ hl).1 hq; nlinarith⟩
  have hc : Tendsto (fun N => Real.sqrt (Real.log (1 / P.h N) / D11 N)) atTop
      (𝓝 (Real.sqrt (L ^ 4 / (16 * π ^ 2))⁻¹)) := by
    refine (Real.continuous_sqrt.tendsto _).comp ((t3'.inv₀ hL4.ne').congr' ?_)
    filter_upwards with n
    exact inv_div _ _
  have hmul := AsymptoticStats.TendstoInDistribution.mul_tendstoInProb hclt
    (A := fun N _ => Real.sqrt (Real.log (1 / P.h N) / D11 N)) (tendstoInProb_of_tendsto hc)
    (fun N => aemeasurable_const)
  have hB := P.measurable_Bh_bJ1β (P.compDesign1 L K₀ c χ)
  refine ⟨_, tendstoInDistribution_congr_ev_54a hmul (fun N => ?_) ?_, ?_⟩
  · have hg := measurable_gnStep_ratio_54a (P.compDesign1 L K₀ c χ) P.bJ1β N (hB N) η
    have hs : Measurable fun v : Fin 3 → ℝ => P.a' ^ 2 - v 1 / (v 2 * v 0) - P.α0 ^ 2 :=
      ((measurable_const.sub ((measurable_pi_apply 1).div
        ((measurable_pi_apply 2).mul (measurable_pi_apply 0)))).sub measurable_const)
    exact ((hs.comp hg).comp_aemeasurable (hξ N).aemeasurable).const_mul _
  · filter_upwards [hpos] with N hN
    funext ω
    rw [← mul_assoc, Real.sqrt_div hN.1.le, div_mul_cancel₀ _ (Real.sqrt_pos.2 hN.2).ne']
  · have hl := HasLaw.comp (Y := fun x : ℝ => Real.sqrt (L ^ 4 / (16 * π ^ 2))⁻¹ * x)
      ⟨(measurable_const_mul _).aemeasurable, gaussianReal_map_const_mul _⟩ hWlaw
    convert hl using 2
    · rfl
    · simp
    · have hp := P.pw_pos
      have heV : 0 < volume.real Dd * P.pw ^ 2 * MLEJets.TaperEff.effTap volume χ Dd := by positivity
      have hk : 0 ≤ kappaChi χ L / P.pw ^ 2 := by rw [hκ]; positivity
      have h16 : 0 ≤ 16 * π ^ 2 / (volume.real Dd * P.pw ^ 2 * MLEJets.TaperEff.effTap volume χ Dd) := by
        positivity
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hk, Real.coe_toNNReal _ h16,
        Real.sq_sqrt (inv_pos.2 hL4).le]
      rw [hκ]
      field_simp

end Main54a

end MaternParams

end MLEJets.Bridge.MaternGrid
