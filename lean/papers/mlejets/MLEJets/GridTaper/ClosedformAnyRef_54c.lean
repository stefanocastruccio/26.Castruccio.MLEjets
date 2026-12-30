import MLEJets.GridTaper.ClosedformA1UnknownEv_54a
import MLEJets.Bridge.CorMaternRangeOneStep_52n
import MLEJets.GridTaper.Companion5bFallback
import MLEJets.Bridge.CorMaternC5bD4Link_52k
import MLEJets.Bridge.CorMaternRawPilot_52r

/-!
# `cor:onestepmatern`(b) for ANY reference range `α_b² = a_r > 0`

The `1/eff(χ)` clauses (`closedform_a1_d4_unknown_{ev,log}_54a`, `ν` unknown) and
(`closedform_a1_ev_53z`, `ν` known) live on `MaternParams`, whose reference range `α_r = c − ρ'` lies below every
admissible truth (`mem_H`); their remainder bound uses `α₀² − α_r² > 0`. Here they are restated on the
general-reference companion models, for **any** `a_r > 0` with no order relation to the truth:

* `ν` unknown: the model `gridModelEv_mB1_52k` (basis `mB1 a_r`, truth `matX0 τ₀ a₀ β₀`), the design `gridDes` on the
  same grid `h, N, m` as the one-step clause (a) (`matern_d4_companion5b_alpha2_scalar_box_54a`), and **the same
  clamped spectral-moment pilot** `x = gnStep(clampB(d/2, hi, b₀, ratioPilot))` (with the same fallback `b₀` and window
  `η`), `α̃² = (rawD4_52r a_r x).2.1 0 = a_r − x₁/(x₂x₀)`.
* `ν` known: the model `gridModelEv_R_52n` (design `desR_52n`, truth `fR_52n Q`), the estimator `pilotR_52n` that is the
  pilot of clause (a) (`range_onestep_d4_alpha2_scalar_53z`).

The identity `α₀² = a_r − μ₁/(βμ₀)` (`range_eq_muD4_52k`) holds for either sign of `α₀² − a_r`. The bound is written,
as in clause (a), with `|D| = (volume (closure D)).toReal` (`volume (frontier D) = 0` assumed, as in (a)).

Generic pieces (any design `D : GridDesign 4 1` carrying the companion model with `e ≡ 1`, `γ = (0, 2)`):
* `gramDiag_div_log_54c`: `D_{N,11}/log(1/h) → L⁴/(16π²)` (analogue of `gramDiag_J1_div_log_d4`);
* `gramDiag_ratio_54c`: `D_{N,11}/D_{N,00} → 0`;
* `clt_known_M_54c`, `clt_unknown_M_54c`: the CLTs `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)` (the latter: the proof of
  `closedform_a1_d4_unknown_M_54a` with `muD4_52k`/`mE1`/`mG1`, for the clamped pilot via `thm5bFallback`);
* `post_54c`: from the CLT and the Gram asymptotics, var/bound `→ 1/eff(χ)` and the log-norming CLT.

Main results: **`closedform_a1_ev_anyref_54c`**, `closedform_a1_log_anyref_54c` (`ν` known);
**`closedform_a1_d4_unknown_anyref_ev_54c`**, **`closedform_a1_d4_unknown_anyref_log_54c`** (`ν` unknown);
`pilot_raw_eq_54c` (the raw-coordinate reading of the clause-(a) pilot is the clause-(b) statistic).

No `sorry`, no `axiom`.
-/

open Real MeasureTheory Filter Topology GaussianLean ProbabilityTheory AsymptoticStats Microergodic
open GaussianLean.Poisson
open scoped RealInnerProductSpace

set_option autoImplicit false

noncomputable section

namespace MLEJets.Bridge.AnyRefR54c

open MLEJets.Bridge MLEJets.Bridge.MaternC5bD4 MLEJets.Bridge.MaternC5bD4R52k GaussianLean.Skeleton
open MLEJets.Partials19b MLEJets.Bridge.MaternD4U MLEJets.Bridge.RawPilotR52r

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### Generic Gram asymptotics for the `J = 1`, `d = 4` companion model with `e ≡ 1` -/

/-- **`D_{N,11}/log(1/h) → L⁴/(16π²)`** for any design carrying the companion model with `e ≡ 1`, `γ = (0, 2)`
(analogue of `gramDiag_J1_div_log_d4` for the `mB1 a_r` basis). -/
theorem gramDiag_div_log_54c {D : GridDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin (1 + 1) → ℝ} {β : ℝ}
    (M : GridModelPaper D f μ (mE1 β) β mG1 4) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) 1 / Real.log (1 / D.h N)) atTop
      (𝓝 (D.L ^ 4 / (16 * π ^ 2))) := by
  have hj : mG1 (1 : Fin (1 + 1)) = ((4 : ℕ) : ℝ) / 2 := by simp [mG1]; norm_num
  have h := M.gramDiag_div_log_tendsto 1 hj
  have he : ∀ y : Freq 4, eDir (mE1 (d := 4) β) (1 : Fin (1 + 1)) y = 1 := fun y => by simp [eDir, mE1]
  simp only [he] at h
  rw [shell_integral_d4] at h
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hp : π ≠ 0 := pi_ne_zero
  have hc : (D.L / (2 * π)) ^ 4 * (2 * π ^ 2 * Real.log 2) / (2 * Real.log 2) = D.L ^ 4 / (16 * π ^ 2) := by
    field_simp; ring
  change Tendsto (fun N => gramDiag (D.K N) (D.a N) 1 / Real.log (1 / D.h N)) atTop
    (𝓝 ((D.L / (2 * π)) ^ 4 * (2 * π ^ 2 * Real.log 2) / (2 * Real.log 2))) at h
  rw [hc] at h
  exact h

/-- **`D_{N,11}/D_{N,00} → 0`** (generic). -/
theorem gramDiag_ratio_54c {D : GridDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin (1 + 1) → ℝ} {β : ℝ}
    (M : GridModelPaper D f μ (mE1 β) β mG1 4) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) 1 / gramDiag (D.K N) (D.a N) 0) atTop (𝓝 0) := by
  have hγ0 : mG1 (0 : Fin (1 + 1)) < ((4 : ℕ) : ℝ) / 2 := by simp [mG1]
  obtain ⟨c0, hc0, hlow⟩ := M.diag_rate_interior 0 hγ0
  have hlead := gramDiag_div_log_54c M
  have hh0 : Tendsto D.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨M.design.h_tendsto, Eventually.of_forall fun N => M.design.h_pos N⟩
  have hlog : Tendsto (fun N => Real.log (1 / D.h N) * D.h N ^ (4 : ℝ)) atTop (𝓝 0) := by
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
    have hh := M.design.h_pos N
    have hhN : D.h N ≤ 1 / 2 := hN2
    simp only [mG1, Fin.isValue, Fin.val_zero, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_ofNat] at hN
    have hpow : 0 < D.h N ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hh _
    have hg0 : 0 < gramDiag (D.K N) (D.a N) 0 := lt_of_lt_of_le (mul_pos hc0 hpow) hN
    have hlogpos : 0 < Real.log (1 / D.h N) := Real.log_pos (by rw [lt_div_iff₀ hh]; linarith)
    set g1 := gramDiag (D.K N) (D.a N) 1
    set g0 := gramDiag (D.K N) (D.a N) 0
    have hg1 : 0 ≤ g1 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have e4 : D.h N ^ (4 : ℝ) * D.h N ^ (-(4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hh]; simp
    rw [div_le_iff₀ hg0]
    have key : g1 / Real.log (1 / D.h N) * (Real.log (1 / D.h N) * D.h N ^ (4 : ℝ) / c0) * (c0 * D.h N ^ (-(4 : ℝ)))
        = g1 := by
      field_simp
      rw [mul_assoc, e4, mul_one]
    calc g1 = _ := key.symm
      _ ≤ g1 / Real.log (1 / D.h N) * (Real.log (1 / D.h N) * D.h N ^ (4 : ℝ) / c0) * g0 :=
        mul_le_mul_of_nonneg_left hN (mul_nonneg (div_nonneg hg1 hlogpos.le)
          (div_nonneg (mul_nonneg hlogpos.le (Real.rpow_nonneg hh.le _)) hc0.le))

/-! ### `ν` known: the CLT of the spectral-moment range estimator, any reference range -/

/-- The plug-in range map `x ↦ a_r − x₁/(βx₀)`. -/
def rm54c (ar β : ℝ) (x : EuclideanSpace ℝ (Fin (1 + 1))) : ℝ := ar - x 1 / (β * x 0)

/-- Its gradient at `μ`: `(μ₁/(βμ₀²), −1/(βμ₀))`. -/
def rmGrad54c (β : ℝ) (μ : Fin (1 + 1) → ℝ) : EuclideanSpace ℝ (Fin (1 + 1)) :=
  WithLp.toLp 2 ![μ 1 / (β * μ 0 ^ 2), -(1 / (β * μ 0))]

theorem hasGradientAt_rm54c (ar : ℝ) {β : ℝ} (hβ : β ≠ 0) {μ : Fin (1 + 1) → ℝ} (hμ : μ 0 ≠ 0) :
    HasGradientAt (rm54c ar β) (rmGrad54c β μ) (WithLp.toLp 2 μ) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (1 + 1)) => β * x 0)
      (β • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (1 + 1))) (WithLp.toLp 2 μ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (1 + 1))).hasFDerivAt.const_mul β
  have hne : β * (WithLp.toLp 2 μ : EuclideanSpace ℝ (Fin (1 + 1))) 0 ≠ 0 := by simpa using mul_ne_zero hβ hμ
  have hinv := (hasFDerivAt_inv hne).comp (WithLp.toLp 2 μ) h0
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (1 + 1)) => x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (1 + 1))) (WithLp.toLp 2 μ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (1 + 1))).hasFDerivAt
  have hm := (h1.mul hinv).const_sub ar
  refine hm.congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext x
    simp [rmGrad54c, Fin.sum_univ_two, PiLp.inner_apply]
    field_simp
    ring
  · simp [rm54c, div_eq_mul_inv]

theorem measurable_rm54c (ar β : ℝ) : Measurable (rm54c ar β) := by
  unfold rm54c
  have h0 : Measurable fun x : EuclideanSpace ℝ (Fin (1 + 1)) => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (1 + 1))).continuous.measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin (1 + 1)) => x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (1 + 1))).continuous.measurable
  exact measurable_const.sub (h1.div (h0.const_mul _))

section CLT

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **CLT of the spectral-moment range estimator `α̃² = a_r − μ̂₁/(βμ̂₀)`, `ν` known, any reference range `a_r`**,
from the companion model on any design (`μ = muD4_52k τ₀ a₀ β a_r`): `√D_{N,11}(α̃² − a₀) ⇒ N(0, κ_χ/β²)`. -/
theorem clt_known_M_54c {D : GridDesign 4 1} {f : Freq 4 → ℝ} {τ₀ a₀ β ar : ℝ} (hβ : 0 < β)
    (M : GridModelPaper D f (muD4_52k τ₀ a₀ β ar) (mE1 β) β mG1 4)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (Pr N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (1 + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k τ₀ a₀ β ar 0 ^ 2 * kappaChi D.χ D.L) •
      (gridGc (mE1 (d := 4) β) β mG1 D.c)⁻¹)) P') :
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω => Real.sqrt (gramDiag (D.K N) (D.a N) 1) *
          ((ar - D.est N (ξ N ω).ofLp 1 / (β * D.est N (ξ N ω).ofLp 0)) - a₀)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi D.χ D.L / β ^ 2).toNNReal) P' := by
  obtain ⟨hGpd, hclt⟩ := thm_grid_a_J_full _ _ _ _ _ _ _ M ξ hξ hY
  have hL : 0 < D.L := M.design.L_pos
  have hμ0 : 0 < muD4_52k τ₀ a₀ β ar 0 := by simp only [muD4_52k, Matrix.cons_val_zero]; exact exp_pos _
  have hγ0 : mG1 (0 : Fin (1 + 1)) < ((4 : ℕ) : ℝ) / 2 := by simp [mG1]
  have hγ1 : mG1 (1 : Fin (1 + 1)) = ((4 : ℕ) : ℝ) / 2 := by simp [mG1]; norm_num
  have hd1 : Tendsto (fun N => gramDiag (D.K N) (D.a N) 1) atTop atTop := M.gramDiag_boundary_tendsto 1 hγ1
  have hd0 : Tendsto (fun N => gramDiag (D.K N) (D.a N) 0) atTop atTop := by
    obtain ⟨c0, hc0', hlow⟩ := M.diag_rate_interior 0 hγ0
    refine tendsto_atTop_mono' atTop hlow ?_
    have hh0' : Tendsto D.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨M.design.h_tendsto, Eventually.of_forall fun N => M.design.h_pos N⟩
    have hinv : Tendsto (fun N => D.h N ^ (-(4 : ℝ))) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hh0'
    have e4 : (2 * mG1 (0 : Fin (1 + 1)) - ((4 : ℕ) : ℝ)) = -4 := by simp [mG1]
    refine (hinv.const_mul_atTop hc0').congr fun N => ?_
    rw [e4]
  have hs : ∀ j : Fin (1 + 1), Tendsto (fun N =>
      Real.sqrt (gramDiag (D.K N) (D.a N) 1) / Real.sqrt (gramDiag (D.K N) (D.a N) j)) atTop
      (𝓝 (![0, 1] j)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have := (gramDiag_ratio_54c M).sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr' ?_
      filter_upwards [hd0.eventually_gt_atTop 0] with N hN
      rw [Real.sqrt_div' _ hN.le]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hd1.eventually_gt_atTop 0] with N hN
      rw [div_self (Real.sqrt_pos.2 hN).ne']
      rfl
  have hS : ((muD4_52k τ₀ a₀ β ar 0 ^ 2 * kappaChi D.χ D.L) • (gridGc (mE1 (d := 4) β) β mG1 D.c)⁻¹).PosSemidef :=
    hGpd.inv.posSemidef.smul (mul_nonneg (sq_nonneg _) (kappaChi_nonneg D.χ hL.le))
  have hgm : ∀ N, AEMeasurable (fun ω => rm54c ar β
      (WithLp.toLp 2 (D.est N (ξ N ω).ofLp))) (Pr N) := by
    intro N
    refine (measurable_rm54c ar β).comp_aemeasurable ?_
    exact ((PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp
      (PiLp.continuous_ofLp 2 _))).measurable.comp_aemeasurable (hξ N).aemeasurable
  have H := delta_method_diagonal_gaussian
    (θhat := fun N ω => WithLp.toLp 2 (D.est N (ξ N ω).ofLp))
    (θ := WithLp.toLp 2 (muD4_52k τ₀ a₀ β ar)) (hasGradientAt_rm54c ar hβ.ne' hμ0.ne')
    (d := fun N j => gramDiag (D.K N) (D.a N) j)
    (Fin.forall_fin_two.2 ⟨hd0, hd1⟩) hs hS hY hclt hgm
  have e : ∀ N ω, (ar - D.est N (ξ N ω).ofLp 1 / (β * D.est N (ξ N ω).ofLp 0)) - a₀ =
      rm54c ar β (WithLp.toLp 2 (D.est N (ξ N ω).ofLp)) -
        rm54c ar β (WithLp.toLp 2 (muD4_52k τ₀ a₀ β ar)) := by
    intro N ω
    have := range_eq_muD4_52k (τ₀ := τ₀) (a₀ := a₀) (ar := ar) hβ.ne'
    simp only [rm54c]
    rw [← this]
  simp_rw [e]
  refine ⟨_, H.1, ?_⟩
  convert H.2 using 3
  have hinv1 := MLEJets.ClosedformSmall.gridGc_inv_apply_self (mE1 (d := 4) β) β mG1 D.c hγ1
    (isUnit_iff_ne_zero.2 hGpd.det_pos.ne')
  have hμ0' := hμ0.ne'
  have hp' := hβ.ne'
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, rmGrad54c,
    Matrix.smul_apply, hinv1]
  field_simp

end CLT

/-! ### `ν` unknown: the CLT of `α̃² = a_r − μ̃₁/(β̃μ̃₀)` with the clamped pilot, any reference range -/

/-- HB for the `J = 1` family `mB1 a_r` (jointly continuous in `(β', ω)`), any design. -/
theorem measurable_Bh_mB1_54c (D : GridDesign 4 1) (ar : ℝ) :
    ∀ N j m, Measurable fun β' => C5b.Bh D (mB1 (d := 4) ar) N β' j m :=
  Microergodic.C5b.measurable_Bh_of_joint D fun _ =>
    (measurable_const.add ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).pow
      (measurable_fst.add_const _).neg

/-- Measurability of the companion estimator from a clamped measurable pilot. -/
theorem measurable_gnStep_clamp_54c (D : GridDesign 4 1) (ar : ℝ) (N : ℕ) (lo hi b₀ : ℝ)
    {βt : (Fin (D.n N) → ℝ) → ℝ} (hβ : Measurable βt) :
    Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) =>
      C5b.gnStep D (mB1 (d := 4) ar) N (C5b.clampB lo hi b₀ (βt x.ofLp)) x.ofLp := by
  have hof : Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => x.ofLp := (PiLp.continuous_ofLp 2 _).measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => (C5b.clampB lo hi b₀ (βt x.ofLp), x.ofLp) :=
    (((C5b.measurable_clampB lo hi b₀).comp hβ).comp hof).prodMk hof
  have h2 : Measurable fun z : ℝ × (Fin (D.n N) → ℝ) => C5b.gnStep D (mB1 (d := 4) ar) N z.1 z.2 :=
    C5b.gnStep_measurable D _ N (measurable_Bh_mB1_54c D ar N)
  have hg : Measurable ((fun z : ℝ × (Fin (D.n N) → ℝ) => C5b.gnStep D (mB1 (d := 4) ar) N z.1 z.2) ∘
      (fun x : EuclideanSpace ℝ (Fin (D.n N)) => (C5b.clampB lo hi b₀ (βt x.ofLp), x.ofLp))) := h2.comp h1
  exact hg

section CLTU

variable {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 3200000 in
/-- **CLT of the spectral-moment range estimator with `ν` unknown, any reference range `a_r`** (the proof of
`closedform_a1_d4_unknown_M_54a` with `muD4_52k`/`mE1`/`mG1` in place of `μJ1`/`eJ1`/`γJ1`): from the companion
model on `withBasis D (mB1 a_r β₀)`, `AssD`, `RegC2`, a pilot `β̃` with the companion's pilot rate and a fallback
`b₀ ∈ (lo, hi)`, the estimator `x = gnStep(clampB(lo, hi, b₀, β̃))`, `α̃² = a_r − x₁/(x₂x₀)` satisfies
`√D_{N,11}(α̃² − a₀) ⇒ N(0, κ_χ/β₀²)`. -/
theorem clt_unknown_M_54c {D : GridDesign 4 1} {f : Freq 4 → ℝ} {τ₀ a₀ β₀ ar lo hi b₀ : ℝ}
    (hb₀ : b₀ ∈ Set.Ioo lo hi) (hβ0 : 0 < β₀)
    (R : C5b.RegC2 (mB1 (d := 4) ar) mE1 f lo hi)
    (M : GridModelPaper (C5b.withBasis D (mB1 (d := 4) ar β₀)) f (muD4_52k τ₀ a₀ β₀ ar) (mE1 β₀) β₀ mG1 4)
    (A : C5b.AssD (mB1 (d := 4) ar) mE1 mEll1 lo hi β₀ mG1 4)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (Pr N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (hβm : ∀ N, Measurable (βt N))
    (hβr : IsLittleOP Pr atTop (fun N ω => βt N (ξ N ω).ofLp - β₀) (C5b.pilotRateH D))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k τ₀ a₀ β₀ ar 0 ^ 2 * kappaChi D.χ D.L) •
      (C5b.gridGec (mE1 (d := 4) β₀) (mEll1 β₀ 0) β₀ mG1 D.c)⁻¹)) P') :
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun N ω =>
          Real.sqrt (gramDiag (D.K N) ((C5b.withBasis D (mB1 (d := 4) ar β₀)).a N) 1) *
          ((ar - C5b.gnStep D (mB1 (d := 4) ar) N (C5b.clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp 1 /
            (C5b.gnStep D (mB1 (d := 4) ar) N (C5b.clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp 2 *
             C5b.gnStep D (mB1 (d := 4) ar) N (C5b.clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp 0))
            - a₀)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi D.χ D.L / β₀ ^ 2).toNNReal) P' := by
  classical
  obtain ⟨hpd, hββ, hclt, -⟩ := C5b.thm5bFallback D (mB1 (d := 4) ar) mE1 mEll1 f (muD4_52k τ₀ a₀ β₀ ar) β₀ mG1 4
    lo hi b₀ hb₀ R M A
  have hclt' := hclt Ω mΩ Pr ξ hξ βt hβm hβr Ω' mΩ' P' Y hY
  have hL : 0 < D.L := M.design.L_pos
  have hpos : ∀ N, 0 < D.h N := M.design.h_pos
  have hh0 : Tendsto D.h atTop (𝓝 0) := M.design.h_tendsto
  have hc0 : 0 < D.c := M.design.c_pos
  -- `(G_{e,c}⁻¹)₁₁ = 1`
  have hb : Microergodic.C5b.bdry (d := 4) mG1 1 := by
    show mG1 (1 : Fin (1 + 1)) = ((4 : ℕ) : ℝ) / 2
    simp [mG1]; norm_num
  have hinv : (C5b.gridGec (mE1 (d := 4) β₀) (mEll1 β₀ 0) β₀ mG1 D.c)⁻¹ 1 1 = 1 := by
    refine GaussianLean.DecoupledInverse.inv_apply_self_of_posDef_col hpd 1 ?_ ?_
    · simp [Microergodic.C5b.gridGec, hb]
    · intro b hb'
      simp [Microergodic.C5b.gridGec, hb, hb']
  -- the rates
  set d3 : ℕ → Fin 3 → ℝ := fun N j => gramDiag (D.K N)
    (Microergodic.C5b.aE D (mB1 (d := 4) ar) N (muD4_52k τ₀ a₀ β₀ ar) β₀) j with hd3
  have e0 : ∀ N, d3 N 0 = gramDiag (D.K N) ((C5b.withBasis D (mB1 (d := 4) ar β₀)).a N) 0 := fun N =>
    MLEJets.Bridge.MaternGrid.MaternParams.gramDiag_aE_castSucc D (mB1 (d := 4) ar) N _ β₀ 0
  have e1 : ∀ N, d3 N 1 = gramDiag (D.K N) ((C5b.withBasis D (mB1 (d := 4) ar β₀)).a N) 1 := fun N =>
    MLEJets.Bridge.MaternGrid.MaternParams.gramDiag_aE_castSucc D (mB1 (d := 4) ar) N _ β₀ 1
  have hγ0 : mG1 (0 : Fin (1 + 1)) < ((4 : ℕ) : ℝ) / 2 := by simp [mG1]
  have hγ1 : mG1 (1 : Fin (1 + 1)) = ((4 : ℕ) : ℝ) / 2 := by simp [mG1]; norm_num
  have hd1 : Tendsto (fun N => d3 N 1) atTop atTop := by
    simp only [e1]; exact M.gramDiag_boundary_tendsto 1 hγ1
  have hd0 : Tendsto (fun N => d3 N 0) atTop atTop := by
    simp only [e0]
    obtain ⟨c0, hc0', hlow⟩ := M.diag_rate_interior 0 hγ0
    refine tendsto_atTop_mono' atTop hlow ?_
    have hh0' : Tendsto D.h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hpos⟩
    have hinv : Tendsto (fun N => D.h N ^ (-(4 : ℝ))) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp hh0'
    have e4 : (2 * mG1 (0 : Fin (1 + 1)) - ((4 : ℕ) : ℝ)) = -4 := by simp [mG1]
    refine (hinv.const_mul_atTop hc0').congr fun N => ?_
    rw [e4]; rfl
  have h10 : Tendsto (fun N => d3 N 1 / d3 N 0) atTop (𝓝 0) := by
    simp only [e0, e1]; exact gramDiag_ratio_54c M
  -- lower bound for `D_{N,ββ}`
  set I := ∫ u in Metric.closedBall (0 : Freq 4) (D.c * π),
    (2 * Real.log (‖u‖ / (D.c * π)) - Microergodic.C5b.Lc (mE1 (d := 4) β₀ 0) (mEll1 β₀ 0) β₀ u) ^ 2 with hI
  have hμ0 : 0 < muD4_52k τ₀ a₀ β₀ ar 0 := by simp only [muD4_52k, Matrix.cons_val_zero]; exact exp_pos _
  set μ0 := muD4_52k τ₀ a₀ β₀ ar 0 with hμ0def
  have hββ' : Tendsto (fun N => d3 N 2 / (μ0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ 4 * I)) atTop (𝓝 1) :=
    hββ
  have hI0 : 0 ≤ I := setIntegral_nonneg Metric.isClosed_closedBall.measurableSet fun u _ => sq_nonneg _
  have hIpos : 0 < I := by
    rcases hI0.lt_or_eq with h | h
    · exact h
    exfalso
    have hz : (fun N => d3 N 2 / (μ0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ 4 * I)) = fun _ => 0 := by
      funext N; rw [← h]; simp
    rw [hz] at hββ'
    have := tendsto_nhds_unique hββ' tendsto_const_nhds
    norm_num at this
  set cb := μ0 ^ 2 * (1 / 2) * (D.L / (2 * π)) ^ 4 * I / 2 with hcb
  have hcbpos : 0 < cb := by rw [hcb]; positivity
  have hlow : ∀ᶠ N in atTop, cb ≤ d3 N 2 * D.h N ^ 4 := by
    filter_upwards [hββ'.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN
    have hh := hpos N
    have hden : 0 < μ0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ 4 * I := by positivity
    rw [lt_div_iff₀ hden] at hN
    have e : μ0 ^ 2 * (1 / 2) * (D.L / (2 * π * D.h N)) ^ 4 * I * D.h N ^ 4 = 2 * cb := by
      rw [hcb]; field_simp
    nlinarith [pow_pos hh 4]
  obtain ⟨Cu, hCu, hup⟩ := M.diag_rate_boundary_upper 1 hγ1
  have hup' : ∀ᶠ N in atTop, 0 ≤ d3 N 1 ∧ d3 N 1 ≤ Cu * Real.log (1 / D.h N) := by
    filter_upwards [hup] with N hN
    rw [e1]; exact ⟨Finset.sum_nonneg fun k _ => sq_nonneg _, hN⟩
  -- `L_N = log(cπ/h)`
  set LN : ℕ → ℝ := fun N => Real.log (Microergodic.C5b.Nh D N) with hLN
  have hLb : ∀ᶠ N in atTop, LN N ^ 2 ≤ 4 * Real.log (1 / D.h N) ^ 2 := by
    have hℓ : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
      have h0' : Tendsto D.h atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hpos⟩
      have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0')
      exact this.congr fun N => by simp [one_div]
    filter_upwards [hℓ.eventually_ge_atTop |Real.log (D.c * π)|] with N hN
    have hh := hpos N
    have e : LN N = Real.log (D.c * π) + Real.log (1 / D.h N) := by
      rw [hLN]
      show Real.log (D.c * π / D.h N) = _
      rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    rw [e]
    have h2 := neg_abs_le (Real.log (D.c * π))
    have h3 := le_abs_self (Real.log (D.c * π))
    nlinarith
  obtain ⟨hd2, h12, hL1, hL2⟩ :=
    MLEJets.Bridge.MaternGrid.MaternParams.rates_of_bounds hpos hh0 hcbpos hlow hup' hLb
  have hd : ∀ j, Tendsto (fun N => d3 N j) atTop atTop := by
    intro j; fin_cases j
    · exact hd0
    · exact hd1
    · exact hd2
  -- the delta method
  have hS : ((μ0 ^ 2 * kappaChi D.χ D.L) •
      (C5b.gridGec (mE1 (d := 4) β₀) (mEll1 β₀ 0) β₀ mG1 D.c)⁻¹).PosSemidef :=
    hpd.inv.posSemidef.smul (mul_nonneg (sq_nonneg _) (kappaChi_nonneg D.χ hL.le))
  have hB := measurable_Bh_mB1_54c D ar
  have hof : ∀ N, Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => x.ofLp := fun N =>
    (PiLp.continuous_ofLp 2 _).measurable
  have hcl : ∀ N, Measurable fun x : EuclideanSpace ℝ (Fin (D.n N)) => C5b.clampB lo hi b₀ (βt N x.ofLp) :=
    fun N => (C5b.measurable_clampB lo hi b₀).comp ((hβm N).comp (hof N))
  have hθm : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (Microergodic.C5b.thetaHatC D (mB1 (d := 4) ar) N β₀
      (C5b.clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp) : EuclideanSpace ℝ (Fin 3))) (Pr N) := fun N =>
    ((PiLp.continuous_toLp 2 _).measurable.comp ((Microergodic.C5b.thetaHatC_measurable D (mB1 (d := 4) ar) N β₀
      (hB N)).comp ((hcl N).prodMk (hof N)))).comp_aemeasurable (hξ N).aemeasurable
  have hxm : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (Microergodic.C5b.gnStep D (mB1 (d := 4) ar) N
      (C5b.clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp) : EuclideanSpace ℝ (Fin 3))) (Pr N) := fun N =>
    ((PiLp.continuous_toLp 2 _).measurable.comp ((Microergodic.C5b.gnStep_measurable D (mB1 (d := 4) ar) N
      (hB N)).comp ((hcl N).prodMk (hof N)))).comp_aemeasurable (hξ N).aemeasurable
  have hθ0 : (WithLp.toLp 2 (Microergodic.C5b.snoc (muD4_52k τ₀ a₀ β₀ ar) β₀) : EuclideanSpace ℝ (Fin 3)) 0 =
    μ0 := rfl
  have hθ1 : (WithLp.toLp 2 (Microergodic.C5b.snoc (muD4_52k τ₀ a₀ β₀ ar) β₀) : EuclideanSpace ℝ (Fin 3)) 1 =
    muD4_52k τ₀ a₀ β₀ ar 1 := rfl
  have hθ2 : (WithLp.toLp 2 (Microergodic.C5b.snoc (muD4_52k τ₀ a₀ β₀ ar) β₀) : EuclideanSpace ℝ (Fin 3)) 2 =
    β₀ := rfl
  obtain ⟨W, hW, hWlaw⟩ := AsymptoticStats.Delta3.delta3_recentred ar
    (θ := WithLp.toLp 2 (Microergodic.C5b.snoc (muD4_52k τ₀ a₀ β₀ ar) β₀))
    (θc := fun N ω => WithLp.toLp 2 (Microergodic.C5b.thetaHatC D (mB1 (d := 4) ar) N β₀
      (C5b.clampB lo hi b₀ (βt N (ξ N ω).ofLp)) (ξ N ω).ofLp))
    (x := fun N ω => Microergodic.C5b.gnStep D (mB1 (d := 4) ar) N (C5b.clampB lo hi b₀ (βt N (ξ N ω).ofLp))
      (ξ N ω).ofLp)
    (d := d3) (L := LN) (by rw [hθ0]; exact hμ0.ne') (by rw [hθ2]; exact hβ0.ne') hd h10 h12 hL1 hL2 hS hY
    hclt' hθm hxm
    (fun N ω => by
      simp only [Microergodic.C5b.thetaHatC, Function.update_self]; rfl)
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
    simp only [AsymptoticStats.Delta3.ratio3]
    rw [snoc_one_apply0, snoc_one_apply1, snoc_one_apply2, ← range_eq_muD4_52k hβ0.ne']
  · convert hWlaw using 3
    simp only [Matrix.smul_apply, hinv, smul_eq_mul, mul_one]
    rw [snoc_one_apply0, snoc_one_apply2, ← hμ0def]
    field_simp

end CLTU

/-! ### From the `√D_{N,11}` CLT to the paper's comparison with the bound -/

section Post

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **The variance against the bound, and the log norming** (general): if `√D_{N,11} X_N ⇒ N(0, κ/β²)` with
`κ = L⁴/(V e)` and `D_{N,11}/log(1/h) → L⁴/(16π²)`, then the variance `(κ/β²)/D_{N,11}` over the bound
`16π²/(Vβ²log(1/h))` tends to `1/e`, its inverse to `e`, and `√log(1/h) X_N ⇒ N(0, 16π²/(Vβ²e))`. -/
theorem post_54c {h D11 : ℕ → ℝ} {X : ∀ N, Ω N → ℝ} {W : Ω' → ℝ} {L V κ e β : ℝ}
    (hpos : ∀ N, 0 < h N) (hh0 : Tendsto h atTop (𝓝 0)) (hL : 0 < L) (hV : 0 < V) (he : 0 < e)
    (hβ : 0 < β) (hκ : κ = L ^ 4 / (V * e))
    (hlead : Tendsto (fun N => D11 N / Real.log (1 / h N)) atTop (𝓝 (L ^ 4 / (16 * π ^ 2))))
    (hclt : TendstoInDistribution (fun N ω => Real.sqrt (D11 N) * X N ω) atTop W Pr P')
    (hW : HasLaw W (gaussianReal 0 (κ / β ^ 2).toNNReal) P')
    (hXm : ∀ N, AEMeasurable (X N) (Pr N)) :
    Tendsto (fun n => (κ / β ^ 2 / D11 n) / (16 * π ^ 2 / (V * β ^ 2 * Real.log (1 / h n)))) atTop
      (𝓝 e⁻¹) ∧
    Tendsto (fun n => (16 * π ^ 2 / (V * β ^ 2 * Real.log (1 / h n))) / (κ / β ^ 2 / D11 n)) atTop (𝓝 e) ∧
    ∃ W' : Ω' → ℝ, TendstoInDistribution (fun N ω => Real.sqrt (Real.log (1 / h N)) * X N ω) atTop W' Pr P' ∧
      HasLaw W' (gaussianReal 0 (16 * π ^ 2 / (V * β ^ 2 * e)).toNNReal) P' := by
  have hpi := Real.pi_pos
  have hL4 : 0 < L ^ 4 / (16 * π ^ 2) := by positivity
  have hℓ : Tendsto (fun N => Real.log (1 / h N)) atTop atTop := by
    have h0' : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hh0, Eventually.of_forall hpos⟩
    have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0')
    exact this.congr fun N => by simp [one_div]
  have hposev : ∀ᶠ N in atTop, 0 < Real.log (1 / h N) ∧ 0 < D11 N := by
    filter_upwards [hℓ.eventually_gt_atTop 0, hlead.eventually (lt_mem_nhds hL4)] with n hl hq
    exact ⟨hl, by have := (lt_div_iff₀ hl).1 hq; nlinarith⟩
  -- the variance against the bound
  have hg := (hlead.inv₀ hL4.ne').const_mul (κ * V / (16 * π ^ 2))
  have hval : κ * V / (16 * π ^ 2) * (L ^ 4 / (16 * π ^ 2))⁻¹ = e⁻¹ := by
    rw [hκ]; field_simp
  rw [hval] at hg
  have h1 : Tendsto (fun n => (κ / β ^ 2 / D11 n) / (16 * π ^ 2 / (V * β ^ 2 * Real.log (1 / h n)))) atTop
      (𝓝 e⁻¹) := by
    refine hg.congr' ?_
    filter_upwards [hposev] with n hn
    have := hn.2
    field_simp
  have h2 := h1.inv₀ (inv_pos.2 he).ne'
  rw [inv_inv] at h2
  refine ⟨h1, h2.congr fun n => inv_div _ _, ?_⟩
  -- the log norming
  have hc : Tendsto (fun N => Real.sqrt (Real.log (1 / h N) / D11 N)) atTop
      (𝓝 (Real.sqrt (L ^ 4 / (16 * π ^ 2))⁻¹)) := by
    refine (Real.continuous_sqrt.tendsto _).comp ((hlead.inv₀ hL4.ne').congr' ?_)
    filter_upwards with n
    exact inv_div _ _
  have hmul := AsymptoticStats.TendstoInDistribution.mul_tendstoInProb hclt
    (A := fun N _ => Real.sqrt (Real.log (1 / h N) / D11 N)) (tendstoInProb_of_tendsto hc)
    (fun N => aemeasurable_const)
  refine ⟨_, MLEJets.Bridge.MaternGrid.MaternParams.tendstoInDistribution_congr_ev_54a hmul
    (fun N => (hXm N).const_mul _) ?_, ?_⟩
  · filter_upwards [hposev] with N hN
    funext ω
    rw [← mul_assoc, Real.sqrt_div hN.1.le, div_mul_cancel₀ _ (Real.sqrt_pos.2 hN.2).ne']
  · have hl := HasLaw.comp (Y := fun x : ℝ => Real.sqrt (L ^ 4 / (16 * π ^ 2))⁻¹ * x)
      ⟨(measurable_const_mul _).aemeasurable, gaussianReal_map_const_mul _⟩ hW
    convert hl using 2
    · rfl
    · simp
    · have heV : 0 < V * β ^ 2 * e := by positivity
      have hk : 0 ≤ κ / β ^ 2 := by rw [hκ]; positivity
      have h16 : 0 ≤ 16 * π ^ 2 / (V * β ^ 2 * e) := by positivity
      ext
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hk, Real.coe_toNNReal _ h16,
        Real.sq_sqrt (inv_pos.2 hL4).le]
      rw [hκ]
      field_simp

end Post

/-! ### `ν` unknown on the general-reference companion model `gridModelEv_mB1_52k` -/

section Unknown

variable {Ω : ℕ → Type} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- The range coordinate of the raw link `rawD4_52r` (clause (a)'s pilot) is `a_r − x₁/(x₂x₀)`. -/
lemma rawD4_range_54c (ar : ℝ) (x : Fin (1 + 2) → ℝ) : (rawD4_52r ar x).2.1 0 = ar - x 1 / (x 2 * x 0) := rfl

lemma measurable_rawD4_range_54c (ar a₀ : ℝ) :
    Measurable fun v : Fin (1 + 2) → ℝ => (rawD4_52r ar v).2.1 0 - a₀ :=
  ((measurable_const.sub ((measurable_pi_apply 1).div
    ((measurable_pi_apply 2).mul (measurable_pi_apply 0)))).sub measurable_const)

set_option maxHeartbeats 3200000 in
/-- The core of the `ν`-unknown clauses (all conclusions at once). -/
theorem closedform_a1_d4_unknown_anyref_core_54c {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀)
    (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (Freq 4)} (hDm : MeasurableSet Dd) (hDfin : volume Dd ≠ ⊤) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi)
    {η : ℝ} (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0)
    (ξ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).n n)))
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).S
      (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) n)) (Pr n))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k τ₀ a₀ β₀ ar 0 ^ 2 * kappaChi χ Lc) •
      (C5b.gridGec (mE1 (d := 4) β₀) (mEll1 β₀ 0) β₀ mG1 cc)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω =>
          Real.sqrt (gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).K n)
            ((C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar β₀)).a n) 1) *
          ((rawD4_52r ar (C5b.gnStep (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar) n
            (C5b.clampB (((4 : ℕ) : ℝ) / 2) hi b₀
              (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) η n (ξ n ω).ofLp))
            (ξ n ω).ofLp)).2.1 0 - a₀)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ Lc / β₀ ^ 2).toNNReal) P') ∧
    0 < MLEJets.TaperEff.effTap volume χ Dd ∧ MLEJets.TaperEff.effTap volume χ Dd < 1 ∧
    Tendsto (fun n => (kappaChi χ Lc / β₀ ^ 2 /
        gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).K n)
          ((C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar β₀)).a n) 1) /
      (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2 * Real.log (1 / h n))))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹) ∧
    Tendsto (fun n => (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2 * Real.log (1 / h n))) /
      (kappaChi χ Lc / β₀ ^ 2 /
        gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).K n)
          ((C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar β₀)).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) ∧
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω => Real.sqrt (Real.log (1 / h n)) *
          ((rawD4_52r ar (C5b.gnStep (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar) n
            (C5b.clampB (((4 : ℕ) : ℝ) / 2) hi b₀
              (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) η n (ξ n ω).ofLp))
            (ξ n ω).ofLp)).2.1 0 - a₀)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (16 * π ^ 2 /
        ((volume (closure Dd)).toReal * β₀ ^ 2 * MLEJets.TaperEff.effTap volume χ Dd)).toNNReal) P' := by
  have hβ0 : 0 < β₀ := by norm_num at hβ; linarith
  -- the taper
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := MLEJets.Bridge.MaternGrid.MaternParams.taper_facts_ev_53z hχs hχc hχD
    hx₀ hDfin
  have heff : 0 < MLEJets.TaperEff.effTap volume χ Dd := by unfold MLEJets.TaperEff.effTap; positivity
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap χ Lc Dd hV hp2 hp4
  have hnf := MLEJets.Bridge.MaternGrid.MaternParams.not_ae_sq_eq_const_ev_53z (by norm_num : 0 < 4)
    hχs.continuous hχc hχD hx₀ ((∫ y, χ y ^ 2) / volume.real Dd)
  have hlt := MLEJets.ClosedformSmall.effTap_lt_one hDm hDfin hV i2 i4 hoff hnf
  have hVc : (volume (closure Dd)).toReal = volume.real Dd :=
    MLEJets.Bridge.MaternGrid.MaternParams.volume_closure_toReal_eq_54a hDf
  -- the model, shifted
  have Mc := gridModelEv_mB1_52k (d := 4) le_rfl (by norm_num) (τ₀ := τ₀) ha har hβ N h m hh hm htend hgrid
    hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  have Ms' : GridModelPaper (C5b.withBasis ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).shift N₀) (mB1 (d := 4) ar β₀)) (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) (muD4_52k τ₀ a₀ β₀ ar)
      (mE1 β₀) β₀ mG1 4 := Ms
  have R := regC2_matern_d4 (d := 4) (τ₀ := τ₀) (β₀ := β₀) ha har (((4 : ℕ) : ℝ) / 2) hi
  have A := assD_mB1_52k (d := 4) (by norm_num) har hβ hhi
  obtain ⟨-, -, -, hpil⟩ := C5b.thm5bFallback ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).shift N₀) (mB1 (d := 4) ar) mE1 mEll1 (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) (muD4_52k τ₀ a₀ β₀ ar)
    β₀ mG1 4 (((4 : ℕ) : ℝ) / 2) hi b₀ hb₀ R Ms' A
  have hr := hpil η hη1 hη2 (fun n => Ω (n + N₀)) (fun n => mΩ (n + N₀)) (fun n => Pr (n + N₀))
    (fun n => ξ (n + N₀)) (fun n => hξ (n + N₀))
  obtain ⟨W, hW, hWlaw⟩ := clt_unknown_M_54c (D := (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).shift N₀) (Pr := fun n => Pr (n + N₀)) hb₀ hβ0 R Ms' A
    (fun n => ξ (n + N₀)) (fun n => hξ (n + N₀)) (fun n => C5b.ratioPilot ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).shift N₀) η n)
    (fun n => MLEJets.Bridge.measurable_ratioPilot _ _ n) hr hY
  set X : ∀ n, Ω n → ℝ := fun n ω => (rawD4_52r ar (C5b.gnStep (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar) n
      (C5b.clampB (((4 : ℕ) : ℝ) / 2) hi b₀ (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) η n (ξ n ω).ofLp)) (ξ n ω).ofLp)).2.1 0 - a₀
    with hX
  set D11 : ℕ → ℝ := fun n => gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).K n) ((C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar β₀)).a n) 1 with hD11
  have hXm : ∀ n, AEMeasurable (X n) (Pr n) := fun n =>
    ((measurable_rawD4_range_54c ar a₀).comp (measurable_gnStep_clamp_54c (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) ar n _ hi b₀
      (MLEJets.Bridge.measurable_ratioPilot (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) η n))).comp_aemeasurable (hξ n).aemeasurable
  have hclt : TendstoInDistribution (fun n ω => Real.sqrt (D11 n) * X n ω) atTop W Pr P' :=
    MLEJets.Bridge.MaternGrid.MaternParams.tendstoInDistribution_of_shift_53z N₀ hW
      fun n => (hXm n).const_mul _
  have t3 := gramDiag_div_log_54c Ms'
  have t3' : Tendsto (fun n => D11 n / Real.log (1 / h n)) atTop (𝓝 (Lc ^ 4 / (16 * π ^ 2))) :=
    (tendsto_add_atTop_iff_nat N₀).1 t3
  have hκ' : kappaChi χ Lc = Lc ^ 4 / ((volume (closure Dd)).toReal * MLEJets.TaperEff.effTap volume χ Dd) := by
    rw [hVc]; exact hκ
  have hVpos : 0 < (volume (closure Dd)).toReal := by rw [hVc]; exact hV
  obtain ⟨p1, p2, W', hW', hW'law⟩ := post_54c hh htend hLc hVpos heff hβ0 hκ' t3' hclt hWlaw hXm
  exact ⟨⟨W, hclt, hWlaw⟩, heff, hlt, p1, p2, W', hW', hW'law⟩

set_option maxHeartbeats 3200000 in
/-- **`cor:onestepmatern`(b) / `cor:boundsS`(a), `ν` UNKNOWN, `d = 4`, ANY reference range `a_r > 0`** (review 54a,
defect D-A). On the model and grid of clause (a) (`matern_d4_companion5b_alpha2_scalar_box_54a`: truth
`matX0 τ₀ a₀ β₀`, grid `h, N, m`, any `a_r > 0`, no order relation between `a_r` and `a₀`), the spectral-moment range
estimator with unknown smoothness, computed from the **same clamped pilot** as clause (a),
`x = gnStep(clampB(d/2, hi, b₀, ratioPilot_η))` (companion Theorem 5(b) with fallback `b₀`), `α̃² = a_r − x₁/(x₂x₀)`
(`= (rawD4_52r a_r x).2.1 0`), satisfies `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β₀²)`; `0 < eff(χ) < 1`; and its variance
`(κ_χ/β₀²)/D_{N,11}` against the bound `16π²/(|D|β₀²log(1/h))` of clause (a) (`|D| = (volume (closure D)).toReal`)
satisfies var/bound `→ 1/eff(χ)`, bound/var `→ eff(χ)`. -/
theorem closedform_a1_d4_unknown_anyref_ev_54c {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀)
    (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (Freq 4)} (hDm : MeasurableSet Dd) (hDfin : volume Dd ≠ ⊤) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi)
    {η : ℝ} (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0)
    (ξ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).n n)))
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).S
      (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) n)) (Pr n))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k τ₀ a₀ β₀ ar 0 ^ 2 * kappaChi χ Lc) •
      (C5b.gridGec (mE1 (d := 4) β₀) (mEll1 β₀ 0) β₀ mG1 cc)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω =>
          Real.sqrt (gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).K n)
            ((C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar β₀)).a n) 1) *
          ((rawD4_52r ar (C5b.gnStep (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar) n
            (C5b.clampB (((4 : ℕ) : ℝ) / 2) hi b₀
              (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) η n (ξ n ω).ofLp))
            (ξ n ω).ofLp)).2.1 0 - a₀)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ Lc / β₀ ^ 2).toNNReal) P') ∧
    0 < MLEJets.TaperEff.effTap volume χ Dd ∧ MLEJets.TaperEff.effTap volume χ Dd < 1 ∧
    Tendsto (fun n => (kappaChi χ Lc / β₀ ^ 2 /
        gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).K n)
          ((C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar β₀)).a n) 1) /
      (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2 * Real.log (1 / h n))))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹) ∧
    Tendsto (fun n => (16 * π ^ 2 / ((volume (closure Dd)).toReal * β₀ ^ 2 * Real.log (1 / h n))) /
      (kappaChi χ Lc / β₀ ^ 2 /
        gramDiag ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).K n)
          ((C5b.withBasis (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar β₀)).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd))
 := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := closedform_a1_d4_unknown_anyref_core_54c ha hβ N h m hh hm htend hDm hDfin hDf hgrid har hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀ ξ hξ hY
  exact ⟨c1, c2, c3, c4, c5⟩

set_option maxHeartbeats 3200000 in
/-- **`cor:onestepmatern`(b), `ν` UNKNOWN, `d = 4`, ANY reference range, in the paper's norming**: with the
estimator of `closedform_a1_d4_unknown_anyref_ev_54c`, `√log(1/h)(α̃² − α₀²) ⇒ N(0, 16π²/(|D|β₀²eff(χ)))`: the limit
variance of the one-step estimator of clause (a), `16π²/(|D|β₀²)`, times `1/eff(χ)`. -/
theorem closedform_a1_d4_unknown_anyref_log_54c {τ₀ a₀ β₀ : ℝ} (ha : 0 < a₀)
    (hβ : ((4 : ℕ) : ℝ) < 2 * β₀)
    (N : ℕ → ℕ) (h : ℕ → ℝ) (m : ∀ n, Fin (N n) → (Fin 4 → ℤ)) (hh : ∀ n, 0 < h n)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set (Freq 4)} (hDm : MeasurableSet Dd) (hDfin : volume Dd ≠ ⊤) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    {ar : ℝ} (har : 0 < ar) {hi : ℝ} (hhi : β₀ < hi) {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Ioo (((4 : ℕ) : ℝ) / 2) hi)
    {η : ℝ} (hη1 : ((4 : ℕ) : ℝ) / (8 * β₀) < η)
    (hη2 : η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * min (C5b.gam1 mG1 4) 2)))
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0)
    (ξ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).n n)))
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 ((gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)).S
      (centFC (matLN (d := 4)) (0 : P3Vec 0) (matX0 τ₀ a₀ β₀)) n)) (Pr n))
    {Y : Ω' → EuclideanSpace ℝ (Fin 3)}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k τ₀ a₀ β₀ ar 0 ^ 2 * kappaChi χ Lc) •
      (C5b.gridGec (mE1 (d := 4) β₀) (mEll1 β₀ 0) β₀ mG1 cc)⁻¹)) P') :
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω => Real.sqrt (Real.log (1 / h n)) *
          ((rawD4_52r ar (C5b.gnStep (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) (mB1 (d := 4) ar) n
            (C5b.clampB (((4 : ℕ) : ℝ) / 2) hi b₀
              (C5b.ratioPilot (gridDes h N m Lc K₀ cc χ (mB1 (d := 4) ar b₀)) η n (ξ n ω).ofLp))
            (ξ n ω).ofLp)).2.1 0 - a₀)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (16 * π ^ 2 /
        ((volume (closure Dd)).toReal * β₀ ^ 2 * MLEJets.TaperEff.effTap volume χ Dd)).toNNReal) P'  := by
  obtain ⟨-, -, -, -, -, c6⟩ := closedform_a1_d4_unknown_anyref_core_54c ha hβ N h m hh hm htend hDm hDfin hDf hgrid har hhi hb₀ hη1 hη2 hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀ ξ hξ hY
  exact c6

end Unknown

/-! ### `ν` known on the general-reference companion model `gridModelEv_R_52n` -/

section Known

open MLEJets.Bridge.MaternRange MLEJets.Bridge.MaternRangeR52n

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (Pr N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

set_option maxHeartbeats 3200000 in
/-- The core of the `ν`-known clauses (all conclusions at once). -/
theorem closedform_a1_known_anyref_core_54c (Q : RangeParams 4) (hh0 : Tendsto Q.h atTop (𝓝 0))
    {Dd : Set (Freq 4)} (hDm : MeasurableSet Dd) (hDfin : volume Dd ≠ ⊤) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), Q.h n • zE k ∈ Dd ↔ ∃ j, Q.m n j = k)
    {ar : ℝ} (har : 0 < ar)
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0)
    (ξ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).n n)))
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).S (fR_52n Q) n)) (Pr n))
    {Y : Ω' → EuclideanSpace ℝ (Fin (1 + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k (Q.ϑ0.ofLp 0) (Q.ϑ0.ofLp 1) Q.pw ar 0 ^ 2 *
      kappaChi χ Lc) • (gridGc (mE1 (d := 4) Q.pw) Q.pw mG1 cc)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω => Real.sqrt (gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1) *
          ((pilotR_52n Q ar ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).est n (ξ n ω).ofLp)).2 - Q.ϑ0.ofLp 1)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ Lc / Q.pw ^ 2).toNNReal) P') ∧
    0 < MLEJets.TaperEff.effTap volume χ Dd ∧ MLEJets.TaperEff.effTap volume χ Dd < 1 ∧
    Tendsto (fun n => (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1) /
      (16 * π ^ 2 / ((volume (closure Dd)).toReal * Q.pw ^ 2 * Real.log (1 / Q.h n))))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹) ∧
    Tendsto (fun n => (16 * π ^ 2 / ((volume (closure Dd)).toReal * Q.pw ^ 2 * Real.log (1 / Q.h n))) /
      (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) ∧
    Tendsto (fun n => (Q.model.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ 4)).Δ n 1 ^ 2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 / (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) ∧
    Tendsto (fun n => (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1) /
        ((Q.model.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ 4)).Δ n 1 ^ 2 *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹) ∧
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω => Real.sqrt (Real.log (1 / Q.h n)) *
          ((pilotR_52n Q ar ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).est n (ξ n ω).ofLp)).2 - Q.ϑ0.ofLp 1)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (16 * π ^ 2 /
        ((volume (closure Dd)).toReal * Q.pw ^ 2 * MLEJets.TaperEff.effTap volume χ Dd)).toNNReal) P' := by
  have hp : 0 < Q.pw := by have := two_pw_52n Q; norm_num at this; linarith
  -- the taper
  obtain ⟨i2, i4, hoff, hp2, hp4, hV⟩ := MLEJets.Bridge.MaternGrid.MaternParams.taper_facts_ev_53z hχs hχc hχD
    hx₀ hDfin
  have heff : 0 < MLEJets.TaperEff.effTap volume χ Dd := by unfold MLEJets.TaperEff.effTap; positivity
  have hκ := MLEJets.TaperEff.kappaChi_eq_effTap χ Lc Dd hV hp2 hp4
  have hnf := MLEJets.Bridge.MaternGrid.MaternParams.not_ae_sq_eq_const_ev_53z (by norm_num : 0 < 4)
    hχs.continuous hχc hχD hx₀ ((∫ y, χ y ^ 2) / volume.real Dd)
  have hlt := MLEJets.ClosedformSmall.effTap_lt_one hDm hDfin hV i2 i4 hoff hnf
  have hVc : (volume (closure Dd)).toReal = volume.real Dd :=
    MLEJets.Bridge.MaternGrid.MaternParams.volume_closure_toReal_eq_54a hDf
  have hκ' : kappaChi χ Lc = Lc ^ 4 / ((volume (closure Dd)).toReal * MLEJets.TaperEff.effTap volume χ Dd) := by
    rw [hVc]; exact hκ
  have hVpos : 0 < (volume (closure Dd)).toReal := by rw [hVc]; exact hV
  -- the model, shifted
  have Mc := gridModelEv_R_52n Q le_rfl (by norm_num) har hh0 hgrid hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  obtain ⟨W, hW, hWlaw⟩ := clt_known_M_54c (D := (MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).shift N₀) (Pr := fun n => Pr (n + N₀)) hp Ms
    (fun n => ξ (n + N₀)) (fun n => hξ (n + N₀)) hY
  have hXm : ∀ n, AEMeasurable (fun ω => (pilotR_52n Q ar ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).est n (ξ n ω).ofLp)).2 - Q.ϑ0.ofLp 1) (Pr n) := by
    intro n
    have hg : AEMeasurable (fun ω => rm54c ar Q.pw (WithLp.toLp 2 ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).est n (ξ n ω).ofLp))) (Pr n) :=
      (measurable_rm54c ar Q.pw).comp_aemeasurable (((PiLp.continuous_toLp 2 _).comp
        ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))).measurable.comp_aemeasurable
          (hξ n).aemeasurable)
    exact hg.sub_const _
  have hclt : TendstoInDistribution (fun n ω => Real.sqrt (gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1) *
      ((pilotR_52n Q ar ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).est n (ξ n ω).ofLp)).2 - Q.ϑ0.ofLp 1)) atTop W Pr P' :=
    MLEJets.Bridge.MaternGrid.MaternParams.tendstoInDistribution_of_shift_53z N₀ hW
      fun n => (hXm n).const_mul _
  have t3 := gramDiag_div_log_54c Ms
  have t3' : Tendsto (fun n => gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1 / Real.log (1 / Q.h n)) atTop
      (𝓝 (Lc ^ 4 / (16 * π ^ 2))) :=
    (tendsto_add_atTop_iff_nat N₀).1 t3
  obtain ⟨p1, p2, W', hW', hW'law⟩ := post_54c Q.hh hh0 hLc hVpos heff hp hκ' t3' hclt hWlaw hXm
  -- the ML bound (`J11_sharp_paper` route of `closedform_a_d4_gram`)
  have hlead : Tendsto (fun n => 1 * Q.pw ^ 2 * gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1 / Real.log (1 / Q.h n)) atTop
      (𝓝 (1 * Lc ^ 4 * Q.pw ^ 2 / (16 * π ^ 2))) := by
    have := t3'.const_mul (1 * Q.pw ^ 2)
    rw [show 1 * Q.pw ^ 2 * (Lc ^ 4 / (16 * π ^ 2)) = 1 * Lc ^ 4 * Q.pw ^ 2 / (16 * π ^ 2) by ring] at this
    exact this.congr fun n => (mul_div_assoc _ _ _).symm
  have hML := RangeParams.closedform_a_d4_gram Q (c := 1 / 2) hVpos (by norm_num) (by norm_num) hh0 heff
    one_pos hLc hκ' hlead
  have hML' : Tendsto (fun n => (Q.model.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ 4)).Δ n 1 ^ 2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 / (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) :=
    hML.congr fun n => by rw [one_mul, one_mul, div_div]
  exact ⟨⟨W, hclt, hWlaw⟩, heff, hlt, p1, p2, hML', (hML'.inv₀ heff.ne').congr fun n => inv_div _ _, W', hW',
    hW'law⟩

set_option maxHeartbeats 3200000 in
/-- **`cor:onestepmatern`(b) / `cor:closedform`(a1), `ν` KNOWN, `d = 4`, ANY reference range `a_r > 0`** (review 54a,
defect D-A; replaces `closedform_a1_ev_53z`, which needs `α_r < α₀`). On the model of clause (a)
(`range_onestep_d4_alpha2_scalar_53z`: `RangeParams 4`, the companion design `desR_52n` about any `a_r > 0`, no order
relation between `a_r` and `α₀²`), the spectral-moment range estimator `α̃² = a_r − μ̂₁/(βμ̂₀)` (`pilotR_52n`, the pilot of
clause (a)) satisfies `√D_{N,11}(α̃² − α₀²) ⇒ N(0, κ_χ/β²)`; `0 < eff(χ) < 1`; var/bound `→ 1/eff(χ)` and
bound/var `→ eff(χ)`, for the bound `16π²/(|D|β²log(1/h))` (`|D| = (volume (closure D)).toReal`) and for the exact
ML bound `Δ_{h,11}²` of the model of clause (a) (`Q.model.withJNorm`). -/
theorem closedform_a1_ev_anyref_54c (Q : RangeParams 4) (hh0 : Tendsto Q.h atTop (𝓝 0))
    {Dd : Set (Freq 4)} (hDm : MeasurableSet Dd) (hDfin : volume Dd ≠ ⊤) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), Q.h n • zE k ∈ Dd ↔ ∃ j, Q.m n j = k)
    {ar : ℝ} (har : 0 < ar)
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0)
    (ξ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).n n)))
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).S (fR_52n Q) n)) (Pr n))
    {Y : Ω' → EuclideanSpace ℝ (Fin (1 + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k (Q.ϑ0.ofLp 0) (Q.ϑ0.ofLp 1) Q.pw ar 0 ^ 2 *
      kappaChi χ Lc) • (gridGc (mE1 (d := 4) Q.pw) Q.pw mG1 cc)⁻¹)) P') :
    (∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω => Real.sqrt (gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1) *
          ((pilotR_52n Q ar ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).est n (ξ n ω).ofLp)).2 - Q.ϑ0.ofLp 1)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (kappaChi χ Lc / Q.pw ^ 2).toNNReal) P') ∧
    0 < MLEJets.TaperEff.effTap volume χ Dd ∧ MLEJets.TaperEff.effTap volume χ Dd < 1 ∧
    Tendsto (fun n => (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1) /
      (16 * π ^ 2 / ((volume (closure Dd)).toReal * Q.pw ^ 2 * Real.log (1 / Q.h n))))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹) ∧
    Tendsto (fun n => (16 * π ^ 2 / ((volume (closure Dd)).toReal * Q.pw ^ 2 * Real.log (1 / Q.h n))) /
      (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) ∧
    Tendsto (fun n => (Q.model.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ 4)).Δ n 1 ^ 2 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1 / (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)) ∧
    Tendsto (fun n => (kappaChi χ Lc / Q.pw ^ 2 / gramDiag ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).K n) ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).a n) 1) /
        ((Q.model.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ 4)).Δ n 1 ^ 2 *
          (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 1 1))
      atTop (𝓝 (MLEJets.TaperEff.effTap volume χ Dd)⁻¹)
 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := closedform_a1_known_anyref_core_54c Q hh0 hDm hDfin hDf hgrid har hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀ ξ hξ hY
  exact ⟨c1, c2, c3, c4, c5, c6, c7⟩

set_option maxHeartbeats 3200000 in
/-- **`cor:onestepmatern`(b), `ν` KNOWN, `d = 4`, ANY reference range, in the paper's norming**:
`√log(1/h)(α̃² − α₀²) ⇒ N(0, 16π²/(|D|β²eff(χ)))` for the spectral-moment estimator of
`closedform_a1_ev_anyref_54c`. -/
theorem closedform_a1_log_anyref_54c (Q : RangeParams 4) (hh0 : Tendsto Q.h atTop (𝓝 0))
    {Dd : Set (Freq 4)} (hDm : MeasurableSet Dd) (hDfin : volume Dd ≠ ⊤) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), Q.h n • zE k ∈ Dd ↔ ∃ j, Q.m n j = k)
    {ar : ℝ} (har : 0 < ar)
    {χ : Freq 4 → ℝ} {Lc K₀ cc : ℝ} (hLc : 0 < Lc) (hK₀ : 0 < K₀) (hc0 : 0 < cc) (hc1 : cc < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq 4} (hx₀ : χ x₀ ≠ 0)
    (ξ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).n n)))
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).S (fR_52n Q) n)) (Pr n))
    {Y : Ω' → EuclideanSpace ℝ (Fin (1 + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((muD4_52k (Q.ϑ0.ofLp 0) (Q.ϑ0.ofLp 1) Q.pw ar 0 ^ 2 *
      kappaChi χ Lc) • (gridGc (mE1 (d := 4) Q.pw) Q.pw mG1 cc)⁻¹)) P') :
    ∃ W : Ω' → ℝ,
      TendstoInDistribution (fun n ω => Real.sqrt (Real.log (1 / Q.h n)) *
          ((pilotR_52n Q ar ((MLEJets.Bridge.MaternRangeR52n.desR_52n Q ar Lc K₀ cc χ).est n (ξ n ω).ofLp)).2 - Q.ϑ0.ofLp 1)) atTop W Pr P' ∧
      HasLaw W (gaussianReal 0 (16 * π ^ 2 /
        ((volume (closure Dd)).toReal * Q.pw ^ 2 * MLEJets.TaperEff.effTap volume χ Dd)).toNNReal) P'  := by
  obtain ⟨-, -, -, -, -, -, -, c8⟩ := closedform_a1_known_anyref_core_54c Q hh0 hDm hDfin hDf hgrid har hLc hK₀ hc0 hc1 hχs hχc hcube hχD hx₀ ξ hξ hY
  exact c8

end Known

end MLEJets.Bridge.AnyRefR54c
