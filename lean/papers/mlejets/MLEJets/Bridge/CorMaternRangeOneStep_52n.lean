import MLEJets.Bridge.CorMaternC5bD4Model_52k
import MLEJets.GridTaper.CompanionRangeBridge

/-!
# `cor:matern`(b), `d = 4`, `ν` known: one step from the spectral moment estimator, any reference range, the taper
constructed

Review defect D1 of `cor_matern_paper_52k`. `MaternRange.RangeParams.range_onestep_d4_companion` assumed
(i) `α_r < α₀` (`hlt`, a truth-dependent tuning constraint) and (ii) a taper `χ` with `tsupport χ ⊆ D` and
`χ(0) ≠ 0` (forcing `0 ∈ D`). Here the same clause is proved on the range-as-jet Matérn model `RangeParams 4`
(`ϑ = (log(C_νφ), α²)`, `ν` known) with

* **any** reference range `a_r = α_b² > 0` of the spectral-moment basis `b_j = (a_r + |ω|²)^{-(p+j)}`,
  `p = ν + d/2` (`MaternC5bD4.mB1 a_r p`), through the any-`a_r` companion model
  (`gridModelEv_mB1_52k`: remainder symbol bound `rem_symbol_mB1_52k`, no `a_r < α₀`);
* the taper **constructed** from the paper's `D ⊆ cl(int D)` (`exists_taper_interior_paper`: support in `int D`,
  `χ(x₀) ≠ 0` at some `x₀`), with the grid meeting `{χ ≠ 0}` only eventually (`GridModelPaperEv`, `chi_hit_ev`).

The pilot is `ϑ̃ = (log μ̂₀, a_r - μ̂₁/(pμ̂₀))` (supp. `part3.tex`, "The pilot": `α̃² = α_b² - μ̃₁/(β̃μ̃₀)`,
`β̃ = β` with the smoothness known), `μ̂` the companion's spectral-moment estimator with this basis.

* `desR_52n`, `fR_52n`, `gE_fR_52n`, **`gridModelEv_R_52n`** (`4 ≤ d ≤ 7`).
* `sig_eq_desR_52n`, **`hasLaw_stage_desR_52n`**: the stage-`n` data have the companion's law.
* `grid_rates_full_ev_52n`: companion Theorem 5(a) rates (and the `log μ̂₀` pilot) under `GridModelPaperEv`.
* `pilotR_52n`, `rangePilot_52n`; **`rangePilot_OP0_52n`** (`4 ≤ d ≤ 7`), **`rangePilot_OP1_d4_52n`**.
* **`range_onestep_d4_companion_52n`**: there is a taper `χ` in `int D` such that the one-step estimator from this
  pilot (exact or Whittle information at the pilot) satisfies `Expand` and `⇒ N(0, 1)` in the norming
  `diag(J_h)^{-1/2}`; with `J11_sharp_paper` the `α²` variance is `16π²/{|D|β²log(1/h)}`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge.MaternRangeR52n

open Real MeasureTheory Filter Topology GaussianLean GaussianLean.TaperGrid GaussianLean.Poisson ProbabilityTheory
open AsymptoticStats MLEJets.Bridge Microergodic GaussianLean.Skeleton MLEJets.Partials19b GaussianLean.MaternKernel
open MLEJets.Bridge.MaternRange MLEJets.Bridge.MaternC5bD4 MLEJets.Bridge.MaternC5bD4R52k MLEJets.Bridge.MaternD4U

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {d : ℕ}

/-- The companion design on the grid of `P` with the `J = 1` basis `b_j = (a_r + |ω|²)^{-(p+j)}`. -/
def desR_52n (P : RangeParams d) (ar L K₀ c : ℝ) (χ : Freq d → ℝ) : GridDesign d 1 :=
  C5b.withBasis (gridDes P.h P.N P.m L K₀ c χ (mB1 (d := d) ar P.pw)) (mB1 (d := d) ar P.pw)

/-- The true density of `P` on `Freq d`: `e^{ϑ₀₁}(ϑ₀₂ + |ω|²)^{-p}`. -/
def fR_52n (P : RangeParams d) : Freq d → ℝ :=
  centFC (matLN (d := d)) (0 : P3Vec 0) (matX0 (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw)

lemma fR_52n_apply (P : RangeParams d) (ω : Freq d) :
    fR_52n P ω = Real.exp (P.ϑ0.ofLp 0) * (P.ϑ0.ofLp 1 + ‖ω‖ ^ 2) ^ (-P.pw) :=
  centFC_matLN_eq P.t0_pos ω

/-- The even part of `fR_52n` is the truth density `f_{ϑ₀}` of the range-as-jet model. -/
lemma gE_fR_52n (P : RangeParams d) : CompanionLoc.gE (fR_52n P) = P.fθ (P.ϑ0, 0) := by
  funext y
  simp only [CompanionLoc.gE, CompanionLoc.fsym, fR_52n_apply, norm_neg]
  simp only [RangeParams.fθ, Gc, maternKernelT, MaternKernel.sq_eq_norm]
  ring

/-- `d < 2p`. -/
lemma two_pw_52n (P : RangeParams d) : (d : ℝ) < 2 * P.pw := by
  unfold RangeParams.pw; have := P.ν_pos; linarith

/-- **The companion model (taper meeting the grid eventually) for the range-as-jet Matérn truth with the `J = 1`
basis about any reference range `a_r > 0`** (`4 ≤ d ≤ 7`). -/
theorem gridModelEv_R_52n (P : RangeParams d) (hd4 : 4 ≤ d) (hd7 : d ≤ 7) {ar : ℝ} (har : 0 < ar)
    (htend : Tendsto P.h atTop (𝓝 0)) {Dd : Set (Freq d)}
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {L K₀ c : ℝ} {χ : Freq d → ℝ} (hL : 0 < L) (hK₀ : 0 < K₀) (hc0 : 0 < c) (hc1 : c < 1)
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hcube : ∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L})
    (hχD : tsupport χ ⊆ Dd) {x₀ : Freq d} (hx₀ : χ x₀ ≠ 0) :
    GridModelPaperEv (desR_52n P ar L K₀ c χ) (fR_52n P) (muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar)
      (mE1 P.pw) P.pw mG1 4 :=
  gridModelEv_mB1_52k hd4 hd7 P.t0_pos har (two_pw_52n P) P.N P.h P.m P.hh P.hm htend hgrid hL hK₀ hc0 hc1
    hχs hχc hcube hχD hx₀

variable {P : RangeParams d} {ar L K₀ c : ℝ} {χ : Freq d → ℝ} {μ : Fin (1 + 1) → ℝ}
  {e : Fin (1 + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (1 + 1) → ℝ} {γR : ℝ}

/-- **The stage-`n` covariance of the range-as-jet model is the companion's grid covariance** (design `desR_52n`). -/
theorem sig_eq_desR_52n (Mc : GridModelPaperEv (desR_52n P ar L K₀ c χ) (fR_52n P) μ e β γ γR)
    (cD : ℝ) (n : ℕ) :
    (P.model.withJNorm cD).toFoldCov.toCovData.Sig n 0 (P.model.withJNorm cD).toFoldCov.toCovData.η0 =
      (desR_52n P ar L K₀ c χ).S (fR_52n P) n := by
  obtain ⟨N₀, Ms⟩ := Mc.exists_shift
  set M' := P.model.withJNorm cD
  have hF : M'.F n 0 M'.η0 = foldE (P.h n) (CompanionLoc.gE (fR_52n P)) := by
    rw [gE_fR_52n]
    show foldE (M'.h n) (M'.fθ (M'.ptS n 0 M'.η0)) = _
    rw [M'.ptS_zero_eta0]
    rfl
  show specCov volume (fun j => M'.h n • zE (M'.m n j)) ((Ch (M'.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (M'.F n 0 M'.η0)) = _
  rw [hF]
  show specCov volume (fun j => P.h n • zE (P.m n j)) ((Ch (P.h n) : Set (EuclideanSpace ℝ (Fin d))).indicator
    (foldE (P.h n) (CompanionLoc.gE (fR_52n P)))) = _
  rw [specCov_grid_eq_covMat (CompanionLoc.dotB d) (P.hh n) CompanionLoc.dotB_apply (P.m n)
    (Ms.foldDens_gE (P.hh n) (P.hh1 n))]
  exact (CompanionLoc.gridCov_eq_covMat (Ms.density.integrable Ms.two_beta) (P.h n) (P.m n)).symm

/-- **Stage-`n` marginal**: under `P_{ϑ₀}` of the range-as-jet model (any atoms), the stage-`n` data vector has the
companion's law `N(0, D.S f n)`, `D = desR_52n`. -/
theorem hasLaw_stage_desR_52n (Mc : GridModelPaperEv (desR_52n P ar L K₀ c χ) (fR_52n P) μ e β γ γR)
    (cD : ℝ) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) (n : ℕ) :
    HasLaw (fun ω : (P.model.withJNorm cD).toFoldCov.toCovData.Ω =>
        (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin ((desR_52n P ar L K₀ c χ).n n))))
      (multivariateGaussian 0 ((desR_52n P ar L K₀ c χ).S (fR_52n P) n))
      (((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) := by
  set Dc := (P.model.withJNorm cD).toFoldCov.toCovData
  have hmeas : Measurable (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_apply n)
  refine ⟨hmeas.aemeasurable, ?_⟩
  show (Measure.infinitePi fun n => Dc.law n 0 Dc.η0).map
    (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) = _
  have e : (fun ω : Dc.Ω => (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (Dc.N n)))) =
      (WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ fun ω : Dc.Ω => ω n := rfl
  rw [e, ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable (measurable_pi_apply n),
    Measure.infinitePi_map_eval]
  unfold P3CovData.law
  rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
  have e2 : ((WithLp.toLp 2 : (Fin (Dc.N n) → ℝ) → EuclideanSpace ℝ (Fin (Dc.N n))) ∘ WithLp.ofLp) = id := by
    funext x; simp
  rw [e2, Measure.map_id]
  exact congrArg _ (sig_eq_desR_52n Mc cD n)

/-- **Companion Theorem 5(a) rates under `GridModelPaperEv`**, including the `log μ̂₀` pilot (reindexing). -/
theorem grid_rates_full_ev_52n {J : ℕ} (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaperEv D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (Pr N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (Pr N)) :
    (∀ j, γ j < d / 2 → IsBigOP Pr atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => D.h N ^ ((d : ℝ) / 2 - γ j))) ∧
    (∀ j, ¬ γ j < d / 2 → IsBigOP Pr atTop (fun N ω => D.est N (ξ N ω).ofLp j - μ j)
      (fun N => (Real.sqrt (Real.log (1 / D.h N)))⁻¹)) ∧
    IsBigOP Pr atTop (fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) 1 := by
  obtain ⟨N₀, Ms⟩ := M.exists_shift
  have H := grid_rates_J_full (D.shift N₀) f μ e β γ γR Ms (Ω := fun N => Ω (N + N₀))
    (P := fun N => Pr (N + N₀)) (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀))
  exact ⟨fun j hj => isBigOP_of_shift N₀ (H.1 j hj), fun j hj => isBigOP_of_shift N₀ (H.2.1 j hj),
    isBigOP_of_shift (X := fun N ω => (D.h N ^ ((d : ℝ) / 2))⁻¹ *
      (Real.log (D.est N (ξ N ω).ofLp 0) - Real.log (μ 0))) (r := fun _ => (1 : ℝ)) N₀ H.2.2⟩

/-- The pilot `(log μ̂₀, a_r - μ̂₁/(pμ̂₀))` of `(log(C_νφ), α²)` (`β̃ = p`, the smoothness known). -/
def pilotR_52n (P : RangeParams d) (ar : ℝ) (μh : Fin (1 + 1) → ℝ) : ℝ × ℝ :=
  (Real.log (μh 0), ar - μh 1 / (P.pw * μh 0))

/-- **The spectral-moment pilot in the local scale**: `ũₙ = Δₙ⁻¹(ϑ̃ₙ - ϑ₀)`, `ϑ̃ₙ = pilotR_52n` of the companion
estimator (design `desR_52n`, basis about `a_r`) on the stage-`n` data. -/
def rangePilot_52n (P : RangeParams d) (ar L K₀ c : ℝ) (χ : Freq d → ℝ) (cD : ℝ) :
    ℕ → (∀ n, Fin (P.N n) → ℝ) → P3Vec 2 := fun n ω =>
  WithLp.toLp 2 ![(P.model.normD cD n 0)⁻¹ *
      ((pilotR_52n P ar ((desR_52n P ar L K₀ c χ).est n (ω n))).1 - P.ϑ0.ofLp 0),
    (P.model.normD cD n 1)⁻¹ *
      ((pilotR_52n P ar ((desR_52n P ar L K₀ c χ).est n (ω n))).2 - P.ϑ0.ofLp 1)]

/-- **The `log(C_νφ)` coordinate of the pilot is `O_P(1)`** (any `d`, given the companion model). -/
theorem rangePilot_OP0_52n (Mc : GridModelPaperEv (desR_52n P ar L K₀ c χ) (fR_52n P)
      (muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar) e β γ γR)
    {cD : ℝ} (hcD : 0 < cD) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) :
    IsBigOP (fun _ : ℕ => ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) atTop
      (fun n ω => (rangePilot_52n P ar L K₀ c χ cD n ω).ofLp 0) 1 := by
  set Pm := (P.model.withJNorm cD).toFoldCov.toCovData.toModel A
  have H := (grid_rates_full_ev_52n _ _ _ _ _ _ _ Mc (Ω := fun _ => Pm.Ω) (Pr := fun _ => Pm.QM Pm.η0)
    (fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin ((desR_52n P ar L K₀ c χ).n N))))
    (fun N => hasLaw_stage_desR_52n Mc cD A N)).2.2
  have e0 : Real.log (muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar 0) = P.ϑ0.ofLp 0 := by
    simp [muD4_52k]
  rw [e0] at H
  refine (H.mul_one_of_le (c := fun n => (P.model.normD cD n 0)⁻¹ * P.h n ^ ((d : ℝ) / 2))
    (√(cD / 2 * (2 * π) ^ d)) (Eventually.of_forall fun n => ?_)).congr_norm
    (Eventually.of_forall fun n ω => ?_)
  · rw [Pi.one_apply, abs_one, mul_one]
    exact Real.abs_le_sqrt (le_of_eq (P.normD0_inv_mul_sq hcD n))
  · have hp : P.h n ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (P.hh n) _).ne'
    congr 1
    simp only [rangePilot_52n, pilotR_52n, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    rw [show (desR_52n P ar L K₀ c χ).h n = P.h n from rfl, mul_assoc,
      ← mul_assoc (P.h n ^ ((d : ℝ) / 2)), mul_inv_cancel₀ hp, one_mul]

/-- **Ratio transfer to the range**: `μ̂₁ - μ₁ = O_P(s)`, `h^{d/2} ≤ |s|` eventually give
`(a_r - μ̂₁/(pμ̂₀)) - α₀² = O_P(s)`. -/
theorem rangePilot_ratio_52n (hd : 0 < d) (Mc : GridModelPaperEv (desR_52n P ar L K₀ c χ) (fR_52n P)
      (muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar) e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {Pr : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (Pr N)]
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((desR_52n P ar L K₀ c χ).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((desR_52n P ar L K₀ c χ).S (fR_52n P) N)) (Pr N))
    (hh0 : Tendsto P.h atTop (𝓝 0)) {s : ℕ → ℝ}
    (hs : IsBigOP Pr atTop (fun N ω => (desR_52n P ar L K₀ c χ).est N (ξ N ω).ofLp 1 -
      muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar 1) s)
    (hhs : ∀ᶠ N in atTop, |P.h N ^ ((d : ℝ) / 2)| ≤ |s N|) :
    IsBigOP Pr atTop (fun N ω => (pilotR_52n P ar ((desR_52n P ar L K₀ c χ).est N (ξ N ω).ofLp)).2 -
      P.ϑ0.ofLp 1) s := by
  have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hγ0 : γ 0 = 0 := Mc.gamma_zero
  have h0 := (grid_rates_full_ev_52n _ _ _ _ _ _ _ Mc ξ hξ).1 0 (by rw [hγ0]; exact hd2)
  rw [hγ0, sub_zero] at h0
  have hp := P.pw_pos
  set μ := muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar
  have hμ0 : 0 < μ 0 := by simp only [μ, muD4_52k, Matrix.cons_val_zero]; exact exp_pos _
  have hX : IsBigOP Pr atTop (fun N ω => P.pw * (desR_52n P ar L K₀ c χ).est N (ξ N ω).ofLp 0 - P.pw * μ 0)
      (fun N => P.h N ^ ((d : ℝ) / 2)) :=
    h0.of_norm_le P.pw (Eventually.of_forall fun N ω => by
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg hp.le])
  have hr : Tendsto (fun N => P.h N ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 ((d : ℝ) / 2) (Or.inr hd2.le)).tendsto.comp hh0
    rwa [Real.zero_rpow hd2.ne'] at this
  have H := isBigOP_div_sub (mul_pos hp hμ0) hr hhs hX hs
  refine H.congr_norm (Eventually.of_forall fun N ω => ?_)
  have hra := range_eq_muD4_52k (τ₀ := P.ϑ0.ofLp 0) (a₀ := P.ϑ0.ofLp 1) (ar := ar) hp.ne'
  rw [hra]
  simp only [pilotR_52n, Real.norm_eq_abs, μ]
  rw [← abs_neg]
  congr 1
  ring

/-- **The `α²` coordinate of the pilot is `O_P(1)`, `d = 4`**: `μ̂₁ - μ₁ = O_P(log(1/h)^{-1/2})` (`γ₁ = 2 = d/2`)
and `J_{h,22} ≤ C log(1/h)` (`J11_le_log`). -/
theorem rangePilot_OP1_d4_52n {P : RangeParams 4} {χ : Freq 4 → ℝ}
    (Mc : GridModelPaperEv (desR_52n P ar L K₀ c χ) (fR_52n P)
      (muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar) (mE1 P.pw) P.pw mG1 4)
    (hh0 : Tendsto P.h atTop (𝓝 0))
    {cD : ℝ} (hcD : 0 < cD) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) :
    IsBigOP (fun _ : ℕ => ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) atTop
      (fun n ω => (rangePilot_52n P ar L K₀ c χ cD n ω).ofLp 1) 1 := by
  set Pm := (P.model.withJNorm cD).toFoldCov.toCovData.toModel A
  set ξ : (N : ℕ) → Pm.Ω → EuclideanSpace ℝ (Fin ((desR_52n P ar L K₀ c χ).n N)) :=
    fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin ((desR_52n P ar L K₀ c χ).n N)))
  have hξ := fun N => hasLaw_stage_desR_52n Mc cD A N
  have hγ1 : ¬ mG1 1 < ((4 : ℕ) : ℝ) / 2 := by simp [mG1]; norm_num
  have hs := (grid_rates_full_ev_52n _ _ _ _ _ _ _ Mc (Ω := fun _ => Pm.Ω) (Pr := fun _ => Pm.QM Pm.η0)
    ξ hξ).2.1 1 hγ1
  have hev2 : ∀ᶠ n in atTop, P.h n ≤ 1 / 2 := hh0.eventually (Iic_mem_nhds (by norm_num))
  have hhs : ∀ᶠ N in atTop, |P.h N ^ (((4 : ℕ) : ℝ) / 2)| ≤ |(Real.sqrt (Real.log (1 / P.h N)))⁻¹| := by
    filter_upwards [hev2] with N hN
    have hh := P.hh N
    have hdiv : (2 : ℝ) ≤ 1 / P.h N := by rw [le_div_iff₀ hh]; linarith
    have hlog : 0 < Real.log (1 / P.h N) := Real.log_pos (by linarith)
    have hlog_le : Real.log (1 / P.h N) ≤ 1 / P.h N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 / P.h N); linarith
    have hsq : Real.sqrt (Real.log (1 / P.h N)) ≤ 1 / P.h N := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hsq0 : 0 < Real.sqrt (Real.log (1 / P.h N)) := Real.sqrt_pos.2 hlog
    rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, abs_of_pos (Real.rpow_pos_of_pos hh _),
      abs_of_pos (inv_pos.2 hsq0), Real.rpow_two, le_inv_comm₀ (by positivity) hsq0]
    refine hsq.trans ?_
    rw [div_le_iff₀ hh]
    have h1 : P.h N ≤ 1 := P.hh1 N
    have : (P.h N ^ 2)⁻¹ * P.h N = (P.h N)⁻¹ := by field_simp
    rw [this, ← one_div, le_div_iff₀ hh]; nlinarith
  have H := rangePilot_ratio_52n (by norm_num) Mc ξ hξ hh0 hs hhs
  set K0 := π ^ 2 * Real.log ((2 * π + √(P.ϑ0.ofLp 1) + 1) ^ 2 / P.ϑ0.ofLp 1) + 17 * π ^ 2 / 2
  have hev : ∀ᶠ n in atTop, P.h n ≤ Real.exp (-1) := hh0.eventually (Iic_mem_nhds (Real.exp_pos _))
  refine (H.mul_one_of_le (c := fun n => (P.model.normD cD n 1)⁻¹)
    (√(cD / 2 * (P.pw ^ 2 * (2 * π ^ 2 + |K0|)))) (hev.mono fun n hn => ?_)).congr_norm
    (Eventually.of_forall fun n ω => ?_)
  · have hhn := P.hh n
    have hℓ : 1 ≤ Real.log (1 / P.h n) := by
      rw [one_div, Real.log_inv]
      have := (Real.log_le_iff_le_exp hhn).2 hn
      linarith
    have hℓ0 : 0 < Real.log (1 / P.h n) := by linarith
    have hJpos := P.Jmat_diag_pos hcD n 1
    have hJ := P.J11_le_log hcD n
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [show (desR_52n P ar L K₀ c χ).h n = P.h n from rfl, mul_pow, sq_abs, sq_abs, normD_inv_sq _ hJpos,
      inv_pow, Real.sq_sqrt hℓ0.le, ← div_eq_mul_inv, div_le_iff₀ hℓ0]
    have hK : K0 ≤ |K0| * Real.log (1 / P.h n) :=
      (le_abs_self K0).trans (le_mul_of_one_le_right (abs_nonneg _) hℓ)
    have hp2 : 0 ≤ cD / 2 * P.pw ^ 2 := by positivity
    calc P.model.Jmat cD n 1 1 ≤ cD / 2 * (P.pw ^ 2 * (2 * π ^ 2 * Real.log (1 / P.h n) + K0)) := hJ
      _ = cD / 2 * P.pw ^ 2 * (2 * π ^ 2 * Real.log (1 / P.h n) + K0) := by ring
      _ ≤ cD / 2 * P.pw ^ 2 * (2 * π ^ 2 * Real.log (1 / P.h n) + |K0| * Real.log (1 / P.h n)) := by
          gcongr
      _ = _ := by ring
  · rfl

/-- **`cor:matern`(b), one-step part, `d = 4`, `ν` known: the one-step estimator from the spectral moment estimator
attains the bound.** On the range-as-jet Matérn model (`ϑ = (log(C_νφ), α²)`), for **any** reference range
`a_r > 0` of the spectral-moment basis `b_j = (a_r + |ω|²)^{-(p+j)}` and with only the paper's conditions on `D`
(`D ⊆ cl(int D)`; the taper `χ` is constructed, with support in `int D` and `χ ≢ 0`), the one-step estimator from the
pilot `(log μ̂₀, a_r - μ̂₁/(pμ̂₀))` (`rangePilot_52n`), with the exact or the Whittle information at the pilot,
satisfies the efficient expansion and `T ⇒ N(0, 1)` in the scale `Δ_h = diag(J_h)^{-1/2}`
(`J_{h,22} ∼ |D|β²log(1/h)/(16π²)`, `J11_sharp_paper`). Replaces `range_onestep_d4_companion` (which assumed
`a_r < α₀` and `tsupport χ ⊆ D`, `χ(0) ≠ 0`). -/
theorem range_onestep_d4_companion_52n (P : RangeParams 4) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin 4))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin 4 → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ar : ℝ} (har : 0 < ar) :
    ∃ (χ : Freq 4 → ℝ) (Lc : ℝ), 0 < Lc ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∃ a : Freq 4, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc}) ∧ tsupport χ ⊆ interior Dd ∧
      (∃ x₀, χ x₀ ≠ 0) ∧
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ 4
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    let ut := rangePilot_52n P ar Lc 1 (1 / 2) χ cD
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀⟩ := exists_taper_interior_paper hDd0 hcl
  refine ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, ⟨x₀, hx₀⟩, ?_⟩
  intro cD M' Pm ut Ihat T hI hT
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have Mc := gridModelEv_R_52n P le_rfl (by norm_num) har hh0 hgrid hLc one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀
  have hOP : P3OP (Pm.QM Pm.η0) ut := p3OP_of_coords
    (rangePilot_OP0_52n Mc hcD _) (rangePilot_OP1_d4_52n Mc hh0 hcD _)
  exact P.range_onestep_d4 hN A hDm hDd hDd0 hDf hgrid hh0 nobs ut Ihat T hOP hI hT

/-- **The `α²` coordinate of the pilot is `O_P(1)`, `5 ≤ d ≤ 7`**: `μ̂₁ - μ₁ = O_P(h^{d/2-2})` (`γ₁ = 2 < d/2`) and
`J_{h,22}h^{d-4} ≤ C` (`Jmat11_mul_rpow_le`). -/
theorem rangePilot_OP1_d5_52n (hd5 : 5 ≤ d)
    (Mc : GridModelPaperEv (desR_52n P ar L K₀ c χ) (fR_52n P)
      (muD4_52k (P.ϑ0.ofLp 0) (P.ϑ0.ofLp 1) P.pw ar) (mE1 P.pw) P.pw mG1 4)
    (hh0 : Tendsto P.h atTop (𝓝 0))
    {cD : ℝ} (hcD : 0 < cD) (A : P3Atoms 2 0 (P.model.withJNorm cD).toFoldCov.toCovData.N) :
    IsBigOP (fun _ : ℕ => ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).QM
        ((P.model.withJNorm cD).toFoldCov.toCovData.toModel A).η0) atTop
      (fun n ω => (rangePilot_52n P ar L K₀ c χ cD n ω).ofLp 1) 1 := by
  set Pm := (P.model.withJNorm cD).toFoldCov.toCovData.toModel A
  set ξ : (N : ℕ) → Pm.Ω → EuclideanSpace ℝ (Fin ((desR_52n P ar L K₀ c χ).n N)) :=
    fun N ω => (WithLp.toLp 2 (ω N) : EuclideanSpace ℝ (Fin ((desR_52n P ar L K₀ c χ).n N)))
  have hξ := fun N => hasLaw_stage_desR_52n Mc cD A N
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  have hγ1 : mG1 1 < (d : ℝ) / 2 := by simp [mG1]; linarith
  have hs := (grid_rates_full_ev_52n _ _ _ _ _ _ _ Mc (Ω := fun _ => Pm.Ω) (Pr := fun _ => Pm.QM Pm.η0)
    ξ hξ).1 1 hγ1
  have e : mG1 1 = 2 := by simp [mG1]
  rw [e] at hs
  have H := rangePilot_ratio_52n (by omega) Mc ξ hξ hh0 hs (Eventually.of_forall fun N => by
    have hh := P.hh N
    show |P.h N ^ ((d : ℝ) / 2)| ≤ |P.h N ^ ((d : ℝ) / 2 - 2)|
    rw [abs_of_pos (Real.rpow_pos_of_pos hh _), abs_of_pos (Real.rpow_pos_of_pos hh _)]
    exact Real.rpow_le_rpow_of_exponent_ge hh (P.hh1 N) (by linarith))
  refine (H.mul_one_of_le (c := fun n => (P.model.normD cD n 1)⁻¹)
    (√(cD / 2 * P.pw ^ 2 * (P.K ^ 2 * ((2 / (1 - 4 / (d : ℝ))) ^ d * (1 + π) ^ ((d : ℝ) - 4)))))
    (Eventually.of_forall fun n => ?_)).congr_norm (Eventually.of_forall fun n ω => ?_)
  · have hhn := P.hh n
    have hJpos := P.Jmat_diag_pos hcD n 1
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [show (desR_52n P ar L K₀ c χ).h n = P.h n from rfl, mul_pow, sq_abs, sq_abs, normD_inv_sq _ hJpos,
      ← Real.rpow_natCast (P.h n ^ _) 2, ← Real.rpow_mul hhn.le,
      show ((d : ℝ) / 2 - 2) * ((2 : ℕ) : ℝ) = (d : ℝ) - 4 by push_cast; ring]
    exact P.Jmat11_mul_rpow_le hd5 hcD n
  · rfl

/-- **`cor:matern`(c), one-step part, `5 ≤ d ≤ 7`, `ν` known** (not claimed by the main text; kept for the
supplement's `d ≥ 5` one-step): as `range_onestep_d4_companion_52n`, any reference range `a_r > 0`, the taper
constructed; limit `N(0, Γ₂⁻¹)`, `Γ₂ = gram2 d p`. Replaces `range_onestep_d5_companion`. -/
theorem range_onestep_d5_companion_52n (P : RangeParams d) (hd5 : 5 ≤ d) (hd7 : d ≤ 7) (hN : ∀ n, 0 < P.N n)
    (A : P3Atoms 2 0 P.N)
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    (hcl : Dd ⊆ closure (interior Dd))
    (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ) {ar : ℝ} (har : 0 < ar) :
    ∃ (χ : Freq d → ℝ) (Lc : ℝ), 0 < Lc ∧ ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∃ a : Freq d, tsupport χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + Lc}) ∧ tsupport χ ⊆ interior Dd ∧
      (∃ x₀, χ x₀ ≠ 0) ∧
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let M' := P.model.withJNorm cD
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    let ut := rangePilot_52n P ar Lc 1 (1 / 2) χ cD
    ∀ (Ihat : ℕ → Pm.Ω → Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ → Pm.Ω → P3Vec 2),
      (Ihat = (fun n ω => Pm.Info n (ut n ω) Pm.η0) ∨ Ihat = (fun n ω => M'.JwU cD n (ut n ω) M'.η0)) →
      Pm.IsOneStep Pm.η0 M'.calUΘ ut Ihat T →
      Pm.Expand T Pm.η0 ∧ ((∀ n, AEMeasurable (T n) (Pm.QM Pm.η0)) →
        TendstoInDistribution T atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (RangeParams.gram2 d P.pw)⁻¹)) := by
  obtain ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, x₀, hx₀⟩ := exists_taper_interior_paper hDd0 hcl
  refine ⟨χ, Lc, hLc, hχs, hχc, hcube, hχD, ⟨x₀, hx₀⟩, ?_⟩
  intro cD M' Pm ut Ihat T hI hT
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have Mc := gridModelEv_R_52n P (by omega) hd7 har hh0 hgrid hLc one_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hχs hχc hcube (hχD.trans interior_subset) hx₀
  have hOP : P3OP (Pm.QM Pm.η0) ut := p3OP_of_coords
    (rangePilot_OP0_52n Mc hcD _) (rangePilot_OP1_d5_52n hd5 Mc hh0 hcD _)
  exact P.range_onestep_d5 hd5 hN A hDm hDd hDd0 hDf hgrid hh0 nobs ut Ihat T hOP hI hT

end MLEJets.Bridge.MaternRangeR52n
