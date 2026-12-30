import MLEJets.Bridge.SemiparNoisyMLWorking_52q
import MLEJets.Bridge.SemiparNoisyOneStep_52f

/-!
# `thm:semipar`(c), measurement error: the one-step estimator of the WORKING experiment

`thm:semipar`(c): "the one-step estimator ... behave[s] as if the working family were correct"; proof: "Theorem
`lk-main`(b) applies with the nuisance held at `(η*,0)`". (`semipar_noisy_onestep_{ii,iii}_52f`) states this
for the one-step estimator built from the augmented experiment (score field at `ι(η*,0)`, scale `Δ⋆`). Here the one-step
estimator is built from the WORKING experiment `Xw` (its score field at `(·,η*)`, its scale `Δₙ`, `Î` admissible for
its information field), with pilot and `Î` under the truth `P⋆`, and the conclusion is in the working family's terms:
`Tₙ + Îₙ⁻¹ scₙ(Tₙ,η*) − Γₙ⁻¹Zₙ → 0` in `P⋆`-probability (`Γₙ`, `Zₙ` the working family's at `(ϑ₀,η₀)`).

Route (exact identities, then 52f): with `ρ = Δ⋆/Δ`,
* `working_sc_eq_52q`: `scw(u,η)ₐ = ρₐ⁻¹ sc⋆(ρ⁻¹ ⊙ u, ι(η,0))ₐ` (derivative of `working_logLik_eq_ml_52q`);
* `working_I_eq_52q`: `Iw(u,η)ₐ_b = ρₐ⁻¹ρ_b⁻¹ I⋆(ρ⁻¹ ⊙ u, ι(η,0))ₐ_b` (same covariance, rescaled scores);
* `working_oneStep_eq_52q`: one-step(w; `Tw`, `Îw`) `= ρ ⊙` one-step(⋆; `ρ⁻¹ ⊙ Tw`, `ρÎwρ`);
* then `semipar_noisy_onestep_{ii,iii}_52f` for the augmented estimator, `convP_rescale_52l` and `working_centre_52q`.

* **`semipar_noisy_onestep_working_ii_52q`**, **`semipar_noisy_onestep_working_iii_52q`**.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module ProbabilityTheory

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- `F = G(c·) + k` gives `F'(0) = c G'(0)` (Mathlib's `deriv`, no differentiability needed). -/
lemma deriv_comp_affine_52q (F G : ℝ → ℝ) (c k : ℝ) (h : ∀ t, F t = G (c * t) + k) :
    deriv F 0 = c * deriv G 0 := by
  have e : F = fun t => G (c * t) + k := funext h
  rw [e, deriv_add_const, deriv_comp_mul_left, mul_zero, smul_eq_mul]

/-- Vector algebra of the rescaled one-step estimator: `T + Î⁻¹(ρ⁻¹ ⊙ s) = ρ ⊙ (ρ⁻¹ ⊙ T + (ρÎρ)⁻¹ s)`. -/
lemma oneStep_rescale_alg_52q {k : ℕ} (ρ : Fin k → ℝ) (hρ : ∀ a, ρ a ≠ 0) (I : Matrix (Fin k) (Fin k) ℝ)
    (T s : Fin k → ℝ) :
    T + I⁻¹ *ᵥ (fun a => (ρ a)⁻¹ * s a) = dscale_52q ρ (dscale_52q (fun a => (ρ a)⁻¹) T +
      (Matrix.of fun a b => ρ a * ρ b * I a b)⁻¹ *ᵥ s) := by
  have h := rescale_inv_mulVec_52q ρ hρ I (fun a => (ρ a)⁻¹ * s a)
  have hs : (fun a => ρ a * ((ρ a)⁻¹ * s a)) = s := by
    funext a; rw [← mul_assoc, mul_inv_cancel₀ (hρ a), one_mul]
  rw [hs] at h
  rw [← h]
  funext a
  simp only [dscale_52q, Pi.add_apply]
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (hρ a), one_mul]

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r' : ℕ} (A : AugCoord (P2Vec r) (P2Vec r')) (hs : HStar d P.γ')

local notation "PA" => P.augN A hs

local notation "ΔA" => P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq

local notation "Δw" => P1ScoreFamily.natΔ P K x σ0sq

local notation "CA" => P1ScoreFamily.noisyCov (P.augN A hs) K x (P1ScoreFamily.natΔ (P.augN A hs) K x σ0sq)
  (P1ScoreFamily.natΔ_pos (P.augN A hs) K x σ0sq) σ0sq hσ

local notation "Cw" => P1ScoreFamily.noisyCov P K x (P1ScoreFamily.natΔ P K x σ0sq)
  (P1ScoreFamily.natΔ_pos P K x σ0sq) σ0sq hσ

/-- **The working score field is the rescaled augmented one on the slice.** -/
lemma working_sc_eq_52q (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (ω : EuclideanSpace ℝ (Fin (K n))) :
    (Cw).covData.toExper.sc n u η ω = fun a => ((ΔA) n a / (Δw) n a)⁻¹ *
      (CA).covData.toExper.sc n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) (A.ι (η, 0)) ω a := by
  funext a
  set ρi : Fin (q + 1) → ℝ := fun a => ((ΔA) n a / (Δw) n a)⁻¹ with hρi
  set c := Real.log (GaussianLean.Density.mvGaussianPDFReal ((CA).covData.Sig n 0 (PA).η0) ω) -
    Real.log (GaussianLean.Density.mvGaussianPDFReal ((Cw).covData.Sig n 0 P.η0) ω) with hc
  have hfun : (fun t : ℝ => (Cw).covData.logLik n (u + t • Pi.single a 1) η ω) =
      fun t => (fun s : ℝ => (CA).covData.logLik n (dscale_52q ρi u + s • Pi.single a 1) (A.ι (η, 0)) ω + c)
        (ρi a * t) := by
    funext t
    have h := P.working_logLik_eq_ml_52q K x σ0sq hσ A hs n (u + t • Pi.single a 1) η ω
    have hd : dscale_52q ρi (u + t • Pi.single a 1) = dscale_52q ρi u + (ρi a * t) • Pi.single a 1 := by
      funext b
      by_cases hb : b = a
      · subst hb; simp [dscale_52q]; ring
      · simp [dscale_52q, Pi.single_apply, hb]
    simp only
    rw [← hd]
    exact h
  exact deriv_comp_affine_52q _ _ (ρi a) c (fun t => congrFun hfun t)

/-- **The working information field is the rescaled augmented one on the slice.** -/
lemma working_I_eq_52q (n : ℕ) (u : Fin (q + 1) → ℝ) (η : P2Vec r) (a b : Fin (q + 1)) :
    (Cw).covData.toExper.I n u η a b = ((ΔA) n a / (Δw) n a)⁻¹ * ((ΔA) n b / (Δw) n b)⁻¹ *
      (CA).covData.toExper.I n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) u) (A.ι (η, 0)) a b := by
  set ρi : Fin (q + 1) → ℝ := fun a => ((ΔA) n a / (Δw) n a)⁻¹ with hρi
  have hS : @Eq (Matrix (Fin (K n)) (Fin (K n)) ℝ) ((Cw).covData.Sig n u η)
      ((CA).covData.Sig n (dscale_52q ρi u) (A.ι (η, 0))) :=
    (@Eq.trans (Matrix (Fin (K n)) (Fin (K n)) ℝ) _
      ((P.noisyCov K x (ΔA) ((PA).natΔ_pos K x σ0sq) σ0sq hσ).covData.Sig n (dscale_52q ρi u) η) _
      (P.augN_noisyCov_Sig_slice A hs K x _ _ σ0sq hσ n _ η)
      (P.noisyCov_Sig_rescale_52q K x σ0sq hσ _ _ _ _ n u η)).symm
  have key : ∀ f : EuclideanSpace ℝ (Fin (K n)) → ℝ,
      ∫ y, f y ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K n))) ((Cw).covData.Sig n u η)) =
        ∫ y, f y ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K n)))
          ((CA).covData.Sig n (dscale_52q ρi u) (A.ι (η, 0)))) := fun f => by rw [hS]
  have hsc : ∀ y : EuclideanSpace ℝ (Fin (K n)), (Cw).covData.scoreField n u η y a *
      (Cw).covData.scoreField n u η y b = ρi a * ρi b * ((CA).covData.scoreField n (dscale_52q ρi u) (A.ι (η, 0)) y a *
        (CA).covData.scoreField n (dscale_52q ρi u) (A.ι (η, 0)) y b) := fun y => by
    have h := P.working_sc_eq_52q K x σ0sq hσ A hs n u η y
    have ha := congrFun h a
    have hb := congrFun h b
    exact (congrArg₂ (· * ·) ha hb).trans (mul_mul_mul_comm _ _ _ _)
  exact ((key _).trans (integral_congr_ae (ae_of_all _ hsc))).trans (integral_const_mul _ _)

/-- **The working one-step estimator is the rescaled augmented one**: with `ρ = Δ⋆/Δ`,
`Tw + Îw⁻¹ scw(Tw, η*) = ρ ⊙ (T⋆ + Î⋆⁻¹ sc⋆(T⋆, ι(η*,0)))`, `T⋆ = ρ⁻¹ ⊙ Tw`, `Î⋆ = ρ Îw ρ`. -/
lemma working_oneStep_eq_52q (Tw : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ)
    (Iw : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (ηs : P2Vec r) (n : ℕ)
    (ω : EuclideanSpace ℝ (Fin (K n))) :
    oneStepEst (Cw).covData.toExper.sc Iw Tw ηs n ω = dscale_52q (fun a => (ΔA) n a / (Δw) n a)
      (oneStepEst (CA).covData.toExper.sc
        (fun n ω => Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b)
        (fun n ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) n ω) := by
  have hρ0 : ∀ a, (ΔA) n a / (Δw) n a ≠ 0 := fun a =>
    (div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)).ne'
  have hsc := P.working_sc_eq_52q K x σ0sq hσ A hs n (Tw n ω) ηs ω
  exact (congrArg (fun v => Tw n ω + (Iw n ω)⁻¹ *ᵥ v) hsc).trans
    (oneStep_rescale_alg_52q (fun a => (ΔA) n a / (Δw) n a) hρ0 (Iw n ω) (Tw n ω) _)

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (ii): the one-step estimator of the WORKING experiment** (nuisance held at `η* ∈ H'`):
working score field at `(Tₙ,η*)`, a measurable pilot `Tₙ = O_P(1)` under `P⋆` on the working scale, a measurable `Îₙ`
admissible for the working information field at `(Tₙ,η*)` under `P⋆`; then the one-step estimator is measurable and
`Tₙ + Îₙ⁻¹scₙ(Tₙ,η*) − Γₙ⁻¹Zₙ → 0` in `P⋆`-probability (`Γₙ`, `Zₙ` the working family's at `(ϑ₀,η₀)`). Other
hypotheses as `semipar_noisy_onestep_ii_52f`. -/
theorem semipar_noisy_onestep_working_ii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    {D : Set E} (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hjet : P.InfoEpsJet K x σ0sq)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tw : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hTm : ∀ n, Measurable (Tw n))
    (hT : BddP (Pb (CA).covData.toExper (PA).η0) (fun n ω => ‖Tw n ω‖))
    {Iw : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Iw n ω i j)
    (hadm : ∀ i j, ConvP (Pb (CA).covData.toExper (PA).η0)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Iw n ω i j - (Cw).covData.toExper.I n (Tw n ω) ηs i j)) :
    let Xw := (Cw).covData.toExper
    (∀ n, Measurable (fun (ω : EuclideanSpace ℝ (Fin (K n))) => oneStepEst Xw.sc Iw Tw ηs n ω)) ∧
      ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖oneStepEst Xw.sc Iw Tw ηs n ω - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) := by
  intro Xw
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetA := P.augN_jetInfoLower_of_c1_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet'
  have hxD' := hxD
  have hρpos : ∀ n a, 0 < (ΔA) n a / (Δw) n a := fun n a =>
    div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)
  have hρ1 : ∀ a, Tendsto (fun n => (ΔA) n a / (Δw) n a) atTop (𝓝 1) := fun a =>
    P.augN_natΔ_ratio_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet' a
  have hev2 : ∀ᶠ n in atTop, ∀ a, ((ΔA) n a / (Δw) n a)⁻¹ ≤ 2 := eventually_all.2 fun a => by
    have := (hρ1 a).inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ n in atTop, ∀ a, (ΔA) n a / (Δw) n a ≤ 2 :=
    eventually_all.2 fun a => (hρ1 a).eventually (ge_mem_nhds (by norm_num))
  -- the augmented pilot and `Î`
  have hTm' : ∀ n, Measurable (fun ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) := fun n =>
    (continuous_dscale_52q _).measurable.comp (hTm n)
  have hT' : BddP (Pb (CA).covData.toExper (PA).η0)
      (fun n ω => ‖dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)‖) := by
    have hb := AsymptoticStats.BddP.mul (AsymptoticStats.BddP.const (P := Pb (CA).covData.toExper (PA).η0)
      (c := fun _ => (2 : ℝ)) 2 (fun _ => by norm_num)) hT
    refine hb.of_abs_le_ae (hev2.mono fun n hn => ae_of_all _ fun ω => ?_)
    rw [abs_norm, abs_mul, abs_norm, abs_two]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    simp only [dscale_52q, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hρpos n a)]
    exact mul_le_mul (by simpa [abs_of_pos (hρpos n a)] using hn a)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Tw n ω) a) (abs_nonneg _) (by norm_num)
  have hIm' : ∀ n i j, Measurable fun ω => (Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) *
      Iw n ω a b) i j := fun n i j => (hIm n i j).const_mul _
  have hI : ∀ n ω i j, (CA).covData.toExper.I n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω))
      (A.ι (ηs, 0)) i j = (ΔA) n i / (Δw) n i * ((ΔA) n j / (Δw) n j) * (Cw).covData.toExper.I n (Tw n ω) ηs i j :=
    fun n ω i j => by
      rw [P.working_I_eq_52q K x σ0sq hσ A hs n (Tw n ω) ηs i j]
      have h1 := ((PA).natΔ_pos K x σ0sq n i).ne'
      have h2 := ((PA).natΔ_pos K x σ0sq n j).ne'
      have h3 := (P.natΔ_pos K x σ0sq n i).ne'
      have h4 := (P.natΔ_pos K x σ0sq n j).ne'
      field_simp
  have hadm' : ∀ i j, ConvP (Pb (CA).covData.toExper (PA).η0) (fun n ω =>
      (Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b) i j -
        (CA).covData.toExper.I n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) i j) := by
    intro i j
    have hb : AsymptoticStats.BddP (Pb (CA).covData.toExper (PA).η0)
        (fun n _ => (ΔA) n i / (Δw) n i * ((ΔA) n j / (Δw) n j)) :=
      AsymptoticStats.BddP.of_bound 4 ((hev3).mono fun n hn => ae_of_all _ fun _ => by
        rw [abs_le]
        have := mul_le_mul (hn i) (hn j) (hρpos n j).le (by norm_num)
        constructor <;> nlinarith [mul_pos (hρpos n i) (hρpos n j)])
    refine (AsymptoticStats.BddP.mul_convP hb (hadm i j)).of_abs_le fun n ω => le_of_eq ?_
    rw [hI n ω i j]
    simp only [of_apply]
    ring_nf
  have h52 := P.semipar_noisy_onestep_ii_52f K x σ0sq hσ A hs hU hd hγd hK hD hxD hjet hηs hD2c hTm' hT' hIm' hadm'
  have hEigA := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (PA).η0_mem hjetA
  have hres := convP_rescale_52l h52.2.1 (bddP_inv_score_52l (CA).covData hEigA) hρ1
  have hcen := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD' hjet' hjetA
  have heq : ∀ n (ω : EuclideanSpace ℝ (Fin (K n))), oneStepEst Xw.sc Iw Tw ηs n ω =
      dscale_52q (fun a => (ΔA) n a / (Δw) n a) (oneStepEst (CA).covData.toExper.sc
        (fun n ω => Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b)
        (fun n ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) n ω) :=
    fun n ω => P.working_oneStep_eq_52q K x σ0sq hσ A hs Tw Iw ηs n ω
  refine ⟨fun n => ?_, ?_⟩
  · have hm : Measurable (fun (ω : EuclideanSpace ℝ (Fin (K n))) => dscale_52q (fun a => (ΔA) n a / (Δw) n a)
        (oneStepEst (CA).covData.toExper.sc
          (fun n ω => Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b)
          (fun n ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) n ω)) :=
      (continuous_dscale_52q _).measurable.comp (h52.1 n)
    have e : (fun (ω : EuclideanSpace ℝ (Fin (K n))) => oneStepEst Xw.sc Iw Tw ηs n ω) =
        fun ω => dscale_52q (fun a => (ΔA) n a / (Δw) n a) (oneStepEst (CA).covData.toExper.sc
          (fun n ω => Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b)
          (fun n ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) n ω) :=
      funext fun ω => heq n ω
    rw [e]
    exact hm
  · refine AsymptoticStats.ConvP.of_abs_le (AsymptoticStats.ConvP.add hres hcen) fun n ω => ?_
    rw [abs_norm, heq n ω]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω) _).trans ?_
    rw [norm_sub_rev (((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω)]
    exact le_abs_self _

set_option maxHeartbeats 1600000 in
include hσ in
/-- **`thm:semipar`(c), branch (iii): the one-step estimator of the WORKING experiment** (designs without large gaps,
`ass:nlnondeg` at the truth): the conclusion of `semipar_noisy_onestep_working_ii_52q`. -/
theorem semipar_noisy_onestep_working_iii_52q (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) (hQ : QuasiUnifK2 D K x)
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    {ηs : P2Vec r} (hηs : ηs ∈ P.H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tw : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ} (hTm : ∀ n, Measurable (Tw n))
    (hT : BddP (Pb (CA).covData.toExper (PA).η0) (fun n ω => ‖Tw n ω‖))
    {Iw : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hIm : ∀ n i j, Measurable fun ω => Iw n ω i j)
    (hadm : ∀ i j, ConvP (Pb (CA).covData.toExper (PA).η0)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Iw n ω i j - (Cw).covData.toExper.I n (Tw n ω) ηs i j)) :
    let Xw := (Cw).covData.toExper
    (∀ n, Measurable (fun (ω : EuclideanSpace ℝ (Fin (K n))) => oneStepEst Xw.sc Iw Tw ηs n ω)) ∧
      ConvP (Pb (CA).covData.toExper (PA).η0) (fun n (ω : EuclideanSpace ℝ (Fin (K n))) =>
        ‖oneStepEst Xw.sc Iw Tw ηs n ω - (Xw.Γ n P.η0)⁻¹ *ᵥ Xw.Z n P.η0 ω‖) := by
  intro Xw
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' : P.JetInfoLower K x σ0sq := by
    obtain ⟨-, D₂, hDi, Ch, hfill⟩ := hQ
    obtain ⟨a, b, c, e, f⟩ := hnd
    exact P.rawInfo_jet_lower_rep K x σ0sq hσ hd hγd a b c e f hDi hK hfill
  have hjetA := P.augN_jetInfoLower_52f K x σ0sq hσ A hs hd hγd hnd hQ hK
  have hxD := hQ.1
  have hxD' := hQ.1
  have hρpos : ∀ n a, 0 < (ΔA) n a / (Δw) n a := fun n a =>
    div_pos ((PA).natΔ_pos K x σ0sq n a) (P.natΔ_pos K x σ0sq n a)
  have hρ1 : ∀ a, Tendsto (fun n => (ΔA) n a / (Δw) n a) atTop (𝓝 1) := fun a =>
    P.augN_natΔ_ratio_52f K x σ0sq hσ A hs hU hd hγd hD hxD hK hjet' a
  have hev2 : ∀ᶠ n in atTop, ∀ a, ((ΔA) n a / (Δw) n a)⁻¹ ≤ 2 := eventually_all.2 fun a => by
    have := (hρ1 a).inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ n in atTop, ∀ a, (ΔA) n a / (Δw) n a ≤ 2 :=
    eventually_all.2 fun a => (hρ1 a).eventually (ge_mem_nhds (by norm_num))
  -- the augmented pilot and `Î`
  have hTm' : ∀ n, Measurable (fun ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) := fun n =>
    (continuous_dscale_52q _).measurable.comp (hTm n)
  have hT' : BddP (Pb (CA).covData.toExper (PA).η0)
      (fun n ω => ‖dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)‖) := by
    have hb := AsymptoticStats.BddP.mul (AsymptoticStats.BddP.const (P := Pb (CA).covData.toExper (PA).η0)
      (c := fun _ => (2 : ℝ)) 2 (fun _ => by norm_num)) hT
    refine hb.of_abs_le_ae (hev2.mono fun n hn => ae_of_all _ fun ω => ?_)
    rw [abs_norm, abs_mul, abs_norm, abs_two]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    simp only [dscale_52q, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hρpos n a)]
    exact mul_le_mul (by simpa [abs_of_pos (hρpos n a)] using hn a)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Tw n ω) a) (abs_nonneg _) (by norm_num)
  have hIm' : ∀ n i j, Measurable fun ω => (Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) *
      Iw n ω a b) i j := fun n i j => (hIm n i j).const_mul _
  have hI : ∀ n ω i j, (CA).covData.toExper.I n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω))
      (A.ι (ηs, 0)) i j = (ΔA) n i / (Δw) n i * ((ΔA) n j / (Δw) n j) * (Cw).covData.toExper.I n (Tw n ω) ηs i j :=
    fun n ω i j => by
      rw [P.working_I_eq_52q K x σ0sq hσ A hs n (Tw n ω) ηs i j]
      have h1 := ((PA).natΔ_pos K x σ0sq n i).ne'
      have h2 := ((PA).natΔ_pos K x σ0sq n j).ne'
      have h3 := (P.natΔ_pos K x σ0sq n i).ne'
      have h4 := (P.natΔ_pos K x σ0sq n j).ne'
      field_simp
  have hadm' : ∀ i j, ConvP (Pb (CA).covData.toExper (PA).η0) (fun n ω =>
      (Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b) i j -
        (CA).covData.toExper.I n (dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) i j) := by
    intro i j
    have hb : AsymptoticStats.BddP (Pb (CA).covData.toExper (PA).η0)
        (fun n _ => (ΔA) n i / (Δw) n i * ((ΔA) n j / (Δw) n j)) :=
      AsymptoticStats.BddP.of_bound 4 ((hev3).mono fun n hn => ae_of_all _ fun _ => by
        rw [abs_le]
        have := mul_le_mul (hn i) (hn j) (hρpos n j).le (by norm_num)
        constructor <;> nlinarith [mul_pos (hρpos n i) (hρpos n j)])
    refine (AsymptoticStats.BddP.mul_convP hb (hadm i j)).of_abs_le fun n ω => le_of_eq ?_
    rw [hI n ω i j]
    simp only [of_apply]
    ring_nf
  have h52 := P.semipar_noisy_onestep_iii_52f K x σ0sq hσ A hs hU hd hγd hnd hD hQ hK hηs hD2c hTm' hT' hIm' hadm'
  have hEigA := (PA).noisy_eigBdd_eta_IE1_52b K x σ0sq hσ hd hγd hK hjetA hD hxD (PA).η0_mem hjetA
  have hres := convP_rescale_52l h52.2.1 (bddP_inv_score_52l (CA).covData hEigA) hρ1
  have hcen := P.working_centre_52q K x σ0sq hσ A hs hU hd hγd hK hD hxD' hjet' hjetA
  have heq : ∀ n (ω : EuclideanSpace ℝ (Fin (K n))), oneStepEst Xw.sc Iw Tw ηs n ω =
      dscale_52q (fun a => (ΔA) n a / (Δw) n a) (oneStepEst (CA).covData.toExper.sc
        (fun n ω => Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b)
        (fun n ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) n ω) :=
    fun n ω => P.working_oneStep_eq_52q K x σ0sq hσ A hs Tw Iw ηs n ω
  refine ⟨fun n => ?_, ?_⟩
  · have hm : Measurable (fun (ω : EuclideanSpace ℝ (Fin (K n))) => dscale_52q (fun a => (ΔA) n a / (Δw) n a)
        (oneStepEst (CA).covData.toExper.sc
          (fun n ω => Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b)
          (fun n ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) n ω)) :=
      (continuous_dscale_52q _).measurable.comp (h52.1 n)
    have e : (fun (ω : EuclideanSpace ℝ (Fin (K n))) => oneStepEst Xw.sc Iw Tw ηs n ω) =
        fun ω => dscale_52q (fun a => (ΔA) n a / (Δw) n a) (oneStepEst (CA).covData.toExper.sc
          (fun n ω => Matrix.of fun a b => (ΔA) n a / (Δw) n a * ((ΔA) n b / (Δw) n b) * Iw n ω a b)
          (fun n ω => dscale_52q (fun a => ((ΔA) n a / (Δw) n a)⁻¹) (Tw n ω)) (A.ι (ηs, 0)) n ω) :=
      funext fun ω => heq n ω
    rw [e]
    exact hm
  · refine AsymptoticStats.ConvP.of_abs_le (AsymptoticStats.ConvP.add hres hcen) fun n ω => ?_
    rw [abs_norm, heq n ω]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω) _).trans ?_
    rw [norm_sub_rev (((CA).covData.toExper.Γ n (PA).η0)⁻¹ *ᵥ (CA).covData.toExper.Z n (PA).η0 ω)]
    exact le_abs_self _

end P1ScoreFamily

end

end MLEJets.Bridge
