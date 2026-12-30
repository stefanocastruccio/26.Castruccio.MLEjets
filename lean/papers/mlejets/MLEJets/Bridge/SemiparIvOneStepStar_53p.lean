import MLEJets.Bridge.SemiparIvOneStep_53l
import MLEJets.Bridge.NlBetaNoisyStar_52m
import MLEJets.Bridge.NlBetaNoisyStabNatEv_52u

/-!
# `thm:semipar` branch (iv)(c): the one-step estimator with the nuisance fixed at ANY `η* ∈ H`

Paper: supp/semipar.tex (c): "…, the one-step estimator, …". `thm:efficiency`(b) defines the one-step estimator
with the nuisance fixed at any `η*`. Review 53l, defect D1, one-step part: the one-step was only stated
with the nuisance held at the true `η₀`.

Route. thm:lk-main(b) with the nuisance held at `η*` needs only local hypotheses at `(ϑ₀,η*)` and (c1)–(c3) at
`η*`; the far region is not involved.

* `nlbeta_onestep_core_53p`: `nlbeta_onestep_gen_53l` with the package `NlBetaAss_52m` replaced by the local
  ingredients its proof uses. These are `QuNearF`, `QuNearF2`, `Θ'` open around `ϑ₀`, and the `C²` property of
  `ϑ ↦ log f_{ϑ,η₀}` on `Θ'`.
* `rebase_*_53p`: the family rebased at `η*` (`NlBetaAss_52m.rebaseFam_52m`), taken with the SAME norming `Δ`, has
  the same laws, scores, informations and `Γₙ(η)` as the original family. Only its reference nuisance changes.
* `V3Orders_of_f0_le_53p`: the (V3) orders transfer along `f₀' ≤ λf₀`. For the rebased family `λ = e^{B_H}`.
* **`nlbeta_onestep_star_53p`**: `prop:nlbeta`(b), one-step part, with the nuisance held at ANY `η* ∈ H`, for a
  general `NlBetaFamily` under `NlBetaAss_52m` and `ass:infoeps`. Every one-step estimator
  `Tₙ = ũₙ + Î⁻¹scₙ(ũₙ,η*)` (pilot `O_P(1)` under `P₀`, `Î` admissible for `Iₙ(ũₙ,η*)` under `P₀`, all stage
  statistics) satisfies `Tₙ = Γₙ⁻¹Zₙ + o_P(1)` under `P₀ = P_{ϑ₀,η₀}`. Proof:
  1. the rebased core gives the expansion under `P_{ϑ₀,η*}` around `Γₙ(η*)⁻¹Zₙ(η*)`;
  2. contiguity (c3) moves it to `P₀`;
  3. `P2Model.expand_of_rebased` with (c1), (c2) at `η*` (`nlbeta_stab_eta_nat_ev_52u`) recentres it at
     `Γₙ⁻¹Zₙ`.
* **`semipar_iv_onestep_star_J_53p`** / **`semipar_iv_onestep_star_53p`**: the one-step of the WORKING family with
  the nuisance held at `η* ∈ H`, under the truth `f_⋆`. Pilot `O_P(1)` and `Î` admissible for the working
  `Iₙ(ũₙ,η*)` UNDER `f_⋆`. Conclusions:
  * `Tₙ = Γₙ⁻¹Zₙ + o_P(1)` and `Tₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)` under `f_⋆`;
  * the limit law `Tₙ ⇒ N(0,Γ⁻¹)` under `f_⋆` along every subsequence on which the working `Γₙ → Γ ≻ 0`
    (review m4).

  With `η* = η₀` this contains `semipar_iv_onestep_53l`.

`IsOneStep` keeps the guard "`ũₙ ∈ 𝒰ₙ` and `det Î ≠ 0`, else `Tₙ = ũₙ`" (review m5). The guard fails with
probability tending to zero and does not change the asymptotics; the paper's estimator has no such guard.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy ProbabilityTheory
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox ConvP BddP)
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)
open scoped ENNReal Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

set_option maxHeartbeats 3200000 in
/-- **The one-step core** (`nlbeta_onestep_gen_53l` from its local ingredients): `QuNearF`, `QuNearF2` on
`Θ' × H`, `Θ'` open around `ϑ₀`, `C²` of `ϑ ↦ log f_{ϑ,η₀}` on `Θ'`, a norming with the rates, the noise rate, the
(V3) orders and eigenvalue bounds of `Γₙ(η₀)`. Every one-step estimator at `η₀` with an `O_P(1)` pilot and an
admissible `Î` expands efficiently under `P_{ϑ₀,η₀}`. -/
theorem nlbeta_onestep_core_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ' : Set (Fin q → ℝ)} {H : Set (P2Vec r)} {γ : Fin q → ℝ} {C R BH : ℝ}
    (hN : P.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R (C + Real.log 2) BH)
    (hN2 : P.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) (C + Real.log 2) D2ℓ)
    (hO : IsOpen Θ') (hϑ : P.ϑ0 ∈ Θ')
    (hD2 : ∀ θ ∈ Θ', ∀ ω a, HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single a 1)) (D2ℓ θ P.η0 ω a) θ)
    (hD2c : ∀ ω a, ContinuousOn (fun θ => D2ℓ θ P.η0 ω a) Θ')
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hβL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {Cnz : ℝ} (hnz : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cnz) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (hω : P.V3Orders_53l L K σ0sq γ Δ)
    (A : P2Atoms (q + 1) r K) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) {cE CE : ℝ} (hcE : 0 < cE)
    (hEig : ∀ᶠ n in atTop, P2EigIn (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Γn n P.η0) cE CE)
    (calU : ℕ → Set (P2Vec (q + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (hut : P2OP (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).QM P.η0) ut)
    (hadm : ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).AdmissibleI P.η0 ut Ihat)
    (hT : ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).IsOneStep P.η0 calU ut Ihat T) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Expand T P.η0 := by
  set C' := P.noisyCov L K xd Δ hΔ σ0sq hσ with hC'
  have hc := C'.isCovModel A
  obtain ⟨hLt, -, -, -⟩ := trunc_natural_52m P.dim_lt hLn hK
  obtain ⟨hbΔ, hbt⟩ := P.band_props_52m L Δ hLt hβL
  have hwm : ∀ j, Measurable (fun ω : EuclideanSpace ℝ (Fin d) => GaussianLean.R1.wP (γ j) ω) := fun j => by
    unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _
  obtain ⟨hint2, hint4, hL2, hL4⟩ := P.V3ev_of_orders_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd
    Δ hΔ σ0sq hσ 1 1 hD hxD hwm (fun j ω => wP_nonneg _ ω) hω hnz
  obtain ⟨ρ, hρ, hΘρ⟩ := Metric.isOpen_iff.1 hO P.ϑ0 hϑ
  set Cs := max (CsN R (C + Real.log 2) BH) 1 with hCsdef
  have hloc := P.noisyRepB_localM_ev_52u D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hN hN2 hwm (fun n => le_max_right _ _)
    one_pos le_rfl hρ hΘρ hΔ0 hβL hbΔ hbt hint4 hL2 hL4
  have hreg := P.noisyRepB_regL4_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ
    (fun n => max (2 * 2 / L n) 0) 1 Cs hwm hint2 hint4
  set Rg := P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ 1 Cs with hRg
  have hdv : hc.cov.IsDeriv := C'.covData_isDeriv
  have hW : Rg.WhitensAt hc.cov.Sig _ :=
    L2Rep.whitensAt_of_whitensCov (P.noisyRepM_whitens L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq)
      (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
      (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m (fun j => GaussianLean.R1.wP (γ j)) L
        (fun n => max (2 * 2 / L n) 0) σ0sq 1 n a z)))
  have hη : NuisCondEigen hc.cov Rg.η₀ := L2Rep.nuisCondEigen_base_L4 hdv hW rfl hloc hreg
  have hc1 : ∀ i j, Tendsto (fun n => hc.cov.info n Rg.η₀ i j - hc.cov.info n hc.cov.η₀ i j) atTop (𝓝 0) :=
    fun i j => tendsto_const_nhds.congr fun n => (sub_self (hc.cov.info n hc.cov.η₀ i j)).symm
  have hC2 := fun T => P.repG_hC2_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd Δ hΔ σ0sq hσ 1 Cs
    hO hϑ hD2 hD2c hΔ0 hβL T
  have hDeq : p2CovD (C'.toModel A) (fun n u => C'.Sig n u C'.η0) (fun n b => C'.dSig n C'.η0 b) =
      fun n b => hc.cov.Dw n hc.cov.η₀ b := by
    funext n b
    simp only [p2CovD, CovData.Dw, CovData.wh]
    show C'.Δ n b • (invSqrt (C'.Sig n 0 C'.η0) * C'.dSig n C'.η0 b * (invSqrt (C'.Sig n 0 C'.η0))ᵀ) =
      invSqrt (C'.Sig n (WithLp.toLp 2 0) C'.η0) * (C'.Δ n b • C'.dSig n C'.η0 b) *
        (invSqrt (C'.Sig n (WithLp.toLp 2 0) C'.η0))ᵀ
    rw [WithLp.toLp_zero, Matrix.mul_smul, Matrix.smul_mul]
  have hscore := P2Model.ScoreCubeWithin.unifScoreApprox hc.toP2IsCovAt.isGaussian
    (p2ScoreCubeWithin_of_exper hc hDeq
      (L2Rep.scoreUnifHS_L4 hc.cov.isCovExper_toExper hdv hW hloc hreg hC2 hη hc1).toWithin)
  have hinfo := hc.infoUnif_of_l2Rep_L4 hdv hW rfl hloc hreg
  exact P2Model.p2_expand_oneStep_of_unif hc.toP2IsCovAt.isGaussian hcE hEig hscore hinfo hballs hut hadm hT

/-! ### The (V3) orders along `f₀' ≤ λf₀` -/

include hσ in
/-- **The (V3) orders transfer to a family with the same envelopes and `f₀' ≤ λf₀`**, `λ ≥ 1` (the proof of
`aug_V3Orders_53l` with a general second family). -/
theorem V3Orders_of_f0_le_53p (Q : NlBetaFamily q r d) (γ : Fin q → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ)
    (henv : Q.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) =
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0))
    {lam : ℝ} (hl : 1 ≤ lam) (hfle : ∀ ω, Q.f0 ω ≤ lam * P.f0 ω)
    (hω : P.V3Orders_53l L K σ0sq γ Δ) : Q.V3Orders_53l L K σ0sq γ Δ := by
  have hf : ∀ ω, 0 ≤ Q.f0 ω ∧ Q.f0 ω ≤ lam * P.f0 ω := fun ω =>
    ⟨(Real.exp_pos (Q.ℓ Q.ϑ0 Q.η0 ω)).le, hfle ω⟩
  have hm : ∀ (C₀ : ℝ), 0 ≤ C₀ → ∀ (n : ℕ) ω, 0 ≤ min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq) ∧
      min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq) ≤ lam * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) :=
    fun C₀ hC₀ n ω => by
      have hσ' := hσ
      have hx0 : 0 ≤ (K n : ℝ) * P.f0 ω / σ0sq := by
        have := (Real.exp_pos (P.ℓ P.ϑ0 P.η0 ω)).le; unfold f0; positivity
      refine ⟨le_min hC₀ (by have := (hf ω).1; positivity), ?_⟩
      refine le_trans (min_le_min_left _ ?_) (min_mul_le_53l hC₀ hl hx0)
      rw [mul_div_assoc', mul_left_comm]
      gcongr
      exact (hf ω).2
  have hFm : ∀ n a, Measurable (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a) := fun n a => by
    unfold envF_52m
    by_cases h : a = Fin.last q
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]
      exact (P.measurable_menvC _ (fun j => by
        unfold GaussianLean.R1.wP; exact (measurable_const.add measurable_norm).pow_const _) L n _).mul
        ((measurable_const.add measurable_norm).pow_const _)
  have hmm : ∀ (C₀ : ℝ) (n : ℕ), Measurable fun ω => min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq) := fun C₀ n =>
    measurable_const.min ((measurable_const.mul Q.f0_meas).div_const _)
  unfold V3Orders_53l
  rw [henv]
  intro C₀ hC₀
  obtain ⟨hint, ⟨C', hC'⟩, hlim⟩ := hω C₀ hC₀
  have hdom : ∀ (k : ℕ), Even k → ∀ n a ω,
      0 ≤ P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq) ∧
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq) ≤
      lam * (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := fun k hk n a ω => by
    have he := hk.pow_nonneg (P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
      (fun n => max (2 * 2 / L n) 0) n a ω)
    obtain ⟨m1, m2⟩ := hm C₀ hC₀ n ω
    refine ⟨mul_nonneg he m1, ?_⟩
    calc _ ≤ P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
          (lam * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := mul_le_mul_of_nonneg_left m2 he
      _ = _ := by ring
  have hintA : ∀ (k : ℕ), Even k → ∀ n a, Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) → Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq)) := fun k hk n a hI =>
    (hI.const_mul lam).mono' (((hFm n a).pow_const k).mul (hmm C₀ n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hdom k hk n a ω).1]; exact (hdom k hk n a ω).2)
  have hintle : ∀ (k : ℕ), Even k → ∀ n a, Integrable (fun ω =>
      P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) →
      0 ≤ ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq) ∧
      ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * Q.f0 ω / σ0sq) ≤
      lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L (fun n => max (2 * 2 / L n) 0) n a ω ^ k *
        min C₀ ((K n : ℝ) * P.f0 ω / σ0sq) := fun k hk n a hI => by
    refine ⟨integral_nonneg fun ω => (hdom k hk n a ω).1, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono (hintA k hk n a hI) (hI.const_mul lam) fun ω => (hdom k hk n a ω).2
  refine ⟨hint.mono fun n hn a => ⟨hintA 2 even_two n a (hn a).1, hintA 4 (by decide) n a (hn a).2⟩,
    ⟨lam * C', ?_⟩, fun a => ?_⟩
  · filter_upwards [hC', hint] with n hn hi a
    obtain ⟨i1, i2⟩ := hintle 2 even_two n a (hi a).1
    calc Δ n a ^ 2 * ∫ ω, _ ≤ Δ n a ^ 2 * (lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
          (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) :=
          mul_le_mul_of_nonneg_left i2 (sq_nonneg _)
      _ = lam * (Δ n a ^ 2 * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
          (fun n => max (2 * 2 / L n) 0) n a ω ^ 2 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) := by ring
      _ ≤ lam * C' := mul_le_mul_of_nonneg_left (hn a) (by linarith)
  · have h0 := (hlim a).const_mul lam
    rw [mul_zero] at h0
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [hint] with n hi
      exact mul_nonneg (by positivity) (hintle 4 (by decide) n a (hi a).2).1
    · filter_upwards [hint] with n hi
      obtain ⟨i1, i2⟩ := hintle 4 (by decide) n a (hi a).2
      calc Δ n a ^ 4 * ∫ ω, _ ≤ Δ n a ^ 4 * (lam * ∫ ω, P.envF_52m (fun j => GaussianLean.R1.wP (γ j)) L
            (fun n => max (2 * 2 / L n) 0) n a ω ^ 4 * min C₀ ((K n : ℝ) * P.f0 ω / σ0sq)) :=
            mul_le_mul_of_nonneg_left i2 (by positivity)
        _ = _ := by ring

/-! ### The family rebased at `η*`, same norming: same laws, scores, informations -/

section Rebase

variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (ηs : P2Vec r) (hηs' : ηs ∈ H')
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)

lemma rebase_deriv_53p (n : ℕ) (v : P2Vec (q + 1)) (e : P2Vec r) (a : Fin (q + 1))
    (y : EuclideanSpace ℝ (Fin (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq
      hσ).toGauss.N n))) :
    deriv (fun t : ℝ => ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (v + t • EuclideanSpace.single a 1) e y) 0 =
    deriv (fun t : ℝ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (v + t • EuclideanSpace.single a 1) e y) 0 := by
  simp only [P2GaussCovData.logLikY]
  rw [deriv_sub_const, deriv_sub_const]
  rfl

lemma rebase_score_53p (A : P2Atoms (q + 1) r K) (n : ℕ) (u : P2Vec (q + 1)) (e : P2Vec r)
    (ω : ∀ n, Fin (K n) → ℝ) :
    (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).score n u e ω =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).score n u e ω := by
  show WithLp.toLp 2 (fun a => deriv (fun t : ℝ => ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ
      σ0sq hσ).toGauss.logLikY n (u + t • EuclideanSpace.single a 1) e (WithLp.toLp 2 (ω n))) 0) =
    WithLp.toLp 2 (fun a => deriv (fun t : ℝ => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.logLikY
      n (u + t • EuclideanSpace.single a 1) e (WithLp.toLp 2 (ω n))) 0)
  simp only [rebase_deriv_53p]
  rfl

lemma rebase_infoU_53p (n : ℕ) (u : P2Vec (q + 1)) (e : P2Vec r) :
    ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.infoU n u e =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.infoU n u e := by
  ext a b
  simp only [P2GaussCovData.infoU, Matrix.of_apply, rebase_deriv_53p]
  rfl

lemma rebase_Info_53p (A : P2Atoms (q + 1) r K) (n : ℕ) (u : P2Vec (q + 1)) (e : P2Vec r) :
    (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n u e =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n u e := by
  show Matrix.of (fun a b => ((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq
      hσ).toGauss.infoU n u e a b / (Δ n a * Δ n b)) =
    Matrix.of (fun a b => (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss.infoU n u e a b / (Δ n a * Δ n b))
  rw [P.rebase_infoU_53p L K xd σ0sq hσ h ηs hηs' Δ hΔ n u e]

lemma rebase_Γn_53p (A : P2Atoms (q + 1) r K) (n : ℕ) (e : P2Vec r) :
    (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Γn n e =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Γn n e := by
  unfold P2Model.Γn
  exact congrArg _ (P.rebase_Info_53p L K xd σ0sq hσ h ηs hηs' Δ hΔ A n 0 e)

lemma rebase_QM_53p (A : P2Atoms (q + 1) r K) (e : P2Vec r) :
    (((NlBetaAss_52m.rebaseFam_52m P h ηs hηs').noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).QM e =
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).QM e := rfl

end Rebase

set_option maxHeartbeats 3200000 in
/-- **`prop:nlbeta`(b), one-step part, with the nuisance held at ANY `η* ∈ H`, general `NlBetaFamily`** (natural
norming, `Lₙ = log N_n`, `ass:infoeps`): every one-step estimator `Tₙ = ũₙ + Î⁻¹scₙ(ũₙ,η*)` whose pilot is
`O_P(1)` under `P₀` and whose `Î` is admissible for `Iₙ(ũₙ,η*)` under `P₀`, all three computed from the stage
data, is efficient under `P₀`: `Tₙ = Γₙ⁻¹Zₙ + o_P(1)` (`Expand T η₀`). -/
theorem nlbeta_onestep_star_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D) (ηs : P2Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P2Vec (q + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (huts : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat ut)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Ihat)
    (hTs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat T)
    (hut : P2OP (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).QM
      P.η0) ut)
    (hadm : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).AdmissibleI
      ηs ut Ihat)
    (hT : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).IsOneStep
      ηs calU ut Ihat T) :
    ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Expand T P.η0 := by
  set Δ := P.natΔ L K xd σ0sq with hΔdef
  have hΔp : ∀ n a, 0 < Δ n a := P.natΔ_pos L K xd σ0sq
  set Dg := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toGauss with hDg
  set M := (P.noisyCov L K xd Δ hΔp σ0sq hσ).toModel A with hM
  have hηs' : ηs ∈ H' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.sub hηs
  set Ps := NlBetaAss_52m.rebaseFam_52m P h ηs hηs' with hPs
  set Ms := (Ps.noisyCov L K xd Δ hΔp σ0sq hσ).toModel A with hMs
  -- rates, orders, eigenvalues
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  have hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  -- (c1)–(c3) at `η*`
  obtain ⟨hΓs, hZs0, hcon, -⟩ := P.nlbeta_stab_eta_nat_ev_52u D2ℓ L K xd σ0sq hσ h hLn hK A hd hD hxD one_pos
    hΔj hβL hω hηs
  -- the rebased family: local ingredients
  obtain ⟨R, BH, hN⟩ := h.quNearF_52m
  have hNs : Ps.QuNearF Θ' H (fun j => GaussianLean.R1.wP (γ j)) R (C + Real.log 2) (2 * BH) :=
    P.rebase_quNearF_52m ηs h.c_pos _ _ _ hN hηs
  have hN2 := h.quNearF2log_52m
  have hN2s : Ps.QuNearF2 Θ' H (fun j => GaussianLean.R1.wP (γ j)) (C + Real.log 2) D2ℓ := ⟨hN2.D2, hN2.F2⟩
  have hBH : 0 ≤ BH := by
    have := hN.nuis P.η0 hN.η0mem 0
    simpa using this
  have hωs : Ps.V3Orders_53l L K σ0sq γ Δ :=
    P.V3Orders_of_f0_le_53p L K σ0sq hσ Ps γ Δ rfl (Real.one_le_exp hBH) (fun ω => by
      have h1 := (abs_le.1 (hN.nuis ηs hηs ω)).2
      show Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ Real.exp BH * Real.exp (P.ℓ P.ϑ0 P.η0 ω)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)) hω
  -- the models agree
  have eΓ : ∀ n e, Ms.Γn n e = M.Γn n e := fun n e => P.rebase_Γn_53p L K xd σ0sq hσ h ηs hηs' Δ hΔp A n e
  have eZ : ∀ n e (ω : ∀ n, Fin (K n) → ℝ), Ms.Z n e ω = M.Z n e ω := fun n e ω =>
    P.rebase_score_53p L K xd σ0sq hσ h ηs hηs' Δ hΔp A n 0 e ω
  have eQ : ∀ e, Ms.QM e = M.QM e := fun e => rfl
  -- eigenvalues of `Γₙ(η*)`
  have hop : Tendsto (fun n => ‖P2act (M.Γn n ηs - M.Γn n M.η0)‖) atTop (𝓝 0) := by
    have h1 := ((continuous_P2act (q + 1)).tendsto 0).comp hΓs
    have h0 : P2act (0 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = 0 := by
      unfold P2act; exact map_zero _
    rw [Function.comp_def, h0] at h1
    have h2 := (continuous_norm.tendsto _).comp h1
    rw [norm_zero] at h2
    exact h2
  have hsmall : ∀ᶠ n in atTop, ‖P2act (M.Γn n ηs - M.Γn n M.η0)‖ ≤ cE / 2 :=
    (tendsto_order.1 hop).2 _ (by linarith) |>.mono fun n hn => hn.le
  have hEigS : ∀ᶠ n in atTop, P2EigIn (Ms.Γn n Ps.η0) (cE / 2) (((q + 1 : ℕ) : ℝ) + cE / 2) := by
    filter_upwards [hEig A, hsmall] with n hE0 hs
    have h' := P2EigIn_of_near hE0 hs
    have e : cE - cE / 2 = cE / 2 := by ring
    rw [e] at h'
    show P2EigIn (Ms.Γn n ηs) _ _
    rw [eΓ]
    exact h'
  -- the hypotheses under `P_{ϑ₀,η*}`
  have hutS : P2OP (Ms.QM Ps.η0) ut := Dg.op_stage_transfer_53l A hcon.2 huts hut
  have hadmS : Ms.AdmissibleI Ps.η0 ut Ihat := by
    intro i j
    have := Dg.tim_stage_transfer_53l A hcon.2 (X := fun n ω => P2norm (Δ n) (Ihat n ω - M.Info n (ut n ω) ηs) i j)
      (fun n ω ω' hω => by
        show P2norm (Δ n) (Ihat n ω - M.Info n (ut n ω) ηs) i j =
          P2norm (Δ n) (Ihat n ω' - M.Info n (ut n ω') ηs) i j
        rw [hIs n ω ω' hω, huts n ω ω' hω]) (hadm i j)
    refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
    show P2norm (Δ n) (Ihat n ω - M.Info n (ut n ω) ηs) i j =
      P2norm (Δ n) (Ihat n ω - Ms.Info n (ut n ω) ηs) i j
    rw [P.rebase_Info_53p L K xd σ0sq hσ h ηs hηs' Δ hΔp A]
  have hTS : Ms.IsOneStep Ps.η0 calU ut Ihat T := by
    intro n ω
    refine (hT n ω).trans ?_
    have e := P.rebase_score_53p L K xd σ0sq hσ h ηs hηs' Δ hΔp A n (ut n ω) ηs ω
    split_ifs <;> first
      | exact congrArg (fun z => ut n ω + P2act (P2norm (M.Δ n) (Ihat n ω))⁻¹ z) e.symm
      | rfl
  -- the core for the rebased family
  have hExpS : Ms.Expand T Ps.η0 :=
    Ps.nlbeta_onestep_core_53p L K xd σ0sq hσ D2ℓ hNs hN2s h.isOpen' h.ϑ0_mem_52m
      (fun θ hθ ω a => h.D2 θ hθ ηs hηs' ω a) (fun ω a => h.D2cont ηs hηs' ω a) hLn hK Δ hΔp hΔ0 hβL hnz hωs
      A hD hxD (by linarith : (0 : ℝ) < cE / 2) hEigS calU hballs ut Ihat T hutS hadmS hTS
  -- the residual `Tₙ − Γₙ(η*)⁻¹Zₙ(η*)` is `o_P(1)` under `P_{ϑ₀,η*}`, then under `P₀`
  have hR1 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM ηs)
      (fun n ω => ‖T n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω)‖) := by
    have h1 : TendstoInMeasure (M.QM ηs) (fun n ω => T n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω)) atTop 0 := by
      refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) hExpS
      show T n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω) = T n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω)
      rw [eΓ]
      exact congrArg (fun z => T n ω - P2act (M.Γn n ηs)⁻¹ z) (eZ n ηs ω)
    exact (tendstoInMeasure_zero_iff_convP_norm _ _).1 h1
  have hR : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => ‖T n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω)‖) := by
    have hZst := Dg.isStageStat_score A (fun _ => 0) ηs
    exact Dg.convP_stage_transfer' A hcon.1
      (X := fun n ω => ‖T n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω)‖)
      (fun n ω ω' hω => by
        show ‖T n ω - P2act (M.Γn n ηs)⁻¹ (M.score n 0 ηs ω)‖ =
          ‖T n ω' - P2act (M.Γn n ηs)⁻¹ (M.score n 0 ηs ω')‖
        rw [hTs n ω ω' hω]
        exact congrArg (fun z => ‖T n ω' - P2act (M.Γn n ηs)⁻¹ z‖) (hZst n ω ω' hω)) hR1
  -- recentring at `Γₙ⁻¹Zₙ` (`expand_of_rebased` with `ρ ≡ 1`)
  have hG : M.IsGaussian _ _ _ := (P2GaussCovData.isCovAt_toModel Dg _).isGaussian
  have hBinf := hG.bddP_Z (C := ((q + 1 : ℕ) : ℝ))
    ((hEig A).mono fun n hn b => MLEJets.NlBetaW.diag_le_of_P2EigIn' hn b)
  have hB0 : BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖M.Z n M.η0 ω‖) := by
    refine ((BddP.const (P := fun _ => M.QM M.η0) (c := fun _ => Real.sqrt ((q + 1 : ℕ) : ℝ))
      (Real.sqrt ((q + 1 : ℕ) : ℝ)) (fun n => le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _)))).mul hBinf).of_abs_le
      fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    exact MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp (M.Z n M.η0 ω)
  refine MLEJets.Bridge.P2Model.expand_of_rebased M hcE (hEig A) hΓs hZs0 hB0 zero_le_one
    (ρ := fun _ _ => 1) (Eventually.of_forall fun n b => le_rfl) hR (fun n ω => ?_)
  ext b
  simp [P2act_apply, Matrix.one_apply]

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ')

set_option maxHeartbeats 3200000 in
/-- **`thm:semipar`(iv)(c), the one-step estimator of the WORKING family with the nuisance held at ANY `η* ∈ H`,
under `f_⋆`, general jets**. Working score, information and natural norming. The pilot `ũₙ` is `O_P(1)` and `Î` is
admissible for the working `Iₙ(ũₙ,η*)` UNDER THE TRUTH `f_⋆`. `ũₙ`, `Î`, `Tₙ` are computed from the stage data.
Then, under `f_⋆`:
1. `Tₙ = Γₙ⁻¹Zₙ + o_P(1)` (working `Γₙ`, `Zₙ` at `η₀`);
2. `Tₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)`;
3. for measurable `Tₙ`, `Tₙ ⇒ N(0,Γ⁻¹)` along every subsequence on which the working `Γₙ → Γ ≻ 0`.

Inputs: the working package, `ass:infoeps` of the working family, the gradient bound of `h_⋆`, locations in a
bounded set. -/
theorem semipar_iv_onestep_star_J_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (ηs : P2Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P2Vec (q + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (huts : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat ut)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Ihat)
    (hTs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat T)
    (hut : P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)) ut)
    (hadm : ∀ i j, TendstoInMeasure
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n)
        (Ihat n ω - ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Info n
          (ut n ω) ηs) i j) atTop 0)
    (hT : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsOneStep
      ηs calU ut Ihat T) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => T n ω -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => T n ω -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 ∧
    ((∀ n, AEMeasurable (T n)
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k => T (φ k)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹)) := by
  set Ma := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
    A0 with hMa
  set Mw := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw with hMw
  set Dg := ((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss
    with hDg
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, cE, hcE, hEig⟩ := P.nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd) (σ0sq := σ0sq)
    (hσ := hσ) hd γ hγj hLn hK hIE
  have hω := P.hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd) hd γ hγj hLn hK hIE
  have hnz := P.natΔ_noise L K xd σ0sq hσ hd hD hxD Aw hK
  have hΔ0 : ∀ a, Tendsto (fun n => P.natΔ L K xd σ0sq n a) atTop (𝓝 0) := by
    intro a
    induction a using Fin.lastCases with
    | last => exact hnz.2
    | cast i => exact hΔj i
  have hγ' : (d : ℝ) < 2 * γ' := by obtain ⟨Cη, RH, hn⟩ := h.nuis; exact hn.gt
  have hcon := P.augW_mutContig_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 hγ' hD hxD
  have eQ : Mw.QM P.η0 = Ma.QM (augJ P.η0 0) :=
    (P.augW_QM_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A0 Aw P.η0).symm
  -- the pilot and `Î` under the working truth
  have hutw : P2OP (Mw.QM P.η0) ut := by
    rw [eQ]; exact Dg.op_stage_transfer_53l A0 hcon.1 huts hut
  have hadmw : Mw.AdmissibleI ηs ut Ihat := by
    intro i j
    rw [show Mw.QM Mw.η0 = Ma.QM (augJ P.η0 0) from eQ]
    refine Dg.tim_stage_transfer_53l A0 hcon.1 (fun n ω ω' hω => ?_) (hadm i j)
    show P2norm (P.natΔ L K xd σ0sq n) (Ihat n ω - Mw.Info n (ut n ω) ηs) i j =
      P2norm (P.natΔ L K xd σ0sq n) (Ihat n ω' - Mw.Info n (ut n ω') ηs) i j
    rw [hIs n ω ω' hω, huts n ω ω' hω]
  have hExp := P.nlbeta_onestep_star_53p L K xd σ0sq hσ D2ℓ h hLn hK hIE Aw hd hD hxD ηs hηs calU hballs ut Ihat T
    huts hIs hTs hutw hadmw hT
  -- transfer of the expansion to `f_⋆`
  have h1 : TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => T n ω - P2act (Mw.Γn n P.η0)⁻¹ (Mw.Z n P.η0 ω)) atTop 0 := by
    unfold P2Model.Expand at hExp
    rw [tendstoInMeasure_zero_iff_convP_norm] at hExp
    have hZ0 := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.isStageStat_score
      Aw (fun _ => 0) P.η0
    rw [eQ] at hExp
    refine (tendstoInMeasure_zero_iff_convP_norm _ _).2 ?_
    exact Dg.convP_stage_transfer' A0 hcon.2
      (X := fun n ω => ‖T n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.Z n Mw.η0 ω)‖)
      (fun n ω ω' hω => by
        show ‖T n ω - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.score n 0 P.η0 ω)‖ =
          ‖T n ω' - P2act (Mw.Γn n Mw.η0)⁻¹ (Mw.score n 0 P.η0 ω')‖
        rw [hTs n ω ω' hω]
        exact congrArg (fun z => ‖T n ω' - P2act (Mw.Γn n Mw.η0)⁻¹ z‖) (hZ0 n ω ω' hω)) hExp
  have hSt := P.augW_stab_53l L K xd hs hγ σ0sq hσ D2ℓ h hCg hg hLn hK hIE A0 hd hD hxD
  have h2 := P.star_of_working_53l hs hγ L K xd σ0sq hσ A0 Aw T hSt hcE (hEig Aw) h1
  refine ⟨h1, h2, fun hmeas φ Γ hφ hΓ hΓpd => ?_⟩
  have hωa := P.aug_V3Orders_53l L K σ0sq hσ hs hγ 1 ⟨zero_le_one, le_rfl⟩ γ (P.natΔ L K xd σ0sq) hω
  have hA1 := NlBetaAss_52m.aug_53l P hs hγ 1 ⟨zero_le_one, le_rfl⟩ h hCg hg
  have hLAN := (P.aug_52o hs hγ 1 ⟨zero_le_one, le_rfl⟩).nlbeta_lan_gen_53l L K xd σ0sq hσ (augD2ℓ_52o D2ℓ) hA1
    hLn hK (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) hΔ0 hβL hnz hωa A0 hD hxD
  exact P.law_of_star_53l L K xd σ0sq hσ hs hγ A0 Aw T hSt hLAN h2 hmeas φ Γ hφ hΓ hΓpd

/-- **`thm:semipar`(iv)(c), the one-step estimator with the nuisance held at ANY `η* ∈ H`, under `f_⋆`, `(τ,β)`
jets**: as `semipar_iv_onestep_star_J_53p`, with `ass:infoeps` of the working family derived (quasi-uniform
design). -/
theorem semipar_iv_onestep_star_53p
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (A0 : P2Atoms (q + 1) (r + 1) K) (Aw : P2Atoms (q + 1) r K) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m)
    (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2) (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ))))
    (ηs : P2Vec r) (hηs : ηs ∈ H)
    (calU : ℕ → Set (P2Vec (q + 1)))
    (hballs : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (q + 1)) T ⊆ calU n)
    (ut : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (Ihat : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (T : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1))
    (huts : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat ut)
    (hIs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat Ihat)
    (hTs : (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat T)
    (hut : P2OP (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)) ut)
    (hadm : ∀ i j, TendstoInMeasure
      (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => P2norm (P.natΔ L K xd σ0sq n)
        (Ihat n ω - ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Info n
          (ut n ω) ηs) i j) atTop 0)
    (hT : ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).IsOneStep
      ηs calU ut Ihat T) :
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (fun n ω => T n ω -
          P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
            P.η0)⁻¹
          (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Z n P.η0 ω))
        atTop 0 ∧
    TendstoInMeasure (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
      (fun n ω => T n ω -
        P2act (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel Aw).Γn n
          P.η0)⁻¹
        ((((P.augW_53l hs hγ).noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
          A0).Z n (augJ P.η0 1) ω)) atTop 0 ∧
    ((∀ n, AEMeasurable (T n)
        (P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))) →
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
      Tendsto (fun k => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        Aw).Γn (φ k) P.η0) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k => T (φ k)) atTop id
        (fun _ => P.starLaw_53l hs hγ L K xd σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq))
        (multivariateGaussian 0 Γ⁻¹)) :=
  P.semipar_iv_onestep_star_J_53p L K xd σ0sq hσ hs hγ D2ℓ h hCg hg hLn hK
    (NlBetaAss_52m.infoEps_TB_53l P L K xd D2ℓ σ0sq hσ h hF3 h2 hLn hK Aw hd hD hxD hD₂ m hmd hβm hm hCh hfill)
    A0 Aw hd hD hxD ηs hηs calU hballs ut Ihat T huts hIs hTs hut hadm hT

end NlBetaFamily

end MLEJets.NlBeta
