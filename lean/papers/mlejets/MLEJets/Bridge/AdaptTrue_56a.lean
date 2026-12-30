import MLEJets.Bridge.OneStepTrue_56a
import MLEJets.Bridge.MaternGridWitness
import MLEJets.Bridge.P3GridBPaperH
import MLEJets.Bridge.GdmleAttains_55e

/-!
# `cor:adaptive` for the true covariances (generic part)

In the setting of `OneStepTrue_56a.lean` (`S n u e` the true covariance of the grid data at `(ϑ₀+Δ_hu,e)`, `D` a model
whose covariances agree with `S` near every bounded local parameter for large `n`, with the local conclusions at every
`η ∈ H`):

* `adapt_a_true_56a`: at every `η ∈ H` the convolution theorem (`LocalMinimaxConv`: the limit law of a regular
  estimator is `N(0,Γ⁻¹) ∗ M`) and the local asymptotic minimax bound for every estimator, with `N(0,Γ⁻¹)`;
* `adapt_b_true_56a`: an estimator with `T = Γ⁻¹Z_h(η*) + o_P(1)` under `P_{ϑ₀,η*}` has `T = Γ⁻¹Z_h(η) + o_P(1)` under
  `P_{ϑ₀,η}` for every `η ∈ H`, and is regular and efficient there.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats GaussianLean.Density
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q r : ℕ}

/-- Two sequences of laws and maps that agree for large `n` have the same limits in distribution. -/
theorem TendstoInDistribution.congr_ev_56a {F : Type*} [MeasurableSpace F] [TopologicalSpace F] [OpensMeasurableSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω'] {P P' : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (P' n)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X X' : ∀ n, Ω n → F} {Y : Ω' → F} (h : TendstoInDistribution X atTop Y P ν)
    (hm : ∀ n, AEMeasurable (X' n) (P' n)) (hP : ∀ᶠ n in atTop, P n = P' n) (hX : ∀ᶠ n in atTop, X n = X' n) :
    TendstoInDistribution X' atTop Y P' ν := by
  refine ⟨hm, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  filter_upwards [hP, hX] with n h1 h2
  apply Subtype.ext
  show Measure.map (X n) (P n) = Measure.map (X' n) (P' n)
  rw [h1, h2]

namespace P3CovData

variable (D : P3CovData q r) (A : P3Atoms q r D.N)

/-- The conclusions at `(ϑ₀,η)` used below (all proved for the grid models from the paper's assumptions). -/
structure NuisFacts_56a (H : Set (P3Vec r)) (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop where
  posDef : Γ.PosDef
  mem0 : D.η0 ∈ H
  cond : ∀ η ∈ H, NuisCondEigen D.covData η
  contig : ∀ η ∈ H, P3MutContig (fun n => (D.toModel A).Pn n 0 η) (fun n => (D.toModel A).Pn n 0 D.η0)
  score : ∀ η ∈ H, TendstoInMeasure ((D.toModel A).QM η)
    (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0
  gam : ∀ η ∈ H, Tendsto (fun n => (D.toModel A).Γn n η) atTop (𝓝 Γ)
  clt : ∀ η ∈ H, TendstoInDistribution (fun n => (D.toModel A).Z n η) atTop id (fun _ => (D.toModel A).QM η)
    (multivariateGaussian 0 Γ)

variable {D A} {H : Set (P3Vec r)} {Γ : Matrix (Fin q) (Fin q) ℝ}
  {S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}

/-- `S` agrees with the model's covariances near every bounded local parameter, for large `n`. -/
def LocEq_56a (D : P3CovData q r) (H : Set (P3Vec r)) (S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) :
    Prop :=
  ∀ R : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → ∀ e ∈ H, ∀ᶠ u' in 𝓝 u, S n u' e = D.Sig n u' e

theorem LocEq_56a.law (h : LocEq_56a D H S) (u : P3Vec q) {e : P3Vec r} (he : e ∈ H) :
    ∀ᶠ n in atTop, multivariateGaussian 0 (D.Sig n u e) = tLaw_56a S n u e :=
  (h ‖u‖).mono fun n hn => (congrArg (multivariateGaussian 0) (hn u le_rfl e he).self_of_nhds).symm

/-- The true score at `(ϑ₀,e)` is the model's, for large `n`. -/
theorem LocEq_56a.score (h : LocEq_56a D H S) {e : P3Vec r} (he : e ∈ H) :
    ∀ᶠ n in atTop, (fun y => WithLp.toLp 2 (D.covData.score n e y)) = tScore_56a S n 0 e := by
  filter_upwards [h 0] with n hn
  have hS := hn 0 (by simp) e he
  funext y
  have h6 := D.score_zero (trivAtoms q r D.N) n e (Function.update (fun _ _ => 0) n y.ofLp)
  simp only [Function.update_self, WithLp.toLp_ofLp] at h6
  refine Eq.trans (?_ : _ = (D.toModel (trivAtoms q r D.N)).score n 0 e (Function.update (fun _ _ => 0) n y.ofLp)) ?_
  · rw [h6]; rfl
  · show WithLp.toLp 2 _ = WithLp.toLp 2 _
    congr 1; funext a
    have hc : Continuous fun t : ℝ => (0 : P3Vec q) + t • (EuclideanSpace.single a 1 : P3Vec q) := by fun_prop
    have ht : Tendsto (fun t : ℝ => (0 : P3Vec q) + t • (EuclideanSpace.single a 1 : P3Vec q)) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    have h2 : (fun t : ℝ => Real.log (mvGaussianPDFReal (S n (0 + t • EuclideanSpace.single a 1) e) y)) =ᶠ[𝓝 0]
        fun t : ℝ => Real.log (mvGaussianPDFReal (D.Sig n (0 + t • EuclideanSpace.single a 1) e) y) :=
      (ht.eventually hS).mono fun t ht => by simp only [ht]
    rw [h2.deriv_eq]
    simp only [Function.update_self, WithLp.toLp_ofLp]
    show deriv (fun t : ℝ => _ - _) 0 = _
    rw [deriv_sub_const]

/-- `T = Γ⁻¹Zₙ(η) + o_P(1)` under the stage laws, for the true objects and for the model. -/
theorem LocEq_56a.expand_iff (h : LocEq_56a D H S) (hF : D.NuisFacts_56a A H Γ) {η : P3Vec r} (hη : η ∈ H)
    (T : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → P3Vec q) :
    ConvP (fun n => tLaw_56a S n 0 η) (fun n y => ‖T n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ↔
      (D.toModel A).Expand (fun n (ω : D.Ω) => T n (WithLp.toLp 2 (ω n))) η := by
  have e1 : ConvP (fun n => tLaw_56a S n 0 η) (fun n y => ‖T n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ↔
      ConvP (fun n => multivariateGaussian 0 (D.Sig n 0 η))
        (fun n y => ‖T n y - P3act Γ⁻¹ (WithLp.toLp 2 (D.covData.score n η y))‖) := by
    unfold ConvP
    refine forall_congr' fun ε => forall_congr' fun _ => tendsto_congr' ?_
    filter_upwards [h.law 0 hη, h.score hη] with n h1 h2
    rw [← h1, ← h2]
  rw [e1, ← D.convP_stage_56a A (η := η)]
  have e2 : (fun n (ω : D.Ω) => ‖T n (WithLp.toLp 2 (ω n)) -
      P3act Γ⁻¹ (WithLp.toLp 2 (D.covData.score n η (WithLp.toLp 2 (ω n))))‖) =
      fun n (ω : D.Ω) => ‖T n (WithLp.toLp 2 (ω n)) - P3act Γ⁻¹ ((D.toModel A).Z n η ω)‖ := by
    funext n ω
    congr 3
    exact (D.score_zero A n η ω).symm
  rw [e2]
  constructor
  · intro h1
    unfold P3Model.Expand
    rw [tendstoInMeasure_zero_iff_convP_norm]
    have hZ0 := bddP_norm_of_tendstoInDistribution (hF.clt η hη)
    have hZ : BddP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η) (fun n ω => ‖(D.toModel A).Z n η ω‖) := hZ0
    have hc := tendsto_norm_P3act_inv_sub_56a hF.posDef (hF.gam D.η0 hF.mem0)
    have h2 := h1.add ((ConvP.of_tendsto (P := fun _ => (D.toModel A).QM η) hc).mul_bddP hZ)
    refine h2.of_abs_le_ae (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    have e : T n (WithLp.toLp 2 (ω n)) - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n η ω) =
        (T n (WithLp.toLp 2 (ω n)) - P3act Γ⁻¹ ((D.toModel A).Z n η ω)) -
          (P3act ((D.toModel A).Γn n D.η0)⁻¹ - P3act Γ⁻¹) ((D.toModel A).Z n η ω) := by
      show _ = _ - (P3act _ _ - P3act _ _)
      exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
  · intro h1
    exact (D.regular_of_expand_56a A (hF.cond η hη) hF.posDef (hF.gam D.η0 hF.mem0) (hF.gam η hη) (hF.clt η hη) h1).1

/-- **`cor:adaptive`(b), generic form.** -/
theorem adapt_b_true_56a (h : LocEq_56a D H S) (hF : D.NuisFacts_56a A H Γ) {ηs : P3Vec r} (hηs : ηs ∈ H)
    (T : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → P3Vec q)
    (hT : ConvP (fun n => tLaw_56a S n 0 ηs) (fun n y => ‖T n y - P3act Γ⁻¹ (tScore_56a S n 0 ηs y)‖)) :
    ∀ η ∈ H, ConvP (fun n => tLaw_56a S n 0 η) (fun n y => ‖T n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ∧
      ((∀ n, Measurable (T n)) → ∀ u : P3Vec q,
        TendstoInDistribution (fun n y => T n y - u) atTop id (fun n => tLaw_56a S n u η) (multivariateGaussian 0 Γ⁻¹)) := by
  intro η hη
  have h1 := (h.expand_iff hF hηs T).1 hT
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto (hF.gam D.η0 hF.mem0) hF.posDef
  have h2 := D.expand_transfer_stat_from A (hF.contig ηs hηs).1 (hF.score ηs hηs) (hF.contig η hη).2 (hF.score η hη)
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) (fun n ω ω' h => by simp only [h]) h1
  refine ⟨(h.expand_iff hF hη T).2 h2, fun hm u => ?_⟩
  have h3 := (D.regular_of_expand_56a A (hF.cond η hη) hF.posDef (hF.gam D.η0 hF.mem0) (hF.gam η hη) (hF.clt η hη)
    h2).2 hm u
  exact TendstoInDistribution.congr_ev_56a h3 (fun n => ((hm n).sub_const u).aemeasurable) (h.law u hη)
    (Eventually.of_forall fun n => rfl)

/-- **`cor:adaptive`(a), generic form**: the convolution theorem and the local asymptotic minimax bound at `(ϑ₀,η)`,
`η ∈ H`, for the true laws, with the bound `N(0,Γ⁻¹)`, the same for every `η`. -/
theorem adapt_a_true_56a (h : LocEq_56a D H S) (hF : D.NuisFacts_56a A H Γ) {η : P3Vec r} (hη : η ∈ H) :
    LocalMinimaxConv (fun n => tLaw_56a S n 0 η) (fun (u : EuclideanSpace ℝ (Fin q)) n => tLaw_56a S n u η)
      (fun n y => tScore_56a S n 0 η y) Γ ∧
    ∀ T : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → EuclideanSpace ℝ (Fin q), (∀ n, AEMeasurable (T n) (tLaw_56a S n 0 η)) →
      ∀ ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
            liminf (fun n => I.sup fun u => ∫⁻ y, ℓ (T n y - u) ∂(tLaw_56a S n u η)) atTop := by
  classical
  set X := D.covData.toExper
  have hX : IsCovExper X D.covData := D.covData.isCovExper_toExper
  have hP : ∀ n u, IsProbabilityMeasure (X.P n u η) := fun n u => hX.isProbabilityMeasure_all n u η
  have hΓe : Tendsto (fun k => X.Γ (id k) η) atTop (𝓝 Γ) :=
    (hF.gam η hη).congr fun n => (D.covData_info_eq_Γn A n η).symm
  have hE := hF.cond η hη
  -- the Gaussian laws of the model at a given stage are mutually absolutely continuous
  have hac : ∀ n (u : P3Vec q), multivariateGaussian 0 (D.Sig n u η) ≪ multivariateGaussian 0 (D.Sig n 0 η) := fun n u => by
    rw [multivariateGaussian_eq_withDensity_ratio (D.Sig_pd n 0 η) (D.Sig_pd n u η)]
    exact withDensity_absolutelyContinuous _ _
  -- a map that is a.e. measurable for the true law, set to `0` at the finitely many stages where the laws differ
  have hfix : ∀ T : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → EuclideanSpace ℝ (Fin q),
      (∀ n, AEMeasurable (T n) (tLaw_56a S n 0 η)) → ∃ T' : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → EuclideanSpace ℝ (Fin q),
        (∀ n (u : P3Vec q), AEMeasurable (T' n) (multivariateGaussian 0 (D.Sig n u η))) ∧ ∀ᶠ n in atTop, T n = T' n := by
    intro T hT
    refine ⟨fun n => if multivariateGaussian 0 (D.Sig n 0 η) = tLaw_56a S n 0 η then T n else 0, fun n u => ?_, ?_⟩
    · by_cases hn : multivariateGaussian 0 (D.Sig n 0 η) = tLaw_56a S n 0 η
      · simp only [if_pos hn]
        exact ((hn ▸ hT n : AEMeasurable (T n) (multivariateGaussian 0 (D.Sig n 0 η)))).mono_ac (hac n u)
      · simp only [if_neg hn]; exact aemeasurable_const
    · filter_upwards [h.law 0 hη] with n hn
      rw [if_pos hn]
  refine ⟨?_, fun T hT ℓ hℓ hlsc => ?_⟩
  · intro T Lm _ hreg J _ hJ
    have hT0 : ∀ n, AEMeasurable (T n) (tLaw_56a S n 0 η) := fun n => by
      have := (hreg 0).forall_aemeasurable n
      simpa using this
    obtain ⟨T', hT', hTT⟩ := hfix T hT0
    have hL := lamAt_of_cov hX hE.lan hE.hlind hP id Γ strictMono_id hΓe hF.posDef
    refine hL T' Lm (fun u => ?_) J ?_
    · refine TendstoInDistribution.congr_ev_56a (hreg u) (fun n => (hT' n u).sub_const u)
        ((h.law u hη).mono fun n hn => hn.symm) (hTT.mono fun n hn => by funext y; show T n y - u = T' n y - u; rw [hn])
    · refine TendstoInDistribution.congr_ev_56a hJ (fun n => (hT' n 0).prodMk ?_)
        ((h.law 0 hη).mono fun n hn => hn.symm) ?_
      · exact ((WithLp.measurable_toLp 2 _).comp (measurable_score_55e hX n η : Measurable (X.Z n η))).aemeasurable
      · filter_upwards [hTT, h.score hη] with n h1 h2
        funext y
        show (T n y, tScore_56a S n 0 η y) = (T' n y, WithLp.toLp 2 (D.covData.score n η y))
        rw [h1, ← h2]
  · obtain ⟨T', hT', hTT⟩ := hfix T hT
    have hL := lamMinimaxAt_of_nuisCondEigen hX hE hP id Γ strictMono_id hΓe hF.posDef (fun n y => (T' n y).ofLp)
      (fun n => (WithLp.measurable_ofLp 2 _).comp_aemeasurable (hT' n 0)) ℓ hℓ hlsc
    refine hL.trans (iSup_mono fun I => le_of_eq (liminf_congr ?_))
    have h1 : ∀ᶠ n in atTop, ∀ u ∈ I, multivariateGaussian 0 (D.Sig n u η) = tLaw_56a S n u η :=
      (Finset.eventually_all I).2 fun u _ => h.law u hη
    filter_upwards [h1, hTT] with n h1 h2
    refine Finset.sup_congr rfl fun u hu => ?_
    show ∫⁻ y, ℓ (WithLp.toLp 2 (T' n y).ofLp - u) ∂(multivariateGaussian 0 (D.Sig n u η)) = _
    rw [h1 u hu, h2]

end P3CovData

end MLEJets.Bridge
