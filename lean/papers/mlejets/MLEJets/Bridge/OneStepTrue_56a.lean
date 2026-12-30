import MLEJets.Bridge.SemiparGridLan_52e
import MLEJets.Bridge.GridNuisLan_52e
import MLEJets.Bridge.CorRemlLaw51t

/-!
# `thm:onestep`: the one-step estimator from the true covariances, with regularity (generic part)

The objects of `thm:onestep` written from the true covariance matrices `S n u e = Σ_h(ϑ₀+Δ_hu, e)` of the grid data
(any function of `(u,e)`; no parameter clipping, no surrogate):

* `tLaw_56a S n u e = N(0, S n u e)`, the law `P_{ϑ₀+Δ_hu,e}` of the grid data;
* `tScore_56a S n u e y = ∇_u log φ_{S n u e}(y) = Δ_h∇_ϑℓ_h(ϑ₀+Δ_hu,e)`, the normalized score;
* `tInfo_56a S n u e = E_{u,e}[score scoreᵀ] = Δ_hI_h(ϑ₀+Δ_hu,e)Δ_h`, the normalized Fisher information;
* `tOneStep_56a S G W e ũ`: `ũ + W(ũ)⁻¹·score(ũ,e)` if `ũ ∈ G_n` and `W(ũ)` is nonsingular, `ũ` otherwise
  (`ϑ̂ = ϑ̃ + Î⁻¹∇ℓ_h(ϑ̃,e)` in the coordinates `u = Δ_h⁻¹(ϑ-ϑ₀)`, `W = Δ_hÎΔ_h`).

**`oneStep_true_56a`**: if on every ball `|u| ≤ R`, for large `n`, `S` agrees near `u` with the covariances of a
model `D` satisfying the local conclusions (uniform score expansion at `e`, information, contiguity, `Z_h(η)-Z_h(η₀) → 0`,
`NuisCondEigen`), then for every `O_P(1)` pilot the estimator satisfies `T = Γ⁻¹Z_h(η) + o_P(1)` under `P_{ϑ₀,η}`, and
it is regular and efficient: `T - u ⇒ N(0,Γ⁻¹)` under every local alternative `P_{ϑ₀+Δ_hu,η}`.

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats GaussianLean.Density
open GaussianLean.Skeleton.LK (AttainsAt ExpandsUnder tendsto_inv_of_tendsto)

set_option linter.unusedSectionVars false

variable {q r : ℕ} {m : ℕ → ℕ}

section defs

variable (S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (m n)) (Fin (m n)) ℝ)

/-- The law `N(0,Σ_h(ϑ₀+Δ_hu,e))` of the grid data. -/
def tLaw_56a (n : ℕ) (u : P3Vec q) (e : P3Vec r) : Measure (EuclideanSpace ℝ (Fin (m n))) :=
  multivariateGaussian 0 (S n u e)

instance (n : ℕ) (u : P3Vec q) (e : P3Vec r) : IsProbabilityMeasure (tLaw_56a S n u e) := by
  unfold tLaw_56a; infer_instance

/-- The normalized score `∇_u log φ_{Σ_h(ϑ₀+Δ_hu,e)}(y)`. -/
def tScore_56a (n : ℕ) (u : P3Vec q) (e : P3Vec r) (y : EuclideanSpace ℝ (Fin (m n))) : P3Vec q :=
  WithLp.toLp 2 fun a => deriv (fun t : ℝ => Real.log (mvGaussianPDFReal (S n (u + t • EuclideanSpace.single a 1) e) y)) 0

/-- The normalized Fisher information `E_{u,e}[score scoreᵀ]`. -/
def tInfo_56a (n : ℕ) (u : P3Vec q) (e : P3Vec r) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => ∫ y, tScore_56a S n u e y a * tScore_56a S n u e y b ∂(tLaw_56a S n u e)

open Classical in
/-- **The one-step estimator** in the coordinates `u = Δ_h⁻¹(ϑ-ϑ₀)`: from the pilot `ũ`, with the normalized
information estimate `W n ũ` (`= Δ_hÎΔ_h`) and the score at `(ũ,e)`; `ũ` itself outside the guard `G n` or if
`W n ũ` is singular. -/
def tOneStep_56a (G : ℕ → Set (P3Vec q)) (W : ℕ → P3Vec q → Matrix (Fin q) (Fin q) ℝ) (e : P3Vec r)
    (ut : ∀ n, EuclideanSpace ℝ (Fin (m n)) → P3Vec q) (n : ℕ) (y : EuclideanSpace ℝ (Fin (m n))) : P3Vec q :=
  if ut n y ∈ G n ∧ (W n (ut n y)).det ≠ 0 then ut n y + P3act (W n (ut n y))⁻¹ (tScore_56a S n (ut n y) e y)
  else ut n y

end defs

theorem tendsto_norm_P3act_inv_sub_56a {Gn : ℕ → Matrix (Fin q) (Fin q) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Γ.PosDef) (h : Tendsto Gn atTop (𝓝 Γ)) :
    Tendsto (fun n => ‖P3act (Gn n)⁻¹ - P3act Γ⁻¹‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (Gn n)⁻¹) atTop (𝓝 Γ⁻¹) :=
    tendsto_inv_of_tendsto h hΓ.det_pos.ne'
  have hc : Continuous (fun M : Matrix (Fin q) (Fin q) ℝ => P3act M) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  exact tendsto_iff_norm_sub_tendsto_zero.1 ((hc.tendsto _).comp h1)

namespace P3CovData

variable (D : P3CovData q r) (A : P3Atoms q r D.N)

/-- Probabilities of stage-`n` events (arbitrary sets, outer measure). -/
theorem QM_stage_56a (n : ℕ) (η : P3Vec r) (s : Set (EuclideanSpace ℝ (Fin (D.N n)))) :
    (D.toModel A).QM η {ω : D.Ω | (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n))) ∈ s} =
      multivariateGaussian 0 (D.Sig n 0 η) s := by
  set e : EuclideanSpace ℝ (Fin (D.N n)) ≃ᵐ (Fin (D.N n) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (D.N n) → ℝ)).symm
  have h1 : (D.toModel A).QM η {ω : D.Ω | (WithLp.toLp 2 (ω n) : EuclideanSpace ℝ (Fin (D.N n))) ∈ s} =
      D.law n 0 η (WithLp.toLp 2 ⁻¹' s) := infinitePi_preimage_eval (fun n => D.law n 0 η) n (WithLp.toLp 2 ⁻¹' s)
  rw [h1]
  show ((multivariateGaussian 0 (D.Sig n 0 η)).map e) _ = _
  rw [MeasurableEquiv.map_apply]
  congr 1

/-- `ConvP` under the stage laws from `ConvP` on the product space. -/
theorem convP_stage_56a {η : P3Vec r} (X : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → ℝ) :
    ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η) (fun n ω => X n (WithLp.toLp 2 (ω n))) ↔
      ConvP (fun n => multivariateGaussian 0 (D.Sig n 0 η)) X := by
  unfold ConvP
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  refine Iff.of_eq (congrArg (fun f => Tendsto f atTop (𝓝 0)) (funext fun n => ?_))
  exact D.QM_stage_56a A n η {y | ε ≤ |X n y|}

theorem bddP_stage_56a {η : P3Vec r} (X : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → ℝ) :
    BddP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η) (fun n ω => X n (WithLp.toLp 2 (ω n))) ↔
      BddP (fun n => multivariateGaussian 0 (D.Sig n 0 η)) X := by
  unfold BddP
  refine forall_congr' fun ε => forall_congr' fun _ => exists_congr fun K => ?_
  refine Iff.of_eq (congrArg (fun f : ℕ → ENNReal => ∀ᶠ n in atTop, f n ≤ ε) (funext fun n => ?_))
  exact D.QM_stage_56a A n η {y | K < |X n y|}

/-- **Regular and efficient at `(ϑ₀,η)`**: for a stage statistic with `T = Γₙ(η₀)⁻¹Zₙ(η) + o_P(1)` under
`P_{ϑ₀,η}`: the expansion with `Γ⁻¹`, and `T - u ⇒ N(0,Γ⁻¹)` under every local alternative. -/
theorem regular_of_expand_56a {η : P3Vec r} (hE : NuisCondEigen D.covData η) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hΓ : Γ.PosDef) (hΓ0 : Tendsto (fun n => (D.toModel A).Γn n D.η0) atTop (𝓝 Γ))
    (hΓη : Tendsto (fun n => (D.toModel A).Γn n η) atTop (𝓝 Γ))
    (hclt : TendstoInDistribution (fun n => (D.toModel A).Z n η) atTop id (fun _ => (D.toModel A).QM η)
      (multivariateGaussian 0 Γ))
    {T : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → P3Vec q}
    (hT : (D.toModel A).Expand (fun n (ω : D.Ω) => T n (WithLp.toLp 2 (ω n))) η) :
    ConvP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η)
      (fun n ω => ‖T n (WithLp.toLp 2 (ω n)) - P3act Γ⁻¹ ((D.toModel A).Z n η ω)‖) ∧
    ((∀ n, Measurable (T n)) → ∀ u : P3Vec q,
      TendstoInDistribution (fun n y => T n y - u) atTop id (fun n => multivariateGaussian 0 (D.Sig n u η))
        (multivariateGaussian 0 Γ⁻¹)) := by
  unfold P3Model.Expand at hT
  rw [tendstoInMeasure_zero_iff_convP_norm] at hT
  refine ⟨?_, fun hTm u => ?_⟩
  · have hZ0 := bddP_norm_of_tendstoInDistribution hclt
    -- `Γₙ⁻¹ → Γ⁻¹` and `Zₙ(η) = O_P(1)`
    have hZ : BddP (Ω := fun _ => D.Ω) (fun _ => (D.toModel A).QM η) (fun n ω => ‖(D.toModel A).Z n η ω‖) :=
      hZ0
    have hc := tendsto_norm_P3act_inv_sub_56a hΓ hΓ0
    have h2 := hT.add ((ConvP.of_tendsto (P := fun _ => (D.toModel A).QM η) hc).mul_bddP hZ)
    refine h2.of_abs_le_ae (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    have e : T n (WithLp.toLp 2 (ω n)) - P3act Γ⁻¹ ((D.toModel A).Z n η ω) =
        (T n (WithLp.toLp 2 (ω n)) - P3act ((D.toModel A).Γn n (D.toModel A).η0)⁻¹ ((D.toModel A).Z n η ω)) +
          (P3act ((D.toModel A).Γn n D.η0)⁻¹ - P3act Γ⁻¹) ((D.toModel A).Z n η ω) := by
      show _ = _ + (P3act _ _ - P3act _ _)
      exact (sub_add_sub_cancel _ _ _).symm
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
  · have hT' : ExpandsUnder D.covData.toExper (fun n y => (T n y).ofLp) η η := by
      have h1 := (D.convP_stage_56a A (η := η) (fun n y => ‖T n y - P3act (D.covData.info n D.η0)⁻¹
        (WithLp.toLp 2 (D.covData.score n η y))‖)).1 (by
          refine hT.of_abs_le_ae (Eventually.of_forall fun n => ae_of_all _ fun ω => le_of_eq ?_)
          rw [abs_norm, abs_norm, D.covData_info_eq_Γn A]
          congr 3
          exact (D.score_zero A n η ω).symm)
      refine h1.of_abs_le_ae (Eventually.of_forall fun n => ae_of_all _ fun y => ?_)
      rw [abs_norm, abs_norm]
      refine le_trans (le_of_eq ?_) (norm_ofLp_le_euclid _)
      congr 1
    have hc1 : ∀ i j, Tendsto (fun n => D.covData.toExper.Γ n η i j - D.covData.toExper.Γ n D.covData.toExper.η₀ i j)
        atTop (𝓝 0) := fun i j => by
      have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hΓη.sub hΓ0) i) j
      rw [sub_self] at h1
      refine h1.congr fun n => ?_
      show _ = D.covData.info n η i j - D.covData.info n D.η0 i j
      rw [D.covData_info_eq_Γn A, D.covData_info_eq_Γn A]; rfl
    have hatt := attainsAt_of_cov D.covData.isCovExper_toExper hE.lan hE.hlind hc1 hT'
    have hP : ∀ n u, IsProbabilityMeasure (D.covData.toExper.P n u η) := fun n u => by
      show IsProbabilityMeasure (multivariateGaussian _ _); infer_instance
    have hΓe : Tendsto (fun k => D.covData.toExper.Γ (id k) η) atTop (𝓝 Γ) :=
      hΓη.congr fun n => (D.covData_info_eq_Γn A n η).symm
    exact hatt hP (fun n => ((WithLp.measurable_ofLp _ _).comp (hTm n)).aemeasurable) id Γ strictMono_id hΓe hΓ u

set_option maxHeartbeats 1600000 in
/-- **`thm:onestep` for the true covariances (generic form).** See the file header. `Γ` is the common limit of
`Γₙ(η₀)`, `Γₙ(η)`; `W` any normalized information estimate with `W n u → Γ` uniformly on balls. -/
theorem oneStep_true_56a {H : Set (P3Vec r)} (hη0 : D.η0 ∈ H) {es : P3Vec r} (hes : es ∈ H)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hsc : UnifScoreApprox (Ω := fun _ => (D.toModel A).Ω) (fun _ => (D.toModel A).QM (D.toModel A).η0)
      (fun n v ω => WithLp.ofLp ((D.toModel A).score n (WithLp.toLp 2 v) es ω))
      (fun n ω => WithLp.ofLp ((D.toModel A).Z n (D.toModel A).η0 ω)) (fun n => (D.toModel A).Γn n (D.toModel A).η0))
    (hinfo : (D.toModel A).InfoUnif es)
    (hcond : ∀ η ∈ H, NuisCondEigen D.covData η ∧
      P3Contig (fun n => (D.toModel A).Pn n 0 D.η0) (fun n => (D.toModel A).Pn n 0 η) ∧
      TendstoInMeasure ((D.toModel A).QM η) (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0 ∧
      Tendsto (fun n => (D.toModel A).Γn n η) atTop (𝓝 Γ) ∧
      TendstoInDistribution (fun n => (D.toModel A).Z n η) atTop id (fun _ => (D.toModel A).QM η)
        (multivariateGaussian 0 Γ))
    (S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) {G : ℕ → Set (P3Vec q)}
    {W : ℕ → P3Vec q → Matrix (Fin q) (Fin q) ℝ}
    (hloc : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → u ∈ G n ∧ ∀ e ∈ H, ∀ᶠ u' in 𝓝 u, S n u' e = D.Sig n u' e)
    (hW : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : P3Vec q, ‖u‖ ≤ R → ∀ i j, |(W n u - Γ) i j| ≤ ε)
    {ut : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → P3Vec q}
    (hut : BddP (fun n => tLaw_56a S n 0 D.η0) (fun n y => ‖ut n y‖)) :
    ∀ η ∈ H, ConvP (fun n => tLaw_56a S n 0 η)
        (fun n y => ‖tOneStep_56a S G W es ut n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ∧
      ((∀ n, Measurable (tOneStep_56a S G W es ut n)) → ∀ u : P3Vec q,
        TendstoInDistribution (fun n y => tOneStep_56a S G W es ut n y - u) atTop id (fun n => tLaw_56a S n u η)
          (multivariateGaussian 0 Γ⁻¹)) := by
  classical
  set P := D.toModel A with hPdef
  have hcm := D.isCovModel_toModel A
  have hGa := hcm.toP3IsCovAt.isGaussian.toModel
  have hΓ0 := (hcond D.η0 hη0).2.2.2.1
  obtain ⟨c, C, hc0, hEig⟩ := P3_eig_of_tendsto hΓ0 hΓ
  -- `S = D.Sig` at a fixed local parameter, eventually
  have hSeq : ∀ u : P3Vec q, ∀ e ∈ H, ∀ᶠ n in atTop, S n u e = D.Sig n u e := fun u e he =>
    (hloc ‖u‖).mono fun n hn => (hn u le_rfl).2 e he |>.self_of_nhds
  have hsceq : ∀ n (u : P3Vec q) e, (∀ᶠ u' in 𝓝 u, S n u' e = D.Sig n u' e) → ∀ ω : D.Ω,
      tScore_56a S n u e (WithLp.toLp 2 (ω n)) = P.score n u e ω := fun n u e h ω => by
    show WithLp.toLp 2 _ = WithLp.toLp 2 _
    congr 1; funext a
    have hc : Continuous fun t : ℝ => u + t • (EuclideanSpace.single a 1 : P3Vec q) := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, S n (u + t • (EuclideanSpace.single a 1 : P3Vec q)) e =
        D.Sig n (u + t • (EuclideanSpace.single a 1 : P3Vec q)) e :=
      (show Tendsto (fun t : ℝ => u + t • (EuclideanSpace.single a 1 : P3Vec q)) (𝓝 0) (𝓝 u) by
        simpa using hc.tendsto 0).eventually h
    have h2 : (fun t : ℝ => Real.log (mvGaussianPDFReal (S n (u + t • EuclideanSpace.single a 1) e)
        (WithLp.toLp 2 (ω n)))) =ᶠ[𝓝 0] fun t : ℝ => Real.log (mvGaussianPDFReal
          (D.Sig n (u + t • EuclideanSpace.single a 1) e) (WithLp.toLp 2 (ω n))) :=
      h1.mono fun t ht => by simp only [ht]
    rw [h2.deriv_eq]
    show _ = deriv (fun t : ℝ => _ - _) 0
    rw [deriv_sub_const]
  -- the pilot
  have hpilot : P3OP (P.QM P.η0) (fun n (ω : D.Ω) => ut n (WithLp.toLp 2 (ω n))) := by
    have h1 : BddP (fun n => multivariateGaussian 0 (D.Sig n 0 D.η0)) (fun n y => ‖ut n y‖) := fun ε hε => by
      obtain ⟨K, hK⟩ := hut ε hε
      refine ⟨K, ?_⟩
      filter_upwards [hK, hSeq 0 D.η0 hη0] with n hn hs
      rw [tLaw_56a, hs] at hn
      exact hn
    have h2 := (D.bddP_stage_56a A (η := D.η0) (fun n y => ‖ut n y‖)).2 h1
    intro ε hε
    obtain ⟨K, hK⟩ := h2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine ⟨K, hK.mono fun n hn => ?_⟩
    simp only [abs_norm] at hn
    exact hn
  -- the estimator computed with the model `D`
  set Ih : ℕ → P3Vec q → Matrix (Fin q) (Fin q) ℝ := fun n u => Matrix.of fun i j => W n u i j / (D.Δ n i * D.Δ n j)
    with hIh
  have hIhW : ∀ n u, P3norm (P.Δ n) (Ih n u) = W n u := fun n u => by
    ext i j
    rw [P3norm_apply]
    show D.Δ n i * (W n u i j / (D.Δ n i * D.Δ n j)) * D.Δ n j = _
    have h1 := (D.Δ_pos n i).ne'
    have h2 := (D.Δ_pos n j).ne'
    field_simp
  have hdet : ∀ n u, (Ih n u).det ≠ 0 ↔ (W n u).det ≠ 0 := fun n u => by
    rw [← hIhW n u]
    unfold P3norm P3diag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have h1 : ∏ i, P.Δ n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (D.Δ_pos n i).ne'
    constructor
    · intro h; exact mul_ne_zero (mul_ne_zero h1 h) h1
    · intro h h'; exact h (by rw [h']; ring)
  set u' : ℕ → P.Ω → P3Vec q := fun n (ω : D.Ω) => ut n (WithLp.toLp 2 (ω n)) with hu'
  set T0 : ℕ → P.Ω → P3Vec q := fun n ω => if u' n ω ∈ G n ∧ (Ih n (u' n ω)).det ≠ 0 then
    u' n ω + P3act (P3norm (P.Δ n) (Ih n (u' n ω)))⁻¹ (P.score n (u' n ω) es ω) else u' n ω with hT0
  have hadm : P.AdmissibleI es u' (fun n ω => Ih n (u' n ω)) := by
    intro i j
    refine P3_oP_of_OP_unif (P.QM P.η0) (fun n u => P3norm (P.Δ n) (Ih n u - P.Info n u es) i j) u'
      (fun R ε hε => ?_) hpilot
    have h3 : Tendsto (fun n => (P.Γn n P.η0 - Γ) i j) atTop (𝓝 0) := by
      have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hΓ0.sub_const Γ) i) j
      rw [sub_self] at this; exact this
    filter_upwards [hW R (ε / 3) (by positivity), hinfo R (ε / 3) (by positivity),
      h3.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < ε / 3 by positivity))] with n h1 h2 h4 u hu
    have a1 := abs_le.1 (h1 u hu i j)
    have a2 := abs_le.1 (h2 u hu i j)
    have a3 := abs_le.1 (show |(P.Γn n P.η0 - Γ) i j| ≤ ε / 3 by simpa [Real.dist_eq] using h4)
    rw [P3norm_sub, hIhW]
    simp only [Matrix.sub_apply] at a1 a2 a3 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hexp0 : P.Expand T0 P.η0 := P3Model.p3_expand_oneStep_of_unif hGa hc0 hEig hsc hinfo
    (fun R => (hloc R).mono fun n hn u hu => (hn u (mem_closedBall_zero_iff.1 hu)).1) hpilot hadm (fun n ω => rfl)
  -- the estimator from `S`
  set T1 : ℕ → P.Ω → P3Vec q := fun n (ω : D.Ω) => tOneStep_56a S G W es ut n (WithLp.toLp 2 (ω n)) with hT1
  have hexp1 : P.Expand T1 P.η0 := by
    unfold P3Model.Expand at hexp0 ⊢
    rw [tendstoInMeasure_zero_iff_convP_norm] at hexp0 ⊢
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    rcases eq_or_ne δ ⊤ with hδt | hδt
    · exact Eventually.of_forall fun n => hδt ▸ le_top
    have hδ2 : 0 < (δ / 2).toReal := ENNReal.toReal_pos (ENNReal.half_pos hδ.ne').ne' (ENNReal.div_ne_top hδt two_ne_zero)
    obtain ⟨K, hK⟩ := hpilot (δ / 2).toReal hδ2
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hδt two_ne_zero)] at hK
    filter_upwards [hK, (ENNReal.tendsto_nhds_zero.1 (hexp0 ε hε)) (δ / 2) (ENNReal.half_pos hδ.ne'), hloc K]
      with n h1 h2 h3
    refine (measure_mono (t := {ω | K < ‖u' n ω‖} ∪ {ω | ε ≤ |‖T0 n ω - P3act (P.Γn n P.η0)⁻¹ (P.Z n P.η0 ω)‖|})
      fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
    by_cases hk : K < ‖u' n ω‖
    · exact Or.inl hk
    · refine Or.inr ?_
      have he : T1 n ω = T0 n ω := by
        have h4 := h3 (u' n ω) (not_lt.1 hk)
        simp only [hT1, hT0, tOneStep_56a]
        have h5 : tScore_56a S n (ut n (WithLp.toLp 2 (ω n))) es (WithLp.toLp 2 (ω n)) = P.score n (u' n ω) es ω :=
          hsceq n (u' n ω) es (h4.2 es hes) ω
        rw [h5, hIhW]
        by_cases hd : (W n (u' n ω)).det ≠ 0
        · rw [if_pos ⟨h4.1, hd⟩, if_pos ⟨h4.1, (hdet n _).2 hd⟩]
        · rw [if_neg (fun h => hd h.2), if_neg (fun h => hd ((hdet n _).1 h.2))]
      have hω' : ε ≤ |‖T1 n ω - P3act (P.Γn n P.η0)⁻¹ (P.Z n P.η0 ω)‖| := hω
      rw [he] at hω'
      exact hω'
  have hTs : D.IsStageStat T1 := fun n ω ω' h => by simp only [hT1, h]
  intro η hη
  obtain ⟨hE, hct, hZ, hΓη, hclt⟩ := hcond η hη
  have hexp : P.Expand T1 η := D.expand_transfer_stat A hct hZ
    (hEig.mono fun n hn v => P3act_inv_le_of_eigIn hc0 hn v) hTs hexp1
  obtain ⟨h1, h2⟩ := D.regular_of_expand_56a A hE hΓ hΓ0 hΓη hclt (T := tOneStep_56a S G W es ut) hexp
  refine ⟨?_, fun hm u => ?_⟩
  · -- the expansion, from the product space to the stage laws
    have h3 := (D.convP_stage_56a A (η := η)
      (fun n y => ‖tOneStep_56a S G W es ut n y - P3act Γ⁻¹ (WithLp.toLp 2 (D.covData.score n η y))‖)).1 (by
        refine h1.of_abs_le_ae (Eventually.of_forall fun n => ae_of_all _ fun ω => le_of_eq ?_)
        rw [abs_norm, abs_norm]
        congr 3
        exact (D.score_zero A n η ω).symm)
    intro ε hε
    refine (h3 ε hε).congr' ?_
    filter_upwards [hloc 0] with n hn
    have h4 := (hn 0 (by simp)).2 η hη
    rw [tLaw_56a, h4.self_of_nhds]
    congr 1
    ext y
    have h5 := hsceq n 0 η h4 (Function.update (fun _ _ => 0) n y.ofLp)
    have h6 := D.score_zero A n η (Function.update (fun _ _ => 0) n y.ofLp)
    simp only [Function.update_self, WithLp.toLp_ofLp] at h5 h6
    simp only [Set.mem_setOf_eq]
    rw [h5, h6]
    rfl
  · refine ⟨fun n => ((hm n).sub_const u).aemeasurable, aemeasurable_id, ?_⟩
    refine (h2 hm u).tendsto.congr' ?_
    filter_upwards [hSeq u η hη] with n hn
    apply Subtype.ext
    show Measure.map _ (multivariateGaussian 0 (D.Sig n u η)) = Measure.map _ (tLaw_56a S n u η)
    rw [tLaw_56a, hn]

end P3CovData

end MLEJets.Bridge
