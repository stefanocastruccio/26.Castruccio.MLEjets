import MLEJets.Bridge.CorAdaptivePaper_56a
noncomputable section
set_option autoImplicit false
namespace MLEJets.Bridge
open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open GaussianLean.Density
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {p q r d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem tight_of_bddP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Y : ∀ n, Ω n → F} (hY : ∀ n, AEMeasurable (Y n) (P n)) (h : BddP P (fun n ω => ‖Y n ω‖)) :
    IsTightMeasureSet (Set.range fun n => (P n).map (Y n)) := by
  have hpr : ∀ n, IsProbabilityMeasure ((P n).map (Y n)) := fun n => (Measure.isProbabilityMeasure_map_iff (hY n)).2 inferInstance
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨K, hK⟩ := h ε hε
  filter_upwards [eventually_ge_atTop K] with R hR
  refine limsup_le_of_le (by isBoundedDefault) (hK.mono fun n hn => ?_)
  rw [Measure.map_apply_of_aemeasurable (hY n) (measurableSet_lt measurable_const measurable_norm)]
  refine (measure_mono fun ω hω => ?_).trans hn
  show K < |‖Y n ω‖|
  rw [abs_norm]; exact hR.trans_lt hω

/-- **The convolution theorem for every regular estimator** (no joint convergence assumed: Prokhorov). -/
theorem conv_of_facts {D : P3CovData q r} {A : P3Atoms q r D.N} {H : Set (P3Vec r)}
    {Γ : Matrix (Fin q) (Fin q) ℝ} {S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (h : P3CovData.LocEq_56a D H S) (hF : D.NuisFacts_56a A H Γ) {η : P3Vec r} (hη : η ∈ H)
    (T : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → EuclideanSpace ℝ (Fin q)) (Lm : Measure (EuclideanSpace ℝ (Fin q)))
    [IsProbabilityMeasure Lm] (hreg : IsRegularEst (fun (u : EuclideanSpace ℝ (Fin q)) n => tLaw_56a S n u η) T Lm) :
    ∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧ Lm = multivariateGaussian 0 Γ⁻¹ ∗ M := by
  classical
  set X := D.covData.toExper
  have hX : IsCovExper X D.covData := D.covData.isCovExper_toExper
  have hP : ∀ n u, IsProbabilityMeasure (X.P n u η) := fun n u => hX.isProbabilityMeasure_all n u η
  have hE := hF.cond η hη
  have hac : ∀ n (u : P3Vec q), multivariateGaussian 0 (D.Sig n u η) ≪ multivariateGaussian 0 (D.Sig n 0 η) := fun n u => by
    rw [multivariateGaussian_eq_withDensity_ratio (D.Sig_pd n 0 η) (D.Sig_pd n u η)]
    exact withDensity_absolutelyContinuous _ _
  have hT0 : ∀ n, AEMeasurable (T n) (tLaw_56a S n 0 η) := fun n => by simpa using (hreg 0).forall_aemeasurable n
  set T' : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → EuclideanSpace ℝ (Fin q) := fun n =>
    if multivariateGaussian 0 (D.Sig n 0 η) = tLaw_56a S n 0 η then T n else 0
  have hT' : ∀ n (u : P3Vec q), AEMeasurable (T' n) (multivariateGaussian 0 (D.Sig n u η)) := fun n u => by
    by_cases hn : multivariateGaussian 0 (D.Sig n 0 η) = tLaw_56a S n 0 η
    · simp only [T', ite_eq_left hn]
      exact ((hn ▸ hT0 n : AEMeasurable (T n) (multivariateGaussian 0 (D.Sig n 0 η)))).mono_ac (hac n u)
    · simp only [T', ite_eq_right hn]; exact aemeasurable_const
  have hTT : ∀ᶠ n in atTop, T n = T' n := by
    filter_upwards [h.law 0 hη] with n hn
    simp only [T', ite_eq_left hn]
  have hreg' : ∀ u : EuclideanSpace ℝ (Fin q), TendstoInDistribution (fun n y => T' n y - u) atTop id
      (fun n => multivariateGaussian 0 (D.Sig n u η)) Lm := fun u =>
    TendstoInDistribution.congr_ev_56a (hreg u) (fun n => (hT' n u).sub_const u)
        ((h.law u hη).mono fun n hn => hn.symm) (hTT.mono fun n hn => by funext y; show T n y - u = T' n y - u; rw [hn])
  set Z : ∀ n, EuclideanSpace ℝ (Fin (D.N n)) → EuclideanSpace ℝ (Fin q) := fun n y => WithLp.toLp 2 (D.covData.score n η y)
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    (WithLp.measurable_toLp 2 _).comp (measurable_score_55e hX n η : Measurable (X.Z n η))
  have hZb : BddP (fun n => multivariateGaussian 0 (D.Sig n 0 η)) (fun n y => ‖Z n y‖) := by
    refine (D.bddP_stage_56a A (η := η) (fun n y => ‖Z n y‖)).1 ?_
    have hb := bddP_norm_of_tendstoInDistribution (hF.clt η hη)
    have e : (fun n (ω : D.Ω) => ‖Z n (WithLp.toLp 2 (ω n))‖) = fun n ω => ‖(D.toModel A).Z n η ω‖ := by
      funext n ω; exact congrArg norm (D.score_zero A n η ω).symm
    rw [e]; exact hb
  have hTb : BddP (fun n => multivariateGaussian 0 (D.Sig n 0 η)) (fun n y => ‖T' n y‖) := by
    have := bddP_norm_of_tendstoInDistribution (hreg' 0)
    simpa using this
  have hTm : ∀ n, AEMeasurable (fun y => (T' n y, Z n y)) (multivariateGaussian 0 (D.Sig n 0 η)) := fun n =>
    (hT' n 0).prodMk (hZm n).aemeasurable
  have hpr : ∀ n, IsProbabilityMeasure ((multivariateGaussian 0 (D.Sig n 0 η)).map fun y => (T' n y, Z n y)) :=
    fun n => (Measure.isProbabilityMeasure_map_iff (hTm n)).2 inferInstance
  let ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) := fun n => ⟨_, hpr n⟩
  have hnb : BddP (fun n => multivariateGaussian 0 (D.Sig n 0 η)) (fun n y => ‖(T' n y, Z n y)‖) := by
    intro ε hε
    obtain ⟨K1, h1⟩ := hTb (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨K2, h2⟩ := hZb (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨max K1 K2, ?_⟩
    filter_upwards [h1, h2] with n a b
    refine (measure_mono (t := {y | K1 < |‖T' n y‖|} ∪ {y | K2 < |‖Z n y‖|}) fun y hy => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add a b).trans_eq (ENNReal.add_halves ε)))
    have hy' : max K1 K2 < |‖(T' n y, Z n y)‖| := hy
    rw [abs_norm, Prod.norm_def, lt_max_iff] at hy'
    rcases hy' with h3 | h3
    · left; show K1 < |‖T' n y‖|; rw [abs_norm]; exact (le_max_left _ _).trans_lt h3
    · right; show K2 < |‖Z n y‖|; rw [abs_norm]; exact (le_max_right _ _).trans_lt h3
  have hcpt := isCompact_closure_of_isTightMeasureSet (S := Set.range ν) (by
    refine (tight_of_bddP hTm hnb).subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩)
  obtain ⟨J, -, φ, hφ, hJ⟩ := hcpt.tendsto_subseq (x := ν) (fun n => subset_closure ⟨n, rfl⟩)
  have hΓe : Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) :=
    ((hF.gam η hη).congr fun n => (D.covData_info_eq_Γn A n η).symm).comp hφ.tendsto_atTop
  have hL := lamAt_of_cov hX hE.lan hE.hlind hP φ Γ hφ hΓe hF.posDef
  refine (hL (fun k => T' (φ k)) Lm (fun u => ?_) (J : Measure _) ⟨fun k => hTm (φ k), aemeasurable_id, ?_⟩).1
  · have h1 := hreg' u
    exact ⟨fun k => h1.forall_aemeasurable (φ k), h1.aemeasurable_limit, h1.tendsto.comp hφ.tendsto_atTop⟩
  · have e : ((J : Measure (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))).map id).toProbabilityMeasure = J := by
      apply Subtype.ext; exact Measure.map_id
    rw [e]
    exact hJ.congr fun k => Subtype.ext rfl
section unknown

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

set_option maxHeartbeats 1600000 in
/-- **`cor:adaptive`(a), (b), smoothness unknown** (`ass:H`: `AssHS` with G at `η₀`; centred coordinates). -/
theorem convolution_unknown (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) :
    ∀ η ∈ H, ∀ (T : ∀ n, EuclideanSpace ℝ (Fin (N n)) → EuclideanSpace ℝ (Fin (p + 2)))
      (Lm : Measure (EuclideanSpace ℝ (Fin (p + 2)))) [IsProbabilityMeasure Lm],
      IsRegularEst (fun (u : EuclideanSpace ℝ (Fin (p + 2))) n => tLaw_56a (fun n u e => gridSig_56a h m
        (fun ω => Real.exp (L e (jetPt_56a x₀ h (centDelta Dd (L η0) x₀ h) n u) ω)) n) n u η) T Lm →
      ∃ M : Measure (EuclideanSpace ℝ (Fin (p + 2))), IsProbabilityMeasure M ∧ Lm = multivariateGaussian 0 Γ⁻¹ ∗ M := by
  have hηs := hH.η0_mem
  set Δ := centDelta Dd (L η0) x₀ h with hΔd
  have hE := hH.E η0 hηs
  have hF := hH.F η0 hηs
  have hLS := hH.logScale η0 hηs
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 hG
  set D := (centNuisCov hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm).toCovData with hD
  let A : P3Atoms (p + 2) r D.N := trivAtoms (p + 2) r D.N
  obtain ⟨-, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨CG, hCG⟩ := hG
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨-, hcond⟩ := centNuis_conds hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm hDd hDd0 hgrid' hES A
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔpos n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔpos n a).le) hES
  have hopen : ∀ n, IsOpen {u : P3Vec (p + 2) | (ofJet x₀ + WithLp.toLp 2 fun b => Δ n b * u b) ∈
      cmTheta d x₀ U (h n)} := fun n =>
    ((centModel hE hF hU hUc hx₀ hLS N η0 Δ none h m hΔpos hh hh1 hm).isOpen n).preimage (by fun_prop)
  refine fun η hη T Lm _ hreg => conv_of_facts (D := D) (A := A) (fun R => ?_)
    ⟨hΓ, hηs, fun η hη => (hcond η hη).1, fun η hη => (hcondH η hη).1, fun η hη => (hcondH η hη).2.1,
      fun η hη => (hcondH η hη).2.2.1, fun η hη => (hcondH η hη).2.2.2⟩ hη T Lm hreg
  filter_upwards [centModel_ball_sub hE hF hU hUc hx₀ hLS N η0 Δ none h m hΔpos hh hh1 hm hΔ0 hΔlog R]
    with n hn u hu e he
  have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) R :=
    mem_closedBall_zero_iff.2 ((norm_ofLp_le_euclid u).trans hu)
  filter_upwards [(hopen n).mem_nhds (hn hu').1] with u' hu'
  exact (centNuisCov_Sig_true_56a hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm n hu' he).1

end unknown
namespace P3FoldModelABH
/-- **`cor:adaptive`(a), (b), smoothness known**: Assumption H with Assumptions A–B on `Θ' × H`, (B2) at `(ϑ₀,e)`,
`e ∈ H` (`hfH`, `hfH'`; for `∂_af` at `(ϑ₀,η₀)`: `hgω`, `hgω'`), Assumption C at `η₀`. -/
theorem convolution_known (M : P3FoldModelABH q r d) (hq : 0 < q)
    (hN : ∀ n, 0 < M.N n) (hB : M.AssBC2H) (heven : M.EvenH) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {Aω : ℝ} (hAω : 0 ≤ Aω)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    ∀ η ∈ M.H, ∀ (T : ∀ n, EuclideanSpace ℝ (Fin (M.N n)) → EuclideanSpace ℝ (Fin q))
      (Lm : Measure (EuclideanSpace ℝ (Fin q))) [IsProbabilityMeasure Lm],
      IsRegularEst (fun (u : EuclideanSpace ℝ (Fin q)) n =>
        tLaw_56a (M.trueSig_56a ((volume (closure Dd)).toReal / (2 * π) ^ d)) n u η) T Lm →
      ∃ M : Measure (EuclideanSpace ℝ (Fin q)), IsProbabilityMeasure M ∧ Lm = multivariateGaussian 0 Γ⁻¹ ∗ M := by
  obtain ⟨h1, A, h2⟩ := known_facts_56a M.noNoise_56a hq hN hB heven hd hDm hDd hDd0 hDf hgrid hAω hgω hgω' hfH hfH'
    hh0 hγd hC1 hC2 hΓ (noNoise_Hi_56a hJ) rfl
  exact fun η hη T Lm _ hreg => conv_of_facts h1 h2 hη T Lm hreg

end P3FoldModelABH
end MLEJets.Bridge
