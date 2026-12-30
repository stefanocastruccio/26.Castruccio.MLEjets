import MLEJets.Bridge.ComposeField

/-!
# `thm:lk-field`(ii), (iv) for a field model from the matrix conditions and the inputs of `thm:lk-main`(d)

`MLEJets.Bridge.ComposeField` derives `thm:lk-field` for a Part 3 model linked to the field (`P3IsFieldModel`) from the
paper-hypothesis bundle `P3PaperHyp0` of the earlier route. On the `L²` route the same conclusions follow from
* (ii): the matrix conditions `P3GaussCond0` (`‖Dₙ,ₐ‖_op → 0`, `tr Dₙ,ₐ² ≤ C`), which `lem:pc-local` gives on the `L²`
  route (`p3GaussCond0_of_repMat`); stated for **bounded sequences** `uₙ` (the form used in (iv) with
  `uₙ = Γₙ⁻¹t'`): `p3LkField_ii_seq_of_gc`;
* (iv): the three inputs of `thm:lk-main`(d) (`P3LkSupMatWithin`, `P3LkKLMat`, `P3LkTailHS`) and contiguity at the
  points of `H₁`, which give (d3) (expansion part) and the tightness of `ûₙ` (`covPath_inputs_of_far`):
  `p3LkField_iv_of_inputs`. Remaining named inputs, as in `ComposeField`: `P3LkNuisLip`, `FieldRegular`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLogLik fieldLogLik field_lk_i_sub field_lk_ii_mixing quadScore quadScoreCov)
open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Set
open AsymptoticStats (UnifQuadApproxOn quadCrit argmaxSet unifConv_and_argmax_of_expansion)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {q r : ℕ} {M : P3Model q r}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {Y : M.Ω → E → ℝ} {t : ∀ n, Fin (M.N n) → E}

theorem p3FieldA_norm_tendsto_gc (hg : P3GaussCond0 M Sig dSig) (a : Fin q) :
    Tendsto (fun n => ‖p3FieldA M Sig dSig n a‖) atTop (𝓝 0) := by
  have h := (hg.hnorm a).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [p3FieldA, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

theorem p3FieldA_cov_bdd_gc (hc : P3IsCovAt M Sig dSig) (hg : P3GaussCond0 M Sig dSig) :
    ∃ C, ∀ n a b, |AsymptoticStats.quadScoreCov (p3FieldA M Sig dSig n) a b| ≤ C := by
  obtain ⟨C, hC⟩ := hg.lan.h3
  refine ⟨C / 2, fun n a b => ?_⟩
  have hsq : ∀ a, ∑ i, ∑ j, p3CovD M Sig dSig n a i j ^ 2 ≤ C := by
    intro a
    refine le_trans (le_of_eq ?_) (hC n a)
    have hs := hc.isGaussian.D_symm n a
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : p3CovD M Sig dSig n a j i = p3CovD M Sig dSig n a i j := by
      rw [← Matrix.transpose_apply (p3CovD M Sig dSig n a) i j, hs]
    rw [this, sq]
  have hpt : ∀ i j, |2 * (p3FieldA M Sig dSig n a i j * p3FieldA M Sig dSig n b i j)| ≤
      (p3CovD M Sig dSig n a i j ^ 2 + p3CovD M Sig dSig n b i j ^ 2) / 4 := by
    intro i j
    simp only [p3FieldA, Matrix.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p3CovD M Sig dSig n a i j - p3CovD M Sig dSig n b i j),
      sq_nonneg (p3CovD M Sig dSig n a i j + p3CovD M Sig dSig n b i j)]
  calc |AsymptoticStats.quadScoreCov (p3FieldA M Sig dSig n) a b|
      = |∑ i, ∑ j, 2 * (p3FieldA M Sig dSig n a i j * p3FieldA M Sig dSig n b i j)| := by
        simp only [AsymptoticStats.quadScoreCov, Matrix.of_apply, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (p3CovD M Sig dSig n a i j ^ 2 + p3CovD M Sig dSig n b i j ^ 2) / 4 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpt i j))
    _ = ((∑ i, ∑ j, p3CovD M Sig dSig n a i j ^ 2) + ∑ i, ∑ j, p3CovD M Sig dSig n b i j ^ 2) / 4 := by
        simp only [← Finset.sum_div, ← Finset.sum_add_distrib]
    _ ≤ C / 2 := by linarith [hsq a, hsq b]

/-- **`thm:lk-field`(ii) for bounded sequences, from the matrix conditions**: for every bounded sequence `uₙ`, `s ∈ ℝ`
and bounded `𝓕_D`-measurable `V`, `E₀[e^{is uₙᵀZₙ}V] - e^{-s²uₙᵀΓₙuₙ/2}E₀[V] → 0`. -/
theorem p3LkField_ii_seq_of_gc (hF : P3IsFieldModel μ M Y t) (hc : P3IsCovAt M Sig dSig)
    (hg : P3GaussCond0 M Sig dSig) {D : Set E} (hTD : ∀ n, (fieldDesign (t n) : Set E) ⊆ D) :
    ∀ (u : ℕ → P3Vec q), (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : M.Ω → ℝ), p3FieldMeas M Y D V →
      (∃ B, ∀ ω, |V ω| ≤ B) →
      Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0)) -
        Complex.exp (-(s ^ 2 / 2 * P3qf (M.Γn n M.η0) (u n))) * ∫ ω, (V ω : ℂ) ∂(M.QM M.η0)) atTop (𝓝 0) := by
  intro u ⟨Bu, hBu⟩ s V ⟨g, hg', hVg⟩ ⟨B, hB⟩
  set g' : (E → ℝ) → ℝ := fun x => max (-|B|) (min |B| (g x)) with hg'def
  have hg'm : Measurable[GaussianLean.fieldSigma D] g' :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable.comp hg'
  have hg'b : Measurable g' := hg'm.mono (GaussianLean.fieldSigma_le D) le_rfl
  have hVg' : ∀ ω, V ω = g' (Y ω) := fun ω => by
    have h1 := hB ω
    rw [hVg] at h1 ⊢
    have h2 := abs_le.1 (h1.trans (le_abs_self B))
    simp only [hg'def]
    rw [min_eq_right h2.2, max_eq_right h2.1]
  set Vc : (E → ℝ) → ℂ := fun x => (g' x : ℂ) with hVcdef
  have hVm : StronglyMeasurable[GaussianLean.fieldSigma D] Vc :=
    (@Measurable.comp _ _ _ (GaussianLean.fieldSigma D) _ _ _ _ Complex.measurable_ofReal hg'm).stronglyMeasurable
  have hVC : ∀ x, ‖Vc x‖ ≤ |B| := fun x => by
    simp only [hVcdef, Complex.norm_real, Real.norm_eq_abs, hg'def]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg B]) (min_le_left _ _)⟩
  have hu : ∃ C, ∀ n a, |(WithLp.ofLp (u n)) a| ≤ C :=
    ⟨Bu, fun n a => by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (u n) a).trans (hBu n)⟩
  have hmix := field_lk_ii_mixing μ D (fun n => fieldDesign (t n)) hTD (p3FieldW μ M t Sig)
    (fun n i => p3FieldW_mem n i) (hF.orthonormal hc) (p3FieldA M Sig dSig)
    (fun n a => p3FieldA_isHermitian hc n a) (fun a => p3FieldA_norm_tendsto_gc hg a) (p3FieldA_cov_bdd_gc hc hg)
    (fun n => WithLp.ofLp (u n)) hu s hVm hVC
  refine hmix.congr fun n => ?_
  have hq : ∀ a, Measurable fun x => AsymptoticStats.quadScore μ (p3FieldA M Sig dSig n) (p3FieldW μ M t Sig n) x a :=
    AsymptoticStats.measurable_quadScore μ _ _
  have hVcm : Measurable Vc := Complex.measurable_ofReal.comp hg'b
  have e1 : ∫ x, Complex.exp (Complex.I * ((s * ∑ a, (WithLp.ofLp (u n)) a *
        AsymptoticStats.quadScore μ (p3FieldA M Sig dSig n) (p3FieldW μ M t Sig n) x a : ℝ) : ℂ)) * Vc x
        ∂(gaussianField μ) =
      ∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0) := by
    have hm : Measurable fun x => Complex.exp (Complex.I * ((s * ∑ a, (WithLp.ofLp (u n)) a *
        AsymptoticStats.quadScore μ (p3FieldA M Sig dSig n) (p3FieldW μ M t Sig n) x a : ℝ) : ℂ)) * Vc x := by
      refine (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
        (measurable_const.mul (Finset.measurable_sum _ fun a _ => measurable_const.mul (hq a)))))).mul hVcm
    rw [← hF.law0, integral_map hF.Y_meas.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hF.Z_eq_quadScore hc n] with ω hω
    rw [hω, hVg' ω, inner_toLp_eq_sum]
    simp only [hVcdef]
    push_cast
    ring_nf
  have e2 : ∫ x, Vc x ∂(gaussianField μ) = ∫ ω, (V ω : ℂ) ∂(M.QM M.η0) := by
    rw [← hF.law0, integral_map hF.Y_meas.aemeasurable hVcm.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [hVcdef, hVg' ω])
  have e3 : P3qf (M.Γn n M.η0) (u n) =
      WithLp.ofLp (u n) ⬝ᵥ AsymptoticStats.quadScoreCov (p3FieldA M Sig dSig n) *ᵥ WithLp.ofLp (u n) := by
    rw [P3qf, P3IsFieldModel.Γn_eq_quadScoreCov hc n]
  rw [e1, e2, e3]
  congr 2
  push_cast
  ring_nf

/-- **(d3), expansion part, and the rates, from the inputs of `thm:lk-main`(d)** (`covPath_inputs_of_far`), for a
Gaussian model `M` with covariance experiment `C`. -/
theorem p3_covPath_inputs_of_inputs {C : CovData M.N q (P3Vec r)} {nobs : ℕ → ℝ}
    (hC : P3CovLik M C) (hpath : P3LikPath M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailHS M nobs C)
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsAsMax M.L U H1 uh eh) :
    UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.L n (WithLp.toLp 2 u) η ω - M.L n 0 η ω) (fun n ω => (M.Z n M.η0 ω).ofLp)
        (fun n => M.Γn n M.η0) H1 ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(M.Z n M.η0 ω).ofLp‖) ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(uh n ω).ofLp‖) := by
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc0 hev
  obtain ⟨η₁, hη₁⟩ := hAll.1.H1_ne
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := hsup calU U H H1 hAll
  obtain ⟨c', C₀, hc', hk⟩ := hkl calU U H H1 hAll
  have ht := htail calU U H H1 hAll
  exact covPath_inputs_of_far C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hAll.1.U_ball (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η)
    (Z := fun n => M.Z n M.η0) hC.Z_eq hC.Γ_eq hEig hmax
    (unifQuadApproxOn_of_lkSupMatCondWithin_comp C.isCovExper_toExper _ (by simp) hH₁ hs) hc'
    (hk.mono fun n hn u hu η hη => hn u hu η (hAll.1.H1_sub hη))
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ (contig_of_mapContig (hcontig η₁ hη₁))

/-- **`thm:lk-field`(iv) from the field links and the inputs of `thm:lk-main`(d)** (the argument of
`p3LkField_iv_of_paperHyps` with (d3) and the rates from `p3_covPath_inputs_of_inputs`). Remaining named inputs, at
the given `H`: the Lipschitz part of (d3) (`LipInProb` of `η ↦ Lₙ(0,η)` on `H`) and `FieldRegular Lc H` (continuous
paths of the version `Lc`). -/
theorem p3LkField_iv_of_inputs {C : CovData M.N q (P3Vec r)} {nobs : ℕ → ℝ}
    (hC : P3CovLik M C) (hpath : P3LikPath M C)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    (hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (C.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp))
    (hsup : P3LkSupMatWithin M nobs C) (hkl : P3LkKLMat M nobs C) (htail : P3LkTailHS M nobs C)
    (hF : P3IsFieldModel μ M Y t) {D : Set E} (hD : FieldDesignDense D t) {Lc : P3Vec r → M.Ω → ℝ}
    (hver : P3FieldVersion μ M Y D Lc)
    (hlip : AsymptoticStats.LipInProb (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n η ω => M.L n 0 η ω) H)
    (hreg : FieldRegular Lc H)
    (hequiv : ∀ η ∈ H, AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η))
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r} (hmax : M.IsAsMax M.L U H1 uh eh) :
      (∀ ε > 0, Tendsto (fun n => M.QM M.η0 {ω | ∃ η ∈ H, ε ≤ |M.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  have hP := hAll.1
  obtain ⟨hd3, -, hrate⟩ := p3_covPath_inputs_of_inputs hC hpath hAll hcontig hsup hkl htail hmax
  have hi := p3LkField_i_of_field hF hD hver
  have hpt : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => M.L n (WithLp.toLp 2 (0 : Fin q → ℝ)) η ω - Lc η ω) := fun η hη =>
    (AsymptoticStats.convP_const_iff_tendstoInMeasure _ _).2 (hi η (hequiv η hη))
  have hS : Tendsto (fun n => M.QM M.η0 {ω | ¬ ((uh n ω).ofLp ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n} ∧
      eh n ω ∈ H1 ∧ ∀ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}, ∀ η ∈ H1,
        M.L n (WithLp.toLp 2 u) η ω ≤ M.L n (WithLp.toLp 2 (uh n ω).ofLp) (eh n ω) ω)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω ⟨?_, h.2.1, fun u hu η hη => ?_⟩
    · show WithLp.toLp 2 (uh n ω).ofLp ∈ U n
      simpa using h.1
    · have := h.2.2 (WithLp.toLp 2 u) hu η hη
      simpa using this
  obtain ⟨h1, h2⟩ := unifConv_and_argmax_of_expansion (μ := M.QM M.η0) (V := Fin q → ℝ)
    (Ln := fun n u η ω => M.L n (WithLp.toLp 2 u) η ω)
    (Q := fun n u ω => quadCrit (M.Γn n M.η0) (M.Z n M.η0 ω).ofLp u) (U := fun n => {u | WithLp.toLp 2 u ∈ U n})
    hP.H_compact hP.H1_closed hP.H1_sub hpt hlip hreg.1 hreg.2 hd3 hrate hS
  refine ⟨fun ε hε => (h1 ε hε).congr fun n => rfl, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg, argmaxSet]
    using h2 ε hε

end MLEJets.Bridge
