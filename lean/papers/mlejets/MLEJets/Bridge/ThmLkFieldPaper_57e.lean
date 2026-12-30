import MLEJets.Bridge.ThmLkMainPaper_57e
import MLEJets.Bridge.ThmLkFieldBundle_56e

/-!
# `thm:lk-field`, all clauses, nothing bounded for fixed `n`

**`thm_lk_field_paper_57e`**: (i) from the equivalence of the field laws and the density of the design; (ii) under the
local hypotheses; (iii) under the hypotheses of `thm:lk-main`(c) at every `η ∈ H`; (iv) under the hypotheses of
`thm:lk-main`(d) (`LkAll_56e`, the hypotheses `sec:lk-hyp`): (d1) and all the conclusions `FieldArgmax_56e`, for the
maximisation over any `U'ₙ ⊇ Uₙ` when the maximiser lies in `Uₙ` with probability tending to one; and the last sentence
of (iv): the conclusions for any `(û,η̂)` satisfying (d1) and (d3) (the latter with asymptotic equicontinuity of
`η ↦ Lₙ(η)`, weaker than a Lipschitz constant `O_P(1)`). The "e.g." criterion for the equivalence is
`fieldEquiv_of_ellip_log_56e`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton Set
open GaussianLean.Skeleton.LK MLEJets.HSAnalysis MLEJets.NlBeta
open AsymptoticStats (FieldEquiv scoreLikVec ExperimentsConverge_56e AsymEquicontInProb UnifQuadApproxOn)
open scoped ENNReal InnerProductSpace

section Generic

variable {q r : ℕ} {X : Type*} [MeasurableSpace X] {D : P3CovData q r} {R : L2Rep q (P3Vec r) D.N X}
  {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {𝒰 U : ℕ → Set (P3Vec q)} {H H₁ : Set (P3Vec r)}

lemma sq_norm_toLp_57e (w : Fin q → ℝ) : ‖(WithLp.toLp 2 w : P3Vec q)‖ ^ 2 = w ⬝ᵥ w := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

/-- The local hypotheses in the form used for (ii), (iii). -/
theorem LkLoc_56e.toU (h : LkLoc_56e D.covData R V) : RevR.LkLocalU D R V := by
  refine ⟨h.whitens, h.base, h.localM, h.reg, ?_⟩
  obtain ⟨c, C, hc, hev⟩ := h.eig
  refine ⟨c, C, hc, hev.mono fun n hn u => ?_⟩
  have h1 := hn u.ofLp
  rw [← sq_norm_toLp_57e, WithLp.toLp_ofLp] at h1
  have e : quad (D.covData.info n D.covData.η₀) u.ofLp = P3qf (infoN_56e D n D.η0) u := by
    rw [show D.covData.info n D.covData.η₀ = infoN_56e D n D.η0 from covData_info_56e n D.η0]; rfl
  rw [e] at h1
  exact h1

/-- **Asymptotic equicontinuity of `η ↦ Lₙ(0,η)`** on `H`, for the covariance experiment. -/
theorem LkAll_56e.equi {m : ℕ → ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {U 𝒰 : ℕ → Set (Fin q → ℝ)}
    {H H₁ : Set N} (h : LkAll_56e C R V U 𝒰 H H₁) :
    AsymEquicontInProb (Pb C.toExper C.toExper.η₀) (fun n η ω => C.toExper.L n 0 η ω) H := by
  intro ε hε γ hγ
  obtain ⟨δ₁, hδ₁, h1⟩ := h.chaosEqui 0 (ε / 2) γ (half_pos hε) hγ
  obtain ⟨δ₂, hδ₂, h2⟩ := h.kEqui 0 (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  refine le_trans (measure_mono ?_) hn1
  rintro ω ⟨η, hη, η', hη', hd, hle⟩
  have h0 : (0 : Fin q → ℝ) ∈ Metric.closedBall (0 : Fin q → ℝ) 0 := Metric.mem_closedBall_self le_rfl
  have hdd : dist ((0 : Fin q → ℝ), η) (0, η') = dist η η' := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  refine ⟨(0, η), ⟨h0, hη⟩, (0, η'), ⟨h0, hη'⟩, hdd ▸ hd.trans_le (min_le_left _ _), ?_⟩
  have hk := hn2 (0, η) ⟨h0, hη⟩ (0, η') ⟨h0, hη'⟩ (hdd ▸ hd.trans_le (min_le_right _ _))
  have hle' : ε ≤ |C.logLik n 0 η ω - C.logLik n 0 η' ω| := hle
  rw [C.logLik_eq_chaos_sub_kl, C.logLik_eq_chaos_sub_kl] at hle'
  have e : ∀ a b c d : ℝ, a - b - (c - d) = (a - c) - (b - d) := fun a b c d => by ring
  rw [e] at hle'
  have h3 := abs_sub (chaosV C n 0 η ω - chaosV C n 0 η' ω) (C.klM n 0 η - C.klM n 0 η')
  have h4 : ε ≤ |chaosV C n 0 η ω - chaosV C n 0 η' ω| + |C.klM n 0 η - C.klM n 0 η'| := hle'.trans h3
  simp only at hk ⊢
  linarith

/-- **(d3) and (d1) on any sample space carrying the data**, `(û,η̂)` maximising over `Uₙ × H₁` on events of
probability tending to one (they may depend on the whole sample point), and equicontinuity of `η ↦ Lₙ(η)`. -/
theorem lk_d13_57e (h : LkAll_56e D.covData R V (preQ_56e U) (preQ_56e 𝒰) H H₁) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (y : ∀ n, Ω → Fin (D.N n) → ℝ) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = D.law n 0 D.η0) {uh : ℕ → Ω → P3Vec q} {eh : ℕ → Ω → P3Vec r}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
      dataL_56e D n u η (y n ω) ≤ dataL_56e D n (uh n ω) (eh n ω) (y n ω))}) atTop (𝓝 0)) :
    AsymEquicontInProb (Ω := fun _ => Ω) (fun _ => μ) (fun n η ω => dataL_56e D n 0 η (y n ω)) H ∧
    (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |dataL_56e D n u η (y n ω) - dataL_56e D n 0 η (y n ω) -
        (inner ℝ u (dataZ_56e D n D.η0 (y n ω)) - P3qf (infoN_56e D n D.η0) u / 2)|}) atTop (𝓝 0)) ∧
    TendstoInMeasure μ (fun n ω => uh n ω - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (y n ω))) atTop 0 := by
  set C := D.covData with hC
  have hP := h.sets
  have hH₁ : H₁ ⊆ H := hP.2.2.2.2.2.2.2.2.1
  obtain ⟨η₁, hη₁⟩ := hP.2.2.2.2.2.2.2.2.2.2
  have hUb : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P3Vec q) T ⊆ U n := fun T =>
    (hP.2.2.1 T).mono fun n hn u hu => by
      have h1 : u.ofLp ∈ preQ_56e U n := hn (mem_closedBall_zero_iff.2
        ((show ‖u.ofLp‖ ≤ ‖u‖ from norm_le_norm_toLp u.ofLp).trans (mem_closedBall_zero_iff.1 hu)))
      exact h1
  have hlaw' : ∀ n, μ.map (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) =
      multivariateGaussian 0 (C.Sig n 0 C.η₀) := by
    intro n
    have e : (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) = WithLp.toLp 2 ∘ y n := rfl
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (PiLp.continuous_toLp 2 _).measurable.aemeasurable (hy n), hlaw n]
    show ((multivariateGaussian 0 (D.Sig n 0 D.η0)).map WithLp.ofLp).map (WithLp.toLp 2) = _
    rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable]
    exact Measure.map_id
  have hy' : ∀ n, AEMeasurable (fun ω => (WithLp.toLp 2 (y n ω) : EuclideanSpace ℝ (Fin (D.N n)))) μ := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hy n)
  have hpt : ∀ n (u : P3Vec q) η ω, dataL_56e D n u η (y n ω) = C.logLik n u.ofLp η (WithLp.toLp 2 (y n ω)) :=
    fun n u η ω => (D.isCovModel_toModel (P3Atoms.triv q r D.N)).logLikY_eq n u.ofLp η (WithLp.toLp 2 (y n ω))
  have hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, dataL_56e D n u η (y n ω) = C.logLik n u.ofLp η (WithLp.toLp 2 (y n ω)) :=
    fun n => ae_of_all _ fun ω u η _ => hpt n u η ω
  have hZ : ∀ n, ∀ᵐ ω ∂μ, (dataZ_56e D n D.η0 (y n ω)).ofLp = C.score n C.η₀ (WithLp.toLp 2 (y n ω)) := fun n =>
    ae_of_all _ fun ω => (covData_score_56e n D.η0 (y n ω)).symm
  have hEig : EigBdd (fun n => infoN_56e D n D.η0) := by
    have e : (fun n => infoN_56e D n D.η0) = fun n => C.info n C.η₀ := funext fun n => (covData_info_56e n D.η0).symm
    rw [e]; exact h.loc.eig
  have hd3E : UnifQuadApproxOn (Pb C.toExper C.toExper.η₀) (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω)
      (fun n => C.toExper.Z n C.toExper.η₀) (fun n => C.toExper.Γ n C.toExper.η₀) H₁ := fun T ε hε =>
    tendsto_zero_of_le' (h.d3 T ε hε) (Eventually.of_forall fun n => measure_mono fun ω hω => by
      obtain ⟨u, hu, η, hη, hle⟩ := hω
      exact ⟨u, hu, η, hH₁ hη, hle⟩)
  obtain ⟨c', C₀', hc', hk⟩ := h.klM_lower
  have hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c' * ‖u.ofLp‖ ^ 2 - C₀' ≤ C.klM n u.ofLp η :=
    hk.mono fun n hn u hu η hη => hn u.ofLp hu η (hH₁ hη)
  obtain ⟨Ke, hKe0, hKe⟩ := exists_sq_norm_toLp_le q
  have hkl' : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c' / Ke ^ 2 * ‖u‖ ^ 2 - C₀' ≤ C.klM n u.ofLp η := by
    filter_upwards [hkl] with n hn u hu η hη
    refine le_trans (sub_le_sub_right ?_ _) (hn u hu η hη)
    have h1 := hKe u.ofLp
    rw [WithLp.toLp_ofLp] at h1
    calc _ ≤ c' / Ke ^ 2 * (Ke ^ 2 * ‖u.ofLp‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp
  have ht : TailHSBody C (preQ_56e U) H₁ := h.tail hP.2.2.2.1 hH₁
  have hcg : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁)) (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀)) :=
    (c3_of_cov_eigen C.isCovExper_toExper ((h.nuis_at (hH₁ hη₁)).condEigen h.loc)).2
  have hin := covPath_inputs_of_far C μ (fun n ω => WithLp.toLp 2 (y n ω)) hy' hlaw' hUb
    (Lik := fun n u η ω => dataL_56e D n u η (y n ω)) hpath (Z := fun n ω => dataZ_56e D n D.η0 (y n ω)) hZ
    (Γ := fun n => infoN_56e D n D.η0) (fun n => (covData_info_56e n D.η0).symm) hEig hmax hd3E (by positivity) hkl'
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ hcg
  have hex := expand_of_covPath_of_far C μ (fun n ω => WithLp.toLp 2 (y n ω)) hy' hlaw' hUb
    (Lik := fun n u η ω => dataL_56e D n u η (y n ω)) hpath (Z := fun n ω => dataZ_56e D n D.η0 (y n ω)) hZ
    (Γ := fun n => infoN_56e D n D.η0) (fun n => (covData_info_56e n D.η0).symm) hEig hmax hd3E (by positivity) hkl'
    (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁ hcg
  refine ⟨fun ε hε γ hγ => ?_, fun T ε hε => ?_, hex⟩
  · obtain ⟨δ, hδ, hev⟩ := h.equi ε hε γ hγ
    refine ⟨δ, hδ, hev.mono fun n hn => le_trans ?_ hn⟩
    refine le_trans (measure_mono ?_) ((Measure.le_map_apply (hy' n) _).trans
      (le_of_eq (congrArg (fun ν : Measure _ => ν _) (hlaw' n))))
    rintro ω ⟨η, hη, η', hη', hd, hle⟩
    refine ⟨η, hη, η', hη', hd, ?_⟩
    beta_reduce at hle
    rw [hpt, hpt] at hle
    exact hle
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hin.1 T ε hε) (fun _ => zero_le)
      fun n => measure_mono ?_
    rintro ω ⟨u, hu, η, hη, hle⟩
    refine ⟨u.ofLp, (show ‖u.ofLp‖ ≤ ‖u‖ from norm_le_norm_toLp u.ofLp).trans hu, η, hη, ?_⟩
    have e : AsymptoticStats.quadCrit (infoN_56e D n D.η0) (dataZ_56e D n D.η0 (y n ω)).ofLp u.ofLp =
        inner ℝ u (dataZ_56e D n D.η0 (y n ω)) - P3qf (infoN_56e D n D.η0) u / 2 := by
      rw [AsymptoticStats.quadCrit, PiLp.inner_apply, P3qf, dotProduct]
      have : ∀ i, inner ℝ (u i) (dataZ_56e D n D.η0 (y n ω) i) = u.ofLp i * (dataZ_56e D n D.η0 (y n ω)).ofLp i :=
        fun i => by simp [mul_comm]
      simp only [this]
      ring
    rw [e]; exact hle

end Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **`thm:lk-field`**, clauses (i)-(iv) (see the module docstring). -/
theorem thm_lk_field_paper_57e (D : P3CovData q r) (μ : P3Vec r → Measure E) [∀ η, IsFiniteMeasure (μ η)]
    (x : ∀ n, Fin (D.N n) → E) (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j))
    {Dd : Set E} (hD : FieldDesignDense Dd x) {H : Set (P3Vec r)} (h0H : D.η0 ∈ H)
    (hequiv : ∀ η ∈ H, FieldEquiv (μ D.η0) Dd (gaussianField (μ η))) :
    -- (i)
    (∀ η ∈ H, TendstoInMeasure (gaussianField (μ D.η0)) (fun n y => dataL_56e D n 0 η (fieldEval (x n) y)) atTop
        (fun y => limL_56e Dd (μ D.η0) (μ η) fun t => y t) ∧
      P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0)) ∧
    ∀ (R : L2Rep q (P3Vec r) D.N X) (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ), RevR.LkLocalU D R V →
    -- (ii)
    ((∀ u : ℕ → P3Vec q, (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (W : (E → ℝ) → ℝ),
        Measurable[GaussianLean.fieldSigma Dd] W → (∃ B, ∀ y, |W y| ≤ B) →
        Tendsto (fun n =>
          (∫ y, Complex.exp (Complex.I * s * inner ℝ (u n) (dataZ_56e D n D.η0 (fieldEval (x n) y))) * W y
            ∂(gaussianField (μ D.η0))) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (infoN_56e D n D.η0) (u n))) * ∫ y, (W y : ℂ) ∂(gaussianField (μ D.η0)))
          atTop (𝓝 0)) ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), Tendsto φ atTop atTop →
        Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ) →
        ∀ (k : ℕ) (ηs : Fin k → P3Vec r), (∀ j, ηs j ∈ H) → TendstoInDistribution
          (fun i y => scoreLikVec (dataZ_56e D (φ i) D.η0 (fieldEval (x (φ i)) y)).ofLp
            (fun j => dataL_56e D (φ i) 0 (ηs j) (fieldEval (x (φ i)) y))) atTop
          (fun p => scoreLikVec p.2.ofLp fun j => limL_56e Dd (μ D.η0) (μ (ηs j)) fun t => p.1 t)
          (fun _ => gaussianField (μ D.η0)) ((gaussianField (μ D.η0)).prod (multivariateGaussian 0 Γ))) ∧
    -- (iii)
    ((∀ η ∈ H, RevR.LkNuisU D R η) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), Tendsto φ atTop atTop →
        Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ) → Γ.PosDef ∧
        ExperimentsConverge_56e (I := P3Vec q × H) (fun i p => D.law (φ i) p.1 p.2)
          (fun p => (multivariateGaussian p.1 Γ⁻¹).prod (fieldOn_56e Dd (μ p.2)))) ∧
    -- (iv), from the hypotheses of `thm:lk-main`(d); maximisation over any `U'ₙ ⊇ Uₙ`
    (∀ (𝒰 U U' : ℕ → Set (P3Vec q)) (H₁ : Set (P3Vec r)),
      LkAll_56e D.covData R V (preQ_56e U) (preQ_56e 𝒰) H H₁ → (∀ n, U n ⊆ U' n) →
      ∀ (uh : ℕ → (E → ℝ) → P3Vec q) (eh : ℕ → (E → ℝ) → P3Vec r),
        Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U' n, ∀ η ∈ H₁,
          dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))})
          atTop (𝓝 0) →
        TendstoInMeasure (gaussianField (μ D.η0))
          (fun n y => uh n y - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y))) atTop 0 ∧
        FieldArgmax_56e D μ x Dd H H₁ uh eh) ∧
    -- (iv), last sentence: from (d1), (d3) at the maximisers
    (IsCompact H → ∀ (H₁ : Set (P3Vec r)), IsClosed H₁ → H₁ ⊆ H → H₁.Nonempty →
      ∀ (U : ℕ → Set (P3Vec q)) (uh : ℕ → (E → ℝ) → P3Vec q) (eh : ℕ → (E → ℝ) → P3Vec r),
      Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
          dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))})
          atTop (𝓝 0) →
      TendstoInMeasure (gaussianField (μ D.η0))
          (fun n y => uh n y - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y))) atTop 0 →
      (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => gaussianField (μ D.η0) {y | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
          ε ≤ |dataL_56e D n u η (fieldEval (x n) y) - dataL_56e D n 0 η (fieldEval (x n) y) -
          (inner ℝ u (dataZ_56e D n D.η0 (fieldEval (x n) y)) - P3qf (infoN_56e D n D.η0) u / 2)|}) atTop (𝓝 0)) →
      AsymEquicontInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField (μ D.η0))
        (fun n η y => dataL_56e D n 0 η (fieldEval (x n) y)) H →
      FieldArgmax_56e D μ x Dd H H₁ uh eh) := by
  obtain ⟨h1, h2⟩ := thm_lk_field_bundle_56e (X := X) D μ x hcov hD h0H hequiv
  refine ⟨h1, fun R V h => ?_⟩
  obtain ⟨a, b, -, -⟩ := h2 R V h
  set A := P3Atoms.triv q r D.N
  refine ⟨a, b, fun 𝒰 U U' H₁ hG hUU uh eh hmax => ?_, fun hHc H₁ hc hs hn U uh eh hmax hd1 hd3 hE =>
    fieldArgmax_of_d_56e hcov hD hHc hc hs hn hequiv A (h.gaussCond A) h.eig hE hd3 hd1 hmax⟩
  have hmax' : Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
      dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le) fun n =>
      measure_mono fun y hy hy' => hy ⟨hy'.1, hy'.2.1, fun u hu η hη => hy'.2.2 u (hUU n hu) η hη⟩
  have hP := hG.sets
  obtain ⟨hE, hd3, hd1⟩ := lk_d13_57e hG (gaussianField (μ D.η0)) (fun n y => fieldEval (x n) y)
    (fun n => (measurable_fieldEval (x n)).aemeasurable) (fun n => law_eval_56e hcov n D.η0) hmax'
  exact ⟨hd1, fieldArgmax_of_d_56e hcov hD hP.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.1
    hP.2.2.2.2.2.2.2.2.2.2 hequiv A (h.gaussCond A) h.eig hE hd3 hd1 hmax'⟩

end MLEJets.Bridge
#print axioms MLEJets.Bridge.thm_lk_field_paper_57e
