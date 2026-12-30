import MLEJets.Bridge.FieldLimitExp_56e

/-!
# Asymptotic independence of the score and the field, and the limit experiment (common part, continued)

See `FieldLimitExp_56e`. `FieldIndep_56e` collects the conclusions of `thm:indep`; **`fieldIndep_of_lan_56e`** proves
them for a Gaussian model of data that are the values of a stationary field at the points of a dense design.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Density
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv ExperimentsConverge_56e ConvP MutContig)
open scoped ENNReal InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ}

section Defs

variable (D : P3CovData q r) (μ : P3Vec r → Measure E) [∀ η, IsFiniteMeasure (μ η)]
  (x : ∀ n, Fin (D.N n) → E) (Dd : Set E) (H : Set (P3Vec r)) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ)

/-- **The conclusions of `thm:indep`** (and of `thm:lk-field`(i)-(iii)) along the sequence `φ` (`φ = id`: the whole
sequence), under which `Γₙ → Γ`. Data `yₙ = (Y(xₙ,ᵢ))ᵢ ∼ D.law n u η` at `(ϑ₀+Δₙu,η)`; `gaussianField (μ η)` the law
of the field at `(ϑ₀,η)`, `fieldOn_56e Dd (μ η)` that of its restriction to `Dd`, `limL_56e` the log-likelihood ratio
`L(η)` of the field on `Dd`; `P₀ = P_{ϑ₀,η₀}`, `η₀ = D.η0`.
* `equiv`, `lik`, `contig`: (a), (i);
* `joint`: (b), (ii): `(Zₙ(η₀), Lₙ(η₁), …, Lₙ(η_k)) ⇒ (Z, L(η₁), …, L(η_k))` under `P₀`, the limit being defined on the
  product of the path space and `ℝ^q` with the law `P₀ ⊗ N(0,Γ)` (`Z` independent of the field);
* `mixing`: `E₀[e^{is uₙᵀZₙ}V] - e^{-s²uₙᵀΓₙuₙ/2}E₀V → 0` for bounded `uₙ` and every bounded functional `V` of the field;
* `expConv`: (c), (iii): the experiments `(P_{ϑ₀+Δₙu,η} : u ∈ ℝ^q, η ∈ H)` converge (Le Cam's weak convergence, at
  every base point) to `(N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_{Dd} : u ∈ ℝ^q, η ∈ H)`;
* `expContig`: every `P_{ϑ₀+Δₙu,η}` is mutually contiguous with `P₀`. -/
structure FieldIndep_56e : Prop where
  equiv : ∀ η ∈ H, fieldOn_56e Dd (μ η) ≪ fieldOn_56e Dd (μ D.η0) ∧ fieldOn_56e Dd (μ D.η0) ≪ fieldOn_56e Dd (μ η)
  lik : ∀ η ∈ H, TendstoInMeasure (gaussianField (μ D.η0))
    (fun n y => dataL_56e D n 0 η (fieldEval (x n) y)) atTop (fun y => limL_56e Dd (μ D.η0) (μ η) fun t => y t)
  contig : ∀ η ∈ H, P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0)
  joint : ∀ (k : ℕ) (ηs : Fin k → P3Vec r), (∀ j, ηs j ∈ H) → TendstoInDistribution
    (fun i y => scoreLikVec (dataZ_56e D (φ i) D.η0 (fieldEval (x (φ i)) y)).ofLp
      (fun j => dataL_56e D (φ i) 0 (ηs j) (fieldEval (x (φ i)) y))) atTop
    (fun p => scoreLikVec p.2.ofLp fun j => limL_56e Dd (μ D.η0) (μ (ηs j)) fun t => p.1 t)
    (fun _ => gaussianField (μ D.η0)) ((gaussianField (μ D.η0)).prod (multivariateGaussian 0 Γ))
  mixing : ∀ u : ℕ → P3Vec q, (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : (E → ℝ) → ℝ),
    Measurable[GaussianLean.fieldSigma Dd] V → (∃ B, ∀ y, |V y| ≤ B) →
    Tendsto (fun n => (∫ y, Complex.exp (Complex.I * s * inner ℝ (u n) (dataZ_56e D n D.η0 (fieldEval (x n) y))) * V y
        ∂(gaussianField (μ D.η0))) -
      Complex.exp (-(s ^ 2 / 2 * P3qf (P3norm (D.Δ n) (Matrix.of fun a b => D.infoU n 0 D.η0 a b /
        (D.Δ n a * D.Δ n b))) (u n))) * ∫ y, (V y : ℂ) ∂(gaussianField (μ D.η0))) atTop (𝓝 0)
  expConv : ExperimentsConverge_56e (I := P3Vec q × H) (fun i p => D.law (φ i) p.1 p.2)
    (fun p => (multivariateGaussian p.1 Γ⁻¹).prod (fieldOn_56e Dd (μ p.2)))
  expContig : ∀ (u : P3Vec q), ∀ η ∈ H, MutContig (fun i => D.law (φ i) 0 D.η0) (fun i => D.law (φ i) u η)

end Defs

section Proof

variable {D : P3CovData q r} {μ : P3Vec r → Measure E} [∀ η, IsFiniteMeasure (μ η)]
  {x : ∀ n, Fin (D.N n) → E}

/-- The law of the data is that of the field at the design points. -/
lemma law_eval_56e (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j)) (n : ℕ) (η : P3Vec r) :
    (gaussianField (μ η)).map (fieldEval (x n)) = D.law n 0 η :=
  map_eval_gaussianField (μ η) (x n) (D.Sig_pd n 0 η).posSemidef (hcov n η)

/-- The data sequence realised by the field. -/
def fieldReal_56e (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j)) : D.Realization where
  Ω := E → ℝ
  y n := fieldEval (x n)
  y_meas n := measurable_fieldEval (x n)
  Q η := ⟨gaussianField (μ η), inferInstance⟩
  law n η := law_eval_56e hcov n η

variable (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j)) (A : P3Atoms q r D.N)

theorem isFieldModel_56e :
    P3IsFieldModel (μ D.η0) (P3CovData.toModelOn (fieldReal_56e hcov) A) (fun ω => ω) x where
  Y_meas := measurable_id
  law0 := Measure.map_id
  data_eq _ _ := rfl
  L_eq n η := by
    have hf := measurable_fieldEval (x n)
    have hσ : GaussianLean.fieldSigma (fieldDesign (x n) : Set E) =
        MeasurableSpace.comap (fieldEval (x n)) inferInstance := by
      have e1 : (fieldDesign (x n) : Set E) = Set.range (x n) := by
        simp [fieldDesign, Finset.coe_image, Set.image_univ]
      rw [e1, fieldSigma_range_eq_comap]; rfl
    have hQ : (gaussianField (μ η)).map (fieldEval (x n)) = ((gaussianField (μ D.η0)).map (fieldEval (x n))).withDensity
        fun y => ENNReal.ofReal (Real.exp (dataL_56e D n 0 η y)) := by
      rw [law_eval_56e hcov, law_eval_56e hcov]; exact law_density_56e D n 0 η
    have hae := trimLR_comap_ae_eq (P := gaussianField (μ D.η0)) hf
      ((measurable_dataL_56e D n 0 η).exp.ennreal_ofReal) hQ
    show (fun ω => dataL_56e D n 0 η (fieldEval (x n) ω)) =ᵐ[gaussianField (μ D.η0)] _
    filter_upwards [hae] with y hy
    have hc := congrFun (trimLR_congr (P := gaussianField (μ D.η0)) (Q := gaussianField (μ η))
      hσ (GaussianLean.fieldSigma_le _) hf.comap_le) y
    have hl : p3FieldLaw (P3CovData.toModelOn (fieldReal_56e hcov) A) (fun ω => ω) η = gaussianField (μ η) :=
      Measure.map_id
    rw [hl]
    refine Eq.symm ((congrArg Real.log (hc.trans hy)).trans ?_)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

include hcov in
/-- Joint convergence of the score and the log-likelihood ratios, on the path space. -/
theorem joint_56e {Dd : Set E} (hD : FieldDesignDense Dd x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hg : P3GaussCond0 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a))
    (hΓn : Tendsto (fun i => (D.toModel A).Γn (φ i) D.η0) atTop (𝓝 Γ))
    {k : ℕ} (ηs : Fin k → P3Vec r) (hQ : ∀ j, FieldEquiv (μ D.η0) Dd (gaussianField (μ (ηs j)))) :
    TendstoInDistribution
      (fun i y => scoreLikVec (dataZ_56e D (φ i) D.η0 (fieldEval (x (φ i)) y)).ofLp
        (fun j => dataL_56e D (φ i) 0 (ηs j) (fieldEval (x (φ i)) y))) atTop
      (fun p => scoreLikVec p.2.ofLp fun j => limL_56e Dd (μ D.η0) (μ (ηs j)) fun t => p.1 t)
      (fun _ => gaussianField (μ D.η0)) ((gaussianField (μ D.η0)).prod (multivariateGaussian 0 Γ)) := by
  set M := P3CovData.toModelOn (fieldReal_56e hcov) A
  have hF := isFieldModel_56e hcov A
  have hc : P3IsCovAt M (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) :=
    (P3CovData.isCovModel_toModelOn (fieldReal_56e hcov) A).toP3IsCovAt
  have hg' : P3GaussCond0 M (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) := ⟨hg.lan, hg.hnorm⟩
  have hΓ' : Tendsto (fun i => AsymptoticStats.quadScoreCov (p3FieldA M (fun n u => D.Sig n u D.η0)
      (fun n a => D.dSig n D.η0 a) (φ i))) atTop (𝓝 Γ) :=
    hΓn.congr fun i => P3IsFieldModel.Γn_eq_quadScoreCov hc (φ i)
  have h := AsymptoticStats.field_lk_ii_joint (μ D.η0) Dd (fun n => fieldDesign (x n)) hD.subset hD.2
    (p3FieldW (μ D.η0) M x fun n u => D.Sig n u D.η0) (fun n i => p3FieldW_mem n i) (hF.orthonormal hc)
    (p3FieldA M (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a)) (fun n a => p3FieldA_isHermitian hc n a)
    (fun a => p3FieldA_norm_tendsto_gc hg' a) (fun j => gaussianField (μ (ηs j))) hQ φ hφ Γ hΓ'
  refine h.congr (fun i => ?_) ?_
  · have hZ := hF.Z_eq_quadScore hc (φ i)
    have hL : ∀ᵐ y ∂(gaussianField (μ D.η0)), ∀ j, dataL_56e D (φ i) 0 (ηs j) (fieldEval (x (φ i)) y) =
        AsymptoticStats.dataLogLik (μ D.η0) (fieldDesign (x (φ i))) (gaussianField (μ (ηs j))) y :=
      eventually_all.2 fun j => by
        have := hF.L_eq (φ i) (ηs j)
        rwa [show p3FieldLaw M (fun ω => ω) (ηs j) = gaussianField (μ (ηs j)) from Measure.map_id] at this
    have hZ' : ∀ᵐ y ∂(gaussianField (μ D.η0)), dataZ_56e D (φ i) D.η0 (fieldEval (x (φ i)) y) = WithLp.toLp 2
        (AsymptoticStats.quadScore (μ D.η0) (p3FieldA M (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) (φ i))
          (p3FieldW (μ D.η0) M x (fun n u => D.Sig n u D.η0) (φ i)) y) := hZ
    filter_upwards [hZ', hL] with y h1 h2
    rw [h1]
    simp only [h2]
  · have hall : ∀ᵐ y ∂(gaussianField (μ D.η0)), ∀ j, fieldLogLik (μ D.η0) Dd (gaussianField (μ (ηs j))) y =
        limL_56e Dd (μ D.η0) (μ (ηs j)) fun t => y t := eventually_all.2 fun j => fieldLogLik_ae_56e Dd _ _ (hQ j)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall] with p hp
    simp only [hp]

/-- `X = o_P(1)` for a function of the data at stage `n`, on the sequence space and on the data space. -/
lemma convP_data_56e {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] (η : P3Vec r)
    {F : ∀ n, (Fin (D.N n) → ℝ) → G} (hFm : ∀ n, Measurable (F n))
    (h : TendstoInMeasure (D.seqLaw η : Measure D.Ω) (fun n (ω : D.Ω) => F n (ω n)) atTop 0) :
    ConvP (fun n => D.law n 0 η) (fun n y => ‖F n y‖) := by
  intro ε hε
  rw [tendstoInMeasure_iff_norm] at h
  refine (h ε hε).congr fun n => ?_
  have hs : MeasurableSet {y | ε ≤ |‖F n y‖|} := measurableSet_le measurable_const (hFm n).norm.abs
  have e : (D.seqLaw η : Measure D.Ω).map (fun ω => ω n) = D.law n 0 η := Measure.infinitePi_map_eval _ n
  show _ = D.law n 0 η {y | ε ≤ |‖F n y‖|}
  rw [← e, Measure.map_apply (measurable_pi_apply n) hs]
  congr 1; ext ω
  show ε ≤ ‖F n (ω n) - 0‖ ↔ ε ≤ |‖F n (ω n)‖|
  rw [sub_zero, abs_norm]

lemma convP_p3contig_56e {P Q : ∀ n, Measure (Fin (D.N n) → ℝ)} (hc : P3Contig P Q)
    {X : ∀ n, (Fin (D.N n) → ℝ) → ℝ} (hX : ∀ n, Measurable (X n)) (h : ConvP P X) : ConvP Q X := fun ε hε =>
  hc _ (fun n => measurableSet_le measurable_const (hX n).abs) (h ε hε)

include hcov in
/-- **`thm:indep` / `thm:lk-field`(i)-(iii) from LAN at every `η ∈ H`** (see the module docstring;
`G n η` is `Γₙ(η)`, or any matrices with the same limit). -/
theorem fieldIndep_of_lan_56e {Dd : Set E} (hD : FieldDesignDense Dd x) {H : Set (P3Vec r)} (h0H : D.η0 ∈ H)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hequiv : ∀ η ∈ H, FieldEquiv (μ D.η0) Dd (gaussianField (μ η)))
    (hg : P3GaussCond0 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a))
    (hΓ0 : Tendsto (fun i => (D.toModel A).Γn (φ i) D.η0) atTop (𝓝 Γ))
    {G : ℕ → P3Vec r → Matrix (Fin q) (Fin q) ℝ} (hΓn : ∀ η ∈ H, Tendsto (fun i => G (φ i) η) atTop (𝓝 Γ))
    (hcontig : ∀ η ∈ H, P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0))
    (hZ : ∀ η ∈ H, TendstoInMeasure ((D.toModel A).QM D.η0)
      (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0)
    (hLAN : ∀ η ∈ H, ∀ u : P3Vec q, TendstoInMeasure ((D.toModel A).QM η)
      (fun n ω => (D.toModel A).L n u η ω - (D.toModel A).L n 0 η ω -
        (inner ℝ u ((D.toModel A).Z n η ω) - (1 / 2) * P3qf (G n η) u)) atTop 0) :
    FieldIndep_56e D μ x Dd H φ Γ := by
  set ν := μ D.η0 with hν
  have hF := isFieldModel_56e hcov A
  have hcm : P3IsCovAt (P3CovData.toModelOn (fieldReal_56e hcov) A) (fun n u => D.Sig n u D.η0)
      (fun n a => D.dSig n D.η0 a) := (P3CovData.isCovModel_toModelOn (fieldReal_56e hcov) A).toP3IsCovAt
  have hjoint := fun (k : ℕ) (ηs : Fin k → P3Vec r) (hηs : ∀ j, ηs j ∈ H) =>
    joint_56e hcov A hD hφ hg hΓ0 ηs fun j => hequiv _ (hηs j)
  have hΓt : Γᵀ = Γ := by
    have := hΓ.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hdet : IsUnit Γ.det := isUnit_iff_ne_zero.2 hΓ.det_pos.ne'
  -- the expansion under `P₀`
  have hexp : ∀ (u : P3Vec q), ∀ η ∈ H, ConvP (fun i => D.law (φ i) 0 D.η0) (fun i y =>
      |dataL_56e D (φ i) u η y - (inner ℝ u (dataZ_56e D (φ i) D.η0 y) - P3qf Γ u / 2 + dataL_56e D (φ i) 0 η y)|) := by
    intro u η hη
    have mL := fun n v => measurable_dataL_56e D n v η
    have mZ := fun n e => measurable_dataZ_56e D n e
    have a1 : ConvP (fun n => D.law n 0 D.η0) (fun n y => ‖dataL_56e D n u η y - dataL_56e D n 0 η y -
        (inner ℝ u (dataZ_56e D n η y) - (1 / 2) * P3qf (G n η) u)‖) := by
      have m1 : ∀ n, Measurable fun y => dataL_56e D n u η y - dataL_56e D n 0 η y -
        (inner ℝ u (dataZ_56e D n η y) - (1 / 2) * P3qf (G n η) u) := fun n =>
        ((mL n u).sub (mL n 0)).sub ((measurable_const.inner (mZ n η)).sub_const _)
      exact convP_p3contig_56e (hcontig η hη).1 (fun n => (m1 n).norm) (convP_data_56e η m1 (hLAN η hη u))
    have a2 : ConvP (fun n => D.law n 0 D.η0) (fun n y => ‖dataZ_56e D n η y - dataZ_56e D n D.η0 y‖) :=
      convP_data_56e D.η0 (fun n => (mZ n η).sub (mZ n D.η0)) (hZ η hη)
    have a3 : Tendsto (fun i => P3qf Γ u / 2 - (1 / 2) * P3qf (G (φ i) η) u) atTop (𝓝 0) := by
      have hc : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => P3qf M u := by unfold P3qf; fun_prop
      have := (((hc.tendsto Γ).comp (hΓn η hη)).const_mul (1 / 2)).const_sub (P3qf Γ u / 2)
      simpa [Function.comp_def, div_eq_inv_mul] using this
    have b1 : ConvP (fun i => D.law (φ i) 0 D.η0) _ := fun ε hε => (a1 ε hε).comp hφ
    have b2 : ConvP (fun i => D.law (φ i) 0 D.η0) _ := fun ε hε => ((a2.const_mul ‖u‖) ε hε).comp hφ
    refine ((b1.add b2).add (ConvP.of_tendsto a3).abs).of_abs_le fun i y => ?_
    rw [abs_abs]
    refine le_trans ?_ (le_abs_self _)
    have hin : |inner ℝ u (dataZ_56e D (φ i) η y) - inner ℝ u (dataZ_56e D (φ i) D.η0 y)| ≤
        ‖u‖ * ‖dataZ_56e D (φ i) η y - dataZ_56e D (φ i) D.η0 y‖ := by
      rw [← inner_sub_right]; exact abs_real_inner_le_norm _ _
    have e : dataL_56e D (φ i) u η y - (inner ℝ u (dataZ_56e D (φ i) D.η0 y) - P3qf Γ u / 2 + dataL_56e D (φ i) 0 η y) =
        (dataL_56e D (φ i) u η y - dataL_56e D (φ i) 0 η y -
          (inner ℝ u (dataZ_56e D (φ i) η y) - (1 / 2) * P3qf (G (φ i) η) u)) +
        (inner ℝ u (dataZ_56e D (φ i) η y) - inner ℝ u (dataZ_56e D (φ i) D.η0 y)) +
        (P3qf Γ u / 2 - (1 / 2) * P3qf (G (φ i) η) u) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [← Real.norm_eq_abs (dataL_56e D (φ i) u η y - dataL_56e D (φ i) 0 η y - _)]
    exact add_le_add (add_le_add le_rfl hin) le_rfl
  -- the limit log-likelihood ratios
  set ℓ : P3Vec q × H → P3Vec q × (Dd → ℝ) → ℝ := fun p z =>
    WithLp.ofLp p.1 ⬝ᵥ (Γ *ᵥ WithLp.ofLp z.1) - P3qf Γ p.1 / 2 + limL_56e Dd ν (μ p.2) z.2 with hℓ
  have hℓm : ∀ p, Measurable (ℓ p) := fun p => by
    refine Measurable.add ?_ ((measurable_limL_56e Dd ν (μ p.2)).comp measurable_snd)
    exact (by fun_prop : Measurable fun z : P3Vec q × (Dd → ℝ) =>
      WithLp.ofLp p.1 ⬝ᵥ (Γ *ᵥ WithLp.ofLp z.1) - P3qf Γ p.1 / 2)
  set b₀ : P3Vec q × H := (0, ⟨D.η0, h0H⟩)
  set Pl : P3Vec q × H → Measure (P3Vec q × (Dd → ℝ)) := fun p =>
    (multivariateGaussian p.1 Γ⁻¹).prod (fieldOn_56e Dd (μ p.2))
  have hdl : ∀ p, Pl p = (Pl b₀).withDensity fun z => ENNReal.ofReal (Real.exp (ℓ p z)) := by
    intro p
    have h1 := MLEJets.Shared56b.gauss_shift_56b hΓ (WithLp.ofLp p.1)
    have h2 := fieldOn_density_56e Dd ν (μ p.2) (hequiv _ p.2.2)
    have mg : Measurable fun z : P3Vec q => ENNReal.ofReal (Real.exp (WithLp.ofLp p.1 ⬝ᵥ (Γ *ᵥ z.ofLp) -
        GaussianLean.Skeleton.LK.quad Γ (WithLp.ofLp p.1) / 2)) := by fun_prop
    show (multivariateGaussian (WithLp.toLp 2 (WithLp.ofLp p.1)) Γ⁻¹).prod (fieldOn_56e Dd (μ p.2)) = _
    rw [h1, h2, prod_withDensity mg (measurable_limL_56e Dd ν (μ p.2)).exp.ennreal_ofReal]
    congr 1; funext z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    rfl
  -- convergence of the log-likelihood ratios under `P₀`
  have hconv : ∀ (k : ℕ) (p : Fin k → P3Vec q × H), TendstoInDistribution
      (fun i y => (WithLp.toLp 2 fun j => dataL_56e D (φ i) (p j).1 (p j).2 y : EuclideanSpace ℝ (Fin k))) atTop
      (fun z => WithLp.toLp 2 fun j => ℓ (p j) z) (fun i => D.law (φ i) 0 D.η0) (Pl b₀) := by
    intro k p
    set g : EuclideanSpace ℝ (Fin q ⊕ Fin k) → EuclideanSpace ℝ (Fin k) := fun v =>
      WithLp.toLp 2 fun j => ∑ a, (p j).1 a * v (Sum.inl a) - P3qf Γ (p j).1 / 2 + v (Sum.inr j) with hgdef
    have hgc : Continuous g := by simp only [g]; fun_prop
    set Xd : ∀ i, (Fin (D.N (φ i)) → ℝ) → EuclideanSpace ℝ (Fin q ⊕ Fin k) := fun i y =>
      scoreLikVec (dataZ_56e D (φ i) D.η0 y).ofLp (fun j => dataL_56e D (φ i) 0 (p j).2 y)
    have hXdm : ∀ i, Measurable (Xd i) := fun i => AsymptoticStats.measurable_scoreLikVec
      (fun a => (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_dataZ_56e D (φ i) D.η0)))
      (fun j => measurable_dataL_56e D (φ i) 0 (p j).2)
    have hJ := (hjoint k (fun j => (p j).2) fun j => (p j).2.2).continuous_comp hgc
    set lim₁ : (E → ℝ) × P3Vec q → EuclideanSpace ℝ (Fin q ⊕ Fin k) := fun z =>
      scoreLikVec z.2.ofLp fun j => limL_56e Dd ν (μ (p j).2) fun t => z.1 t
    have hlim₁ : Measurable lim₁ := AsymptoticStats.measurable_scoreLikVec
      (fun a => (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
      (fun j => (measurable_limL_56e Dd ν (μ (p j).2)).comp ((measurable_restr_56e Dd).comp measurable_fst))
    set lim : P3Vec q × (Dd → ℝ) → EuclideanSpace ℝ (Fin k) := fun z => WithLp.toLp 2 fun j => ℓ (p j) z
    have hlimm : Measurable lim := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hℓm (p j))
    -- the two descriptions of the limit law
    have hGmap : (multivariateGaussian 0 Γ⁻¹).map (fun z : P3Vec q => (WithLp.toLp 2 (Γ *ᵥ z.ofLp) : P3Vec q)) =
        multivariateGaussian 0 Γ := by
      have h := GaussianLean.map_multivariateGaussian Γ⁻¹ Γ hΓ.inv.posSemidef
      rw [hΓt, Matrix.mul_nonsing_inv _ hdet, one_mul] at h
      rw [← h]; congr 1
    have hmid : (Pl b₀).map lim = ((gaussianField ν).prod (multivariateGaussian 0 Γ)).map (g ∘ lim₁) := by
      have e1 : (gaussianField ν).prod (multivariateGaussian 0 Γ) =
          ((gaussianField ν).prod (multivariateGaussian 0 Γ⁻¹)).map
            (Prod.map id fun z : P3Vec q => (WithLp.toLp 2 (Γ *ᵥ z.ofLp) : P3Vec q)) := by
        rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), hGmap, Measure.map_id]
      have e2 : Pl b₀ = ((gaussianField ν).prod (multivariateGaussian 0 Γ⁻¹)).map
          (fun w => (w.2, fun t : Dd => w.1 t)) := by
        have h := Measure.map_prod_map (multivariateGaussian (0 : P3Vec q) Γ⁻¹) (gaussianField ν) measurable_id
          (measurable_restr_56e Dd)
        rw [Measure.map_id] at h
        refine h.trans ?_
        rw [← Measure.prod_swap, Measure.map_map (measurable_id.prodMap (measurable_restr_56e Dd)) measurable_swap]
        rfl
      rw [e1, e2, Measure.map_map hlimm (show Measurable fun w : (E → ℝ) × P3Vec q =>
        (w.2, fun t : Dd => w.1 t) from measurable_snd.prodMk ((measurable_restr_56e Dd).comp measurable_fst)),
        Measure.map_map (hgc.measurable.comp hlim₁) (measurable_id.prodMap (by fun_prop))]
      congr 1
    have hbase : TendstoInDistribution (fun i y => g (Xd i y)) atTop lim (fun i => D.law (φ i) 0 D.η0) (Pl b₀) := by
      refine ⟨fun i => (hgc.measurable.comp (hXdm i)).aemeasurable, hlimm.aemeasurable, ?_⟩
      convert hJ.tendsto using 2 with i
      · apply Subtype.ext
        show (D.law (φ i) 0 D.η0).map _ = (gaussianField ν).map _
        rw [← law_eval_56e hcov (φ i) D.η0]
        exact Measure.map_map (hgc.measurable.comp (hXdm i)) (measurable_fieldEval _)
      · apply Subtype.ext
        exact hmid
    refine AsymptoticStats.tendstoInDistribution_of_convP_norm_sub hbase (fun i =>
      ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
        measurable_dataL_56e D (φ i) (p j).1 (p j).2)).aemeasurable) ?_
    refine (ConvP.sum Finset.univ fun j _ => hexp (p j).1 (p j).2 (p j).2.2).of_abs_le fun i y => ?_
    rw [abs_norm]
    refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : inner ℝ (p j).1 (dataZ_56e D (φ i) D.η0 y) = ∑ a, (p j).1 a * dataZ_56e D (φ i) D.η0 y a :=
      inner_toLp_eq_sum _ _
    rw [hin]
    rfl
  have hdn : ∀ i (p : P3Vec q × H), D.law (φ i) p.1 p.2 = (D.law (φ i) b₀.1 b₀.2).withDensity
      fun y => ENNReal.ofReal (Real.exp (dataL_56e D (φ i) p.1 p.2 y)) := fun i p => law_density_56e D (φ i) p.1 p.2
  have : ∀ p, IsProbabilityMeasure (Pl p) := fun p => by infer_instance
  refine ⟨fun η hη => (fieldEquiv_iff_56e Dd _ _).1 (hequiv η hη), fun η hη => ?_, hcontig, hjoint, ?_, ?_, ?_⟩
  · have h := AsymptoticStats.field_lk_i ν Dd (fun n => fieldDesign (x n)) hD.subset hD.2 _ (hequiv η hη)
    refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ?_) (fieldLogLik_ae_56e Dd ν (μ η) (hequiv η hη)) h
    have := hF.L_eq n η
    rw [show p3FieldLaw (P3CovData.toModelOn (fieldReal_56e hcov) A) (fun ω => ω) η = gaussianField (μ η) from
      Measure.map_id] at this
    exact this.symm
  · intro u hu s V hV hB
    exact p3LkField_ii_seq_of_gc hF hcm ⟨hg.lan, hg.hnorm⟩ (fun n => hD.subset n) u hu s V ⟨V, hV, fun _ => rfl⟩ hB
  · exact AsymptoticStats.experimentsConverge_of_base_56e (Pn := fun i (p : P3Vec q × H) => D.law (φ i) p.1 p.2)
      (P := Pl) b₀ (fun i p => measurable_dataL_56e D (φ i) p.1 p.2) hℓm hdn hdl hconv
  · intro u η hη
    refine AsymptoticStats.mutContig_of_base_56e (Pn := fun i (p : P3Vec q × H) => D.law (φ i) p.1 p.2)
      (P := Pl) b₀ (fun i p => measurable_dataL_56e D (φ i) p.1 p.2) hℓm hdn hdl (fun p => ?_) (u, ⟨η, hη⟩)
    exact (hconv 1 fun _ => p).continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) (by fun_prop)

end Proof

end MLEJets.Bridge
