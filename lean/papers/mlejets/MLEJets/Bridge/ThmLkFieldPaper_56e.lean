import MLEJets.Bridge.LkFieldD_56e
import MLEJets.Bridge.GridFieldLaw_56e

/-!
# `thm:lk-field` (`supp/tool_lik.tex`): the field on `D`

**`thm_lk_field_paper_56e`**. Setting: the field `Y` on `E` (`E = ℝ^d` in the paper) has at `(ϑ₀,η)` the stationary
Gaussian law `gaussianField (μ η)` with spectral measure `μ η`; the data are `(Y(xₙ,ᵢ))ᵢ`, without measurement error:
their covariance at `(ϑ₀,η)` is `Σₙ(0,η) = (K_η(xₙ,ᵢ - xₙ,ⱼ))` (`hcov`). `D : P3CovData q r` is the family of
covariance matrices `Σₙ(u,η)` at `(ϑ₀ + Δₙu, η)`, `D.law n u η` the law `P_{u,η}` of the data, `Lₙ(u,η) = dataL_56e`,
`Zₙ(η) = dataZ_56e`, `Γₙ(η) = infoN_56e`; `Dd` is the set `D` of the paper, `FieldDesignDense Dd x` says that the design
points lie in it and that each of its points is a limit of design points; `𝓕_D = fieldSigma Dd`, `L(η) = limL_56e`.

| paper | here |
|---|---|
| (i) `Lₙ(η) → L(η)` in `P₀`-probability; mutual contiguity | conjunct 1 (equivalence and density only) |
| (ii) under (a): asymptotic independence of `uₙᵀZₙ` and `𝓕_D`; joint convergence along subsequences with `Γₙ → Γ` | conjunct 2, `LkLocal_56e` = hypotheses of `thm:lk-main`(a) |
| (iii) under (c) at every `η ∈ H`: convergence of the experiments along those subsequences | conjunct 3, `LkNuis_56e` = hypotheses of (c); `ExperimentsConverge_56e` = van der Vaart Def. 9.1 with every base point |
| (iv) under all the hypotheses | conjunct 4, `LkGlobal_56e`; `FieldArgmax_56e` lists every conclusion; the maximisation may be over any `U'ₙ ⊇ Uₙ` when the maximiser lies in `Uₙ` with probability tending to one (last sentence of (iv), `cor:lk-near`) |
| "this holds when ... `|log(f/f₀)| ≤ C w_{γ'}`, `2γ' > d`" | `fieldEquiv_of_ellip_log_56e` |

The hypotheses of `thm:lk-main` are those of `sec:lk-hyp` for a representation on `L²(X,νₙ)` with symbols bounded for each
`n`. The parts of the theorem that use only the conclusions of `thm:lk-main` (hence any other way to obtain them, e.g.
weights `(1+|ω|)^{κₙ}`) are `joint_56e`, `mixing_56e` (from (a)), `fieldIndep_of_lan_56e` (from (c1)-(c4)) and
`fieldArgmax_of_d_56e` (from (d1), (d3)).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton Set
open AsymptoticStats (FieldEquiv scoreLikVec ExperimentsConverge_56e)
open scoped ENNReal InnerProductSpace

section Contig

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ} {D : P3CovData q r} {μ : P3Vec r → Measure E} [∀ η, IsFiniteMeasure (μ η)]
  {x : ∀ n, Fin (D.N n) → E}

/-- **`thm:lk-field`(i), contiguity**: from the equivalence of the field laws on `𝓕_D`. -/
theorem mutContig_law_56e (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j)) {Dd : Set E}
    (hD : FieldDesignDense Dd x) {η : P3Vec r} (hequiv : FieldEquiv (μ D.η0) Dd (gaussianField (μ η))) :
    P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0) := by
  have h := AsymptoticStats.field_lk_i_mutContig (μ D.η0) Dd (fun n => fieldDesign (x n)) hD.subset
    (gaussianField (μ η)) hequiv
  have hm : ∀ n (A : Set (Fin (D.N n) → ℝ)), MeasurableSet A →
      MeasurableSet[GaussianLean.fieldSigma (fieldDesign (x n) : Set E)] (fieldEval (x n) ⁻¹' A) := by
    intro n A hA
    have hσ : GaussianLean.fieldSigma (fieldDesign (x n) : Set E) =
        MeasurableSpace.comap (fieldEval (x n)) inferInstance := by
      have e1 : (fieldDesign (x n) : Set E) = Set.range (x n) := by
        simp [fieldDesign, Finset.coe_image, Set.image_univ]
      rw [e1, fieldSigma_range_eq_comap]; rfl
    rw [hσ]
    exact ⟨A, hA, rfl⟩
  have e : ∀ n (η' : P3Vec r) (A : Set (Fin (D.N n) → ℝ)), MeasurableSet A →
      ((gaussianField (μ η')).trim (GaussianLean.fieldSigma_le (fieldDesign (x n) : Set E))) (fieldEval (x n) ⁻¹' A) =
        D.law n 0 η' A := fun n η' A hA => by
    rw [trim_measurableSet_eq _ (hm n A hA), ← law_eval_56e hcov n η', Measure.map_apply (measurable_fieldEval _) hA]
  constructor
  · intro A hA h0
    have := h.2 (fun n => fieldEval (x n) ⁻¹' A n) (h0.congr fun n => (e n η (A n) (hA n)).symm)
    exact this.congr fun n => e n D.η0 (A n) (hA n)
  · intro A hA h0
    have := h.1 (fun n => fieldEval (x n) ⁻¹' A n) (h0.congr fun n => (e n D.η0 (A n) (hA n)).symm)
    exact this.congr fun n => e n η (A n) (hA n)

/-- **`thm:lk-field`(i), convergence of the log-likelihood ratios.** -/
theorem lik_tendsto_56e (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j)) {Dd : Set E}
    (hD : FieldDesignDense Dd x) {η : P3Vec r} (hequiv : FieldEquiv (μ D.η0) Dd (gaussianField (μ η))) :
    TendstoInMeasure (gaussianField (μ D.η0)) (fun n y => dataL_56e D n 0 η (fieldEval (x n) y)) atTop
      (fun y => limL_56e Dd (μ D.η0) (μ η) fun t => y t) := by
  have hF := isFieldModel_56e hcov (P3Atoms.triv q r D.N)
  have h := AsymptoticStats.field_lk_i (μ D.η0) Dd (fun n => fieldDesign (x n)) hD.subset hD.2 _ hequiv
  refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ?_) (fieldLogLik_ae_56e Dd _ (μ η) hequiv) h
  have := hF.L_eq n η
  rw [show p3FieldLaw (P3CovData.toModelOn (fieldReal_56e hcov) (P3Atoms.triv q r D.N)) (fun ω => ω) η =
    gaussianField (μ η) from Measure.map_id] at this
  exact this.symm

end Contig

/-- **The sufficient condition for equivalence named in `thm:lk-field`**: `f₀` satisfies the ellipticity bounds
`c(1+|ω|)^{-s} ≤ f₀ ≤ C(1+|ω|)^{-s}` (`s > d`), `f > 0` is measurable and `|log(f/f₀)| ≤ K(1+|ω|)^{-γ'}` with `2γ' > d`;
then the laws of the field on any bounded set are equivalent. -/
theorem fieldEquiv_of_ellip_log_56e {d : ℕ} {f f' : (Fin d → ℝ) → ℝ} (hf : SpecDens_56e f) (hfm : Measurable f')
    (hfp : ∀ ω, 0 < f' ω) {c C s γ' K : ℝ} (hc : 0 < c) (hs : (d : ℝ) < s) (hγ : (d : ℝ) < 2 * γ') (hK : 0 ≤ K)
    (hlo : ∀ ω : EuclideanSpace ℝ (Fin d), c * (1 + ‖ω‖) ^ (-s) ≤ f (WithLp.ofLp ω))
    (hhi : ∀ ω : EuclideanSpace ℝ (Fin d), f (WithLp.ofLp ω) ≤ C * (1 + ‖ω‖) ^ (-s))
    (hlog : ∀ ω : EuclideanSpace ℝ (Fin d), |Real.log (f' (WithLp.ofLp ω) / f (WithLp.ofLp ω))| ≤ K * (1 + ‖ω‖) ^ (-γ'))
    {Dd : Set (EuclideanSpace ℝ (Fin d))} (hDd : Bornology.IsBounded Dd) :
    ∃ (_ : IsFiniteMeasure (specMeas_56e f)) (_ : IsFiniteMeasure (specMeas_56e f')),
      FieldEquiv (specMeas_56e f) Dd (gaussianField (specMeas_56e f')) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp : ∀ (ω : EuclideanSpace ℝ (Fin d)) (t : ℝ), 0 < (1 + ‖ω‖) ^ t := fun ω t =>
    Real.rpow_pos_of_pos (by positivity) _
  have hf0 : ∀ ω : EuclideanSpace ℝ (Fin d), 0 < f (WithLp.ofLp ω) := fun ω => (mul_pos hc (hp ω _)).trans_le (hlo ω)
  have hlogK : ∀ ω : EuclideanSpace ℝ (Fin d), |Real.log (f' (WithLp.ofLp ω) / f (WithLp.ofLp ω))| ≤ K := fun ω =>
    (hlog ω).trans (mul_le_of_le_one_right hK
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)))
  have hratio : ∀ ω : EuclideanSpace ℝ (Fin d), Real.exp (-K) * f (WithLp.ofLp ω) ≤ f' (WithLp.ofLp ω) ∧
      f' (WithLp.ofLp ω) ≤ Real.exp K * f (WithLp.ofLp ω) := fun ω => by
    have hq : 0 < f' (WithLp.ofLp ω) / f (WithLp.ofLp ω) := div_pos (hfp _) (hf0 ω)
    have h := abs_le.1 (hlogK ω)
    exact ⟨(le_div_iff₀ (hf0 ω)).1 ((Real.le_log_iff_exp_le hq).1 h.1),
      (div_le_iff₀ (hf0 ω)).1 ((Real.log_le_iff_le_exp hq).1 h.2)⟩
  have hC : 0 ≤ C := by
    have h1 := (hf0 0).trans_le (hhi 0)
    exact (pos_of_mul_pos_left h1 (hp 0 _).le).le
  have hf' : SpecDens_56e f' := by
    obtain ⟨t, ht, B, hB⟩ := hf.decay
    refine ⟨fun ω => (hfp ω).le, hfm, t, ht, Real.exp K * B, fun ξ => ?_⟩
    have h := (hratio (WithLp.toLp 2 ξ)).2
    rw [WithLp.ofLp_toLp] at h
    calc f' ξ ≤ _ := h
      _ ≤ Real.exp K * (B * (1 + ‖ξ‖) ^ (-t)) := mul_le_mul_of_nonneg_left (hB ξ) (Real.exp_pos _).le
      _ = _ := by ring
  have i1 : IsFiniteMeasure (specMeas_56e f) := hf.isFiniteMeasure
  have i2 : IsFiniteMeasure (specMeas_56e f') := hf'.isFiniteMeasure
  refine ⟨i1, i2, fieldEquiv_of_log_56e hf hf' (c := c) (C := C) (c' := Real.exp (-K) * c) (C' := Real.exp K * C) (s := s)
    (γ' := γ') (K := K) hc (by positivity) (by linarith) hγ hK hlo hhi (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) hDd⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hlo ω) (Real.exp_pos _).le).trans (hratio ω).1
  · rw [mul_assoc]
    exact (hratio ω).2.trans (mul_le_mul_of_nonneg_left (hhi ω) (Real.exp_pos _).le)
  · rw [← Real.log_div (hfp _).ne' (hf0 ω).ne']; exact hlog ω

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- **`thm:lk-field`** (see the module docstring for the clause map). -/
theorem thm_lk_field_paper_56e (D : P3CovData q r) (μ : P3Vec r → Measure E) [∀ η, IsFiniteMeasure (μ η)]
    (x : ∀ n, Fin (D.N n) → E) (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j))
    {Dd : Set E} (hD : FieldDesignDense Dd x) {H : Set (P3Vec r)} (h0H : D.η0 ∈ H)
    (hequiv : ∀ η ∈ H, FieldEquiv (μ D.η0) Dd (gaussianField (μ η))) :
    -- (i)
    (∀ η ∈ H, TendstoInMeasure (gaussianField (μ D.η0)) (fun n y => dataL_56e D n 0 η (fieldEval (x n) y)) atTop
        (fun y => limL_56e Dd (μ D.η0) (μ η) fun t => y t) ∧
      P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0)) ∧
    -- (ii)
    (∀ (R : L2Rep q (P3Vec r) D.N X) (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ), LkLocal_56e D R V →
      (∀ u : ℕ → P3Vec q, (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (W : (E → ℝ) → ℝ),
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
    (∀ (R : L2Rep q (P3Vec r) D.N X) (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ), LkLocal_56e D R V →
      (∀ η ∈ H, LkNuis_56e D R η) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), Tendsto φ atTop atTop →
        Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ) → Γ.PosDef ∧
        ExperimentsConverge_56e (I := P3Vec q × H) (fun i p => D.law (φ i) p.1 p.2)
          (fun p => (multivariateGaussian p.1 Γ⁻¹).prod (fieldOn_56e Dd (μ p.2)))) ∧
    -- (iv)
    (∀ (R : L2Rep q (P3Vec r) D.N X) (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) (𝒰 U U' : ℕ → Set (P3Vec q))
      (H₁ : Set (P3Vec r)), LkLocal_56e D R V → LkGlobal_56e D R 𝒰 U H H₁ → (∀ n, U n ⊆ U' n) →
      ∀ (uh : ℕ → (E → ℝ) → P3Vec q) (eh : ℕ → (E → ℝ) → P3Vec r),
        Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U' n, ∀ η ∈ H₁,
          dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))})
          atTop (𝓝 0) →
        TendstoInMeasure (gaussianField (μ D.η0))
          (fun n y => uh n y - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y))) atTop 0 ∧
        FieldArgmax_56e D μ x Dd H H₁ uh eh) := by
  set A := P3Atoms.triv q r D.N
  refine ⟨fun η hη => ⟨lik_tendsto_56e hcov hD (hequiv η hη), mutContig_law_56e hcov hD (hequiv η hη)⟩,
    fun R V h => ⟨fun u hu s W hW hB => mixing_56e hcov hD A (h.gaussCond A) u hu s W hW hB,
      fun φ Γ hφ hΓ k ηs hηs => joint_56e hcov A hD hφ (h.gaussCond A) hΓ ηs fun j => hequiv _ (hηs j)⟩,
    fun R V h hη φ Γ hφ hΓ => ?_, fun R V 𝒰 U U' H₁ h hG hUU uh eh hmax => ?_⟩
  · have hPD := h.posDef hφ hΓ
    refine ⟨hPD, ?_⟩
    refine (fieldIndep_of_lan_56e hcov A hD h0H hφ hPD hequiv (h.gaussCond A) hΓ
      (G := fun n η => (D.toModel A).Γn n η) (fun η hηH => ?_)
      (fun η hηH => mutContig_law_56e hcov hD (hequiv η hηH)) (fun η hηH => ((hη η hηH).conds A h).2.2.1)
      (fun η hηH u => ((hη η hηH).conds A h).2.2.2.1 (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩)).expConv
    have h1 := (((hη η hηH).conds A h).1.comp hφ).add hΓ
    rw [zero_add] at h1
    refine h1.congr fun i => ?_
    show (D.toModel A).Γn (φ i) η - (D.toModel A).Γn (φ i) D.η0 + (D.toModel A).Γn (φ i) D.η0 = _
    abel
  · have hmax' : Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
        dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le) fun n =>
        measure_mono fun y hy hy' => hy ⟨hy'.1, hy'.2.1, fun u hu η hη => hy'.2.2 u (hUU n hu) η hη⟩
    have hym : ∀ n, AEMeasurable (fieldEval (x n)) (gaussianField (μ D.η0)) := fun n =>
      (measurable_fieldEval (x n)).aemeasurable
    obtain ⟨hd3, hd1⟩ := hG.d13 h (gaussianField (μ D.η0)) (fun n y => fieldEval (x n) y) hym
      (fun n => law_eval_56e hcov n D.η0)
      (fun η hη => (mutContig_law_56e hcov hD (hequiv η (hG.H1_sub hη))).1) hmax'
    exact ⟨hd1, fieldArgmax_of_d_56e hcov hD hG.H_compact hG.H1_closed hG.H1_sub hG.H1_ne hequiv A (h.gaussCond A) h.eig
      (hG.equicont h (gaussianField (μ D.η0)) (fun n y => fieldEval (x n) y) hym fun n => law_eval_56e hcov n D.η0)
      hd3 hd1 hmax'⟩

end Main

end MLEJets.Bridge

