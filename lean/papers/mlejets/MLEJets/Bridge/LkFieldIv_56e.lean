import MLEJets.Bridge.FieldIndep_56e
import MLEJets.Bridge.IndepTransfer_55e
import MLEJets.Bridge.GridCentGlobalMLEFull
import MLEJets.Bridge.P3JointMlePaper
import MLEJets.Bridge.P3GridLam
import AsymptoticStats.ArgmaxNearMax

/-!
# `thm:lk-field`(iv) from (d1), (d3) at the maximisers

`supp/tool_lik.tex`, `thm:lk-field`(iv), last sentence: "The proof uses `thm:lk-main`(d) only through (d1) and (d3) at
the maximisers; so (iv) holds for maximisers over `Θ × H₁` when `cor:lk-near` supplies (d1) and (d3) on a near region in
which every maximiser lies with probability tending to one."

* `FieldArgmax_56e`: the conclusions of (iv) for a sequence `(û, η̂)`;
* **`fieldArgmax_of_d_56e`**: they hold when `(û, η̂)` satisfies (d1), maximises `Lₙ` over some `Uₙ × H₁` on events of
  probability tending to one, and (d3) holds: the expansion on compacts over `H₁`, and `η ↦ Lₙ(η)` asymptotically
  equicontinuous in probability on `H` (which a Lipschitz bound with an `O_P(1)` constant implies,
  `LipInProb.asymEquicontInProb`). `Uₙ` is any set: the near region, or the whole parameter set.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open AsymptoticStats (FieldEquiv ConvP BddP AsymEquicontInProb argmaxSet)
open scoped ENNReal InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ}

section Defs

variable (D : P3CovData q r)

/-- `Γₙ = ΔₙIₙ(ϑ₀,η)Δₙ`. -/
def infoN_56e (n : ℕ) (η : P3Vec r) : Matrix (Fin q) (Fin q) ℝ :=
  P3norm (D.Δ n) (Matrix.of fun a b => D.infoU n 0 η a b / (D.Δ n a * D.Δ n b))

variable (μ : P3Vec r → Measure E) [∀ η, IsFiniteMeasure (μ η)] (x : ∀ n, Fin (D.N n) → E) (Dd : Set E)
  (H H₁ : Set (P3Vec r))

/-- `Lc` is a version of the field log-likelihood ratio `L` on `H` with measurable marginals and continuous paths. -/
structure ContVersion_56e (Lc : P3Vec r → (E → ℝ) → ℝ) : Prop where
  version : ∀ η ∈ H, Lc η =ᵐ[gaussianField (μ D.η0)] fun y => limL_56e Dd (μ D.η0) (μ η) fun t => y t
  meas : ∀ η ∈ H, Measurable (Lc η)
  cont : ∀ y, ContinuousOn (fun η => Lc η y) H

/-- **The conclusions of `thm:lk-field`(iv)** for estimators `(ûₙ, η̂ₙ)` (functions of the path; functions of the data
`(Y(xₙ,ᵢ))ᵢ` are a special case), `P₀` the law of the field at the truth.
* `score_indep`, `est_indep`: `Γₙ⁻¹Zₙ`, and `ûₙ` (when measurable), are asymptotically independent of the field on `Dd`,
  in the sense of (ii): `E₀[e^{is tᵀΓₙ⁻¹Zₙ}V] - e^{-s²tᵀΓₙ⁻¹t/2}E₀V → 0` for bounded functionals `V` of the field;
* `exists_version`: `L` has a version with continuous paths on `H`;
* for every such version: `unif`: `sup_H|Lₙ - L| → 0` in probability; `nearMax`: `L(η̂) ≥ sup_{H₁}L - o_P(1)`;
  `argmax`: the set `M` of maximisers of `L` on `H₁` is nonempty and compact (every path) and `dist(η̂, M) → 0` in
  probability; `unique`: if `M = {η̂_∞}` a.s., then `η̂ → η̂_∞` in probability. -/
structure FieldArgmax_56e (uh : ℕ → (E → ℝ) → P3Vec q) (eh : ℕ → (E → ℝ) → P3Vec r) : Prop where
  score_indep : ∀ (t : P3Vec q) (s : ℝ) (V : (E → ℝ) → ℝ), Measurable[GaussianLean.fieldSigma Dd] V →
    (∃ B, ∀ y, |V y| ≤ B) →
    Tendsto (fun n => (∫ y, Complex.exp (Complex.I * s *
        inner ℝ t (P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y)))) * V y
        ∂(gaussianField (μ D.η0))) -
      Complex.exp (-(s ^ 2 / 2 * P3qf (infoN_56e D n D.η0)⁻¹ t)) * ∫ y, (V y : ℂ) ∂(gaussianField (μ D.η0)))
      atTop (𝓝 0)
  est_indep : (∀ n, AEMeasurable (uh n) (gaussianField (μ D.η0))) →
    ∀ (t : P3Vec q) (s : ℝ) (V : (E → ℝ) → ℝ), Measurable[GaussianLean.fieldSigma Dd] V → (∃ B, ∀ y, |V y| ≤ B) →
    Tendsto (fun n => (∫ y, Complex.exp (Complex.I * s * inner ℝ t (uh n y)) * V y ∂(gaussianField (μ D.η0))) -
      Complex.exp (-(s ^ 2 / 2 * P3qf (infoN_56e D n D.η0)⁻¹ t)) * ∫ y, (V y : ℂ) ∂(gaussianField (μ D.η0)))
      atTop (𝓝 0)
  exists_version : ∃ Lc, ContVersion_56e D μ Dd H Lc
  unif : ∀ Lc, ContVersion_56e D μ Dd H Lc → ∀ ε > 0, Tendsto (fun n => gaussianField (μ D.η0)
    {y | ∃ η ∈ H, ε ≤ |dataL_56e D n 0 η (fieldEval (x n) y) - Lc η y|}) atTop (𝓝 0)
  nearMax : ∀ Lc, ContVersion_56e D μ Dd H Lc → ∀ δ > 0, Tendsto (fun n => gaussianField (μ D.η0)
    {y | Lc (eh n y) y + δ ≤ sSup ((fun η => Lc η y) '' H₁)}) atTop (𝓝 0)
  argmax : ∀ Lc, ContVersion_56e D μ Dd H Lc →
    (∀ y, (argmaxSet Lc H₁ y).Nonempty ∧ IsCompact (argmaxSet Lc H₁ y)) ∧
    TendstoInMeasure (gaussianField (μ D.η0)) (fun n y => Metric.infDist (eh n y) (argmaxSet Lc H₁ y)) atTop 0
  unique : ∀ Lc, ContVersion_56e D μ Dd H Lc → ∀ einf : (E → ℝ) → P3Vec r,
    (∀ᵐ y ∂(gaussianField (μ D.η0)), argmaxSet Lc H₁ y = {einf y}) →
    TendstoInMeasure (gaussianField (μ D.η0)) eh atTop einf

end Defs

section Proof

variable {D : P3CovData q r} {μ : P3Vec r → Measure E} [∀ η, IsFiniteMeasure (μ η)]
  {x : ∀ n, Fin (D.N n) → E}

/-- `Γₙ` of the covariance data is symmetric. -/
lemma infoN_symm_56e (n : ℕ) (η : P3Vec r) : (infoN_56e D n η)ᵀ = infoN_56e D n η := by
  ext a b
  rw [transpose_apply, infoN_56e, P3norm_apply, P3norm_apply, of_apply, of_apply]
  have : D.infoU n 0 η b a = D.infoU n 0 η a b := by
    simp only [P3CovData.infoU, of_apply]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [this]; ring

/-- Under a symmetric invertible `Γ`, `tᵀΓ⁻¹z = (Γ⁻¹t)ᵀz` and `(Γ⁻¹t)ᵀΓ(Γ⁻¹t) = tᵀΓ⁻¹t`. -/
lemma inner_act_inv_56e {G : Matrix (Fin q) (Fin q) ℝ} (hG : Gᵀ = G) (t z : P3Vec q) :
    inner ℝ t (P3act G⁻¹ z) = inner ℝ (P3act G⁻¹ t) z := by
  have hGi : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hG]
  have e : ∀ a b : P3Vec q, inner ℝ a b = WithLp.ofLp a ⬝ᵥ WithLp.ofLp b := fun a b => by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [e, e]
  show WithLp.ofLp t ⬝ᵥ (G⁻¹ *ᵥ WithLp.ofLp z) = (G⁻¹ *ᵥ WithLp.ofLp t) ⬝ᵥ WithLp.ofLp z
  rw [dotProduct_mulVec, ← mulVec_transpose, hGi]

lemma qf_act_inv_56e {G : Matrix (Fin q) (Fin q) ℝ} (hG : Gᵀ = G) (hdet : IsUnit G.det) (t : P3Vec q) :
    P3qf G (P3act G⁻¹ t) = P3qf G⁻¹ t := by
  have hGi : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hG]
  show (G⁻¹ *ᵥ WithLp.ofLp t) ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ WithLp.ofLp t)) = WithLp.ofLp t ⬝ᵥ (G⁻¹ *ᵥ WithLp.ofLp t)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, dotProduct_mulVec (WithLp.ofLp t), ← mulVec_transpose,
    hGi]

lemma det_of_eigIn_56e {G : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (hc : 0 < c) (h : P3EigIn G c C) : IsUnit G.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := (h (WithLp.toLp 2 v)).1
  have h2 : P3qf G (WithLp.toLp 2 v) = 0 := by show v ⬝ᵥ (G *ᵥ v) = 0; rw [hv0, dotProduct_zero]
  rw [h2] at h1
  have h3 : 0 < ‖(WithLp.toLp 2 v : P3Vec q)‖ := norm_pos_iff.2 fun h => hv (by simpa using h)
  nlinarith [mul_pos hc (pow_pos h3 2)]

/-- `Γₙ` as the information of the generic covariance data. -/
lemma covData_info_56e (n : ℕ) (η : P3Vec r) : D.covData.info n η = infoN_56e D n η :=
  D.covData_info_eq_Γn (P3Atoms.triv q r D.N) n η

lemma covData_score_56e (n : ℕ) (η : P3Vec r) (y : Fin (D.N n) → ℝ) :
    D.covData.score n η (WithLp.toLp 2 y) = (dataZ_56e D n η y).ofLp := by
  rw [dataZ_eq_56e]
  funext a
  simp only [CovData.score, P3CovData.covData, WithLp.toLp_zero]

/-- **The score is tight**: `Zₙ = O_P(1)` under `P₀` when the eigenvalues of `Γₙ` are bounded. -/
lemma score_tight_56e {c C : ℝ} (hev : ∀ᶠ n in atTop, P3EigIn (infoN_56e D n D.η0) c C) :
    BddP (fun n => D.law n 0 D.η0) (fun n y => ‖(dataZ_56e D n D.η0 y).ofLp‖) := by
  have hX := D.covData.isCovExper_toExper
  have hb := bddP_score_of_cov (X := D.covData.toExper) hX (K := C) (hev.mono fun n hn w => by
    have h1 := (hn (WithLp.toLp 2 w)).2
    rw [show ‖(WithLp.toLp 2 w : P3Vec q)‖ ^ 2 = w ⬝ᵥ w by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]] at h1
    rw [hX.Γ_eq, hX.η₀_eq, show D.covData.η₀ = D.η0 from rfl, covData_info_56e]
    exact h1)
  intro γ hγ
  obtain ⟨K, hKb⟩ := hb γ hγ
  refine ⟨K, hKb.mono fun n hn => ?_⟩
  have hP : LK.Pb D.covData.toExper D.covData.toExper.η₀ n = multivariateGaussian 0 (D.Sig n 0 D.η0) := by
    show D.covData.toExper.P n 0 _ = _
    rw [hX.P_eq, hX.η₀_eq]
    simp only [P3CovData.covData, WithLp.toLp_zero]
  rw [hP] at hn
  have hs : MeasurableSet {y : Fin (D.N n) → ℝ | K < |‖(dataZ_56e D n D.η0 y).ofLp‖|} :=
    measurableSet_lt measurable_const ((WithLp.measurable_ofLp 2 _).comp (measurable_dataZ_56e D n D.η0)).norm.abs
  show ((multivariateGaussian 0 (D.Sig n 0 D.η0)).map WithLp.ofLp) _ ≤ γ
  rw [Measure.map_apply (WithLp.measurable_ofLp 2 _) hs]
  refine le_trans (measure_mono fun y hy => ?_) hn
  have hy' : K < |‖(dataZ_56e D n D.η0 y.ofLp).ofLp‖| := hy
  rw [← covData_score_56e, WithLp.toLp_ofLp] at hy'
  show K < |‖D.covData.toExper.Z n D.covData.toExper.η₀ y‖|
  rw [hX.Z_eq, hX.η₀_eq]
  exact hy'

variable (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j))

include hcov in
/-- **`thm:lk-field`(ii), first claim**, in the notation of this file. -/
lemma mixing_56e {Dd : Set E} (hD : FieldDesignDense Dd x) (A : P3Atoms q r D.N)
    (hg : P3GaussCond0 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a))
    (u : ℕ → P3Vec q) (hu : ∃ B, ∀ n, ‖u n‖ ≤ B) (s : ℝ) (V : (E → ℝ) → ℝ)
    (hV : Measurable[GaussianLean.fieldSigma Dd] V) (hB : ∃ B, ∀ y, |V y| ≤ B) :
    Tendsto (fun n => (∫ y, Complex.exp (Complex.I * s * inner ℝ (u n) (dataZ_56e D n D.η0 (fieldEval (x n) y))) * V y
        ∂(gaussianField (μ D.η0))) -
      Complex.exp (-(s ^ 2 / 2 * P3qf (infoN_56e D n D.η0) (u n))) * ∫ y, (V y : ℂ) ∂(gaussianField (μ D.η0)))
      atTop (𝓝 0) :=
  p3LkField_ii_seq_of_gc (isFieldModel_56e hcov A)
    (P3CovData.isCovModel_toModelOn (fieldReal_56e hcov) A).toP3IsCovAt ⟨hg.lan, hg.hnorm⟩ (fun n => hD.subset n)
    u hu s V ⟨V, hV, fun _ => rfl⟩ hB

include hcov in
/-- **`thm:lk-field`(iv) from (d1) and (d3)** (see the module docstring). -/
theorem fieldArgmax_of_d_56e {Dd : Set E} (hD : FieldDesignDense Dd x) {H H₁ : Set (P3Vec r)} (hH : IsCompact H)
    (hH₁ : IsClosed H₁) (hH₁H : H₁ ⊆ H) (hH₁n : H₁.Nonempty)
    (hequiv : ∀ η ∈ H, FieldEquiv (μ D.η0) Dd (gaussianField (μ η))) (A : P3Atoms q r D.N)
    (hg : P3GaussCond0 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a))
    (heig : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P3EigIn (infoN_56e D n D.η0) c C)
    (hequi : AsymEquicontInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField (μ D.η0))
      (fun n η y => dataL_56e D n 0 η (fieldEval (x n) y)) H)
    {U : ℕ → Set (P3Vec q)} {uh : ℕ → (E → ℝ) → P3Vec q} {eh : ℕ → (E → ℝ) → P3Vec r}
    (hd3 : ∀ T ε : ℝ, 0 < ε → Tendsto (fun n => gaussianField (μ D.η0) {y | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
      ε ≤ |dataL_56e D n u η (fieldEval (x n) y) - dataL_56e D n 0 η (fieldEval (x n) y) -
        (inner ℝ u (dataZ_56e D n D.η0 (fieldEval (x n) y)) - P3qf (infoN_56e D n D.η0) u / 2)|}) atTop (𝓝 0))
    (hd1 : TendstoInMeasure (gaussianField (μ D.η0))
      (fun n y => uh n y - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y))) atTop 0)
    (hmax : Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
      dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))}) atTop (𝓝 0)) :
    FieldArgmax_56e D μ x Dd H H₁ uh eh := by
  set ν := μ D.η0 with hν
  obtain ⟨c, C, hc, hev⟩ := heig
  have hF := isFieldModel_56e hcov A
  have hK : IsCompact H₁ := hH.of_isClosed_subset hH₁ hH₁H
  set Zp : ℕ → (E → ℝ) → P3Vec q := fun n y => dataZ_56e D n D.η0 (fieldEval (x n) y)
  have hZm : ∀ n, Measurable (Zp n) := fun n => (measurable_dataZ_56e D n D.η0).comp (measurable_fieldEval _)
  have hsy := fun n => infoN_symm_56e (D := D) n D.η0
  -- the mixing property with `uₙ = Γₙ⁻¹t`
  have hscore : ∀ (t : P3Vec q) (s : ℝ) (V : (E → ℝ) → ℝ), Measurable[GaussianLean.fieldSigma Dd] V →
      (∃ B, ∀ y, |V y| ≤ B) →
      Tendsto (fun n => (∫ y, Complex.exp (Complex.I * s * inner ℝ t (P3act (infoN_56e D n D.η0)⁻¹ (Zp n y))) * V y
        ∂(gaussianField ν)) -
      Complex.exp (-(s ^ 2 / 2 * P3qf (infoN_56e D n D.η0)⁻¹ t)) * ∫ y, (V y : ℂ) ∂(gaussianField ν))
      atTop (𝓝 0) := by
    intro t s V hV hB
    classical
    set v : ℕ → P3Vec q := fun n =>
      if P3EigIn (infoN_56e D n D.η0) c C then P3act (infoN_56e D n D.η0)⁻¹ t else 0 with hv
    have hvb : ∃ B, ∀ n, ‖v n‖ ≤ B := by
      refine ⟨c⁻¹ * ‖t‖, fun n => ?_⟩
      simp only [hv]
      split_ifs with h
      · exact P3act_inv_le_of_eigIn hc h t
      · rw [norm_zero]; positivity
    have h := mixing_56e hcov hD A hg v hvb s V hV hB
    refine h.congr' (hev.mono fun n hn => ?_)
    have e1 : v n = P3act (infoN_56e D n D.η0)⁻¹ t := ite_eq_left hn
    have e2 : P3qf (infoN_56e D n D.η0) (v n) = P3qf (infoN_56e D n D.η0)⁻¹ t := by
      rw [e1]; exact qf_act_inv_56e (hsy n) (det_of_eigIn_56e hc hn) t
    rw [e2]
    refine congrArg (fun z : ℂ => z - _) (integral_congr_ae (ae_of_all _ fun y => ?_))
    have e3 : inner ℝ (v n) (Zp n y) = inner ℝ t (P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)) := by
      rw [e1, inner_act_inv_56e (hsy n)]
    show Complex.exp (Complex.I * s * inner ℝ (v n) (Zp n y)) * V y = _
    rw [e3]
  -- tightness of `û`
  have hZb : BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField ν) (fun n y => ‖(Zp n y).ofLp‖) := by
    intro γ hγ
    obtain ⟨K, hKb⟩ := score_tight_56e hev γ hγ
    refine ⟨K, hKb.mono fun n hn => ?_⟩
    have hn' : D.law n 0 D.η0 {y | K < |‖(dataZ_56e D n D.η0 y).ofLp‖|} ≤ γ := hn
    rw [← law_eval_56e hcov n D.η0] at hn'
    exact (Measure.le_map_apply (measurable_fieldEval _).aemeasurable _).trans hn'
  have hut : BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField ν) (fun n y => ‖(uh n y).ofLp‖) := by
    obtain ⟨K₀, hK₀, hK₀'⟩ := exists_norm_toLp_le q
    have h1 : ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField ν)
        (fun n y => ‖uh n y - P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)‖) := by
      intro ε hε
      rw [tendstoInMeasure_iff_norm] at hd1
      simpa only [Pi.zero_apply, sub_zero, abs_norm] using hd1 ε hε
    have hZb' : BddP (Ω := fun _ => E → ℝ) (fun _ => gaussianField ν) (fun n y => c⁻¹ * K₀ * ‖(Zp n y).ofLp‖) := by
      intro γ hγ
      obtain ⟨K, hKb⟩ := hZb γ hγ
      refine ⟨c⁻¹ * K₀ * K, hKb.mono fun n hn => (measure_mono fun y hy => ?_).trans hn⟩
      have hy' : c⁻¹ * K₀ * K < |c⁻¹ * K₀ * ‖(Zp n y).ofLp‖| := hy
      have h0 : 0 ≤ c⁻¹ * K₀ := mul_nonneg (inv_pos.2 hc).le hK₀
      rw [abs_mul, abs_of_nonneg h0] at hy'
      exact lt_of_mul_lt_mul_left hy' h0
    have h2 := h1.add_bddP hZb'
    intro γ hγ
    obtain ⟨K, hKb⟩ := h2 γ hγ
    refine ⟨K, (hKb.and hev).mono fun n ⟨hn, hen⟩ => (measure_mono fun y hy => ?_).trans hn⟩
    have hy' : K < |‖(uh n y).ofLp‖| := hy
    show K < |‖uh n y - P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)‖ + c⁻¹ * K₀ * ‖(Zp n y).ofLp‖|
    refine hy'.trans_le ?_
    rw [abs_norm]
    refine le_trans ?_ (le_abs_self _)
    have h3 : ‖Zp n y‖ ≤ K₀ * ‖(Zp n y).ofLp‖ := by simpa using hK₀' (Zp n y).ofLp
    have h4 := P3act_inv_le_of_eigIn hc hen (Zp n y)
    have h5 : ‖uh n y‖ ≤ ‖uh n y - P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)‖ +
        ‖P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)‖ := by
      simpa using norm_add_le (uh n y - P3act (infoN_56e D n D.η0)⁻¹ (Zp n y))
        (P3act (infoN_56e D n D.η0)⁻¹ (Zp n y))
    have h6 : ‖(uh n y).ofLp‖ ≤ ‖uh n y‖ := norm_ofLp_le_euclid (uh n y)
    have h7 : c⁻¹ * ‖Zp n y‖ ≤ c⁻¹ * (K₀ * ‖(Zp n y).ofLp‖) := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hc).le
    linarith
  -- `Lₙ(η) → L(η)` pointwise
  have hpt : ∀ η ∈ H, TendstoInMeasure (gaussianField ν) (fun n y => dataL_56e D n 0 η (fieldEval (x n) y)) atTop
      (fun y => limL_56e Dd ν (μ η) fun t => y t) := by
    intro η hη
    have h := AsymptoticStats.field_lk_i ν Dd (fun n => fieldDesign (x n)) hD.subset hD.2 _ (hequiv η hη)
    refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ?_) (fieldLogLik_ae_56e Dd ν (μ η) (hequiv η hη)) h
    have := hF.L_eq n η
    rw [show p3FieldLaw (P3CovData.toModelOn (fieldReal_56e hcov) A) (fun ω => ω) η = gaussianField (μ η) from
      Measure.map_id] at this
    exact this.symm
  -- the argmax step, for every continuous version
  have key : ∀ Lc, ContVersion_56e D μ Dd H Lc →
      (∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField ν
        {y | ∃ η ∈ H, ε ≤ |dataL_56e D n 0 η (fieldEval (x n) y) - Lc η y|}) atTop (𝓝 0)) ∧
      (∀ δ > (0 : ℝ), Tendsto (fun n => gaussianField ν {y | eh n y ∉ H₁ ∨ ∃ η ∈ H₁, Lc (eh n y) y + δ ≤ Lc η y})
        atTop (𝓝 0)) ∧
      ∀ ε > (0 : ℝ), Tendsto (fun n => gaussianField ν {y | ε ≤ Metric.infDist (eh n y) (argmaxSet Lc H₁ y)})
        atTop (𝓝 0) := by
    intro Lc hLc
    refine AsymptoticStats.unifConv_nearMax_argmax_of_expansion_equicont (V := Fin q → ℝ)
      (Ln := fun n u η y => dataL_56e D n (WithLp.toLp 2 u) η (fieldEval (x n) y))
      (Q := fun n u y => inner ℝ (WithLp.toLp 2 u : P3Vec q) (Zp n y) -
        P3qf (infoN_56e D n D.η0) (WithLp.toLp 2 u) / 2)
      (uh := fun n y => (uh n y).ofLp) (U := fun n => {u | WithLp.toLp 2 u ∈ U n}) hH hH₁ hH₁H (fun η hη => ?_)
      hequi hLc.meas hLc.cont (fun T ε hε => ?_) hut ?_
    · refine (AsymptoticStats.convP_const_iff_tendstoInMeasure _ _).2 ?_
      have h1 := TendstoInMeasure.congr' (Eventually.of_forall fun n => EventuallyEq.rfl) (hLc.version η hη).symm
        (hpt η hη)
      rw [tendstoInMeasure_iff_dist] at h1 ⊢
      intro ε hε
      refine (h1 ε hε).congr fun n => ?_
      simp only [Real.dist_eq, sub_zero]
      rfl
    · obtain ⟨K₀, hK₀, hK₀'⟩ := exists_norm_toLp_le q
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd3 (K₀ * T) ε hε) (fun _ => zero_le)
        fun n => measure_mono ?_
      rintro y ⟨u, hu, η, hη, h⟩
      exact ⟨WithLp.toLp 2 u, (hK₀' u).trans (mul_le_mul_of_nonneg_left hu hK₀), η, hη, h⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
        fun n => measure_mono fun y hy h => hy ⟨?_, h.2.1, fun u hu η hη => ?_⟩
      · show WithLp.toLp 2 (uh n y).ofLp ∈ U n
        simpa using h.1
      · have := h.2.2 (WithLp.toLp 2 u) hu η hη
        simpa using this
  refine ⟨hscore, fun hum t s V hV hB => ?_, ?_, fun Lc hLc => (key Lc hLc).1, fun Lc hLc => ?_, fun Lc hLc =>
    ⟨fun y => ?_, ?_⟩, fun Lc hLc einf huniq => ?_⟩
  · -- independence of `û`
    obtain ⟨B, hB'⟩ := hB
    have hVm : Measurable V := hV.mono (GaussianLean.fieldSigma_le Dd) le_rfl
    have hWm : ∀ n, Measurable fun y => s * inner ℝ t (P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)) := fun n =>
      (measurable_const.inner ((P3act (infoN_56e D n D.η0)⁻¹).continuous.measurable.comp (hZm n))).const_mul _
    have hum' : ∀ n, Measurable fun y => s * inner ℝ t ((hum n).mk _ y) := fun n =>
      (measurable_const.inner (hum n).measurable_mk).const_mul _
    have hconv : ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField ν) (fun n y =>
        s * inner ℝ t ((hum n).mk _ y) - s * inner ℝ t (P3act (infoN_56e D n D.η0)⁻¹ (Zp n y))) := by
      have h1 : ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField ν)
          (fun n y => ‖uh n y - P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)‖) := by
        intro ε hε
        rw [tendstoInMeasure_iff_norm] at hd1
        simpa only [Pi.zero_apply, sub_zero, abs_norm] using hd1 ε hε
      refine (h1.const_mul (|s| * ‖t‖)).of_abs_le_ae (Eventually.of_forall fun n => ?_)
      filter_upwards [(hum n).ae_eq_mk] with y hy
      rw [← hy, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |s| * ‖t‖ * _),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    have h2 := MLEJets.IndepR55e.tendsto_integral_exp_sub_55e hum' hWm hconv (V := fun y => (V y : ℂ)) (C := B)
      (Complex.measurable_ofReal.comp hVm).aestronglyMeasurable
      (fun y => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hB' y)
    have h3 := h2.add (hscore t s V hV ⟨B, hB'⟩)
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    have e1 : (∫ y, Complex.exp (Complex.I * ((s * inner ℝ t ((hum n).mk _ y) : ℝ) : ℂ)) * V y ∂(gaussianField ν)) =
        ∫ y, Complex.exp (Complex.I * s * inner ℝ t (uh n y)) * V y ∂(gaussianField ν) := by
      refine integral_congr_ae ?_
      filter_upwards [(hum n).ae_eq_mk] with y hy
      rw [← hy]; push_cast; ring_nf
    have e2 : (∫ y, Complex.exp (Complex.I * ((s * inner ℝ t (P3act (infoN_56e D n D.η0)⁻¹ (Zp n y)) : ℝ) : ℂ)) * V y
        ∂(gaussianField ν)) =
        ∫ y, Complex.exp (Complex.I * s * inner ℝ t (P3act (infoN_56e D n D.η0)⁻¹ (Zp n y))) * V y
          ∂(gaussianField ν) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      push_cast; ring_nf
    rw [e1, e2]; ring
  · obtain ⟨Lc, h1, h2, h3⟩ := AsymptoticStats.AsymEquicontInProb.exists_continuous_version hequi hpt
      (fun η _ => (measurable_limL_56e Dd ν (μ η)).comp (measurable_restr_56e Dd))
    exact ⟨Lc, fun η _ => h1 η, h2, h3⟩
  · exact AsymptoticStats.nearMaxSup_of_nearMax hK (fun y => (hLc.cont y).mono hH₁H) (key Lc hLc).2.1
  · exact ⟨AsymptoticStats.argmaxSet_nonempty hK hH₁n ((hLc.cont y).mono hH₁H),
      AsymptoticStats.isCompact_argmaxSet hK hH₁ ((hLc.cont y).mono hH₁H)⟩
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
      using (key Lc hLc).2.2 ε hε
  · exact AsymptoticStats.tendstoInMeasure_of_argmaxSet_eq_singleton huniq (key Lc hLc).2.2

end Proof

end MLEJets.Bridge

