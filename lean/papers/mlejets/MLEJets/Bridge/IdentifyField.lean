import AsymptoticStats.FieldLikelihood
import MLEJets.Bridge.ComposeP3
import GaussianLean.KarhunenLoeve.FieldDichotomy

/-!
# The field on `D` identified with the skeleton (structural link for `thm:lk-field`)

`MLEJets.FieldLik` proves `thm:lk-field` (i)–(iii) in the field setting: `P₀ = gaussianField μ` on the path space
`E → ℝ`, `𝓕_T = fieldSigma T`, `Lₙ(η) = dataLogLik`, `L(η) = fieldLogLik`, score `quadScore μ A W` with `W` orthonormal in
`fieldSpan μ Tₙ`. This file identifies the Part 3 skeleton model `M : P3Model q r` with that setting and derives the
fields (i), (ii) of `P3LkField`.

## The structural link `P3IsFieldModel M μ Y t`

The sample space `M.Ω` carries the field: `Y : M.Ω → (E → ℝ)` is the map `ω ↦ (s ↦ Y(s)(ω))` of paths, and
* `Y_meas`: `Y` is measurable;
* `law0`: the law of the field at the truth `(ϑ₀, η₀)` is `gaussianField μ` (`P₀ = gaussianField μ`);
* `data_eq`: the data at stage `n` are the values of the field at the design points `tₙ,ᵢ`, `yₙ,ᵢ = Y(tₙ,ᵢ)`;
* `L_eq`: the skeleton's log-likelihood ratio `Lₙ(0,η)` of the data is, `P₀`-a.s., the log Radon–Nikodym derivative
  of the laws of the field at `(ϑ₀,η)` and `(ϑ₀,η₀)` restricted to `𝓕_{Tₙ} = σ(Y(t) : t ∈ Tₙ)` (`dataLogLik`); this is the
  definition of the likelihood ratio of the data, read for the skeleton's pathwise Gaussian formula `P3Model.L`.

The law of the field at `(ϑ₀, η)` is *defined* as the image `(M.QM η).map Y` (`p3FieldLaw`), the σ-algebra `𝓕_D`
on `M.Ω` as the pull-back of `fieldSigma D` (`p3FieldMeas`: `V = g ∘ Y` with `g` `𝓕_D`-measurable), the field
log-likelihood as a version `Lc` of `fieldLogLik ∘ Y` (`P3FieldVersion`: `Lc η = fieldLogLik μ D (fieldLaw η) ∘ Y`,
`P₀`-a.s.).

## What is derived (no further hypothesis)

* the whitened data are the orthonormal family `Wₙ,ᵢ = ∑ⱼ (Σₙ(0)^{-1/2})ᵢⱼ Y(tₙ,ⱼ)` of `fieldSpan μ Tₙ`
  (`fieldWhite`, `orthonormal_fieldWhite`: `Σₙ(0)ᵢⱼ = E₀[Y(tᵢ)Y(tⱼ)]` from the two descriptions of the law of the data,
  `inner_fieldL2_eq_of_map`);
* the score at the truth is `quadScore μ Aₙ Wₙ ∘ Y` with `Aₙ,ₐ = ½Dₙ,ₐ` (`Dₙ,ₐ` the whitened derivative matrices
  `p3CovD`), `Γₙ = quadScoreCov Aₙ` (`P3IsFieldModel.Z_eq_quadScore`, `P3IsFieldModel.Γn_eq_quadScoreCov`);
* `‖Aₙ,ₐ‖_op → 0` and the uniform bound on `Γₙ` from the paper's local hypotheses (`P3PaperHyp0`, through
  `p3GaussCond0_of_paperHyps`);
* `P3LkField.i` (`p3LkField_i_of_field`, from `field_lk_i_sub`) and `P3LkField.ii` (`p3LkField_ii_of_field`, from
  `field_lk_ii_mixing`, with `u` constant), for `FD = p3FieldMeas M Y D`, `Lfield = Lc`, `fieldEquiv η =
  FieldEquiv μ D (p3FieldLaw M Y η)`;
* the equivalence hypothesis itself from the spectral Feldman–Hájek theorem of `GaussianLean.KarhunenLoeve`
  (`fieldEquiv_of_isHilbertSchmidt`, `p3FieldEquiv_of_isHilbertSchmidt`): if the field at `(ϑ₀,η)` is the stationary
  Gaussian field with spectral measure `μ'` comparable with `μ` and `𝒯 - I` is Hilbert–Schmidt on `H_μ(D)`
  (`σ_U = fieldSigma U`, `sigmaU_eq_fieldSigma`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLLRVec dataLogLik fieldLogLik field_lk_i_convP field_lk_i_sub field_lk_ii_mixing
  field_lk_iii_llr field_lk_iii_mutContig llrLimit measurable_dataLogLik measurable_fieldLogLik measurable_quadScore
  quadScore quadScoreCov)

open MeasureTheory ProbabilityTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton
open AsymptoticStats (gScore gInfo gInfo_apply)
open scoped InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- The design `Tₙ = {tₙ,ᵢ : i}` as a finite set. -/
def fieldDesign {k : ℕ} (t : Fin k → E) : Finset E := Finset.univ.image t

lemma mem_fieldDesign {k : ℕ} (t : Fin k → E) (i : Fin k) : t i ∈ fieldDesign t :=
  Finset.mem_image_of_mem t (Finset.mem_univ i)

/-- The values of a path at the design points. -/
def fieldEval {k : ℕ} (t : Fin k → E) (x : E → ℝ) : Fin k → ℝ := fun i => x (t i)

lemma measurable_fieldEval {k : ℕ} (t : Fin k → E) : Measurable (fieldEval t) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (t i)

/-- **The covariance of the field at the design points** is the covariance matrix of the data: if the values
`(Y(tᵢ))ᵢ` under `P₀ = gaussianField μ` have law `N(0,S)`, then `⟪Y(tᵢ), Y(tⱼ)⟫_{L²(P₀)} = Sᵢⱼ`. -/
theorem inner_fieldL2_eq_of_map {k : ℕ} (t : Fin k → E) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    (h : (gaussianField μ).map (fieldEval t) = (multivariateGaussian 0 S).map WithLp.ofLp) (i j : Fin k) :
    ⟪fieldL2 μ (t i), fieldL2 μ (t j)⟫_ℝ = S i j := by
  rw [real_inner_fieldL2, ← integral_mul_eval_gaussianField μ (t i) (t j),
    ← GaussianLean.Density.integral_mul_eval_multivariateGaussian hS i j]
  have h1 : ∫ x : E → ℝ, x (t i) * x (t j) ∂(gaussianField μ) =
      ∫ y : Fin k → ℝ, y i * y j ∂((gaussianField μ).map (fieldEval t)) := by
    rw [integral_map (measurable_fieldEval t).aemeasurable (by fun_prop)]
    rfl
  rw [h1, h, integral_map (by fun_prop) (by fun_prop)]

/-- The whitened field vector `Wᵢ = ∑ⱼ Bᵢⱼ Y(tⱼ) ∈ L²(P₀)`. -/
noncomputable def fieldWhite {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → E) (i : Fin k) :
    Lp ℝ 2 (gaussianField μ) :=
  ∑ j, B i j • fieldL2 μ (t j)

lemma fieldWhite_mem {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → E) (i : Fin k) :
    fieldWhite μ B t i ∈ GaussianLean.fieldSpan μ (fieldDesign t) := by
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨t j, mem_fieldDesign t j⟩, rfl⟩

lemma fieldWhite_ae {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (t : Fin k → E) (i : Fin k) :
    (fieldWhite μ B t i : (E → ℝ) → ℝ) =ᵐ[gaussianField μ] fun x => ∑ j, B i j * x (t j) := by
  have hs := coeFn_finset_sum (Finset.univ : Finset (Fin k)) fun j => B i j • fieldL2 μ (t j)
  have hj : ∀ j, (⇑(B i j • fieldL2 μ (t j)) : (E → ℝ) → ℝ) =ᵐ[gaussianField μ] fun x => B i j * x (t j) := by
    intro j
    filter_upwards [Lp.coeFn_smul (B i j) (fieldL2 μ (t j)), fieldL2_ae μ (t j)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have hall := (Filter.eventually_all.2 hj)
  filter_upwards [hs, hall] with x h1 h2
  simp only [fieldWhite]
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => h2 j

/-- **The whitened field vectors are orthonormal** when `B S Bᵀ = I`, `S` the covariance of the data. -/
theorem orthonormal_fieldWhite {k : ℕ} (t : Fin k → E) {S B : Matrix (Fin k) (Fin k) ℝ}
    (hcov : ∀ i j, ⟪fieldL2 μ (t i), fieldL2 μ (t j)⟫_ℝ = S i j) (hw : B * S * Bᵀ = 1) :
    Orthonormal ℝ (fieldWhite μ B t) := by
  rw [orthonormal_iff_ite]
  intro i l
  have h : ⟪fieldWhite μ B t i, fieldWhite μ B t l⟫_ℝ = (B * S * Bᵀ) i l := by
    simp only [fieldWhite, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hcov, conj_trivial,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [h, hw, Matrix.one_apply]

/-- **Transport of convergence in measure along a map.** If `fₙ → 0` in `(μ.map Y)`-measure with `fₙ` measurable, then
`fₙ ∘ Y → 0` in `μ`-measure. -/
lemma tendstoInMeasure_comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ' : Measure Ω}
    {Y : Ω → Ω'} (hY : Measurable Y) {f : ℕ → Ω' → ℝ} (hf : ∀ n, Measurable (f n))
    (h : TendstoInMeasure (μ'.map Y) f atTop 0) :
    TendstoInMeasure μ' (fun n ω => f n (Y ω)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  simp only [Pi.zero_apply, sub_zero]
  rw [Measure.map_apply hY (measurableSet_le measurable_const (hf n).norm)]
  rfl

/-! ### Equivalence of the field laws from the spectral Feldman–Hájek theorem -/

lemma sigmaU_eq_fieldSigma (U : Set E) : sigmaU U = GaussianLean.fieldSigma U := by
  simp only [sigmaU, GaussianLean.fieldSigma, sigmaOfFamily, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_comp]
  rfl

lemma trim_ac_congr {Ω : Type*} {m0 : MeasurableSpace Ω} {P Q : Measure Ω} {m₁ m₂ : MeasurableSpace Ω}
    (e : m₁ = m₂) (h₁ : m₁ ≤ m0) (h₂ : m₂ ≤ m0) (h : Q.trim h₁ ≪ P.trim h₁) : Q.trim h₂ ≪ P.trim h₂ := by
  subst e; exact h

/-- **Equivalence of the laws of the field on `D` from the spectral Feldman–Hájek theorem**
(`GaussianLean.fieldLaw_trim_equiv_of_isHilbertSchmidt`): if the field at `(ϑ₀,η)` is the stationary Gaussian field
with spectral measure `μ'`, comparable with `μ` (`μ' ≤ Cμ`, `μ ≤ C'μ'`), and the relative covariance operator
`𝒯 = covOp` on `H_μ(D)` has `𝒯 - I` Hilbert–Schmidt, then `FieldEquiv μ D (gaussianField μ')`. -/
theorem fieldEquiv_of_isHilbertSchmidt [TopologicalSpace.SeparableSpace E] {μ' : Measure E} [IsFiniteMeasure μ']
    {C C' : NNReal} (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') (D : Set E)
    (hHS : IsHilbertSchmidt (covOp h₁ h₂ D - 1)) : AsymptoticStats.FieldEquiv μ D (gaussianField μ') := by
  obtain ⟨h1, h2⟩ := fieldLaw_trim_equiv_of_isHilbertSchmidt h₁ h₂ D hHS
  exact ⟨trim_ac_congr (sigmaU_eq_fieldSigma D) _ _ h1, trim_ac_congr (sigmaU_eq_fieldSigma D) _ _ h2⟩

end Generic

/-! ### The Part 3 model identified with the field -/

section P3Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ] {q r : ℕ}

/-- The law of the field at `(ϑ₀, η)`: the image of `P_{ϑ₀,η}` under the path map `Y`. -/
noncomputable def p3FieldLaw (M : P3Model q r) (Y : M.Ω → E → ℝ) (η : P3Vec r) : Measure (E → ℝ) :=
  (M.QM η).map Y

lemma p3FieldLaw_isProb (M : P3Model q r) {Y : M.Ω → E → ℝ} (hY : Measurable Y) (η : P3Vec r) :
    IsProbabilityMeasure (p3FieldLaw M Y η) :=
  (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance

/-- `V : M.Ω → ℝ` is `𝓕_D`-measurable: `V = g ∘ Y` with `g` measurable for `fieldSigma D = σ(Y(t) : t ∈ D)`. -/
def p3FieldMeas (M : P3Model q r) (Y : M.Ω → E → ℝ) (D : Set E) (V : M.Ω → ℝ) : Prop :=
  ∃ g : (E → ℝ) → ℝ, Measurable[GaussianLean.fieldSigma D] g ∧ ∀ ω, V ω = g (Y ω)

/-- **Structural link: the Part 3 model carries the field** (see the module docstring). -/
structure P3IsFieldModel (M : P3Model q r) (Y : M.Ω → E → ℝ) (t : ∀ n, Fin (M.N n) → E) : Prop where
  Y_meas : Measurable Y
  law0 : (M.QM M.η0).map Y = gaussianField μ
  data_eq : ∀ n ω, M.data n ω = fieldEval (t n) (Y ω)
  L_eq : ∀ n η, M.L n 0 η =ᵐ[M.QM M.η0]
    fun ω => AsymptoticStats.dataLogLik μ (fieldDesign (t n)) (p3FieldLaw M Y η) (Y ω)

/-- **Structural link: `Lc` is a version of the field log-likelihood** `L(η) = log dP_{ϑ₀,η}|_{𝓕_D}/dP₀|_{𝓕_D}`
(read on `M.Ω` through `Y`): `Lc η` is `P₀`-a.s. equal to `fieldLogLik μ D (p3FieldLaw M Y η) ∘ Y`. -/
def P3FieldVersion (M : P3Model q r) (Y : M.Ω → E → ℝ) (D : Set E) (Lc : P3Vec r → M.Ω → ℝ) : Prop :=
  ∀ η, Lc η =ᵐ[M.QM M.η0] fun ω => AsymptoticStats.fieldLogLik μ D (p3FieldLaw M Y η) (Y ω)

/-- **The design is dense in `D`** (hypothesis of `thm:lk-field`, `lem:proj`): `Tₙ ⊆ D`, and every point of `D` is a
limit of points of `Tₙ`. -/
def FieldDesignDense {N : ℕ → ℕ} (D : Set E) (t : ∀ n, Fin (N n) → E) : Prop :=
  (∀ n i, t n i ∈ D) ∧
    ∀ s ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ fieldDesign (t n)) ∧ Tendsto tn atTop (𝓝 s)

lemma FieldDesignDense.subset {N : ℕ → ℕ} {D : Set E} {t : ∀ n, Fin (N n) → E} (h : FieldDesignDense D t) (n : ℕ) :
    (fieldDesign (t n) : Set E) ⊆ D := by
  intro s hs
  simp only [fieldDesign, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hs
  obtain ⟨i, rfl⟩ := hs
  exact h.1 n i

variable {μ} {M : P3Model q r} {Y : M.Ω → E → ℝ} {t : ∀ n, Fin (M.N n) → E}
  {Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}

/-- The whitened data as elements of `L²(P₀)`: `Wₙ,ᵢ = ∑ⱼ (Σₙ(0)^{-1/2})ᵢⱼ Y(tₙ,ⱼ)`. -/
noncomputable def p3FieldW (μ : Measure E) [IsFiniteMeasure μ] (M : P3Model q r) (t : ∀ n, Fin (M.N n) → E)
    (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (n : ℕ) :
    Fin (M.N n) → Lp ℝ 2 (gaussianField μ) :=
  fieldWhite μ (invSqrt (Sig n 0)) (t n)

/-- The score matrices `Aₙ,ₐ = ½ Dₙ,ₐ` (`Dₙ,ₐ = p3CovD`, the whitened normalized derivatives of `Σₙ`). -/
noncomputable def p3FieldA (M : P3Model q r) (Sig : ∀ n, P3Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ)
    (dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ) (n : ℕ) (a : Fin q) :
    Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  (1 / 2 : ℝ) • p3CovD M Sig dSig n a

/-- The law of the field at the design points is the law of the data, `N(0, Σₙ(0))`. -/
lemma P3IsFieldModel.map_eval (hF : P3IsFieldModel μ M Y t) (hc : P3IsCovAt M Sig dSig) (n : ℕ) :
    (gaussianField μ).map (fieldEval (t n)) = (multivariateGaussian 0 (Sig n 0)).map WithLp.ofLp := by
  rw [← hF.law0, Measure.map_map (measurable_fieldEval _) hF.Y_meas, ← hc.Pn_eq, ← M.Q_data]
  congr 1
  funext ω
  exact (hF.data_eq n ω).symm

/-- **`Σₙ(0)ᵢⱼ = E₀[Y(tᵢ)Y(tⱼ)]`.** -/
lemma P3IsFieldModel.cov_eq (hF : P3IsFieldModel μ M Y t) (hc : P3IsCovAt M Sig dSig) (n : ℕ) (i j : Fin (M.N n)) :
    ⟪fieldL2 μ (t n i), fieldL2 μ (t n j)⟫_ℝ = Sig n 0 i j :=
  inner_fieldL2_eq_of_map μ (t n) (hc.Sig_pd n 0).posSemidef (hF.map_eval hc n) i j

/-- **The whitened data are orthonormal in `fieldSpan μ Tₙ`.** -/
lemma P3IsFieldModel.orthonormal (hF : P3IsFieldModel μ M Y t) (hc : P3IsCovAt M Sig dSig) (n : ℕ) :
    Orthonormal ℝ (p3FieldW μ M t Sig n) :=
  orthonormal_fieldWhite μ (t n) (hF.cov_eq hc n) (invSqrt_whiten (hc.Sig_pd n 0))

lemma p3FieldW_mem (n : ℕ) (i : Fin (M.N n)) : p3FieldW μ M t Sig n i ∈ GaussianLean.fieldSpan μ (fieldDesign (t n)) :=
  fieldWhite_mem μ _ _ _

/-- The whitened data at `ω` are the whitened field vectors at `Y(ω)`, `P₀`-a.s. -/
lemma P3IsFieldModel.W_ae (hF : P3IsFieldModel μ M Y t) (n : ℕ) :
    ∀ᵐ ω ∂M.QM M.η0, ∀ i, p3FieldW μ M t Sig n i (Y ω) = p3CovZ M Sig n ω i := by
  rw [Filter.eventually_all]
  intro i
  have h : ∀ᵐ x ∂((M.QM M.η0).map Y), (fieldWhite μ (invSqrt (Sig n 0)) (t n) i : (E → ℝ) → ℝ) x =
      ∑ j, invSqrt (Sig n 0) i j * x (t n j) := by
    rw [hF.law0]; exact fieldWhite_ae μ (invSqrt (Sig n 0)) (t n) i
  filter_upwards [ae_of_ae_map hF.Y_meas.aemeasurable h] with ω hω
  rw [p3FieldW, hω]
  simp only [p3CovZ, wdata, hF.data_eq n ω]
  simp [mulVec, dotProduct, fieldEval]

lemma p3FieldA_isHermitian (hc : P3IsCovAt M Sig dSig) (n : ℕ) (a : Fin q) : (p3FieldA M Sig dSig n a).IsHermitian := by
  have hD := hc.isGaussian.D_symm n a
  unfold Matrix.IsHermitian p3FieldA
  rw [conjTranspose_smul, conjTranspose_eq_transpose_of_trivial, hD, star_trivial]

lemma quadScore_p3FieldA_eq (n : ℕ) (W : Fin (M.N n) → Lp ℝ 2 (gaussianField μ)) (x : E → ℝ)
    (z : EuclideanSpace ℝ (Fin (M.N n))) (hz : ∀ i, W i x = z i) (a : Fin q) :
    AsymptoticStats.quadScore μ (p3FieldA M Sig dSig n) W x a = gScore (p3CovD M Sig dSig) n z a := by
  simp only [AsymptoticStats.quadScore, gScore, quadForm, p3FieldA, hz, Matrix.smul_apply, smul_eq_mul, trace_smul,
    dotProduct, mulVec, Finset.mul_sum]
  rw [sub_div]
  congr 1
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  · ring

/-- **The score at the truth is the centred quadratic form of the whitened field data**: `Zₙ = quadScore μ Aₙ Wₙ ∘ Y`,
`P₀`-a.s. -/
theorem P3IsFieldModel.Z_eq_quadScore (hF : P3IsFieldModel μ M Y t) (hc : P3IsCovAt M Sig dSig) (n : ℕ) :
    M.Z n M.η0 =ᵐ[M.QM M.η0] fun ω =>
      WithLp.toLp 2 (AsymptoticStats.quadScore μ (p3FieldA M Sig dSig n) (p3FieldW μ M t Sig n) (Y ω)) := by
  filter_upwards [hc.isGaussian.Z_eq n, hF.W_ae n] with ω hZ hW
  rw [hZ]
  congr 1
  funext a
  exact (quadScore_p3FieldA_eq n _ _ _ hW a).symm

/-- **`Γₙ = quadScoreCov Aₙ`.** -/
theorem P3IsFieldModel.Γn_eq_quadScoreCov (hc : P3IsCovAt M Sig dSig) (n : ℕ) :
    M.Γn n M.η0 = AsymptoticStats.quadScoreCov (p3FieldA M Sig dSig n) := by
  rw [hc.isGaussian.Γ_eq n]
  ext a b
  have hb := hc.isGaussian.D_symm n b
  rw [gInfo_apply, AsymptoticStats.quadScoreCov, Matrix.of_apply, Matrix.trace, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply, p3FieldA, Matrix.smul_apply, smul_eq_mul, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : p3CovD M Sig dSig n b j i = p3CovD M Sig dSig n b i j := by
    rw [← Matrix.transpose_apply (p3CovD M Sig dSig n b) i j, hb]
  rw [this]; ring

/-- **`‖Aₙ,ₐ‖_op → 0`** from the paper's local hypotheses. -/
theorem p3FieldA_norm_tendsto (hc : P3IsCovAt M Sig dSig) {F : FinRep q (P3Vec r) M.N}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (h0 : P3PaperHyp0 M Sig dSig F V) (a : Fin q) :
    Tendsto (fun n => ‖p3FieldA M Sig dSig n a‖) atTop (𝓝 0) := by
  have h := ((p3GaussCond0_of_paperHyps hc h0).hnorm a).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [p3FieldA, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- **`Γₙ` is bounded** (entrywise, uniformly in `n`) from the paper's local hypotheses ((H3): `tr Dₙ,ₐ² ≤ C`). -/
theorem p3FieldA_cov_bdd (hc : P3IsCovAt M Sig dSig) {F : FinRep q (P3Vec r) M.N}
    {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (h0 : P3PaperHyp0 M Sig dSig F V) :
    ∃ C, ∀ n a b, |AsymptoticStats.quadScoreCov (p3FieldA M Sig dSig n) a b| ≤ C := by
  obtain ⟨C, hC⟩ := (p3GaussCond0_of_paperHyps hc h0).lan.h3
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
    constructor <;> nlinarith [sq_nonneg (p3CovD M Sig dSig n a i j - p3CovD M Sig dSig n b i j), sq_nonneg (p3CovD M Sig dSig n a i j + p3CovD M Sig dSig n b i j)]
  calc |AsymptoticStats.quadScoreCov (p3FieldA M Sig dSig n) a b|
      = |∑ i, ∑ j, 2 * (p3FieldA M Sig dSig n a i j * p3FieldA M Sig dSig n b i j)| := by
        simp only [AsymptoticStats.quadScoreCov, Matrix.of_apply, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (p3CovD M Sig dSig n a i j ^ 2 + p3CovD M Sig dSig n b i j ^ 2) / 4 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpt i j))
    _ = ((∑ i, ∑ j, p3CovD M Sig dSig n a i j ^ 2) + ∑ i, ∑ j, p3CovD M Sig dSig n b i j ^ 2) / 4 := by
        simp only [← Finset.sum_div, ← Finset.sum_add_distrib]
    _ ≤ C / 2 := by linarith [hsq a, hsq b]

lemma inner_toLp_eq_sum (u : P3Vec q) (z : Fin q → ℝ) : inner ℝ u (WithLp.toLp 2 z) = ∑ a, u a * z a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]

/-- **`P3LkField.i` from the field** (`field_lk_i_sub`): for every `η` with `FieldEquiv μ D (fieldLaw η)`,
`Lₙ(0,η) - Lc(η) → 0` in `P₀`-probability. -/
theorem p3LkField_i_of_field (hF : P3IsFieldModel μ M Y t) {D : Set E} (hD : FieldDesignDense D t)
    {Lc : P3Vec r → M.Ω → ℝ} (hver : P3FieldVersion μ M Y D Lc) :
    ∀ η, AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η) →
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.L n 0 η ω - Lc η ω) atTop 0 := by
  intro η hη
  have := p3FieldLaw_isProb M hF.Y_meas η
  have h := AsymptoticStats.field_lk_i_sub μ D (fun n => fieldDesign (t n)) hD.subset hD.2 _ hη
  rw [← hF.law0] at h
  have h2 := tendstoInMeasure_comp_of_map hF.Y_meas (fun n => (AsymptoticStats.measurable_dataLogLik μ _ _).sub
    (AsymptoticStats.measurable_fieldLogLik μ _ _)) h
  refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl h2
  filter_upwards [hF.L_eq n η, hver η] with ω h1 h2
  rw [h1, h2]
  rfl

/-- **`P3LkField.ii` from the field** (`field_lk_ii_mixing` with `u` constant): for every `u`, `t` and bounded
`𝓕_D`-measurable `V`, `E₀[e^{it uᵀZₙ}V] - e^{-t²uᵀΓₙu/2}E₀[V] → 0`. The hypotheses of `field_lk_ii_mixing` are derived:
`Wₙ` orthonormal in `fieldSpan μ Tₙ`, `Aₙ,ₐ` symmetric with `‖Aₙ,ₐ‖_op → 0`, `Γₙ` bounded (`P3PaperHyp0`). -/
theorem p3LkField_ii_of_field (hF : P3IsFieldModel μ M Y t) (hc : P3IsCovAt M Sig dSig)
    {F : FinRep q (P3Vec r) M.N} {V₀ : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} (h0 : P3PaperHyp0 M Sig dSig F V₀)
    {D : Set E} (hTD : ∀ n, (fieldDesign (t n) : Set E) ⊆ D) :
    ∀ (u : P3Vec q) (s : ℝ) (V : M.Ω → ℝ), p3FieldMeas M Y D V → (∃ B, ∀ ω, |V ω| ≤ B) →
      Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ u (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0)) -
        Complex.exp (-(s ^ 2 / 2 * P3qf (M.Γn n M.η0) u)) * ∫ ω, (V ω : ℂ) ∂(M.QM M.η0)) atTop (𝓝 0) := by
  intro u s V ⟨g, hg, hVg⟩ ⟨B, hB⟩
  set g' : (E → ℝ) → ℝ := fun x => max (-|B|) (min |B| (g x)) with hg'def
  have hg' : Measurable[GaussianLean.fieldSigma D] g' :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable.comp hg
  have hg'b : Measurable g' := hg'.mono (GaussianLean.fieldSigma_le D) le_rfl
  have hVg' : ∀ ω, V ω = g' (Y ω) := fun ω => by
    have h1 := hB ω
    rw [hVg] at h1 ⊢
    have h2 := abs_le.1 (h1.trans (le_abs_self B))
    simp only [hg'def]
    rw [min_eq_right h2.2, max_eq_right h2.1]
  set Vc : (E → ℝ) → ℂ := fun x => (g' x : ℂ) with hVcdef
  have hVm : StronglyMeasurable[GaussianLean.fieldSigma D] Vc :=
    (@Measurable.comp _ _ _ (GaussianLean.fieldSigma D) _ _ _ _ Complex.measurable_ofReal hg').stronglyMeasurable
  have hVC : ∀ x, ‖Vc x‖ ≤ |B| := fun x => by
    simp only [hVcdef, Complex.norm_real, Real.norm_eq_abs, hg'def]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg B]) (min_le_left _ _)⟩
  have hu : ∃ C, ∀ (_ : ℕ) a, |(WithLp.ofLp u) a| ≤ C :=
    ⟨‖u‖, fun _ a => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u a⟩
  have hmix := AsymptoticStats.field_lk_ii_mixing μ D (fun n => fieldDesign (t n)) hTD (p3FieldW μ M t Sig)
    (fun n i => p3FieldW_mem n i) (hF.orthonormal hc) (p3FieldA M Sig dSig)
    (fun n a => p3FieldA_isHermitian hc n a) (fun a => p3FieldA_norm_tendsto hc h0 a) (p3FieldA_cov_bdd hc h0)
    (fun _ => WithLp.ofLp u) hu s hVm hVC
  refine hmix.congr fun n => ?_
  have hq : ∀ a, Measurable fun x => AsymptoticStats.quadScore μ (p3FieldA M Sig dSig n) (p3FieldW μ M t Sig n) x a :=
    AsymptoticStats.measurable_quadScore μ _ _
  have hVcm : Measurable Vc := Complex.measurable_ofReal.comp hg'b
  have e1 : ∫ x, Complex.exp (Complex.I * ((s * ∑ a, (WithLp.ofLp u) a *
        AsymptoticStats.quadScore μ (p3FieldA M Sig dSig n) (p3FieldW μ M t Sig n) x a : ℝ) : ℂ)) * Vc x
        ∂(gaussianField μ) =
      ∫ ω, Complex.exp (Complex.I * s * inner ℝ u (M.Z n M.η0 ω)) * V ω ∂(M.QM M.η0) := by
    have hm : Measurable fun x => Complex.exp (Complex.I * ((s * ∑ a, (WithLp.ofLp u) a *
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
  have e3 : P3qf (M.Γn n M.η0) u = WithLp.ofLp u ⬝ᵥ AsymptoticStats.quadScoreCov (p3FieldA M Sig dSig n) *ᵥ WithLp.ofLp u := by
    rw [P3qf, P3IsFieldModel.Γn_eq_quadScoreCov hc n]
  rw [e1, e2, e3]
  congr 2
  push_cast
  ring_nf

/-- **`fieldEquiv` for the Part 3 model from the spectral Feldman–Hájek criterion**: if the field at `(ϑ₀,η)` is the
stationary Gaussian field with spectral measure `μ'` (`p3FieldLaw M Y η = gaussianField μ'`), comparable with `μ`,
and `𝒯 - I` is Hilbert–Schmidt on `H_μ(D)`, then the laws of the field on `D` at `(ϑ₀,η)` and `(ϑ₀,η₀)` are
equivalent. -/
theorem p3FieldEquiv_of_isHilbertSchmidt [TopologicalSpace.SeparableSpace E] {η : P3Vec r} {μ' : Measure E}
    [IsFiniteMeasure μ'] (hlaw : p3FieldLaw M Y η = gaussianField μ') {C C' : NNReal} (h₁ : μ' ≤ C • μ)
    (h₂ : μ ≤ C' • μ') (D : Set E) (hHS : IsHilbertSchmidt (covOp h₁ h₂ D - 1)) :
    AsymptoticStats.FieldEquiv μ D (p3FieldLaw M Y η) := by
  rw [hlaw]; exact fieldEquiv_of_isHilbertSchmidt μ h₁ h₂ D hHS

end P3Field

end MLEJets.Bridge
