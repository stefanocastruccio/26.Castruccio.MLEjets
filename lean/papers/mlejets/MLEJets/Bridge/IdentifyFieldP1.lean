import MLEJets.Bridge.IdentifyField
import MLEJets.Bridge.ComposeLikThm
import AsymptoticStats.ArgmaxSet

/-!
# The field on `D` and the Part 1 skeleton: meaning of the opaque conclusions of `FieldThm`

The Part 1 skeleton (`GaussianLean.Skeleton.LK.Model`) states `thm:lk-field` as the named hypothesis
`FieldThm M.E M.R M.O M.Dense M.Equiv`, whose conclusions are the **opaque** propositions `M.O.indep`,
`M.O.expConv H`, `M.O.etaConv H₁ S` of `Opq`, and whose premises `M.Dense`, `M.Equiv H` are opaque propositions of the
model. The Part 1 experiment `M.E` lives on the data spaces `ℝ^{mₙ}` (`IsCovExper`), so it does not carry the field on
`D`: the field statements are made on the path space `E → ℝ` with `P₀ = gaussianField μ`, the data at stage `n` being
`yₙ(x) = (x(tₙ,ᵢ))ᵢ` (`fieldData`). An instantiation of `FieldThm` therefore needs a **meaning link** for each opaque
proposition (as `RepMatches` does for the opaque atoms of the representation): `P1FieldLink`.

## The structural link `P1FieldLink M μ D t Qf Lc`

* `law0`: the law of `yₙ` under `P₀ = gaussianField μ` is the law of the data at the truth, `M.E.P n 0 η₀`;
  `lawη`: `Qf η` (the law of the field at `(ϑ₀,η)`) has data marginal `M.E.P n 0 η`; `Qf_prob`: it is a probability;
* `L_eq`: `Lₙ(0,η)(yₙ) = dataLogLik μ Tₙ (Qf η)`, `P₀`-a.s. (the likelihood ratio of the data is the log Radon–Nikodym
  derivative of the field laws on `𝓕_{Tₙ}`); `version`: `Lc η` is a version of `fieldLogLik μ D (Qf η)`;
* `dense`, `equiv`: the opaque premises mean the density of the design (`FieldDesignDense D t`) and the equivalence of
  the field laws on `𝓕_D` (`FieldEquiv μ D (Qf η)`, `η ∈ H`);
* `indep`, `expConv`, `etaConv`: the opaque conclusions hold whenever their concrete forms hold:
  `P1FieldIndep` (`thm:lk-field`(ii), mixing form of `field_lk_ii_mixing`), `P1FieldExpConv` (`thm:lk-field`(iii) in the
  form of `field_lk_iii_llr`, `field_lk_iii_mutContig`: for every finite family of nuisance values in `H` and laws of the
  field at `(ϑ₀ + Δₙuⱼ, ηⱼ)` with the expansion of `thm:lk-main`(c), convergence of the log-likelihood-ratio process
  and mutual contiguity along subsequences with `Γₙ → Γ`), `P1FieldEtaConv` (`thm:lk-field`(iv):
  `infDist(η̂ₙ(yₙ), argmax_{H₁} Lc) → 0` in `P₀`-probability, `FieldEtaConv` on the path space).

## Derived here

`p1FieldIndep_of_paperHyps`, `p1FieldExpConv_of_paperHyps`: the concrete (ii), (iii) from `IsCovExper`, `PaperHyp0`
(through `gaussCond0_of_paperHyps`: `‖Dₙ,ₐ‖_op → 0`, `tr Dₙ,ₐ² ≤ C`) and the link (orthonormality of the whitened field
data from `law0`, `inner_fieldL2_eq_of_map`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open AsymptoticStats (FieldEquiv dataLLRVec dataLogLik fieldLogLik field_lk_i_convP field_lk_i_sub field_lk_ii_mixing
  field_lk_iii_llr field_lk_iii_mutContig llrLimit measurable_dataLogLik measurable_fieldLogLik measurable_quadScore
  quadScore quadScoreCov)

open MeasureTheory ProbabilityTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton.LK
open AsymptoticStats (gScore gInfo gInfo_apply)
open scoped InnerProductSpace Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ] {q : ℕ} {k : ℕ → ℕ}

/-- `uᵀZ` with `Z = quadScore μ (½D) W` is `gScore D` of the whitened data `z` when `W(x) = z`. -/
lemma quadScore_half_eq_gScore (D : ∀ n, Fin q → Matrix (Fin (k n)) (Fin (k n)) ℝ) (n : ℕ)
    (W : Fin (k n) → Lp ℝ 2 (gaussianField μ)) (x : E → ℝ) (z : EuclideanSpace ℝ (Fin (k n)))
    (hz : ∀ i, W i x = z i) (a : Fin q) :
    AsymptoticStats.quadScore μ (fun a => (1 / 2 : ℝ) • D n a) W x a = gScore D n z a := by
  simp only [AsymptoticStats.quadScore, gScore, quadForm, hz, Matrix.smul_apply, smul_eq_mul, trace_smul,
    dotProduct, mulVec, Finset.mul_sum]
  rw [sub_div]
  congr 1
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  · ring

lemma quadScoreCov_half_eq_gInfo (D : ∀ n, Fin q → Matrix (Fin (k n)) (Fin (k n)) ℝ) (n : ℕ)
    (hD : ∀ a, (D n a)ᵀ = D n a) : AsymptoticStats.quadScoreCov (fun a => (1 / 2 : ℝ) • D n a) = gInfo D n := by
  ext a b
  rw [gInfo_apply, AsymptoticStats.quadScoreCov, Matrix.of_apply, Matrix.trace, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : D n b j i = D n b i j := by rw [← Matrix.transpose_apply (D n b) i j, hD b]
  rw [this]; ring

lemma quadScoreCov_half_bdd (D : ∀ n, Fin q → Matrix (Fin (k n)) (Fin (k n)) ℝ)
    (hD : ∀ n a, (D n a)ᵀ = D n a) {C : ℝ} (hC : ∀ n a, (D n a * D n a).trace ≤ C) :
    ∀ n a b, |AsymptoticStats.quadScoreCov (fun a => (1 / 2 : ℝ) • D n a) a b| ≤ C / 2 := by
  intro n a b
  have hsq : ∀ a, ∑ i, ∑ j, D n a i j ^ 2 ≤ C := by
    intro a
    refine le_trans (le_of_eq ?_) (hC n a)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : D n a j i = D n a i j := by rw [← Matrix.transpose_apply (D n a) i j, hD n a]
    rw [this, sq]
  have hpt : ∀ i j, |2 * (((1 / 2 : ℝ) • D n a) i j * ((1 / 2 : ℝ) • D n b) i j)| ≤
      (D n a i j ^ 2 + D n b i j ^ 2) / 4 := by
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (D n a i j - D n b i j), sq_nonneg (D n a i j + D n b i j)]
  calc |AsymptoticStats.quadScoreCov (fun a => (1 / 2 : ℝ) • D n a) a b|
      = |∑ i, ∑ j, 2 * (((1 / 2 : ℝ) • D n a) i j * ((1 / 2 : ℝ) • D n b) i j)| := by
        simp only [AsymptoticStats.quadScoreCov, Matrix.of_apply, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, (D n a i j ^ 2 + D n b i j ^ 2) / 4 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpt i j))
    _ = ((∑ i, ∑ j, D n a i j ^ 2) + ∑ i, ∑ j, D n b i j ^ 2) / 4 := by
        simp only [← Finset.sum_div, ← Finset.sum_add_distrib]
    _ ≤ C / 2 := by linarith [hsq a, hsq b]

/-- `ConvP` is stable under a.e. equality at every `n`. -/
lemma convP_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (h : ∀ n, X n =ᵐ[P] Y n) (hX : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => P) X) :
    AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => P) Y := fun ε hε =>
  (hX ε hε).congr fun n => measure_congr ((h n).mono fun ω hω => by
    change (ε ≤ |X n ω|) ↔ (ε ≤ |Y n ω|); rw [hω])

end Generic

section P1Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- The data vector `yₙ(x) = (x(tₙ,ᵢ))ᵢ` of a path `x`. -/
noncomputable def fieldData (t : ∀ n, Fin (m n) → E) (n : ℕ) (x : E → ℝ) : EuclideanSpace ℝ (Fin (m n)) :=
  WithLp.toLp 2 (fieldEval (t n) x)

lemma measurable_fieldData (t : ∀ n, Fin (m n) → E) (n : ℕ) : Measurable (fieldData t n) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_fieldEval _)

/-- **Concrete `thm:lk-field`(ii)** (meaning of `Opq.indep`): for every `u`, `s ∈ ℝ` and bounded `𝓕_D`-measurable `V`
on the path space, `E₀[e^{is uᵀZₙ(yₙ)}V] - e^{-s²uᵀΓₙu/2}E₀[V] → 0`. -/
def P1FieldIndep (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (t : ∀ n, Fin (m n) → E) (D : Set E) :
    Prop :=
  ∀ (u : Fin q → ℝ) (s : ℝ) (V : (E → ℝ) → ℂ) (C : ℝ), StronglyMeasurable[GaussianLean.fieldSigma D] V →
    (∀ x, ‖V x‖ ≤ C) →
    Tendsto (fun n => ∫ x, Complex.exp (Complex.I * ((s * ∑ a, u a * X.Z n X.η₀ (fieldData t n x) a : ℝ) : ℂ)) * V x
        ∂(gaussianField μ)
      - Complex.exp (-((s ^ 2 * (u ⬝ᵥ X.Γ n X.η₀ *ᵥ u) / 2 : ℝ) : ℂ)) * ∫ x, V x ∂(gaussianField μ))
      atTop (𝓝 0)

/-- **Concrete `thm:lk-field`(iii)** (meaning of `Opq.expConv H`), in the form of `field_lk_iii_llr`,
`field_lk_iii_mutContig`: for nuisance values `ηⱼ ∈ H` (field laws `Qf ηⱼ`), laws `Pu n j` of the field at
`(ϑ₀ + Δₙuⱼ, ηⱼ)` equivalent on `𝓕_{Tₙ}` to `Qf ηⱼ` and satisfying the expansion of `thm:lk-main`(c)
(`log dP_{uⱼ,ηⱼ}/dP_{ϑ₀,ηⱼ} = uⱼᵀZₙ - ½uⱼᵀΓₙuⱼ + o_{P₀}(1)` on the data), along every subsequence with `Γ_{φ i} → Γ`
the log-likelihood ratios `(log dP_{uⱼ,ηⱼ}/dP₀)ⱼ` on the data converge in law under `P₀` to
`(uⱼᵀZ - ½uⱼᵀΓuⱼ + L(ηⱼ))ⱼ`, `Z ~ N(0,Γ)` independent of `𝓕_D`, and every `P_{uⱼ,ηⱼ}` is mutually contiguous with
`P₀`. -/
def P1FieldExpConv (X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (t : ∀ n, Fin (m n) → E) (D : Set E)
    (Qf : N → Measure (E → ℝ)) (H : Set N) : Prop :=
  ∀ (k : ℕ) (ηs : Fin k → N), (∀ j, ηs j ∈ H) → ∀ (Pu : ℕ → Fin k → Measure (E → ℝ)),
    (∀ n j, IsProbabilityMeasure (Pu n j)) →
    (∀ n j, (Pu n j).trim (GaussianLean.fieldSigma_le (fieldDesign (t n) : Set E)) ≪
      (Qf (ηs j)).trim (GaussianLean.fieldSigma_le (fieldDesign (t n) : Set E))) →
    (∀ n j, (Qf (ηs j)).trim (GaussianLean.fieldSigma_le (fieldDesign (t n) : Set E)) ≪
      (Pu n j).trim (GaussianLean.fieldSigma_le (fieldDesign (t n) : Set E))) →
    ∀ u : Fin k → Fin q → ℝ,
    (∀ j, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun n x =>
      trimLogLR (Qf (ηs j)) (Pu n j) (GaussianLean.fieldSigma_le (fieldDesign (t n) : Set E)) x -
        (∑ a, u j a * X.Z n X.η₀ (fieldData t n x) a - (u j ⬝ᵥ X.Γ n X.η₀ *ᵥ u j) / 2))) →
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ Γ : Matrix (Fin q) (Fin q) ℝ,
      Tendsto (fun i => X.Γ (φ i) X.η₀) atTop (𝓝 Γ) →
      TendstoInDistribution (fun i => AsymptoticStats.dataLLRVec μ (fieldDesign (t (φ i))) (Pu (φ i))) atTop
          (AsymptoticStats.llrLimit Γ u fun j => AsymptoticStats.fieldLogLik μ D (Qf (ηs j)))
          (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) ∧
        ∀ j, @AsymptoticStats.MutContig (fun _ => E → ℝ) (fun i => GaussianLean.fieldSigma (fieldDesign (t (φ i)) : Set E))
          (fun i => (gaussianField μ).trim (GaussianLean.fieldSigma_le (fieldDesign (t (φ i)) : Set E)))
          (fun i => (Pu (φ i) j).trim (GaussianLean.fieldSigma_le (fieldDesign (t (φ i)) : Set E)))

/-- **Concrete `thm:lk-field`(iv)** (meaning of `Opq.etaConv H₁ S`): `infDist(η̂ₙ(yₙ), argmax_{H₁} Lc) → 0` in
`P₀`-probability on the path space, `S` a selection on the data spaces. -/
def P1FieldEtaConv [PseudoMetricSpace N] (t : ∀ n, Fin (m n) → E) (Lc : N → (E → ℝ) → ℝ) (H₁ : Set N)
    (S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N) : Prop :=
  AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
    (fun n x => Metric.infDist (S n (fieldData t n x)).2 (AsymptoticStats.argmaxSet Lc H₁ x))

/-- **Structural link for the Part 1 skeleton and the field on `D`** (see the module docstring). -/
structure P1FieldLink [PseudoMetricSpace N] {d : ℕ}
    (M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d) (D : Set E) (t : ∀ n, Fin (m n) → E)
    (Qf : N → Measure (E → ℝ)) (Lc : N → (E → ℝ) → ℝ) : Prop where
  law0 : ∀ n, (gaussianField μ).map (fieldData t n) = M.E.P n 0 M.E.η₀
  lawη : ∀ n η, (Qf η).map (fieldData t n) = M.E.P n 0 η
  Qf_prob : ∀ η, IsProbabilityMeasure (Qf η)
  L_eq : ∀ n η, (fun x => M.E.L n 0 η (fieldData t n x)) =ᵐ[gaussianField μ]
    AsymptoticStats.dataLogLik μ (fieldDesign (t n)) (Qf η)
  version : ∀ η, Lc η =ᵐ[gaussianField μ] AsymptoticStats.fieldLogLik μ D (Qf η)
  dense : M.Dense → FieldDesignDense D t
  equiv : ∀ H, M.Equiv H → ∀ η ∈ H, AsymptoticStats.FieldEquiv μ D (Qf η)
  indep : P1FieldIndep μ M.E t D → M.O.indep
  expConv : ∀ H, P1FieldExpConv μ M.E t D Qf H → M.O.expConv H
  etaConv : ∀ H₁ S, P1FieldEtaConv (q := q) μ t Lc H₁ S → M.O.etaConv H₁ S

variable {μ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N} {t : ∀ n, Fin (m n) → E}

/-- The whitened field data `Wₙ,ᵢ = ∑ⱼ (Σₙ(0,η₀)^{-1/2})ᵢⱼ Y(tₙ,ⱼ)`. -/
noncomputable def p1FieldW (μ : Measure E) [IsFiniteMeasure μ] (C : CovData m q N) (t : ∀ n, Fin (m n) → E)
    (n : ℕ) : Fin (m n) → Lp ℝ 2 (gaussianField μ) :=
  fieldWhite μ (C.wh n C.η₀) (t n)

/-- `Aₙ,ₐ = ½ Dₙ,ₐ`, `Dₙ,ₐ = Σ₀^{-1/2}Σ'ₐΣ₀^{-1/2}` (`CovData.Dw` at `η₀`). -/
noncomputable def p1FieldA (C : CovData m q N) (n : ℕ) (a : Fin q) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  (1 / 2 : ℝ) • C.Dw n C.η₀ a

lemma p1_map_eval (hX : IsCovExper X C) (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀) (n : ℕ) :
    (gaussianField μ).map (fieldEval (t n)) = (multivariateGaussian 0 (C.Sig n 0 C.η₀)).map WithLp.ofLp := by
  rw [← hX.η₀_eq, ← hX.P_eq, ← hlaw n, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
    (measurable_fieldData t n)]
  rfl

lemma p1FieldW_orthonormal (hX : IsCovExper X C)
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀) (n : ℕ) :
    Orthonormal ℝ (p1FieldW μ C t n) :=
  orthonormal_fieldWhite μ (t n)
    (inner_fieldL2_eq_of_map μ (t n) (C.Sig_pd n 0 C.η₀).posSemidef (p1_map_eval hX hlaw n)) (C.wh_whiten n C.η₀)

lemma p1FieldA_isHermitian (n : ℕ) (a : Fin q) : (p1FieldA C n a).IsHermitian := by
  unfold Matrix.IsHermitian p1FieldA
  rw [conjTranspose_smul, conjTranspose_eq_transpose_of_trivial, C.Dw_symm, star_trivial]

/-- **The score at the truth, read on the path space, is the quadratic form of the whitened field data.** -/
lemma p1_Z_ae (hX : IsCovExper X C) (n : ℕ) :
    ∀ᵐ x ∂gaussianField μ, X.Z n X.η₀ (fieldData t n x) = AsymptoticStats.quadScore μ (p1FieldA C n) (p1FieldW μ C t n) x := by
  have hW : ∀ᵐ x ∂gaussianField μ, ∀ i, p1FieldW μ C t n i x = ∑ j, C.wh n C.η₀ i j * x (t n j) :=
    Filter.eventually_all.2 fun i => fieldWhite_ae μ (C.wh n C.η₀) (t n) i
  filter_upwards [hW] with x hx
  rw [hX.Z_eq, hX.η₀_eq, C.score_eq]
  funext a
  refine (quadScore_half_eq_gScore μ (fun n a => C.Dw n C.η₀ a) n _ x _ (fun i => ?_) a).symm
  rw [hx i]
  simp [fieldData, fieldEval, mulVec, dotProduct]

lemma p1_Γ_eq (hX : IsCovExper X C) (n : ℕ) : X.Γ n X.η₀ = AsymptoticStats.quadScoreCov (p1FieldA C n) := by
  rw [hX.Γ_eq, hX.η₀_eq, C.info_eq]
  exact (quadScoreCov_half_eq_gInfo (fun n a => C.Dw n C.η₀ a) n fun a => C.Dw_symm n C.η₀ a).symm

lemma p1FieldA_norm_tendsto {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    [NormedAddCommGroup N] [NormedSpace ℝ N] (h0 : PaperHyp0 C F V) (a : Fin q) :
    Tendsto (fun n => ‖p1FieldA C n a‖) atTop (𝓝 0) := by
  have h := ((gaussCond0_of_paperHyps h0).hnorm a).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [p1FieldA, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

lemma p1FieldA_cov_bdd {F : FinRep q N m} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    [NormedAddCommGroup N] [NormedSpace ℝ N] (h0 : PaperHyp0 C F V) :
    ∃ K, ∀ n a b, |AsymptoticStats.quadScoreCov (p1FieldA C n) a b| ≤ K := by
  obtain ⟨K, hK⟩ := (gaussCond0_of_paperHyps h0).lan.h3
  exact ⟨K / 2, quadScoreCov_half_bdd (fun n a => C.Dw n C.η₀ a) (fun n a => C.Dw_symm n C.η₀ a) hK⟩

/-- **Concrete (ii) derived** (`field_lk_ii_mixing`, `u` constant). -/
theorem p1FieldIndep_of_paperHyps [NormedAddCommGroup N] [NormedSpace ℝ N] {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hX : IsCovExper X C) (h0 : PaperHyp0 C F V)
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀) {D : Set E}
    (hTD : ∀ n, (fieldDesign (t n) : Set E) ⊆ D) : P1FieldIndep μ X t D := by
  intro u s Vc B hVm hVC
  have hu : ∃ K, ∀ (_ : ℕ) a, |u a| ≤ K :=
    ⟨‖u‖, fun _ a => by simpa [Real.norm_eq_abs] using norm_le_pi_norm u a⟩
  have hmix := AsymptoticStats.field_lk_ii_mixing μ D (fun n => fieldDesign (t n)) hTD (p1FieldW μ C t)
    (fun n i => fieldWhite_mem μ _ _ i) (p1FieldW_orthonormal hX hlaw) (p1FieldA C)
    (fun n a => p1FieldA_isHermitian n a) (fun a => p1FieldA_norm_tendsto h0 a) (p1FieldA_cov_bdd h0)
    (fun _ => u) hu s hVm hVC
  refine hmix.congr fun n => ?_
  have e1 : ∫ x, Complex.exp (Complex.I * ((s * ∑ a, u a *
        AsymptoticStats.quadScore μ (p1FieldA C n) (p1FieldW μ C t n) x a : ℝ) : ℂ)) * Vc x ∂(gaussianField μ) =
      ∫ x, Complex.exp (Complex.I * ((s * ∑ a, u a * X.Z n X.η₀ (fieldData t n x) a : ℝ) : ℂ)) * Vc x
        ∂(gaussianField μ) := by
    refine integral_congr_ae ?_
    filter_upwards [p1_Z_ae (t := t) hX n] with x hx
    rw [hx]
  rw [e1, p1_Γ_eq hX n]

/-- **Concrete (iii) derived** (`field_lk_iii_llr`, `field_lk_iii_mutContig`). -/
theorem p1FieldExpConv_of_paperHyps [NormedAddCommGroup N] [NormedSpace ℝ N] {F : FinRep q N m}
    {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hX : IsCovExper X C) (h0 : PaperHyp0 C F V)
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀) {D : Set E} (hD : FieldDesignDense D t)
    {Qf : N → Measure (E → ℝ)} (hQf : ∀ η, IsProbabilityMeasure (Qf η)) {H : Set N}
    (hequiv : ∀ η ∈ H, AsymptoticStats.FieldEquiv μ D (Qf η)) : P1FieldExpConv μ X t D Qf H := by
  intro k ηs hηs Pu hPu hPuQ hQPu u hexp φ hφ Γ hΓ
  have : ∀ j, IsProbabilityMeasure (Qf (ηs j)) := fun j => hQf _
  have hexp' : ∀ j, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun n x =>
      trimLogLR (Qf (ηs j)) (Pu n j) (GaussianLean.fieldSigma_le (fieldDesign (t n) : Set E)) x -
        (∑ a, u j a * AsymptoticStats.quadScore μ (p1FieldA C n) (p1FieldW μ C t n) x a -
          (u j ⬝ᵥ AsymptoticStats.quadScoreCov (p1FieldA C n) *ᵥ u j) / 2)) := fun j =>
    convP_congr_ae (fun n => by
      filter_upwards [p1_Z_ae (t := t) hX n] with x hx
      rw [hx, p1_Γ_eq hX n]) (hexp j)
  have hΓ' : Tendsto (fun i => AsymptoticStats.quadScoreCov (p1FieldA C (φ i))) atTop (𝓝 Γ) :=
    hΓ.congr fun i => p1_Γ_eq hX (φ i)
  have hQ : ∀ j, AsymptoticStats.FieldEquiv μ D (Qf (ηs j)) := fun j => hequiv _ (hηs j)
  refine ⟨AsymptoticStats.field_lk_iii_llr μ D (fun n => fieldDesign (t n)) hD.subset hD.2 (p1FieldW μ C t)
    (fun n i => fieldWhite_mem μ _ _ i) (p1FieldW_orthonormal hX hlaw) (p1FieldA C)
    (fun n a => p1FieldA_isHermitian n a) (fun a => p1FieldA_norm_tendsto h0 a) (fun j => Qf (ηs j)) hQ Pu
    hPuQ hQPu u hexp' φ hφ Γ hΓ', fun j => ?_⟩
  exact AsymptoticStats.field_lk_iii_mutContig μ D (fun n => fieldDesign (t n)) hD.subset hD.2 (p1FieldW μ C t)
    (fun n i => fieldWhite_mem μ _ _ i) (p1FieldW_orthonormal hX hlaw) (p1FieldA C)
    (fun n a => p1FieldA_isHermitian n a) (fun a => p1FieldA_norm_tendsto h0 a) (fun j => Qf (ηs j)) hQ Pu
    hPuQ hQPu u hexp' φ hφ Γ hΓ' j

end P1Field

end MLEJets.Bridge
