import GaussianLean.GaussianFields.ProjectionConditioning
import AsymptoticStats.FieldMixing
import GaussianLean.GaussianFields.RestrictionLR
import AsymptoticStats.MatrixExpansions
import AsymptoticStats.LeCamFirst

/-!
# The field on `D`: likelihoods (`thm:lk-field` (i)–(iii))

Source: `tool_lik.tex`, Theorem "The field on `D`" (`thm:lk-field`), parts (i)–(iii); part (iv) is in
`MLEJets.FieldArgmax`.

## Setting (as in `GaussianLean.GaussianFields.ProjectionConditioning`)

* `P₀ = gaussianField μ` on the path space `E → ℝ` (stationary centered Gaussian field, finite spectral measure `μ`),
  `Y(t)(ω) = ω t`; `𝓕_T = fieldSigma T = σ(Y(t) : t ∈ T)`, `H_T = fieldSpan μ T`, `H_D = gaussianSpace μ D`.
* The design: finite `Tₙ ⊆ D`, with every point of `D` a limit of points of `Tₙ` (`hT`, hypothesis of `lem:proj`).
* The law of the field at `(ϑ₀, η)`: a probability measure `Q` on the path space. The paper's hypothesis that the laws
  of `{Y(t) : t ∈ D}` at `(ϑ₀,η)` and `(ϑ₀,η₀)` are equivalent is `FieldEquiv μ D Q`
  (`Q|_{𝓕_D} ≪ P₀|_{𝓕_D}` and `P₀|_{𝓕_D} ≪ Q|_{𝓕_D}`), taken as a hypothesis as in the paper.
* `fieldLogLik μ D Q = L(η) = log dQ|_{𝓕_D}/dP₀|_{𝓕_D}`, `dataLogLik μ T Q = Lₙ(η) = log dQ|_{𝓕_T}/dP₀|_{𝓕_T}`
  (`GaussianLean.trimLogLR`: Radon–Nikodym derivatives of the restricted measures `Measure.trim`).
* The score (hypotheses of `thm:lk-main`(a), whitened form): `Wₙ` an orthonormal family in `H_{Tₙ}` (the whitened data),
  `Zₙ,ₐ = quadScore μ (Aₙ) (Wₙ) ω a = ∑ᵢⱼ (Aₙ,ₐ)ᵢⱼ WᵢWⱼ - tr Aₙ,ₐ` with `Aₙ,ₐ` symmetric and `‖Aₙ,ₐ‖_op → 0`;
  `Γₙ = quadScoreCov (Aₙ)`, `(Γₙ)ₐ_b = 2 ∑ᵢⱼ (Aₙ,ₐ)ᵢⱼ(Aₙ,_b)ᵢⱼ = Cov(Zₙ,ₐ, Zₙ,_b)`.

## Main results

* `field_lk_i` (**(i)**): `Lₙ(η) → L(η)` in `P₀`-probability, and `P_{ϑ₀,η}|_{𝓕ₙ}` and `P₀|_{𝓕ₙ}` are mutually contiguous
  (`AsymptoticStats.MutContig` on the data spaces `(E → ℝ, 𝓕_{Tₙ})`); `field_lk_i_sub`, `field_lk_i_convP`: the
  difference form used by the skeleton (`P3LkField.i`).
* `field_lk_ii_mixing` (**(ii)**, first claim): `E₀[e^{it uₙᵀZₙ} V] - e^{-t² uₙᵀΓₙuₙ/2} E₀[V] → 0` for bounded `uₙ`,
  `t ∈ ℝ`, bounded `𝓕_D`-measurable `V` (subsequence argument, `Γₙ` bounded).
* `field_lk_ii_joint` (**(ii)**, joint convergence): along every subsequence `φ` with `Γ_{φ m} → Γ`,
  `(Z_{φ m}, L_{φ m}(η₁), …, L_{φ m}(η_k)) ⇒ (Z, L(η₁), …, L(η_k))` under `P₀`, the limit being defined on
  `(E → ℝ) × ℝ^q` with law `P₀ ⊗ N(0, Γ)`: `Z ~ N(0,Γ)` independent of `𝓕_D` (Cramér–Wold is replaced by Lévy's
  continuity theorem for the vector).
* `field_lk_iii_llr` (**(iii)**): under the expansion of `thm:lk-main`(c) (hypothesis `hexp`), the finite-dimensional
  laws of the log-likelihood-ratio process `log dP_{u,η}|_{𝓕ₙ}/dP₀|_{𝓕ₙ}` converge to those of
  `uᵀZ - ½uᵀΓu + L(η)`, `Z ~ N(0,Γ)` independent of `𝓕_D`; `field_lk_iii_mutContig`: every `P_{u,η}` is mutually
  contiguous with `P₀` (on the data spaces) along the subsequence.

## Departures from the paper

* (i): mutual contiguity is proved from the equivalence on `𝓕_D ⊇ 𝓕ₙ` directly
  (`GaussianLean.mutContig_trim_of_equiv`), not through Le Cam's first lemma.
* (ii): the score is in the whitened quadratic-form representation (`lem_mixing_quadForm`), with `‖Aₙ,ₐ‖_op → 0` and
  `Γₙ` bounded (entrywise) as the relevant hypotheses of `thm:lk-main`(a) (the CLT `Zₙ ⇒ N(0,Γ)` itself is not needed:
  the mixing argument gives it). "Subsequence with `Γₙ → Γ`" is a map `φ` with `φ m → ∞`.
* (iii): "the experiments converge" is stated, as is customary (van der Vaart 1998, Ch. 9), as convergence of the
  finite-dimensional laws of the log-likelihood-ratio process under `P₀` plus mutual contiguity of every `P_{u,η}`
  with `P₀`; the further identification of the limit under other base points by Le Cam's third lemma is not
  formalized. The expansion `log dP_{u,η}/dP_{ϑ₀,η} = uᵀZₙ - ½uᵀΓₙu + o_{P₀}(1)` (`thm:lk-main`(c4) transferred to `P₀`
  by (c3)) is a hypothesis, with `Zₙ = Zₙ(η₀)` and `Γₙ = Γₙ(η₀)` ((c1)–(c2) already applied); the data laws
  `P_{u,η}|_{𝓕ₙ}` and `P_{ϑ₀,η}|_{𝓕ₙ}` are assumed equivalent (nondegenerate Gaussian vectors).
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex GaussianLean AsymptoticStats Matrix
open scoped InnerProductSpace ENNReal NNReal Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace AsymptoticStats

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-! ### Setting -/

lemma fieldSigma_mono {T D : Set E} (h : T ⊆ D) : fieldSigma T ≤ fieldSigma D := by
  unfold fieldSigma sigmaOfFamily
  exact iSup_le fun t => le_iSup_of_le (⟨t, h t.2⟩ : D) le_rfl

lemma fieldSpan_le_gaussianSpace {T : Finset E} {D : Set E} (h : (T : Set E) ⊆ D) :
    fieldSpan μ T ≤ gaussianSpace μ D := by
  rw [fieldSpan, Submodule.span_le]
  rintro _ ⟨t, rfl⟩
  exact fieldL2_mem_gaussianSpace μ (h t.2)

/-- **Equivalence of the laws of the field on `D`** (hypothesis of `thm:lk-field`): the restrictions of `Q` (the law at
`(ϑ₀, η)`) and of `P₀ = gaussianField μ` to `𝓕_D` are mutually absolutely continuous. -/
def FieldEquiv (D : Set E) (Q : Measure (E → ℝ)) : Prop :=
  Q.trim (fieldSigma_le D) ≪ (gaussianField μ).trim (fieldSigma_le D) ∧
    (gaussianField μ).trim (fieldSigma_le D) ≪ Q.trim (fieldSigma_le D)

/-- `L(η) = log dQ|_{𝓕_D}/dP₀|_{𝓕_D}`, the log-likelihood ratio of the field on `D` (`Q` the law at `(ϑ₀,η)`). -/
noncomputable def fieldLogLik (D : Set E) (Q : Measure (E → ℝ)) : (E → ℝ) → ℝ :=
  trimLogLR (gaussianField μ) Q (fieldSigma_le D)

/-- `Lₙ(η) = log dQ|_{𝓕_T}/dP₀|_{𝓕_T}`, the log-likelihood ratio of the data `Y(t)`, `t ∈ T`. -/
noncomputable def dataLogLik (T : Finset E) (Q : Measure (E → ℝ)) : (E → ℝ) → ℝ :=
  trimLogLR (gaussianField μ) Q (fieldSigma_le (T : Set E))

lemma measurable_fieldLogLik_sub (D : Set E) (Q : Measure (E → ℝ)) :
    Measurable[fieldSigma D] (fieldLogLik μ D Q) := measurable_trimLogLR_sub _

lemma measurable_fieldLogLik (D : Set E) (Q : Measure (E → ℝ)) : Measurable (fieldLogLik μ D Q) :=
  measurable_trimLogLR _

lemma measurable_dataLogLik (T : Finset E) (Q : Measure (E → ℝ)) : Measurable (dataLogLik μ T Q) :=
  measurable_trimLogLR _

/-! ### Part (i) -/

/-- `lem:condexp` for the real likelihood ratio: `E₀[ρ | 𝓕ₙ] → ρ` in `L¹(P₀)` for `ρ = dQ|_{𝓕_D}/dP₀|_{𝓕_D}`. -/
lemma field_tendsto_condExp_trimLR (D : Set E) (T : ℕ → Finset E)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    (Q : Measure (E → ℝ)) [IsFiniteMeasure Q] :
    Tendsto (fun n => ∫ ω, |(gaussianField μ)[trimLR (gaussianField μ) Q (fieldSigma_le D) |
        fieldSigma (T n : Set E)] ω - trimLR (gaussianField μ) Q (fieldSigma_le D) ω| ∂(gaussianField μ))
      atTop (𝓝 0) := by
  set ρ := trimLR (gaussianField μ) Q (fieldSigma_le D)
  have hρi : Integrable ρ (gaussianField μ) := integrable_trimLR _
  have hV : Integrable (fun ω => (ρ ω : ℂ)) (gaussianField μ) := hρi.ofReal
  have hVm : AEStronglyMeasurable[fieldSigma D] (fun ω => (ρ ω : ℂ)) (gaussianField μ) :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable (stronglyMeasurable_trimLR _)).aestronglyMeasurable
  have h := field_tendsto_condExp μ D T hT _ hV hVm
  refine h.congr fun n => integral_congr_ae ?_
  have hc := Complex.ofRealCLM.comp_condExp_comm (μ := gaussianField μ) (m := fieldSigma (T n : Set E)) hρi
  filter_upwards [hc] with ω hω
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hω
  change ‖((gaussianField μ)[(Complex.ofRealCLM ∘ ρ) | fieldSigma (T n : Set E)]) ω - (ρ ω : ℂ)‖ = _
  rw [← hω, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **`thm:lk-field`(i), convergence.** If every point of `D` is a limit of points of `Tₙ ⊆ D` and the laws of the field
on `D` at `(ϑ₀,η)` (`Q`) and at `(ϑ₀,η₀)` (`P₀`) are equivalent, then `Lₙ(η) → L(η)` in `P₀`-probability. -/
theorem field_lk_i (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    (Q : Measure (E → ℝ)) [IsProbabilityMeasure Q] (hQ : FieldEquiv μ D Q) :
    TendstoInMeasure (gaussianField μ) (fun n => dataLogLik μ (T n) Q) atTop (fieldLogLik μ D Q) :=
  tendstoInMeasure_trimLogLR (fieldSigma_le D) (fun n => fieldSigma_mono (hTD n)) hQ.1 hQ.2
    (field_tendsto_condExp_trimLR μ D T hT Q)

/-- **`thm:lk-field`(i), difference form** (as in the skeleton's `P3LkField.i`): `Lₙ(η) - L(η) → 0` in
`P₀`-probability. -/
theorem field_lk_i_sub (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    (Q : Measure (E → ℝ)) [IsProbabilityMeasure Q] (hQ : FieldEquiv μ D Q) :
    TendstoInMeasure (gaussianField μ) (fun n ω => dataLogLik μ (T n) Q ω - fieldLogLik μ D Q ω) atTop 0 := by
  have h := field_lk_i μ D T hTD hT Q hQ
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  congr 1; ext ω
  simp [Real.dist_eq]

/-- **`thm:lk-field`(i), `o_P(1)` form** (`AsymptoticStats.ConvP`). -/
theorem field_lk_i_convP (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    (Q : Measure (E → ℝ)) [IsProbabilityMeasure Q] (hQ : FieldEquiv μ D Q) :
    ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n ω => dataLogLik μ (T n) Q ω - fieldLogLik μ D Q ω) :=
  (convP_const_iff_tendstoInMeasure _ _).2 (field_lk_i_sub μ D T hTD hT Q hQ)

/-- **`thm:lk-field`(i), contiguity.** Under the equivalence of the laws of the field on `D`, the laws of the data
`P_{ϑ₀,η}|_{𝓕ₙ}` and `P₀|_{𝓕ₙ}` are mutually contiguous (on the data spaces `(E → ℝ, 𝓕_{Tₙ})`). Only `Tₙ ⊆ D` is
used. -/
theorem field_lk_i_mutContig (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (Q : Measure (E → ℝ)) [IsProbabilityMeasure Q] (hQ : FieldEquiv μ D Q) :
    @MutContig (fun _ => E → ℝ) (fun n => fieldSigma (T n : Set E))
      (fun n => (gaussianField μ).trim (fieldSigma_le (T n : Set E))) (fun n => Q.trim (fieldSigma_le (T n : Set E))) :=
  mutContig_trim_of_equiv (fieldSigma_le D) (fun n => fieldSigma_mono (hTD n)) hQ.1 hQ.2

/-! ### The score: centred quadratic forms of the whitened data -/

section Score

variable {q N : ℕ}

/-- The score `Zₐ = ∑ᵢⱼ (Aₐ)ᵢⱼ WᵢWⱼ - tr Aₐ`, `a < q`: centred quadratic forms of the whitened data `W` (an
orthonormal family in `H_T`; second chaos of `H_D`). -/
noncomputable def quadScore (A : Fin q → Matrix (Fin N) (Fin N) ℝ) (W : Fin N → Lp ℝ 2 (gaussianField μ))
    (ω : E → ℝ) : Fin q → ℝ :=
  fun a => ∑ i, ∑ j, A a i j * W i ω * W j ω - (A a).trace

/-- `Γ_{ab} = 2 ∑ᵢⱼ (Aₐ)ᵢⱼ(A_b)ᵢⱼ`, the covariance of the score for orthonormal `W` and symmetric `Aₐ`. -/
noncomputable def quadScoreCov (A : Fin q → Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => 2 * ∑ i, ∑ j, A a i j * A b i j

/-- `A(u) = ∑ₐ uₐ Aₐ`: `uᵀZ` is the centred quadratic form of `A(u)`. -/
noncomputable def quadComb (A : Fin q → Matrix (Fin N) (Fin N) ℝ) (u : Fin q → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ a, u a • A a

lemma quadComb_apply (A : Fin q → Matrix (Fin N) (Fin N) ℝ) (u : Fin q → ℝ) (i j : Fin N) :
    quadComb A u i j = ∑ a, u a * A a i j := by
  simp [quadComb, Matrix.sum_apply]

lemma sum_mul_quadScore (A : Fin q → Matrix (Fin N) (Fin N) ℝ) (W : Fin N → Lp ℝ 2 (gaussianField μ))
    (u : Fin q → ℝ) (ω : E → ℝ) :
    ∑ a, u a * quadScore μ A W ω a =
      ∑ i, ∑ j, quadComb A u i j * W i ω * W j ω - (quadComb A u).trace := by
  simp only [quadScore, quadComb_apply, Matrix.trace, Matrix.diag, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  · rw [Finset.sum_comm]

lemma sum_comm_four_fl {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) : ∑ i, ∑ j, ∑ a, ∑ b, F i j a b = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b :=
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, F i j a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, F i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, F i j a b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma quadComb_sq_sum (A : Fin q → Matrix (Fin N) (Fin N) ℝ) (u : Fin q → ℝ) :
    2 * ∑ i, ∑ j, quadComb A u i j ^ 2 = u ⬝ᵥ quadScoreCov A *ᵥ u := by
  have key : ∀ i j, quadComb A u i j ^ 2 = ∑ a, ∑ b, u a * u b * (A a i j * A b i j) := by
    intro i j
    rw [quadComb_apply, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR : u ⬝ᵥ quadScoreCov A *ᵥ u = ∑ a, ∑ b, ∑ i, ∑ j, 2 * (u a * u b * (A a i j * A b i j)) := by
    simp only [dotProduct, mulVec, quadScoreCov, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hR, ← sum_comm_four_fl]
  simp only [key, Finset.mul_sum]

lemma isHermitian_quadComb (A : Fin q → Matrix (Fin N) (Fin N) ℝ) (u : Fin q → ℝ)
    (hA : ∀ a, (A a).IsHermitian) : (quadComb A u).IsHermitian := by
  unfold Matrix.IsHermitian quadComb
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, (hA a).eq, star_trivial]

lemma norm_quadComb_le (A : Fin q → Matrix (Fin N) (Fin N) ℝ) (u : Fin q → ℝ) :
    ‖quadComb A u‖ ≤ ∑ a, |u a| * ‖A a‖ :=
  (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => by rw [norm_smul, Real.norm_eq_abs]))

lemma abs_dotProduct_mulVec_le_of_entry (G : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hu : ∀ a, |u a| ≤ B) (hG : ∀ a b, |G a b| ≤ C) :
    |u ⬝ᵥ G *ᵥ u| ≤ q * (B * (q * (C * B))) := by
  have hrow : ∀ a, |∑ b, G a b * u b| ≤ q * (C * B) := by
    intro a
    calc |∑ b, G a b * u b| ≤ ∑ b, |G a b * u b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin q, C * B := Finset.sum_le_sum fun b _ => by
          rw [abs_mul]; exact mul_le_mul (hG a b) (hu b) (abs_nonneg _) hC
      _ = q * (C * B) := by simp
  simp only [dotProduct, mulVec]
  calc |∑ a, u a * ∑ b, G a b * u b| ≤ ∑ a, |u a * ∑ b, G a b * u b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin q, B * (q * (C * B)) := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]; exact mul_le_mul (hu a) (hrow a) (abs_nonneg _) hB
    _ = q * (B * (q * (C * B))) := by simp

end Score


/-- Limits of the score covariances `Γₙ` (Gram matrices) are positive semidefinite. -/
lemma posSemidef_of_tendsto_quadScoreCov {q : ℕ} {N : ℕ → ℕ} (A : ∀ m, Fin q → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun m => quadScoreCov (A m)) atTop (𝓝 Γ)) : Γ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · have hsym : ∀ m, (quadScoreCov (A m))ᴴ = quadScoreCov (A m) := fun m => by
      ext a b; simp [quadScoreCov, Matrix.conjTranspose_apply, mul_comm]
    have h1 : Tendsto (fun m => (quadScoreCov (A m))ᴴ) atTop (𝓝 Γᴴ) :=
      ((continuous_id.matrix_conjTranspose).tendsto Γ).comp hΓ
    exact tendsto_nhds_unique (h1.congr hsym) hΓ
  · simp only [star_trivial]
    have hq : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => x ⬝ᵥ M *ᵥ x := by fun_prop
    refine ge_of_tendsto' ((hq.tendsto Γ).comp hΓ) fun m => ?_
    rw [Function.comp_apply, ← quadComb_sq_sum]
    positivity

/-! ### Part (ii): asymptotic independence of the score and the field -/

/-- **Mixing for the score** (from `lem_mixing_quadForm`): for whitened orthonormal families `Wₘ ⊆ H_D`, symmetric
`Aₘ,ₐ` with `‖Aₘ,ₐ‖_op → 0`, bounded `uₘ` with `uₘᵀΓₘuₘ → σ²`: `E₀[e^{it uₘᵀZₘ} V] → e^{-σ²t²/2} E₀[V]` for bounded
`𝓕_D`-measurable `V`. -/
theorem tendsto_integral_cexp_quadScore_mul (D : Set E) {q : ℕ} {N : ℕ → ℕ}
    (W : ∀ m, Fin (N m) → Lp ℝ 2 (gaussianField μ)) (hWD : ∀ m i, W m i ∈ gaussianSpace μ D)
    (hW : ∀ m, Orthonormal ℝ (W m)) (A : ∀ m, Fin q → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hA : ∀ m a, (A m a).IsHermitian) (hop : ∀ a, Tendsto (fun m => ‖A m a‖) atTop (𝓝 0))
    (u : ℕ → Fin q → ℝ) (hu : ∃ B, ∀ m a, |u m a| ≤ B) {σ2 : ℝ}
    (hvar : Tendsto (fun m => u m ⬝ᵥ quadScoreCov (A m) *ᵥ u m) atTop (𝓝 σ2)) (t : ℝ) {V : (E → ℝ) → ℂ}
    (hVm : StronglyMeasurable[fieldSigma D] V) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Tendsto (fun m => ∫ ω, cexp (I * ((t * ∑ a, u m a * quadScore μ (A m) (W m) ω a : ℝ) : ℂ)) * V ω
        ∂(gaussianField μ)) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))) := by
  obtain ⟨B, hB⟩ := hu
  have hA' := fun m => isHermitian_quadComb (A m) (u m) (hA m)
  have hnorm : Tendsto (fun m => ‖quadComb (A m) (u m)‖) atTop (𝓝 0) := by
    have hs : Tendsto (fun m => ∑ a, B * ‖A m a‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun a _ => (hop a).const_mul B
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => (norm_quadComb_le _ _).trans
      (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hB m a) (norm_nonneg _))) hs
  have hmax : Tendsto (fun m => ⨆ k, |(hA' m).eigenvalues k|) atTop (𝓝 0) :=
    squeeze_zero (fun m => Real.iSup_nonneg fun k => abs_nonneg _)
      (fun m => Real.iSup_le (fun k => abs_eigenvalues_le_norm (hA' m) k) (norm_nonneg _)) hnorm
  have hvar' : Tendsto (fun m => 2 * ∑ i, ∑ j, quadComb (A m) (u m) i j ^ 2) atTop (𝓝 σ2) :=
    hvar.congr fun m => (quadComb_sq_sum _ _).symm
  have h := lem_mixing_quadForm μ D W hWD hW (fun m => quadComb (A m) (u m)) hA' hmax hvar' t hVm hVC
  refine h.congr fun m => integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [sum_mul_quadScore]

/-- **`thm:lk-field`(ii), first claim.** Under the hypotheses of `thm:lk-main`(a) (whitened score
`Zₙ = quadScore μ (Aₙ) (Wₙ)` with `Wₙ` orthonormal in `H_{Tₙ}`, `Aₙ,ₐ` symmetric, `‖Aₙ,ₐ‖_op → 0`, `Γₙ` bounded):
`E₀[e^{it uₙᵀZₙ} V] - e^{-t² uₙᵀΓₙuₙ/2} E₀[V] → 0` for every bounded `uₙ`, `t ∈ ℝ` and bounded `𝓕_D`-measurable `V`. -/
theorem field_lk_ii_mixing (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D) {q : ℕ} {N : ℕ → ℕ}
    (W : ∀ n, Fin (N n) → Lp ℝ 2 (gaussianField μ)) (hWT : ∀ n i, W n i ∈ fieldSpan μ (T n))
    (hW : ∀ n, Orthonormal ℝ (W n)) (A : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hA : ∀ n a, (A n a).IsHermitian) (hop : ∀ a, Tendsto (fun n => ‖A n a‖) atTop (𝓝 0))
    (hΓ : ∃ C, ∀ n a b, |quadScoreCov (A n) a b| ≤ C)
    (u : ℕ → Fin q → ℝ) (hu : ∃ B, ∀ n a, |u n a| ≤ B) (t : ℝ) {V : (E → ℝ) → ℂ}
    (hVm : StronglyMeasurable[fieldSigma D] V) {C : ℝ} (hVC : ∀ ω, ‖V ω‖ ≤ C) :
    Tendsto (fun n => ∫ ω, cexp (I * ((t * ∑ a, u n a * quadScore μ (A n) (W n) ω a : ℝ) : ℂ)) * V ω
        ∂(gaussianField μ)
      - cexp (-((t ^ 2 * (u n ⬝ᵥ quadScoreCov (A n) *ᵥ u n) / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))
      atTop (𝓝 0) := by
  obtain ⟨CΓ, hCΓ⟩ := hΓ
  obtain ⟨B, hB⟩ := hu
  set v : ℕ → ℝ := fun n => u n ⬝ᵥ quadScoreCov (A n) *ᵥ u n with hv
  set K : ℝ := q * (max B 0 * (q * (max CΓ 0 * max B 0)))
  have hK : ∀ n, v n ∈ Set.Icc (-K) K := fun n => abs_le.1 (abs_dotProduct_mulVec_le_of_entry _ _ (le_max_right _ _)
    (le_max_right _ _) (fun a => (hB n a).trans (le_max_left _ _)) (fun a b => (hCΓ n a b).trans (le_max_left _ _)))
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨σ2, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (-K) K)
    (x := fun k => v (ns k)) (fun k => hK (ns k))
  refine ⟨φ, ?_⟩
  have hm : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ.tendsto_atTop
  have h1 := tendsto_integral_cexp_quadScore_mul μ D (fun k => W (ns (φ k)))
    (fun k i => fieldSpan_le_gaussianSpace μ (hTD _) (hWT _ i)) (fun k => hW _) (fun k => A (ns (φ k)))
    (fun k => hA _) (fun a => (hop a).comp hm) (fun k => u (ns (φ k))) ⟨B, fun k => hB _⟩ hlim t hVm hVC
  have h2 : Tendsto (fun k => cexp (-((t ^ 2 * v (ns (φ k)) / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ)) atTop
      (𝓝 (cexp (-((σ2 * t ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ))) := by
    refine Tendsto.mul_const _ ((Complex.continuous_exp.tendsto _).comp (Tendsto.neg ?_))
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have := (hlim.const_mul (t ^ 2)).div_const 2
    rw [mul_comm (t ^ 2) σ2] at this
    exact this
  have := h1.sub h2
  rw [sub_self] at this
  exact this

/-! ### Part (ii): joint convergence of the score and the field likelihoods -/

section Joint

/-- The vector `(Z, L₁, …, L_k) ∈ ℝ^{q+k}` (as `EuclideanSpace ℝ (Fin q ⊕ Fin k)`). -/
noncomputable def scoreLikVec {q k : ℕ} (Z : Fin q → ℝ) (L : Fin k → ℝ) : EuclideanSpace ℝ (Fin q ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim Z L)

lemma inner_scoreLikVec {q k : ℕ} (Z : Fin q → ℝ) (L : Fin k → ℝ) (t : EuclideanSpace ℝ (Fin q ⊕ Fin k)) :
    ⟪scoreLikVec Z L, t⟫_ℝ = ∑ a, t (Sum.inl a) * Z a + ∑ j, t (Sum.inr j) * L j := by
  simp [scoreLikVec, PiLp.inner_apply, Fintype.sum_sum_type]

lemma measurable_scoreLikVec {α : Type*} [MeasurableSpace α] {q k : ℕ} {Z : α → Fin q → ℝ} {L : α → Fin k → ℝ}
    (hZ : ∀ a, Measurable fun x => Z x a) (hL : ∀ j, Measurable fun x => L x j) :
    Measurable fun x => scoreLikVec (Z x) (L x) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun s => ?_)
  cases s with
  | inl a => simpa using hZ a
  | inr j => simpa using hL j

lemma norm_euclidean_le_sum_abs_fl {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((∑ i, |x i|) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|) (fun i _ => abs_nonneg _)
    _ = ∑ i, |x i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)

lemma measurable_quadScore {q N : ℕ} (A : Fin q → Matrix (Fin N) (Fin N) ℝ)
    (W : Fin N → Lp ℝ 2 (gaussianField μ)) (a : Fin q) : Measurable fun ω => quadScore μ A W ω a := by
  have hW : ∀ i, Measurable (W i : (E → ℝ) → ℝ) := fun i => (Lp.stronglyMeasurable (W i)).measurable
  unfold quadScore
  fun_prop

/-- **`thm:lk-field`(ii), joint convergence.** Along every subsequence `φ` with `Γ_{φ m} → Γ`, `(Z_{φ m}, L_{φ m}(η₁), …, L_{φ m}(η_k)) ⇒ (Z, L(η₁), …, L(η_k))` under `P₀`, where the limit is defined
on `(E → ℝ) × ℝ^q` with law `P₀ ⊗ N(0, Γ)`: `Z ~ N(0, Γ)` independent of `𝓕_D`. The laws `Q j` (at `(ϑ₀, η_j)`) are
equivalent to `P₀` on `𝓕_D`. -/
theorem field_lk_ii_joint (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    {q k : ℕ} {N : ℕ → ℕ}
    (W : ∀ n, Fin (N n) → Lp ℝ 2 (gaussianField μ)) (hWT : ∀ n i, W n i ∈ fieldSpan μ (T n))
    (hW : ∀ n, Orthonormal ℝ (W n)) (A : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hA : ∀ n a, (A n a).IsHermitian) (hop : ∀ a, Tendsto (fun n => ‖A n a‖) atTop (𝓝 0))
    (Q : Fin k → Measure (E → ℝ)) [∀ j, IsProbabilityMeasure (Q j)] (hQ : ∀ j, FieldEquiv μ D (Q j))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : Tendsto (fun m => quadScoreCov (A (φ m))) atTop (𝓝 Γ)) :
    TendstoInDistribution
      (fun m ω => scoreLikVec (quadScore μ (A (φ m)) (W (φ m)) ω) (fun j => dataLogLik μ (T (φ m)) (Q j) ω))
      atTop (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Q j) p.1))
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) := by
  have hΓpsd := posSemidef_of_tendsto_quadScoreCov (fun m => A (φ m)) hΓ
  -- the comparison vector with the field likelihoods in place of the data likelihoods
  set Y : ℕ → (E → ℝ) → EuclideanSpace ℝ (Fin q ⊕ Fin k) := fun m ω =>
    scoreLikVec (quadScore μ (A (φ m)) (W (φ m)) ω) (fun j => fieldLogLik μ D (Q j) ω)
  have hYm : ∀ m, Measurable (Y m) := fun m =>
    measurable_scoreLikVec (fun a => measurable_quadScore μ _ _ a) (fun j => measurable_fieldLogLik μ D (Q j))
  have hlimm : Measurable fun p : (E → ℝ) × EuclideanSpace ℝ (Fin q) =>
      scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Q j) p.1) :=
    measurable_scoreLikVec (fun a => (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
      (fun j => (measurable_fieldLogLik μ D (Q j)).comp measurable_fst)
  have hY : TendstoInDistribution Y atTop (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Q j) p.1))
      (fun _ => (gaussianField μ)) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun m => (hYm m).aemeasurable) hlimm.aemeasurable
      fun t => ?_
    set u : Fin q → ℝ := fun a => t (Sum.inl a)
    set sL : (E → ℝ) → ℝ := fun ω => ∑ j, t (Sum.inr j) * fieldLogLik μ D (Q j) ω
    set V : (E → ℝ) → ℂ := fun ω => cexp (I * ((sL ω : ℝ) : ℂ))
    have hsLm : Measurable[fieldSigma D] sL :=
      Finset.measurable_sum _ fun j _ => (measurable_fieldLogLik_sub μ D (Q j)).const_mul _
    have hVm : StronglyMeasurable[fieldSigma D] V :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).comp_stronglyMeasurable
        hsLm.stronglyMeasurable
    have hVC : ∀ ω, ‖V ω‖ ≤ 1 := fun ω => by
      simp only [V]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hq : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => u ⬝ᵥ M *ᵥ u := by fun_prop
    have hmix := tendsto_integral_cexp_quadScore_mul μ D (fun m => W (φ m))
      (fun m i => fieldSpan_le_gaussianSpace μ (hTD _) (hWT _ i)) (fun m => hW _) (fun m => A (φ m))
      (fun m => hA _) (fun a => (hop a).comp hφ) (fun _ => u) ⟨‖t‖, fun m a => ?_⟩
      ((hq.tendsto Γ).comp hΓ) 1 hVm hVC
    swap
    · simpa [u, Real.norm_eq_abs] using PiLp.norm_apply_le t (Sum.inl a)
    -- characteristic function of `Yₘ`
    have hL : ∀ m, charFun ((gaussianField μ).map (Y m)) t =
        ∫ ω, cexp (I * ((1 * ∑ a, u a * quadScore μ (A (φ m)) (W (φ m)) ω a : ℝ) : ℂ)) * V ω ∂(gaussianField μ) := by
      intro m
      rw [charFun_apply, integral_map (hYm m).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [Y, V, sL, u]
      rw [inner_scoreLikVec, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    -- characteristic function of the limit
    set u' : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 u
    have hR : charFun (((gaussianField μ).prod (multivariateGaussian 0 Γ)).map
        (fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Q j) p.1))) t =
        cexp (-(((u ⬝ᵥ Γ *ᵥ u) * 1 ^ 2 / 2 : ℝ) : ℂ)) * ∫ ω, V ω ∂(gaussianField μ) := by
      rw [charFun_apply, integral_map hlimm.aemeasurable (by fun_prop)]
      have h1 : ∀ p : (E → ℝ) × EuclideanSpace ℝ (Fin q),
          cexp (⟪scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Q j) p.1), t⟫_ℝ * I) =
            V p.1 * cexp (⟪p.2, u'⟫_ℝ * I) := by
        intro p
        rw [inner_scoreLikVec, ← Complex.exp_add]
        congr 1
        simp only [sL, u', u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        push_cast
        ring
      simp_rw [h1]
      rw [integral_prod_mul (f := V) (g := fun z => cexp (⟪z, u'⟫_ℝ * I)), ← charFun_apply,
        charFun_multivariateGaussian hΓpsd, mul_comm]
      congr 1
      simp [u']
    rw [hR]
    exact hmix.congr fun m => (hL m).symm
  -- replace the field likelihoods by the data likelihoods (`thm:lk-field`(i))
  refine tendstoInDistribution_of_convP_norm_sub hY (fun m => (measurable_scoreLikVec
    (fun a => measurable_quadScore μ _ _ a) (fun j => measurable_dataLogLik μ _ (Q j))).aemeasurable) ?_
  have hj : ∀ j, ConvP (Ω := fun _ => E → ℝ) (fun _ => (gaussianField μ))
      (fun m ω => |dataLogLik μ (T (φ m)) (Q j) ω - fieldLogLik μ D (Q j) ω|) := fun j ε hε =>
    ((field_lk_i_convP μ D T hTD hT (Q j) (hQ j)).abs ε hε).comp hφ
  refine (ConvP.sum Finset.univ fun j _ => hj j).of_abs_le fun m ω => ?_
  rw [abs_norm]
  refine (norm_euclidean_le_sum_abs_fl _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _), Fintype.sum_sum_type]
  simp [scoreLikVec, Y]

end Joint

/-! ### Part (iii): the log-likelihood-ratio process -/

section LLR

/-- The limit of the log-likelihood-ratio process at the points `(u_j, η_j)`, `j < k`:
`(u_jᵀZ - ½u_jᵀΓu_j + L(η_j))_j`, on `(E → ℝ) × ℝ^q` (`Z` the second coordinate). -/
noncomputable def llrLimit {q k : ℕ} (Γ : Matrix (Fin q) (Fin q) ℝ) (u : Fin k → Fin q → ℝ)
    (L : Fin k → (E → ℝ) → ℝ) (p : (E → ℝ) × EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => ∑ a, u j a * p.2 a - (u j ⬝ᵥ Γ *ᵥ u j) / 2 + L j p.1

/-- The log-likelihood ratios of the data, `(log dP_{u_j,η_j}|_{𝓕_T}/dP₀|_{𝓕_T})_j`. -/
noncomputable def dataLLRVec {k : ℕ} (T : Finset E) (Pu : Fin k → Measure (E → ℝ)) (ω : E → ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => trimLogLR (gaussianField μ) (Pu j) (fieldSigma_le (T : Set E)) ω

/-- **`thm:lk-field`(iii), log-likelihood-ratio process.** Hypotheses of (ii); laws `Qη j` of the field at `(ϑ₀, η_j)`,
equivalent to `P₀` on `𝓕_D`; laws `Pu n j` at `(ϑ₀ + Δₙu_j, η_j)`, whose data laws are equivalent to those at
`(ϑ₀, η_j)`; and the expansion of `thm:lk-main`(c) (`hexp`):
`log dP_{u_j,η_j}/dP_{ϑ₀,η_j} = u_jᵀZₙ - ½u_jᵀΓₙu_j + o_{P₀}(1)` on the data. Then along every subsequence `φ` with
`Γ_{φ m} → Γ`, the finite-dimensional laws under `P₀` of `(log dP_{u_j,η_j}/dP₀)_j` (on the data) converge to those of
`(u_jᵀZ - ½u_jᵀΓu_j + L(η_j))_j`, `Z ~ N(0,Γ)` independent of `𝓕_D` (law `P₀ ⊗ N(0,Γ)`): the log-likelihood-ratio
process of the product experiment `(N(u, Γ⁻¹) ⊗ P_{ϑ₀,η}|_{𝓕_D})` at `(0, η₀)`. -/
theorem field_lk_iii_llr (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    {q k : ℕ} {N : ℕ → ℕ}
    (W : ∀ n, Fin (N n) → Lp ℝ 2 (gaussianField μ)) (hWT : ∀ n i, W n i ∈ fieldSpan μ (T n))
    (hW : ∀ n, Orthonormal ℝ (W n)) (A : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hA : ∀ n a, (A n a).IsHermitian) (hop : ∀ a, Tendsto (fun n => ‖A n a‖) atTop (𝓝 0))
    (Qη : Fin k → Measure (E → ℝ)) [∀ j, IsProbabilityMeasure (Qη j)] (hQ : ∀ j, FieldEquiv μ D (Qη j))
    (Pu : ℕ → Fin k → Measure (E → ℝ)) [∀ n j, IsProbabilityMeasure (Pu n j)]
    (hPuQ : ∀ n j, (Pu n j).trim (fieldSigma_le (T n : Set E)) ≪ (Qη j).trim (fieldSigma_le (T n : Set E)))
    (hQPu : ∀ n j, (Qη j).trim (fieldSigma_le (T n : Set E)) ≪ (Pu n j).trim (fieldSigma_le (T n : Set E)))
    (u : Fin k → Fin q → ℝ)
    (hexp : ∀ j, ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun n ω =>
      trimLogLR (Qη j) (Pu n j) (fieldSigma_le (T n : Set E)) ω -
        (∑ a, u j a * quadScore μ (A n) (W n) ω a - (u j ⬝ᵥ quadScoreCov (A n) *ᵥ u j) / 2)))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : Tendsto (fun m => quadScoreCov (A (φ m))) atTop (𝓝 Γ)) :
    TendstoInDistribution (fun m => dataLLRVec μ (T (φ m)) (Pu (φ m))) atTop
      (llrLimit Γ u fun j => fieldLogLik μ D (Qη j))
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) := by
  have hJ := field_lk_ii_joint μ D T hTD hT W hWT hW A hA hop Qη hQ φ hφ Γ hΓ
  -- the affine map `g(z, ℓ) = (u_jᵀz - ½u_jᵀΓu_j + ℓ_j)_j`
  set g : EuclideanSpace ℝ (Fin q ⊕ Fin k) → EuclideanSpace ℝ (Fin k) := fun x =>
    WithLp.toLp 2 fun j => ∑ a, u j a * x (Sum.inl a) - (u j ⬝ᵥ Γ *ᵥ u j) / 2 + x (Sum.inr j)
  have hg : Continuous g := by
    simp only [g]
    fun_prop
  have hJg := (hJ.continuous_comp hg).congr (T := llrLimit Γ u fun j => fieldLogLik μ D (Qη j))
    (fun m => ae_of_all _ fun ω => rfl) (ae_of_all _ fun p => by simp [g, llrLimit, scoreLikVec])
  refine tendstoInDistribution_of_convP_norm_sub hJg (fun m => ?_) ?_
  · exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => measurable_trimLogLR _) |>.aemeasurable
  -- the chain rule `log dP_{u,η}/dP₀ = log dP_{u,η}/dP_{ϑ₀,η} + Lₙ(η)` and the expansion
  have hPQn : ∀ n j, (gaussianField μ).trim (fieldSigma_le (T n : Set E)) ≪
      (Qη j).trim (fieldSigma_le (T n : Set E)) := fun n j =>
    trim_absolutelyContinuous_of_le (fieldSigma_le D) (fieldSigma_mono (hTD n)) (hQ j).2
  have hchain : ∀ n j, ∀ᵐ ω ∂(gaussianField μ), trimLogLR (gaussianField μ) (Pu n j) (fieldSigma_le (T n : Set E)) ω
      = trimLogLR (Qη j) (Pu n j) (fieldSigma_le (T n : Set E)) ω + dataLogLik μ (T n) (Qη j) ω := fun n j =>
    trimLogLR_ae_eq_add _ (hPuQ n j) (hQPu n j) (hPQn n j)
  have hcj : ∀ j, ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun m ω =>
      |trimLogLR (gaussianField μ) (Pu (φ m) j) (fieldSigma_le (T (φ m) : Set E)) ω -
        (∑ a, u j a * quadScore μ (A (φ m)) (W (φ m)) ω a - (u j ⬝ᵥ Γ *ᵥ u j) / 2
          + dataLogLik μ (T (φ m)) (Qη j) ω)|) := by
    intro j
    have h1 : ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun m ω =>
        trimLogLR (Qη j) (Pu (φ m) j) (fieldSigma_le (T (φ m) : Set E)) ω -
          (∑ a, u j a * quadScore μ (A (φ m)) (W (φ m)) ω a
            - (u j ⬝ᵥ quadScoreCov (A (φ m)) *ᵥ u j) / 2)) := fun ε hε => (hexp j ε hε).comp hφ
    have hq : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => u j ⬝ᵥ M *ᵥ u j := by fun_prop
    have h2 : ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun m _ =>
        (u j ⬝ᵥ Γ *ᵥ u j) / 2 - (u j ⬝ᵥ quadScoreCov (A (φ m)) *ᵥ u j) / 2) := by
      refine ConvP.of_tendsto ?_
      have := (((hq.tendsto Γ).comp hΓ).div_const 2).const_sub ((u j ⬝ᵥ Γ *ᵥ u j) / 2)
      simpa using this
    refine (h1.add h2).congr_abs (Eventually.of_forall fun m => ?_)
    filter_upwards [hchain (φ m) j] with ω hω
    rw [abs_abs, hω]
    congr 1
    ring
  refine (ConvP.sum Finset.univ fun j _ => hcj j).of_abs_le fun m ω => ?_
  rw [abs_norm]
  refine (norm_euclidean_le_sum_abs_fl _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [dataLLRVec, g, scoreLikVec]

/-- `E exp(u_jᵀZ - ½u_jᵀΓu_j + L(η_j)) = 1` under `P₀ ⊗ N(0,Γ)`. -/
lemma integral_exp_llrLimit {q k : ℕ} (D : Set E) (Γ : Matrix (Fin q) (Fin q) ℝ) (hΓ : Γ.PosSemidef)
    (u : Fin k → Fin q → ℝ) (Qη : Fin k → Measure (E → ℝ)) [∀ j, IsProbabilityMeasure (Qη j)]
    (hQ : ∀ j, FieldEquiv μ D (Qη j)) (j : Fin k) :
    ∫ p, Real.exp (llrLimit Γ u (fun j => fieldLogLik μ D (Qη j)) p j)
      ∂((gaussianField μ).prod (multivariateGaussian 0 Γ)) = 1 := by
  set u' : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (u j)
  set c : ℝ := (u j ⬝ᵥ Γ *ᵥ u j) / 2
  have hc0 : 0 ≤ u j ⬝ᵥ Γ *ᵥ u j := by simpa using hΓ.dotProduct_mulVec_nonneg (u j)
  have h1 : ∀ p : (E → ℝ) × EuclideanSpace ℝ (Fin q),
      Real.exp (llrLimit Γ u (fun j => fieldLogLik μ D (Qη j)) p j) =
        Real.exp (fieldLogLik μ D (Qη j) p.1) * Real.exp (⟪u', p.2⟫_ℝ - c) := by
    intro p
    rw [← Real.exp_add]
    congr 1
    simp only [llrLimit, PiLp.toLp_apply, u', c, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hs : ∑ a, p.2.ofLp a * u j a = ∑ a, u j a * p.2.ofLp a := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    ring_nf
    linarith [hs]
  simp_rw [h1]
  rw [integral_prod_mul (f := fun ω => Real.exp (fieldLogLik μ D (Qη j) ω))
    (g := fun z => Real.exp (⟪u', z⟫_ℝ - c))]
  have hA : ∫ ω, Real.exp (fieldLogLik μ D (Qη j) ω) ∂(gaussianField μ) = 1 :=
    integral_exp_trimLogLR _ (hQ j).1 (hQ j).2
  have hmp := measurePreserving_inner_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin q))) hΓ u'
  have hB : ∫ z, Real.exp (⟪u', z⟫_ℝ - c) ∂(multivariateGaussian 0 Γ) = 1 := by
    have : ∫ z, Real.exp (⟪u', z⟫_ℝ - c) ∂(multivariateGaussian 0 Γ) =
        ∫ x, Real.exp (x - c) ∂((multivariateGaussian 0 Γ).map fun z => ⟪u', z⟫_ℝ) := by
      rw [integral_map hmp.measurable.aemeasurable (by fun_prop)]
    rw [this, hmp.map_eq]
    simp only [inner_zero_right, Real.exp_sub]
    rw [integral_div]
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := (u' ⬝ᵥ Γ *ᵥ u').toNNReal)) 1
    simp only [mgf, id, one_mul] at hm
    rw [hm]
    simp only [zero_add, one_pow, mul_one]
    rw [div_eq_one_iff_eq (Real.exp_pos _).ne']
    congr 1
    simp [u', c, Real.coe_toNNReal _ hc0]
  rw [hA, hB, one_mul]

/-- **`thm:lk-field`(iii), contiguity.** Under the hypotheses of `field_lk_iii_llr`, every `P_{u_j,η_j}` is mutually
contiguous with `P₀` on the data along the subsequence: the limit ratio `exp(u_jᵀZ - ½u_jᵀΓu_j + L(η_j))` is positive
with mean one (independence of `Z` and `𝓕_D`, `E₀ e^{L(η)} = 1`), and Le Cam's first lemma applies in both forms. -/
theorem field_lk_iii_mutContig (D : Set E) (T : ℕ → Finset E) (hTD : ∀ n, (T n : Set E) ⊆ D)
    (hT : ∀ t ∈ D, ∃ tn : ℕ → E, (∀ᶠ n in atTop, tn n ∈ T n) ∧ Tendsto tn atTop (𝓝 t))
    {q k : ℕ} {N : ℕ → ℕ}
    (W : ∀ n, Fin (N n) → Lp ℝ 2 (gaussianField μ)) (hWT : ∀ n i, W n i ∈ fieldSpan μ (T n))
    (hW : ∀ n, Orthonormal ℝ (W n)) (A : ∀ n, Fin q → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hA : ∀ n a, (A n a).IsHermitian) (hop : ∀ a, Tendsto (fun n => ‖A n a‖) atTop (𝓝 0))
    (Qη : Fin k → Measure (E → ℝ)) [∀ j, IsProbabilityMeasure (Qη j)] (hQ : ∀ j, FieldEquiv μ D (Qη j))
    (Pu : ℕ → Fin k → Measure (E → ℝ)) [∀ n j, IsProbabilityMeasure (Pu n j)]
    (hPuQ : ∀ n j, (Pu n j).trim (fieldSigma_le (T n : Set E)) ≪ (Qη j).trim (fieldSigma_le (T n : Set E)))
    (hQPu : ∀ n j, (Qη j).trim (fieldSigma_le (T n : Set E)) ≪ (Pu n j).trim (fieldSigma_le (T n : Set E)))
    (u : Fin k → Fin q → ℝ)
    (hexp : ∀ j, ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ) (fun n ω =>
      trimLogLR (Qη j) (Pu n j) (fieldSigma_le (T n : Set E)) ω -
        (∑ a, u j a * quadScore μ (A n) (W n) ω a - (u j ⬝ᵥ quadScoreCov (A n) *ᵥ u j) / 2)))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (Γ : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : Tendsto (fun m => quadScoreCov (A (φ m))) atTop (𝓝 Γ)) (j : Fin k) :
    @MutContig (fun _ => E → ℝ) (fun m => fieldSigma (T (φ m) : Set E))
      (fun m => (gaussianField μ).trim (fieldSigma_le (T (φ m) : Set E)))
      (fun m => (Pu (φ m) j).trim (fieldSigma_le (T (φ m) : Set E))) := by
  have hΓpsd := posSemidef_of_tendsto_quadScoreCov (fun m => A (φ m)) hΓ
  have hL := field_lk_iii_llr μ D T hTD hT W hWT hW A hA hop Qη hQ Pu hPuQ hQPu u hexp φ hφ Γ hΓ
  -- the `j`-th likelihood ratio converges in law to `exp(ℓ_j)`
  have hPQn : ∀ n, (gaussianField μ).trim (fieldSigma_le (T n : Set E)) ≪
      (Pu n j).trim (fieldSigma_le (T n : Set E)) := fun n =>
    (trim_absolutelyContinuous_of_le (fieldSigma_le D) (fieldSigma_mono (hTD n)) (hQ j).2).trans (hQPu n j)
  have hQPn : ∀ n, (Pu n j).trim (fieldSigma_le (T n : Set E)) ≪
      (gaussianField μ).trim (fieldSigma_le (T n : Set E)) := fun n =>
    (hPuQ n j).trans (trim_absolutelyContinuous_of_le (fieldSigma_le D) (fieldSigma_mono (hTD n)) (hQ j).1)
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin k) => Real.exp (x j) :=
    Real.continuous_exp.comp (PiLp.continuous_apply 2 _ j)
  set V : (E → ℝ) × EuclideanSpace ℝ (Fin q) → ℝ :=
    (fun x : EuclideanSpace ℝ (Fin k) => Real.exp (x j)) ∘ llrLimit Γ u fun j => fieldLogLik μ D (Qη j)
  have hLj : TendstoInDistribution
      (fun m ω => trimLR (gaussianField μ) (Pu (φ m) j) (fieldSigma_le (T (φ m) : Set E)) ω) atTop V
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) :=
    (hL.continuous_comp hcont).congr (fun m => by
      filter_upwards [exp_trimLogLR_ae _ (hPQn (φ m))] with ω hω
      simpa [dataLLRVec] using hω) (ae_of_all _ fun _ => rfl)
  have hLt := tendstoInDistribution_trim_of_measurable (fun m => fieldSigma_le (T (φ m) : Set E))
    (fun m => measurable_trimLR_sub _) hLj
  have hV1 : ∫ p, V p ∂((gaussianField μ).prod (multivariateGaussian 0 Γ)) = 1 :=
    integral_exp_llrLimit μ D Γ hΓpsd u Qη hQ j
  have hVint : Integrable V ((gaussianField μ).prod (multivariateGaussian 0 Γ)) :=
    Integrable.of_integral_ne_zero (by rw [hV1]; exact one_ne_zero)
  refine ⟨?_, ?_⟩
  · exact @contig_of_tendstoInDistribution_rnDeriv (fun _ => E → ℝ) (fun m => fieldSigma (T (φ m) : Set E))
      (fun m => (gaussianField μ).trim (fieldSigma_le (T (φ m) : Set E)))
      (fun m => (Pu (φ m) j).trim (fieldSigma_le (T (φ m) : Set E))) _ _ (fun m => hQPn (φ m)) _ _ _ _ V hLt
      hVint hV1
  · exact @contig_of_tendstoInDistribution_rnDeriv_pos (fun _ => E → ℝ) (fun m => fieldSigma (T (φ m) : Set E))
      (fun m => (gaussianField μ).trim (fieldSigma_le (T (φ m) : Set E)))
      (fun m => (Pu (φ m) j).trim (fieldSigma_le (T (φ m) : Set E))) _ _ _ _ _ V hLt
      (ae_of_all _ fun p => Real.exp_pos _)

end LLR

end AsymptoticStats
