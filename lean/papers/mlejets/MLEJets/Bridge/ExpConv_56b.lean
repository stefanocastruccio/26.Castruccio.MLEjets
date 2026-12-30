import MLEJets.Bridge.IndepJoint_56b

/-!
# `thm:indep`(c), convergence of the experiments to the product experiment

* `prodLLR_56b Γ u L`: `(z, y) ↦ uᵀΓz - ½uᵀΓu + L(y)`;
* **`prodLLR_density_56b`**: for `Qη` equivalent to `P₀` on `𝓕_D`, `exp prodLLR` is the likelihood ratio of the
  product experiment `N(u,Γ⁻¹) ⊗ Qη|_D` with respect to `N(0,Γ⁻¹) ⊗ P₀|_D`;
* **`ExpConv_56b`**: convergence of the experiments `(P_{ϑ₀+Δₙu,η} : u ∈ ℝ^q, η ∈ H)` (norming `Δₙ = ρₙΔₙ^{model}`)
  to `(N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_D)` along `φ`: for every finite family `(u_j, η_j)`, the log-likelihood ratios
  `log dP_{ϑ₀+Δₙu_j,η_j}/dP₀` of the data converge jointly in law under `P₀` to the log-likelihood ratios of the
  product experiment, and every `P_{ϑ₀+Δₙu_j,η_j}` is mutually contiguous with `P₀`;
* **`expConv_56b`**: from LAN at every `η`, `score_lik_joint_56b` and Le Cam's first lemma.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Shared56b

open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge GaussianLean GaussianLean.Density
open GaussianLean.Skeleton.LK
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv)
open scoped ENNReal InnerProductSpace

/-- **The Gaussian shift**: `dN(u,Γ⁻¹)/dN(0,Γ⁻¹)(z) = exp(uᵀΓz - ½uᵀΓu)`. -/
theorem gauss_shift_56b {q : ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (u : Fin q → ℝ) :
    multivariateGaussian (WithLp.toLp 2 u) Γ⁻¹ = (multivariateGaussian 0 Γ⁻¹).withDensity
      (fun z => ENNReal.ofReal (Real.exp (u ⬝ᵥ (Γ *ᵥ z.ofLp) - quad Γ u / 2))) := by
  have hΓt : Γᵀ = Γ := by
    have := hΓ.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hii : (Γ⁻¹)⁻¹ = Γ := Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hΓ.det_pos.ne')
  set v : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 u
  have hshift : multivariateGaussian v Γ⁻¹ = (multivariateGaussian 0 Γ⁻¹).map (fun z => v + z) := by
    unfold multivariateGaussian
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z; simp
  have hsym : ∀ a b : Fin q → ℝ, a ⬝ᵥ (Γ *ᵥ b) = b ⬝ᵥ (Γ *ᵥ a) := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΓt, dotProduct_comm]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [hshift, lintegral_map hf (by fun_prop), multivariateGaussian_eq_withDensity hΓ.inv,
    ← withDensity_mul _ (measurable_mvGaussianPDF _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_mvGaussianPDF _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by
      exact (measurable_mvGaussianPDF _).mul (by fun_prop)) hf]
  conv_rhs => rw [← lintegral_add_left_eq_self _ v]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, mvGaussianPDF]
  congr 1
  rw [← ENNReal.ofReal_mul (mvGaussianPDFReal_pos hΓ.inv _).le]
  congr 1
  unfold mvGaussianPDFReal
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, hii]
  congr 2
  have e : (v + z).ofLp = u + z.ofLp := rfl
  rw [e, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym z.ofLp u, dotProduct_add]
  unfold quad
  ring

section Field

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {t : ∀ n, Fin (m n) → E} {D : Set E}
  {Qf : N → Measure (E → ℝ)}

/-- `uᵀΓz - ½uᵀΓu + L(y)`: the log-likelihood ratio of `N(u,Γ⁻¹) ⊗ Q|_D` against `N(0,Γ⁻¹) ⊗ P₀|_D` at `(y,z)`, `L` that
of the field on `D`. -/
def prodLLR_56b (Γ : Matrix (Fin q) (Fin q) ℝ) (u : Fin q → ℝ) (L : (E → ℝ) → ℝ)
    (p : (E → ℝ) × EuclideanSpace ℝ (Fin q)) : ℝ := u ⬝ᵥ (Γ *ᵥ p.2.ofLp) - quad Γ u / 2 + L p.1

/-- **`exp prodLLR` is the likelihood ratio of the product experiment**: for `A ∈ 𝓕_D` and a Borel set `B`,
`(Q ⊗ N(u,Γ⁻¹))(A × B) = ∫_{A×B} exp(uᵀΓz - ½uᵀΓu + L(y)) d(P₀ ⊗ N(0,Γ⁻¹))`. -/
theorem prodLLR_density_56b {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (u : Fin q → ℝ)
    (Q : Measure (E → ℝ)) [IsProbabilityMeasure Q] (hQ : FieldEquiv μ D Q) {A : Set (E → ℝ)}
    (hA : MeasurableSet[GaussianLean.fieldSigma D] A) {B : Set (EuclideanSpace ℝ (Fin q))} (hB : MeasurableSet B) :
    Q.prod (multivariateGaussian (WithLp.toLp 2 u) Γ⁻¹) (A ×ˢ B) =
      ∫⁻ p in A ×ˢ B, ENNReal.ofReal (Real.exp (prodLLR_56b Γ u (fieldLogLik μ D Q) p))
        ∂((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) := by
  have hA' : MeasurableSet A := GaussianLean.fieldSigma_le D A hA
  have hLm := AsymptoticStats.measurable_fieldLogLik μ D Q
  have h1 : ∀ p : (E → ℝ) × EuclideanSpace ℝ (Fin q),
      ENNReal.ofReal (Real.exp (prodLLR_56b Γ u (fieldLogLik μ D Q) p)) =
        ENNReal.ofReal (Real.exp (fieldLogLik μ D Q p.1)) *
          ENNReal.ofReal (Real.exp (u ⬝ᵥ (Γ *ᵥ p.2.ofLp) - quad Γ u / 2)) := fun p => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; unfold prodLLR_56b; ring
  simp_rw [h1]
  rw [← Measure.prod_restrict, lintegral_prod_mul
      (f := fun y => ENNReal.ofReal (Real.exp (fieldLogLik μ D Q y)))
      (g := fun z : EuclideanSpace ℝ (Fin q) => ENNReal.ofReal (Real.exp (u ⬝ᵥ (Γ *ᵥ z.ofLp) - quad Γ u / 2)))
      (by fun_prop) (by fun_prop), Measure.prod_prod,
    gauss_shift_56b hΓ u, withDensity_apply _ hB]
  congr 1
  have hint : Integrable (fun ω => Real.exp (fieldLogLik μ D Q ω)) (gaussianField μ) :=
    GaussianLean.integrable_exp_trimLogLR _ hQ.2
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have h2 : ∫ ω in A, Real.exp (fieldLogLik μ D Q ω) ∂(gaussianField μ) = Q.real A := by
    rw [← GaussianLean.setIntegral_trimLR (GaussianLean.fieldSigma_le D) hQ.1 hA]
    exact setIntegral_congr_ae hA' ((GaussianLean.exp_trimLogLR_ae _ hQ.2).mono fun ω h _ => h)
  rw [h2, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable (μ X t D Qf) in
/-- **Convergence of the experiments `(P_{ϑ₀+Δₙu,η} : u ∈ ℝ^q, η ∈ H)` to the product experiment
`(N(u,Γ⁻¹) ⊗ P_{ϑ₀,η}|_D)`** along `φ` (`Δₙ = ρₙΔₙ^{model}`); see the module docstring. -/
def ExpConv_56b (H : Set N) (ρ : ℕ → Fin q → ℝ) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Fin q → ℝ) (ηs : Fin k → N), (∀ j, ηs j ∈ H) →
    TendstoInDistribution
      (fun i y => WithLp.toLp 2 fun j => X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) (fieldData t (φ i) y)) atTop
      (fun p : (E → ℝ) × EuclideanSpace ℝ (Fin q) =>
        WithLp.toLp 2 fun j => prodLLR_56b Γ (u j) (fieldLogLik μ D (Qf (ηs j))) p)
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) ∧
    ∀ j, MutContig (fun i => X.P (φ i) 0 X.η₀) (fun i => X.P (φ i) (fun a => ρ (φ i) a * u j a) (ηs j))

/-- **`thm:indep`(c).** -/
theorem expConv_56b {H : Set N} (hind : P1FieldIndep μ X t D) (hZm : ∀ n, Measurable (X.Z n X.η₀))
    (hP : ∀ n u η, IsProbabilityMeasure (X.P n u η))
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀)
    (hdens : ∀ n u η, X.P n u η = (X.P n 0 X.η₀).withDensity fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω)))
    (hLm : ∀ n u η, Measurable (X.L n u η))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (hΓn : Tendsto (fun i => X.Γ (φ i) X.η₀) atTop (𝓝 Γ)) {ρ : ℕ → Fin q → ℝ}
    (hρ : ∀ a, Tendsto (fun i => ρ (φ i) a) atTop (𝓝 1))
    (hQp : ∀ η, IsProbabilityMeasure (Qf η)) (hQ : ∀ η ∈ H, FieldEquiv μ D (Qf η))
    (hL : ∀ η ∈ H, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n y => X.L n 0 η (fieldData t n y) - fieldLogLik μ D (Qf η) y))
    (hexp : ∀ η ∈ H, ∀ u : Fin q → ℝ, AsymptoticStats.ConvP (Ω := fun i => EuclideanSpace ℝ (Fin (m (φ i))))
      (fun i => X.P (φ i) 0 X.η₀) (fun i ω => (X.L (φ i) (fun a => ρ (φ i) a * u a) η ω - X.L (φ i) 0 η ω) -
        (u ⬝ᵥ (fun a => ρ (φ i) a * X.Z (φ i) X.η₀ ω a) - quad Γ u / 2))) :
    ExpConv_56b μ X t D Qf H ρ φ Γ := by
  intro k u ηs hηs
  have hdet : IsUnit Γ.det := isUnit_iff_ne_zero.2 hΓ.det_pos.ne'
  have hΓt : Γᵀ = Γ := by
    have := hΓ.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hJ := score_lik_joint_56b hind hZm hφ hΓ.posSemidef hΓn hρ ηs (fun n j => hLm n 0 (ηs j))
    (Qf := Qf) (fun j => hL (ηs j) (hηs j))
  set g : EuclideanSpace ℝ (Fin q ⊕ Fin k) → EuclideanSpace ℝ (Fin k) := fun x =>
    WithLp.toLp 2 fun j => ∑ a, u j a * x (Sum.inl a) - quad Γ (u j) / 2 + x (Sum.inr j)
  have hg : Continuous g := by simp only [g]; fun_prop
  have hJg : TendstoInDistribution (fun i y => g (scoreLikVec
        (fun a => ρ (φ i) a * X.Z (φ i) X.η₀ (fieldData t (φ i) y) a)
        (fun j => X.L (φ i) 0 (ηs j) (fieldData t (φ i) y)))) atTop
      (g ∘ fun p => scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1))
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ)) := by
    have h := hJ.continuous_comp (g := g) hg
    exact h
  -- the limit law with `Z = Γ·N(0,Γ⁻¹)`
  set lim : (E → ℝ) × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin k) := fun p =>
    WithLp.toLp 2 fun j => prodLLR_56b Γ (u j) (fieldLogLik μ D (Qf (ηs j))) p
  have hprodm : ∀ (v : Fin q → ℝ) (L : (E → ℝ) → ℝ), Measurable L →
      Measurable (prodLLR_56b Γ v L : (E → ℝ) × EuclideanSpace ℝ (Fin q) → ℝ) := fun v L hLm' => by
    unfold prodLLR_56b
    exact ((by fun_prop : Measurable fun p : (E → ℝ) × EuclideanSpace ℝ (Fin q) =>
      v ⬝ᵥ (Γ *ᵥ p.2.ofLp) - quad Γ v / 2)).add (hLm'.comp measurable_fst)
  have hlimm : Measurable lim := (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
    hprodm _ _ (AsymptoticStats.measurable_fieldLogLik μ D (Qf (ηs j))))
  have hGmap : (multivariateGaussian 0 Γ⁻¹).map (fun z : EuclideanSpace ℝ (Fin q) =>
      (WithLp.toLp 2 (Γ *ᵥ z.ofLp) : EuclideanSpace ℝ (Fin q))) = multivariateGaussian 0 Γ := by
    have h := GaussianLean.map_multivariateGaussian Γ⁻¹ Γ hΓ.inv.posSemidef
    rw [hΓt, Matrix.mul_nonsing_inv _ hdet, one_mul] at h
    rw [← h]
    congr 1
  set S : (E → ℝ) × EuclideanSpace ℝ (Fin q) → (E → ℝ) × EuclideanSpace ℝ (Fin q) :=
    Prod.map id (fun z => WithLp.toLp 2 (Γ *ᵥ z.ofLp))
  have hSm : Measurable S := measurable_id.prodMap (by fun_prop)
  have hSmap : ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)).map S =
      (gaussianField μ).prod (multivariateGaussian 0 Γ) := by
    rw [← hGmap]
    conv_rhs => rw [← Measure.map_id (μ := gaussianField μ)]
    exact (Measure.map_prod_map _ _ measurable_id (by fun_prop)).symm
  have hJl : TendstoInDistribution (fun i y => g (scoreLikVec
        (fun a => ρ (φ i) a * X.Z (φ i) X.η₀ (fieldData t (φ i) y) a)
        (fun j => X.L (φ i) 0 (ηs j) (fieldData t (φ i) y)))) atTop lim
      (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) := by
    refine ⟨hJg.forall_aemeasurable, hlimm.aemeasurable, ?_⟩
    convert hJg.tendsto using 2
    apply Subtype.ext
    show ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)).map lim =
      ((gaussianField μ).prod (multivariateGaussian 0 Γ)).map _
    have hgm : Measurable (g ∘ fun p : (E → ℝ) × EuclideanSpace ℝ (Fin q) =>
        scoreLikVec p.2.ofLp (fun j => fieldLogLik μ D (Qf (ηs j)) p.1)) :=
      hg.measurable.comp (AsymptoticStats.measurable_scoreLikVec
        (fun a => (measurable_pi_apply a).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
        (fun j => (AsymptoticStats.measurable_fieldLogLik μ D (Qf (ηs j))).comp measurable_fst))
    rw [← hSmap, Measure.map_map hgm hSm]
    congr 1
  -- the expansion transported to the path space
  have hexp' : ∀ j, AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun i y => (X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) (fieldData t (φ i) y) -
        X.L (φ i) 0 (ηs j) (fieldData t (φ i) y)) -
        (u j ⬝ᵥ (fun a => ρ (φ i) a * X.Z (φ i) X.η₀ (fieldData t (φ i) y) a) - quad Γ (u j) / 2)) := by
    intro j ε hε
    exact tendsto_preimage_of_map (fun i => measurable_fieldData t (φ i)) (fun i => hlaw (φ i))
      (A := fun i => {ω | ε ≤ |(X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) ω - X.L (φ i) 0 (ηs j) ω) -
        (u j ⬝ᵥ (fun a => ρ (φ i) a * X.Z (φ i) X.η₀ ω a) - quad Γ (u j) / 2)|}) (hexp (ηs j) (hηs j) (u j) ε hε)
  have hmain : TendstoInDistribution
      (fun i y => WithLp.toLp 2 fun j => X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) (fieldData t (φ i) y)) atTop
      lim (fun _ => gaussianField μ) ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) := by
    refine AsymptoticStats.tendstoInDistribution_of_convP_norm_sub hJl (fun i =>
      ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j =>
        (hLm _ _ _).comp (measurable_fieldData t _))).aemeasurable) ?_
    refine (AsymptoticStats.ConvP.sum Finset.univ fun j _ => (hexp' j).abs).of_abs_le fun i ω => ?_
    rw [abs_norm]
    refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g, scoreLikVec, PiLp.sub_apply, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, dotProduct]
    congr 1; ring
  refine ⟨hmain, fun j => ?_⟩
  -- contiguity: Le Cam's first lemma
  have := fun n u η => hP n u η
  set V : (E → ℝ) × EuclideanSpace ℝ (Fin q) → ℝ := fun p =>
    Real.exp (prodLLR_56b Γ (u j) (fieldLogLik μ D (Qf (ηs j))) p)
  have hVm : Measurable V := (hprodm _ _ (AsymptoticStats.measurable_fieldLogLik μ D (Qf (ηs j)))).exp
  have hcts : Continuous fun x : EuclideanSpace ℝ (Fin k) => Real.exp (x j) :=
    Real.continuous_exp.comp (PiLp.continuous_apply 2 _ j)
  have hVpath : TendstoInDistribution (fun i y => Real.exp (X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j)
      (fieldData t (φ i) y))) atTop V (fun _ => gaussianField μ)
      ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) := by
    have h := hmain.continuous_comp (g := fun x : EuclideanSpace ℝ (Fin k) => Real.exp (x j)) hcts
    exact h
  set ℓ : ∀ i, EuclideanSpace ℝ (Fin (m (φ i))) → ℝ := fun i =>
    X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j)
  have hrn : ∀ i, (fun ω => ((X.P (φ i) (fun a => ρ (φ i) a * u j a) (ηs j)).rnDeriv (X.P (φ i) 0 X.η₀) ω).toReal)
      =ᵐ[X.P (φ i) 0 X.η₀] fun ω => Real.exp (ℓ i ω) := fun i => by
    have h := hdens (φ i) (fun a => ρ (φ i) a * u j a) (ηs j)
    rw [h]
    filter_upwards [Measure.rnDeriv_withDensity (X.P (φ i) 0 X.η₀)
      ((hLm (φ i) (fun a => ρ (φ i) a * u j a) (ηs j)).exp.ennreal_ofReal)] with ω hω
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hℓm : ∀ i, Measurable (ℓ i) := fun i => hLm _ _ _
  have hdata : TendstoInDistribution
      (fun i ω => ((X.P (φ i) (fun a => ρ (φ i) a * u j a) (ηs j)).rnDeriv (X.P (φ i) 0 X.η₀) ω).toReal) atTop V
      (fun i => X.P (φ i) 0 X.η₀) ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) := by
    refine ⟨fun i => (hℓm i).exp.aemeasurable.congr (hrn i).symm, hVm.aemeasurable, ?_⟩
    convert hVpath.tendsto using 2 with i
    apply Subtype.ext
    show (X.P (φ i) 0 X.η₀).map _ = (gaussianField μ).map _
    rw [Measure.map_congr (hrn i), ← hlaw (φ i), Measure.map_map (hℓm i).exp (measurable_fieldData t _)]
    rfl
  have hac : ∀ i, X.P (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) ≪ X.P (φ i) 0 X.η₀ := fun i => by
    rw [hdens (φ i) (fun a => ρ (φ i) a * u j a) (ηs j)]; exact withDensity_absolutelyContinuous _ _
  have hlint : ∫⁻ p, ENNReal.ofReal (V p) ∂((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) = 1 := by
    have h := prodLLR_density_56b (μ := μ) (D := D) hΓ (u j) (Qf (ηs j)) (hQ _ (hηs j)) (A := Set.univ)
      (@MeasurableSet.univ _ (GaussianLean.fieldSigma D)) (B := Set.univ) MeasurableSet.univ
    rw [Set.univ_prod_univ, measure_univ, setLIntegral_univ] at h
    exact h.symm
  have hVint : Integrable V ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) := by
    refine ⟨hVm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => (Real.exp_pos _).le), hlint]
    exact ENNReal.one_lt_top
  have hV1 : ∫ p, V p ∂((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (Real.exp_pos _).le) hVm.aestronglyMeasurable,
      hlint, ENNReal.toReal_one]
  exact ⟨AsymptoticStats.contig_of_tendstoInDistribution_rnDeriv hac hdata hVint hV1,
    GaussianLean.contig_of_tendstoInDistribution_rnDeriv_pos hdata (ae_of_all _ fun p => Real.exp_pos _)⟩

end Field

end MLEJets.Shared56b
