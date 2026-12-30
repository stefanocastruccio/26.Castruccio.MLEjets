import MLEJets.Bridge.NuisModel_56b
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace MLEJets.Shared56b
open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge GaussianLean GaussianLean.Density
open GaussianLean.Skeleton.LK
open AsymptoticStats (scoreLikVec fieldLogLik FieldEquiv)
open scoped ENNReal InnerProductSpace

/-- Le Cam's third lemma on laws: `ν_i ⇒ ν`, `w ≥ 0` continuous, `∫w dν_i = ∫w dν = 1` ⟹ `w·ν_i ⇒ w·ν`. -/
theorem weighted_lim {F : Type*} [TopologicalSpace F] [HasOuterApproxClosed F] [MeasurableSpace F] [BorelSpace F]
    {ν : ℕ → ProbabilityMeasure F} {ν0 : ProbabilityMeasure F} (h : Tendsto ν atTop (𝓝 ν0)) {w : F → ℝ} (hw : Continuous w)
    (hw0 : ∀ x, 0 ≤ w x) (h1 : ∀ i, ∫⁻ x, ENNReal.ofReal (w x) ∂(ν i : Measure F) = 1)
    (h2 : ∫⁻ x, ENNReal.ofReal (w x) ∂(ν0 : Measure F) = 1) (g : BoundedContinuousFunction F ℝ) :
    Tendsto (fun i => ∫ x, g x * w x ∂(ν i : Measure F)) atTop (𝓝 (∫ x, g x * w x ∂(ν0 : Measure F))) := by
  have hint : ∀ (m : ProbabilityMeasure F), ∫⁻ x, ENNReal.ofReal (w x) ∂(m : Measure F) = 1 → Integrable w (m : Measure F) := by
    intro m hm
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hw0), hm]; exact ENNReal.one_lt_top
  have hone : ∀ (m : ProbabilityMeasure F), ∫⁻ x, ENNReal.ofReal (w x) ∂(m : Measure F) = 1 → ∫ x, w x ∂(m : Measure F) = 1 := by
    intro m hm
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hw0) hw.aestronglyMeasurable, hm, ENNReal.toReal_one]
  have hb : ∀ x, |g x| ≤ ‖g‖ := fun x => g.norm_coe_le_norm x
  have hgw : ∀ (m : ProbabilityMeasure F), ∫⁻ x, ENNReal.ofReal (w x) ∂(m : Measure F) = 1 →
      Integrable (fun x => g x * w x) (m : Measure F) := fun m hm =>
    (hint m hm).bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ fun x => g.norm_coe_le_norm x)
  -- lower semicontinuity for `(C ± g) w`
  have key : ∀ s : ℝ, |s| ≤ 1 → ∀ ε > 0, ∀ᶠ i in atTop,
      s * ∫ x, g x * w x ∂(ν0 : Measure F) - ε < s * ∫ x, g x * w x ∂(ν i : Measure F) := by
    intro s hs ε hε
    set f : F → ℝ := fun x => (‖g‖ + s * g x) * w x
    have hf : Continuous f := by simp only [f]; fun_prop
    have hf0 : 0 ≤ f := fun x => mul_nonneg (by
      have h3 : |s * g x| ≤ ‖g‖ := by
        rw [abs_mul]; calc _ ≤ 1 * ‖g‖ := mul_le_mul hs (hb x) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      linarith [(abs_le.1 h3).1]) (hw0 x)
    have hfi : ∀ (m : ProbabilityMeasure F) (hm : ∫⁻ x, ENNReal.ofReal (w x) ∂(m : Measure F) = 1),
        ∫⁻ x, ENNReal.ofReal (f x) ∂(m : Measure F) = ENNReal.ofReal (‖g‖ + s * ∫ x, g x * w x ∂(m : Measure F)) := by
      intro m hm
      have e : f = fun x => ‖g‖ * w x + s * (g x * w x) := by funext x; simp only [f]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal (by rw [e]; exact ((hint m hm).const_mul _).add ((hgw m hm).const_mul _)) (ae_of_all _ hf0)]
      rw [e, integral_add ((hint m hm).const_mul _) ((hgw m hm).const_mul _), integral_const_mul, integral_const_mul, hone m hm, mul_one]
    have hl := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μ := (ν0 : Measure F))
      (μs := fun i => (ν i : Measure F)) hf hf0 (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG)
    rw [hfi ν0 h2] at hl
    simp_rw [fun i => hfi (ν i) (h1 i)] at hl
    have hnn : ∀ (m : ProbabilityMeasure F), ∫⁻ x, ENNReal.ofReal (w x) ∂(m : Measure F) = 1 →
        0 ≤ ‖g‖ + s * ∫ x, g x * w x ∂(m : Measure F) := fun m hm => by
      have : 0 ≤ ∫ x, f x ∂(m : Measure F) := integral_nonneg hf0
      have e : f = fun x => ‖g‖ * w x + s * (g x * w x) := by funext x; simp only [f]; ring
      rwa [e, integral_add ((hint m hm).const_mul _) ((hgw m hm).const_mul _), integral_const_mul, integral_const_mul, hone m hm, mul_one] at this
    by_cases hz : ‖g‖ + s * ∫ x, g x * w x ∂(ν0 : Measure F) - ε < 0
    · exact Eventually.of_forall fun i => by have := hnn (ν i) (h1 i); linarith
    · have h3 : ENNReal.ofReal (‖g‖ + s * ∫ x, g x * w x ∂(ν0 : Measure F) - ε) <
          liminf (fun i => ENNReal.ofReal (‖g‖ + s * ∫ x, g x * w x ∂(ν i : Measure F))) atTop :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)) hl
      filter_upwards [eventually_lt_of_lt_liminf h3] with i hi
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).1 hi
      linarith
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [key 1 (by norm_num) ε hε, key (-1) (by norm_num) ε hε] with i a b
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

section Field
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {t : ∀ n, Fin (m n) → E} {D : Set E}
  {Qf : N → Measure (E → ℝ)}

/-- the density formula of the product experiment on every set of `𝓕_D ⊗ Borel` -/
theorem prod_density_all {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (u : Fin q → ℝ)
    (Q : Measure (E → ℝ)) [IsProbabilityMeasure Q] (hQ : FieldEquiv μ D Q) {S : Set ((E → ℝ) × EuclideanSpace ℝ (Fin q))}
    (hS : MeasurableSet[(GaussianLean.fieldSigma D).prod inferInstance] S) :
    Q.prod (multivariateGaussian (WithLp.toLp 2 u) Γ⁻¹) S =
      ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)).withDensity
        (fun p => ENNReal.ofReal (Real.exp (prodLLR_56b Γ u (fieldLogLik μ D Q) p))) S := by
  have hm : (GaussianLean.fieldSigma D).prod (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin q))) ≤
      (inferInstance : MeasurableSpace ((E → ℝ) × EuclideanSpace ℝ (Fin q))) :=
    sup_le_sup (MeasurableSpace.comap_mono (GaussianLean.fieldSigma_le D)) le_rfl
  set A := Q.prod (multivariateGaussian (WithLp.toLp 2 u) Γ⁻¹)
  set B := ((gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)).withDensity
        (fun p => ENNReal.ofReal (Real.exp (prodLLR_56b Γ u (fieldLogLik μ D Q) p)))
  have hrect : ∀ a : Set (E → ℝ), MeasurableSet[GaussianLean.fieldSigma D] a → ∀ b : Set (EuclideanSpace ℝ (Fin q)),
      MeasurableSet b → A (a ×ˢ b) = B (a ×ˢ b) := fun a ha b hb => by
    rw [withDensity_apply _ ((GaussianLean.fieldSigma_le D a ha).prod hb)]
    exact prodLLR_density_56b hΓ u Q hQ ha hb
  have huniv : A Set.univ = B Set.univ := by
    have := hrect Set.univ (@MeasurableSet.univ _ (GaussianLean.fieldSigma D)) Set.univ MeasurableSet.univ
    rwa [Set.univ_prod_univ] at this
  have : A.trim hm = B.trim hm := by
    have : IsFiniteMeasure (A.trim hm) := isFiniteMeasure_trim hm
    refine ext_of_generate_finite (m0 := (GaussianLean.fieldSigma D).prod inferInstance)
      (Set.image2 (· ×ˢ ·) {s | MeasurableSet[GaussianLean.fieldSigma D] s} {s : Set (EuclideanSpace ℝ (Fin q)) | MeasurableSet s})
      (@generateFrom_prod _ _ (GaussianLean.fieldSigma D) _).symm (@isPiSystem_prod _ _ (GaussianLean.fieldSigma D) _) ?_ ?_
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      have hab : MeasurableSet[((GaussianLean.fieldSigma D).prod (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin q))))] (a ×ˢ b) := @MeasurableSet.prod _ _ (GaussianLean.fieldSigma D) _ a b ha hb
      rw [trim_measurableSet_eq hm hab, trim_measurableSet_eq hm hab]; exact hrect a ha b hb
    · rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ ((GaussianLean.fieldSigma D).prod (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin q))))), trim_measurableSet_eq hm (@MeasurableSet.univ _ ((GaussianLean.fieldSigma D).prod (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin q))))), huniv]
  rw [← trim_measurableSet_eq hm hS, this, trim_measurableSet_eq hm hS]

/-- **`ExpConv_56b` is convergence of experiments in the standard sense** (van der Vaart 1998, Def. 9.1): for EVERY base point
`(u₀,η₀')` and every finite family, the log-likelihood ratios with respect to `P_{ϑ₀+Δₙu₀,η₀'}` converge jointly in law under
`P_{ϑ₀+Δₙu₀,η₀'}` to the log-likelihood ratios of the product experiment under `P_{ϑ₀,η₀'}|_D ⊗ N(u₀,Γ⁻¹)`. -/
theorem expConv_standard {H : Set N} {ρ : ℕ → Fin q → ℝ} {φ : ℕ → ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (h : ExpConv_56b μ X t D Qf H ρ φ Γ)
    (hP : ∀ n u η, IsProbabilityMeasure (X.P n u η))
    (hlaw : ∀ n, (gaussianField μ).map (fieldData t n) = X.P n 0 X.η₀)
    (hdens : ∀ n u η, X.P n u η = (X.P n 0 X.η₀).withDensity fun ω => ENNReal.ofReal (Real.exp (X.L n u η ω)))
    (hLm : ∀ n u η, Measurable (X.L n u η))
    (hQp : ∀ η, IsProbabilityMeasure (Qf η)) (hQ : ∀ η ∈ H, FieldEquiv μ D (Qf η))
    (u0 : Fin q → ℝ) (e0 : N) (he0 : e0 ∈ H) (k : ℕ) (u : Fin k → Fin q → ℝ) (ηs : Fin k → N) (hηs : ∀ j, ηs j ∈ H) :
    TendstoInDistribution
      (fun i ω => (WithLp.toLp 2 fun j => X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) ω -
        X.L (φ i) (fun a => ρ (φ i) a * u0 a) e0 ω : EuclideanSpace ℝ (Fin k))) atTop
      (fun p : (E → ℝ) × EuclideanSpace ℝ (Fin q) => WithLp.toLp 2 fun j =>
        prodLLR_56b Γ (u j) (fieldLogLik μ D (Qf (ηs j))) p - prodLLR_56b Γ u0 (fieldLogLik μ D (Qf e0)) p)
      (fun i => X.P (φ i) (fun a => ρ (φ i) a * u0 a) e0)
      ((Qf e0).prod (multivariateGaussian (WithLp.toLp 2 u0) Γ⁻¹)) := by
  classical
  set U : Fin (k + 1) → Fin q → ℝ := Fin.cons u0 u
  set Es : Fin (k + 1) → N := Fin.cons e0 ηs
  have hEs : ∀ j, Es j ∈ H := fun j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp [Es, he0, hηs]
  obtain ⟨hc, -⟩ := h (k + 1) U Es hEs
  set V : ∀ i, EuclideanSpace ℝ (Fin (m (φ i))) → EuclideanSpace ℝ (Fin (k + 1)) := fun i ω =>
    WithLp.toLp 2 fun j => X.L (φ i) (fun a => ρ (φ i) a * U j a) (Es j) ω
  set W : (E → ℝ) × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (k + 1)) := fun p =>
    WithLp.toLp 2 fun j => prodLLR_56b Γ (U j) (fieldLogLik μ D (Qf (Es j))) p
  have hVm : ∀ i, Measurable (V i) := fun i =>
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => hLm _ _ _)
  set w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun x => Real.exp (x 0)
  have hw : Continuous w := Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0)
  set T : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) := fun x => WithLp.toLp 2 fun j => x j.succ - x 0
  have hT : Continuous T := by simp only [T]; fun_prop
  -- `𝓕_D ⊗ Borel` measurability of `W`
  have hLL : ∀ (v : Fin q → ℝ) (Q : Measure (E → ℝ)),
      Measurable[(GaussianLean.fieldSigma D).prod inferInstance] (prodLLR_56b Γ v (fieldLogLik μ D Q)) := fun v Q => by
    unfold prodLLR_56b
    refine Measurable.add ?_ ((measurable_trimLogLR_sub (GaussianLean.fieldSigma_le D)).comp (@measurable_fst _ _ (GaussianLean.fieldSigma D) _))
    exact (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin q) => v ⬝ᵥ (Γ *ᵥ z.ofLp) - quad Γ v / 2).comp
      (@measurable_snd _ _ (GaussianLean.fieldSigma D) _)
  have hWm' : Measurable[(GaussianLean.fieldSigma D).prod inferInstance] W :=
    (WithLp.measurable_toLp 2 _).comp (@measurable_pi_iff _ _ _ ((GaussianLean.fieldSigma D).prod inferInstance) _ _ |>.2 fun j => hLL _ _)
  have hle : (GaussianLean.fieldSigma D).prod (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin q))) ≤
      (inferInstance : MeasurableSpace ((E → ℝ) × EuclideanSpace ℝ (Fin q))) :=
    sup_le_sup (MeasurableSpace.comap_mono (GaussianLean.fieldSigma_le D)) le_rfl
  have hWm : Measurable W := hWm'.mono hle le_rfl
  -- laws
  set P0 := (gaussianField μ).prod (multivariateGaussian 0 Γ⁻¹)
  set Q0 := (Qf e0).prod (multivariateGaussian (WithLp.toLp 2 u0) Γ⁻¹)
  have hwW : ∀ p, w (W p) = Real.exp (prodLLR_56b Γ u0 (fieldLogLik μ D (Qf e0)) p) := fun p => by simp [w, W, U, Es]
  have hwV : ∀ i ω, w (V i ω) = Real.exp (X.L (φ i) (fun a => ρ (φ i) a * u0 a) e0 ω) := fun i ω => by simp [w, V, U, Es]
  have hlim : Q0.map W = (P0.map W).withDensity fun x => ENNReal.ofReal (w x) := by
    ext S hS
    have hS' : MeasurableSet[(GaussianLean.fieldSigma D).prod inferInstance] (W ⁻¹' S) := hWm' hS
    rw [Measure.map_apply hWm hS, prod_density_all hΓ u0 (Qf e0) (hQ _ he0) hS', withDensity_apply _ (hWm hS),
      withDensity_apply _ hS, setLIntegral_map hS (by fun_prop) hWm]
    simp only [hwW]
    rfl
  have hpre : ∀ i, (X.P (φ i) (fun a => ρ (φ i) a * u0 a) e0).map (V i) =
      ((X.P (φ i) 0 X.η₀).map (V i)).withDensity fun x => ENNReal.ofReal (w x) := fun i => by
    ext S hS
    rw [Measure.map_apply (hVm i) hS, hdens (φ i) (fun a => ρ (φ i) a * u0 a) e0, withDensity_apply _ (hVm i hS),
      withDensity_apply _ hS, setLIntegral_map hS (by fun_prop) (hVm i)]
    simp only [hwV]
  have hbase : ∀ i, (gaussianField μ).map (fun y => V i (fieldData t (φ i) y)) = (X.P (φ i) 0 X.η₀).map (V i) := fun i => by
    rw [← hlaw (φ i), Measure.map_map (hVm i) (measurable_fieldData t _)]; rfl
  have hν := hc.tendsto
  have hmass0 : ∫⁻ x, ENNReal.ofReal (w x) ∂(P0.map W) = 1 := by
    have : (Q0.map W) Set.univ = 1 := by
      rw [Measure.map_apply hWm MeasurableSet.univ]; simp [Q0]
    rwa [hlim, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hmass : ∀ i, ∫⁻ x, ENNReal.ofReal (w x) ∂((gaussianField μ).map fun y => V i (fieldData t (φ i) y)) = 1 := fun i => by
    have : ((X.P (φ i) (fun a => ρ (φ i) a * u0 a) e0).map (V i)) Set.univ = 1 := by
      rw [Measure.map_apply (hVm i) MeasurableSet.univ]; simp
    rwa [hpre i, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hbase i] at this
  have hWt := weighted_lim hν hw (fun x => (Real.exp_pos _).le) hmass hmass0
  -- conclusion
  have hTV : TendstoInDistribution (fun i ω => T (V i ω)) atTop (fun p => T (W p))
      (fun i => X.P (φ i) (fun a => ρ (φ i) a * u0 a) e0) Q0 := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun i => (hT.measurable.comp (hVm i)).aemeasurable)
      (hT.measurable.comp hWm).aemeasurable).2 fun f => ?_
    set g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin (k + 1))) ℝ := f.compContinuous ⟨T, hT⟩
    have hdE : ∀ (M : Measure (EuclideanSpace ℝ (Fin (k + 1)))),
        ∫ x, g x ∂(M.withDensity fun x => ENNReal.ofReal (w x)) = ∫ x, g x * w x ∂M := fun M => by
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show (ENNReal.ofReal (w x)).toReal • g x = g x * w x
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    have e1 : ∀ i, ∫ ω, f (T (V i ω)) ∂(X.P (φ i) (fun a => ρ (φ i) a * u0 a) e0) =
        ∫ x, g x * w x ∂((gaussianField μ).map fun y => V i (fieldData t (φ i) y)) := fun i => by
      rw [hbase i, ← hdE, ← hpre i, integral_map (hVm i).aemeasurable g.continuous.aestronglyMeasurable]; rfl
    have e2 : ∫ p, f (T (W p)) ∂Q0 = ∫ x, g x * w x ∂(P0.map W) := by
      rw [← hdE, ← hlim, integral_map hWm.aemeasurable g.continuous.aestronglyMeasurable]; rfl
    have h9 := hWt g
    exact (e2 ▸ h9.congr fun i => (e1 i).symm : _)
  have e3 : ∀ i ω, T (V i ω) = WithLp.toLp 2 fun j => X.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) ω -
        X.L (φ i) (fun a => ρ (φ i) a * u0 a) e0 ω := fun i ω => by simp [T, V, U, Es]
  have e4 : ∀ p, T (W p) = WithLp.toLp 2 fun j =>
        prodLLR_56b Γ (u j) (fieldLogLik μ D (Qf (ηs j))) p - prodLLR_56b Γ u0 (fieldLogLik μ D (Qf e0)) p := fun p => by
    simp [T, W, U, Es]
  simp only [e3, e4] at hTV
  exact hTV
end Field
end MLEJets.Shared56b

namespace MLEJets.Bridge.P1ScoreFamily
open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge MLEJets.Shared56b GaussianLean GaussianLean.Skeleton.LK
open AsymptoticStats (fieldLogLik FieldEquiv)
variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
/-- `expConv_standard` applies to the model of thm:gdlan and cor:field. -/
theorem expConv_standard_model (P : P1ScoreFamily q N d) {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ n, Function.Injective (x n)) {Θ : Set (Fin q → ℝ)} {Dset : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded Dset) {O} {tr : ℕ → (Fin q → ℝ) → ℝ} {k1 k2 : ℕ → (Fin q → ℝ) → ℝ}
    {H : Set N} (hH : H ⊆ P.H') {ρ : ℕ → Fin q → ℝ} {φ : ℕ → ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef)
    (h : ExpConv_56b P.μ0 (P.model K x hx Θ Dset O tr k1 k2).E x Dset P.Qf H ρ φ Γ)
    (hP : ∀ n u η, IsProbabilityMeasure ((P.model K x hx Θ Dset O tr k1 k2).E.P n u η))
    (u0 : Fin q → ℝ) (e0 : N) (he0 : e0 ∈ H) (k : ℕ) (u : Fin k → Fin q → ℝ) (ηs : Fin k → N) (hηs : ∀ j, ηs j ∈ H) :
    have := P.Qf_prob
    TendstoInDistribution
      (fun i ω => (WithLp.toLp 2 fun j => (P.model K x hx Θ Dset O tr k1 k2).E.L (φ i) (fun a => ρ (φ i) a * u j a) (ηs j) ω -
        (P.model K x hx Θ Dset O tr k1 k2).E.L (φ i) (fun a => ρ (φ i) a * u0 a) e0 ω : EuclideanSpace ℝ (Fin k))) atTop
      (fun p : (EuclideanSpace ℝ (Fin d) → ℝ) × EuclideanSpace ℝ (Fin q) => WithLp.toLp 2 fun j =>
        prodLLR_56b Γ (u j) (fieldLogLik P.μ0 Dset (P.Qf (ηs j))) p - prodLLR_56b Γ u0 (fieldLogLik P.μ0 Dset (P.Qf e0)) p)
      (fun i => (P.model K x hx Θ Dset O tr k1 k2).E.P (φ i) (fun a => ρ (φ i) a * u0 a) e0)
      ((P.Qf e0).prod (multivariateGaussian (WithLp.toLp 2 u0) Γ⁻¹)) := by
  intro _
  have hX := CovData.isCovExper_toExper ((P.cov K x (P.Δn K x hx)).toCovData hx (fun _ _ _ _ => Real.exp_pos _)
    (P.DrE (P.Δn K x hx)))
  exact expConv_standard hΓ h hP (P.law0 K x hx) (fun n u η => (covExper_dens_56b hX n u η).2)
    (fun n u η => (covExper_dens_56b hX n u η).1) P.Qf_prob (fun η hη => P.fieldEquiv hD (hH hη)) u0 e0 he0 k u ηs hηs
end MLEJets.Bridge.P1ScoreFamily
