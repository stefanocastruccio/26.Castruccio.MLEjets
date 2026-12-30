import AsymptoticStats.LeCamFirst
import GaussianLean.GaussianFields.RestrictionLR

/-!
# Convergence of statistical experiments (Le Cam's weak convergence)

* `ExperimentsConverge_56e Pn P` (van der Vaart 1998, Definition 9.1): the experiments `(Pn n i : i ∈ I)` converge to
  the experiment `(P i : i ∈ I)` if, for **every** base point `i₀ ∈ I` and every finite family `i₁, …, i_k ∈ I`, the
  vector of likelihood ratios `(dPn n i_j/dPn n i₀)_j` under `Pn n i₀` converges in law to the vector
  `(dP i_j/dP i₀)_j` under `P i₀` (`Measure.rnDeriv`, the density of the absolutely continuous part).
* `experimentsConverge_of_base_56e`: it suffices to know the joint convergence of the log-likelihood ratios at one base
  point `b`, when all laws are given by positive densities with respect to the law at `b` (Le Cam's third lemma for the
  likelihood-ratio process: `tendsto_integral_mul_of_mean_one_56e`).
* `mutContig_of_base_56e`: then every `Pn n i` is mutually contiguous with every `Pn n i'` (Le Cam's first lemma).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace AsymptoticStats

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

/-- Truncation error of a weight with mean one. -/
lemma trunc_err_56e {α : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] {Y : α → S} (hY : AEMeasurable Y Q) {w v : S → ℝ}
    (hYi : Integrable (fun ω => w (Y ω)) Q) (hY1 : ∫ ω, w (Y ω) ∂Q = 1) (hYW : Integrable (fun ω => v (Y ω)) Q)
    (hv : ∀ x, v x ≤ w x) (G : S →ᵇ ℝ) {B : ℝ} (hG : ∀ x, |G x| ≤ B) :
    |∫ ω, G (Y ω) * w (Y ω) ∂Q - ∫ ω, G (Y ω) * v (Y ω) ∂Q| ≤ B * (1 - ∫ ω, v (Y ω) ∂Q) := by
  have hGm : AEStronglyMeasurable (fun ω => G (Y ω)) Q :=
    (G.continuous.measurable.comp_aemeasurable hY).aestronglyMeasurable
  have i1 : Integrable (fun ω => G (Y ω) * w (Y ω)) Q :=
    hYi.bdd_mul hGm (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hG _)
  have i2 : Integrable (fun ω => G (Y ω) * v (Y ω)) Q :=
    hYW.bdd_mul hGm (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hG _)
  rw [← integral_sub i1 i2, ← hY1, ← integral_sub hYi hYW, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (i1.sub i2).abs ((hYi.sub hYW).const_mul _) fun ω => ?_)
  have h0 : 0 ≤ w (Y ω) - v (Y ω) := sub_nonneg.2 (hv _)
  show |G (Y ω) * w (Y ω) - G (Y ω) * v (Y ω)| ≤ B * (w (Y ω) - v (Y ω))
  rw [← mul_sub, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hG _) h0

section Weight

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

/-- **Change of measure in the limit** (the analytic step of Le Cam's third lemma): if `Xₙ ⇒ X` and `w ≥ 0` is a
continuous weight with `E w(Xₙ) = 1 = E w(X)`, then `E[G(Xₙ)w(Xₙ)] → E[G(X)w(X)]` for bounded continuous `G`. -/
theorem tendsto_integral_mul_of_mean_one_56e {X : ∀ n, Ω n → S} {X' : Ω' → S}
    (hX : TendstoInDistribution X atTop X' P P') {w : S → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hi : ∀ n, Integrable (fun ω => w (X n ω)) (P n)) (h1 : ∀ n, ∫ ω, w (X n ω) ∂(P n) = 1)
    (hi' : Integrable (fun ω => w (X' ω)) P') (h1' : ∫ ω, w (X' ω) ∂P' = 1) (G : S →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (X n ω) * w (X n ω) ∂(P n)) atTop (𝓝 (∫ ω, G (X' ω) * w (X' ω) ∂P')) := by
  have hbc : ∀ f : S →ᵇ ℝ, Tendsto (fun n => ∫ ω, f (X n ω) ∂(P n)) atTop (𝓝 (∫ ω, f (X' ω) ∂P')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX.forall_aemeasurable
      hX.aemeasurable_limit).1 hX
  -- truncated weights
  let W : ℕ → S →ᵇ ℝ := fun M => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (w x) M)
    (hw.min continuous_const) M (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hw0 x) (Nat.cast_nonneg M))]; exact min_le_right _ _)
  have hW : ∀ M x, W M x = min (w x) M := fun M x => rfl
  have hiW : ∀ M n, Integrable (fun ω => W M (X n ω)) (P n) := fun M n =>
    Integrable.of_bound (((W M).continuous.measurable.comp_aemeasurable
      (hX.forall_aemeasurable n)).aestronglyMeasurable) ‖W M‖ (ae_of_all _ fun ω => (W M).norm_coe_le_norm _)
  have hiW' : ∀ M, Integrable (fun ω => W M (X' ω)) P' := fun M =>
    Integrable.of_bound (((W M).continuous.measurable.comp_aemeasurable
      hX.aemeasurable_limit).aestronglyMeasurable) ‖W M‖ (ae_of_all _ fun ω => (W M).norm_coe_le_norm _)
  have hWlim : Tendsto (fun M => ∫ ω, W M (X' ω) ∂P') atTop (𝓝 1) := by
    rw [← h1']
    refine tendsto_integral_of_dominated_convergence (fun ω => w (X' ω)) (fun M => (hiW' M).aestronglyMeasurable)
      hi' (fun M => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [hW, Real.norm_eq_abs, abs_of_nonneg (le_min (hw0 _) (Nat.cast_nonneg M))]; exact min_le_left _ _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈w (X' ω)⌉₊] with M hM
      rw [hW, min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hM))]
  set B := ‖G‖ + 1
  have hB : 0 < B := by positivity
  have hG : ∀ x, |G x| ≤ B := fun x => by
    have := G.norm_coe_le_norm x; rw [Real.norm_eq_abs] at this; linarith
  set B := ‖G‖ + 1
  have hB : 0 < B := by positivity
  have hG : ∀ x, |G x| ≤ B := fun x => by
    have := G.norm_coe_le_norm x; rw [Real.norm_eq_abs] at this; linarith
  have hWw : ∀ M x, W M x ≤ w x := fun M x => min_le_left _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (hWlim.eventually (lt_mem_nhds (show 1 - ε / (4 * B) < 1 by
    have : 0 < ε / (4 * B) := by positivity
    linarith))).exists
  have e1 := (hbc (W M)).eventually (lt_mem_nhds hM)
  have e2 := (Metric.tendsto_atTop.1 (hbc (G * W M))) (ε / 4) (by positivity)
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 e1
  obtain ⟨n2, hn2⟩ := e2
  refine ⟨max n1 n2, fun n hn => ?_⟩
  have a1 := trunc_err_56e (P n) (hX.forall_aemeasurable n) (hi n) (h1 n) (hiW M n) (hWw M) G hG
  have a2 := trunc_err_56e P' hX.aemeasurable_limit hi' h1' (hiW' M) (hWw M) G hG
  have a3 := hn2 n ((le_max_right _ _).trans hn)
  have a4 := hn1 n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq] at a3 ⊢
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply] at a3
  have b1 : B * (1 - ∫ ω, W M (X n ω) ∂(P n)) < ε / 4 := by
    have : 1 - ∫ ω, W M (X n ω) ∂(P n) < ε / (4 * B) := by linarith
    calc _ < B * (ε / (4 * B)) := mul_lt_mul_of_pos_left this hB
      _ = ε / 4 := by field_simp
  have b2 : B * (1 - ∫ ω, W M (X' ω) ∂P') < ε / 4 := by
    have : 1 - ∫ ω, W M (X' ω) ∂P' < ε / (4 * B) := by linarith
    calc _ < B * (ε / (4 * B)) := mul_lt_mul_of_pos_left this hB
      _ = ε / 4 := by field_simp
  rw [abs_lt] at a3 ⊢
  have a1' := abs_le.1 a1
  have a2' := abs_le.1 a2
  constructor <;> linarith [a1'.1, a1'.2, a2'.1, a2'.2, a3.1, a3.2]

end Weight

section Def

variable {I : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']

/-- The vector of likelihood ratios `(dP_{i_j}/dP_{b})_{j<k}`. -/
def lrVec_56e {α : Type*} [MeasurableSpace α] (P : I → Measure α) (b : I) {k : ℕ} (i : Fin k → I) (ω : α) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j => ((P (i j)).rnDeriv (P b) ω).toReal

/-- **Convergence of experiments** (Le Cam; van der Vaart 1998, Definition 9.1): for every base point `b` and every
finite family `i₁, …, i_k` of parameters, the likelihood ratios `(dPn n i_j/dPn n b)_j` converge in law under `Pn n b`
to `(dP i_j/dP b)_j` under `P b`. -/
def ExperimentsConverge_56e (Pn : ∀ n, I → Measure (Ω n)) [∀ n i, IsProbabilityMeasure (Pn n i)]
    (P : I → Measure Ω') [∀ i, IsProbabilityMeasure (P i)] : Prop :=
  ∀ (b : I) (k : ℕ) (i : Fin k → I),
    TendstoInDistribution (fun n => lrVec_56e (Pn n) b i) atTop (lrVec_56e P b i) (fun n => Pn n b) (P b)

/-- `d(μ·e^f)/d(μ·e^g) = e^{f-g}`. -/
theorem rnDeriv_exp_56e {α : Type*} [MeasurableSpace α] {μ ν₁ ν₂ : Measure α} [SigmaFinite ν₂] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h1 : ν₁ = μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x)))
    (h2 : ν₂ = μ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) :
    ν₁.rnDeriv ν₂ =ᵐ[ν₂] fun x => ENNReal.ofReal (Real.exp (f x - g x)) := by
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (f x - g x)) := (hf.sub hg).exp.ennreal_ofReal
  have e : ν₁ = ν₂.withDensity fun x => ENNReal.ofReal (Real.exp (f x - g x)) := by
    rw [h2, ← withDensity_mul _ hg.exp.ennreal_ofReal hm, h1]
    congr 1; funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have h := Measure.rnDeriv_withDensity ν₂ hm
  rwa [← e] at h

lemma integrable_exp_56e {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : Measurable f) (h : ν = μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) :
    Integrable (fun x => Real.exp (f x)) μ ∧ ∫ x, Real.exp (f x) ∂μ = 1 := by
  have hl : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ = 1 := by
    have := measure_univ (μ := ν); rwa [h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
  have hi : Integrable (fun x => Real.exp (f x)) μ := by
    refine ⟨hf.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le), hl]; exact ENNReal.one_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) hf.exp.aestronglyMeasurable, hl,
    ENNReal.toReal_one]

lemma integral_density_56e {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}
    (hf : Measurable f) (h : ν = μ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) (G : α → ℝ) :
    ∫ x, G x ∂ν = ∫ x, G x * Real.exp (f x) ∂μ := by
  rw [h, integral_withDensity_eq_integral_toReal_smul hf.exp.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring

lemma measurable_lrVec_56e {α : Type*} [MeasurableSpace α] (Q : I → Measure α) (b : I) {k : ℕ} (i : Fin k → I) :
    Measurable (lrVec_56e Q b i) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => (Measure.measurable_rnDeriv _ _).ennreal_toReal)

/-- `(x₀, x₁, …, x_k) ↦ (e^{x_j - x₀})_j`. -/
def ratioMap_56e (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j => Real.exp (x (Fin.succ j) - x 0)

lemma continuous_ratioMap_56e (k : ℕ) : Continuous (ratioMap_56e k) := by unfold ratioMap_56e; fun_prop

/-- Expectations under `Q b` of functions of the likelihood ratios with base `b`, written under `Q b₀`. -/
lemma integral_lrVec_56e {α : Type*} [MeasurableSpace α] (Q : I → Measure α) [∀ i, IsProbabilityMeasure (Q i)]
    (b₀ : I) {l : I → α → ℝ} (hl : ∀ i, Measurable (l i))
    (hQ : ∀ i, Q i = (Q b₀).withDensity fun ω => ENNReal.ofReal (Real.exp (l i ω))) (b : I) {k : ℕ} (i : Fin k → I)
    (f : EuclideanSpace ℝ (Fin k) →ᵇ ℝ) :
    ∫ ω, f (lrVec_56e Q b i ω) ∂(Q b) =
      ∫ ω, f.compContinuous ⟨ratioMap_56e k, continuous_ratioMap_56e k⟩
        (WithLp.toLp 2 fun j => l ((Fin.cons b i : Fin (k + 1) → I) j) ω) * Real.exp (l b ω) ∂(Q b₀) := by
  rw [← integral_density_56e (hl b) (hQ b) (fun ω => f.compContinuous ⟨ratioMap_56e k, continuous_ratioMap_56e k⟩
    (WithLp.toLp 2 fun j => l ((Fin.cons b i : Fin (k + 1) → I) j) ω))]
  refine integral_congr_ae ?_
  filter_upwards [eventually_all.2 fun j => rnDeriv_exp_56e (hl (i j)) (hl b) (hQ (i j)) (hQ b)] with ω hω
  show f _ = f _
  congr 1
  simp only [lrVec_56e, ratioMap_56e, ContinuousMap.coe_mk]
  congr 1; funext j
  rw [hω j, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp

variable {Pn : ∀ n, I → Measure (Ω n)} [∀ n i, IsProbabilityMeasure (Pn n i)]
  {P : I → Measure Ω'} [∀ i, IsProbabilityMeasure (P i)]

/-- **Convergence of experiments from one base point.** Let `Pn n i = e^{ℓₙ(i)}·Pn n b₀`, `P i = e^{ℓ(i)}·P b₀`. If for
every finite family the log-likelihood ratios `(ℓₙ(i_j))_j` converge in law under `Pn n b₀` to `(ℓ(i_j))_j` under
`P b₀`, then the experiments converge (at every base point). -/
theorem experimentsConverge_of_base_56e (b₀ : I) {ℓn : ∀ n, I → Ω n → ℝ} {ℓ : I → Ω' → ℝ}
    (hm : ∀ n i, Measurable (ℓn n i)) (hm' : ∀ i, Measurable (ℓ i))
    (hd : ∀ n i, Pn n i = (Pn n b₀).withDensity fun ω => ENNReal.ofReal (Real.exp (ℓn n i ω)))
    (hd' : ∀ i, P i = (P b₀).withDensity fun ω => ENNReal.ofReal (Real.exp (ℓ i ω)))
    (hconv : ∀ (k : ℕ) (i : Fin k → I), TendstoInDistribution
      (fun n ω => (WithLp.toLp 2 fun j => ℓn n (i j) ω : EuclideanSpace ℝ (Fin k))) atTop
      (fun ω => WithLp.toLp 2 fun j => ℓ (i j) ω) (fun n => Pn n b₀) (P b₀)) :
    ExperimentsConverge_56e Pn P := by
  intro b k i
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun n => (measurable_lrVec_56e _ b i).aemeasurable) (measurable_lrVec_56e _ b i).aemeasurable]
  intro f
  -- the family `(b, i₁, …, i_k)`
  have hX := hconv (k + 1) (Fin.cons b i)
  set G : EuclideanSpace ℝ (Fin (k + 1)) →ᵇ ℝ := f.compContinuous ⟨ratioMap_56e k, continuous_ratioMap_56e k⟩
  have hw : Continuous fun x : EuclideanSpace ℝ (Fin (k + 1)) => Real.exp (x 0) := by fun_prop
  have key := tendsto_integral_mul_of_mean_one_56e hX hw (fun x => (Real.exp_pos _).le)
    (fun n => (integrable_exp_56e (hm n b) (hd n b)).1) (fun n => (integrable_exp_56e (hm n b) (hd n b)).2)
    (integrable_exp_56e (hm' b) (hd' b)).1 (integrable_exp_56e (hm' b) (hd' b)).2 G
  rw [integral_lrVec_56e P b₀ hm' hd' b i f]
  exact key.congr fun n => (integral_lrVec_56e (Pn n) b₀ (hm n) (hd n) b i f).symm

/-- **Mutual contiguity** of the members of a convergent sequence of experiments with positive densities. -/
theorem mutContig_of_base_56e (b₀ : I) {ℓn : ∀ n, I → Ω n → ℝ} {ℓ : I → Ω' → ℝ}
    (hm : ∀ n i, Measurable (ℓn n i)) (hm' : ∀ i, Measurable (ℓ i))
    (hd : ∀ n i, Pn n i = (Pn n b₀).withDensity fun ω => ENNReal.ofReal (Real.exp (ℓn n i ω)))
    (hd' : ∀ i, P i = (P b₀).withDensity fun ω => ENNReal.ofReal (Real.exp (ℓ i ω)))
    (hconv : ∀ i, TendstoInDistribution (fun n => ℓn n i) atTop (ℓ i) (fun n => Pn n b₀) (P b₀)) (i : I) :
    MutContig (fun n => Pn n b₀) (fun n => Pn n i) := by
  have hrn : ∀ n, (fun ω => ((Pn n i).rnDeriv (Pn n b₀) ω).toReal) =ᵐ[Pn n b₀] fun ω => Real.exp (ℓn n i ω) := by
    intro n
    have h := Measure.rnDeriv_withDensity (Pn n b₀) ((hm n i).exp.ennreal_ofReal)
    rw [← hd n i] at h
    filter_upwards [h] with ω hω
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hV : TendstoInDistribution (fun n ω => ((Pn n i).rnDeriv (Pn n b₀) ω).toReal) atTop
      (fun ω => Real.exp (ℓ i ω)) (fun n => Pn n b₀) (P b₀) :=
    ((hconv i).continuous_comp Real.continuous_exp).congr (fun n => (hrn n).symm) (ae_of_all _ fun _ => rfl)
  obtain ⟨hVi, hV1⟩ := integrable_exp_56e (hm' i) (hd' i)
  exact ⟨contig_of_tendstoInDistribution_rnDeriv
      (fun n => by rw [hd n i]; exact withDensity_absolutelyContinuous _ _) hV hVi hV1,
    GaussianLean.contig_of_tendstoInDistribution_rnDeriv_pos hV (ae_of_all _ fun p => Real.exp_pos _)⟩

end Def

end AsymptoticStats
