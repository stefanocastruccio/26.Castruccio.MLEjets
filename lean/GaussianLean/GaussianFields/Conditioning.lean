import Mathlib
import GaussianLean.GaussianFields.L2Gaussian

/-!
# Projections, Gaussian conditioning and density of exponentials (abstract `lem:proj`, `lem:condexp`)

General results behind lemmas `lem:proj` and `lem:condexp` of the MLE-jets paper (`tool_lik.tex`, §"The field on
`D`"); the field-specific statements are in `MLEJets/FieldConditioning.lean`.

* `tendsto_starProjection_of_infDist`, `tendsto_starProjection_of_approx` (**abstract `lem:proj`**): in an inner
  product space, if closed subspaces `S_n` satisfy `dist(v i, S_n) → 0` for every vector of a family `v` (e.g. `v i`
  is a limit of points of `S_n`), then `P_{S_n} x → x` for every `x` in the closed span of `v`
  (`‖I - P_{S_n}‖ ≤ 1` and density).
* `sigmaOfFamily Z = σ(Z_i : i ∈ ι)`, `charExp Z t s = exp(i ∑_{k ∈ t} s_k Z_k)`, `charExpSpan Z` their complex span.
* `ae_eq_zero_of_integral_charExp_mul`: a `σ(Z)`-measurable integrable `g` orthogonal to every `charExp` vanishes
  (uniqueness of characteristic functions of finite measures, `Measure.ext_of_charFunDual`, plus a π-λ argument);
  hence `mem_charExpSpanL2` (density in `L²(σ(Z); ℂ)`, by orthogonal projection) and
  `exists_mem_charExpSpan_integral_norm_sub_lt` (**density in `L¹(σ(Z); ℂ)`**). No separability or Gaussianity
  is needed; `ι` is arbitrary.
* `condExp_cexp_eq_of_isCenteredGaussianL2` (**Gaussian conditioning**): if all elements of a subspace
  `H ⊆ L²(P)` are centered Gaussian, `W_1..W_m` have classes in `H`, `S = span{W_j}` and `ξ ∈ H`, then
  `E[e^{iξ} | σ(W)] = exp(i P_S ξ - ½‖ξ - P_S ξ‖²)` a.e. (`ξ - P_S ξ` is independent of `σ(W)`: jointly Gaussian
  and uncorrelated).
* `tendsto_integral_norm_condExp_sub_of_tendsto_proj(_on)` (**abstract `lem:condexp`**): if `P_{S_n} Z_i → Z_i` in
  `L²` and every element of `S_n` is `F_n`-measurable, then `E[V | F_n] → V` in `L¹` for all integrable
  `σ(Z)`-measurable `V`. The proof uses only that `exp(i P_{S_n} ξ)` is `F_n`-measurable and
  `‖e^{iξ} - e^{i P_{S_n} ξ}‖_{L¹} ≤ ‖ξ - P_{S_n} ξ‖_{L²}`, density, and the `L¹` contraction of `E[· | F_n]`
  (the explicit Gaussian formula is not needed for the convergence).
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped InnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

/-! ### Abstract `lem:proj` -/

section Projection

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `‖x - P_S x‖ ≤ ‖x - y‖` for every `y ∈ S`. -/
lemma norm_sub_starProjection_le_of_mem_cond (S : Submodule 𝕜 E) [S.HasOrthogonalProjection] (x : E)
    {y : E} (hy : y ∈ S) : ‖x - S.starProjection x‖ ≤ ‖x - y‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨y, hy⟩ : S)

/-- `‖(I - P_S) x‖ ≤ ‖x‖`. -/
lemma norm_sub_starProjection_le_norm_cond (S : Submodule 𝕜 E) [S.HasOrthogonalProjection] (x : E) :
    ‖x - S.starProjection x‖ ≤ ‖x‖ := by
  simpa using norm_sub_starProjection_le_of_mem_cond S x S.zero_mem

variable {α : Type*} {l : Filter α}

/-- The closed submodule of the `x` with `(I - P_{S_n}) x → 0`. -/
def projConvSubmodule (S : α → Submodule 𝕜 E) [∀ n, (S n).HasOrthogonalProjection] (l : Filter α) :
    Submodule 𝕜 E where
  carrier := {x | Tendsto (fun n => x - (S n).starProjection x) l (𝓝 0)}
  zero_mem' := by simpa using tendsto_const_nhds
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    simpa [add_sub_add_comm] using hx.add hy
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at *
    simpa [smul_sub] using hx.const_smul c

lemma isClosed_projConvSubmodule (S : α → Submodule 𝕜 E) [∀ n, (S n).HasOrthogonalProjection] :
    IsClosed (projConvSubmodule S l : Set E) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  show Tendsto _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hyA, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hyA (ε / 2) (by positivity)] with n hn
  rw [dist_zero_right] at hn ⊢
  have h1 : x - (S n).starProjection x =
      ((x - y) - (S n).starProjection (x - y)) + (y - (S n).starProjection y) := by
    rw [map_sub]; abel
  rw [h1]
  calc _ ≤ ‖(x - y) - (S n).starProjection (x - y)‖ + ‖y - (S n).starProjection y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖y - (S n).starProjection y‖ := by
        gcongr; exact norm_sub_starProjection_le_norm_cond _ _
    _ < ε := by rw [dist_eq_norm] at hxy; linarith

/-- **Abstract `lem:proj`.** If the closed subspaces `S_n` approach every vector of a family `v` (`dist(v i, S_n) → 0`),
then `P_{S_n} x → x` for every `x` in the closed span of `v` (using `‖I - P_{S_n}‖ ≤ 1` and density). -/
theorem tendsto_starProjection_of_infDist (S : α → Submodule 𝕜 E) [∀ n, (S n).HasOrthogonalProjection]
    {ι : Type*} (v : ι → E) (hv : ∀ i, Tendsto (fun n => Metric.infDist (v i) (S n)) l (𝓝 0)) {x : E}
    (hx : x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    Tendsto (fun n => (S n).starProjection x) l (𝓝 x) := by
  have hle : (Submodule.span 𝕜 (Set.range v)).topologicalClosure ≤ projConvSubmodule S l := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_projConvSubmodule S)
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show Tendsto _ _ _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (hv i).congr fun n => ?_
    rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm]
  have h := hle hx
  have : Tendsto (fun n => x - (x - (S n).starProjection x)) l (𝓝 (x - 0)) := tendsto_const_nhds.sub h
  simpa using this

/-- `lem:proj`, with approximating points: if every `v i` is a limit of points `s_n ∈ S_n` (eventually), then
`P_{S_n} → I` strongly on the closed span of `v`. -/
theorem tendsto_starProjection_of_approx (S : α → Submodule 𝕜 E) [∀ n, (S n).HasOrthogonalProjection]
    {ι : Type*} (v : ι → E)
    (hv : ∀ i, ∃ s : α → E, (∀ᶠ n in l, s n ∈ S n) ∧ Tendsto s l (𝓝 (v i))) {x : E}
    (hx : x ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    Tendsto (fun n => (S n).starProjection x) l (𝓝 x) := by
  refine tendsto_starProjection_of_infDist S v (fun i => ?_) hx
  obtain ⟨s, hsS, hs⟩ := hv i
  have hd : Tendsto (fun n => dist (v i) (s n)) l (𝓝 0) := by
    simpa [dist_comm] using (tendsto_iff_dist_tendsto_zero.1 hs)
  refine squeeze_zero' (Eventually.of_forall fun n => Metric.infDist_nonneg) ?_ hd
  filter_upwards [hsS] with n hn
  exact Metric.infDist_le_dist_of_mem hn

end Projection

/-! ### Exponentials of a family of random variables and the σ-algebra they generate -/

section Density

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

set_option warn.classDefReducibility false in
/-- The σ-algebra `σ(Z_i : i ∈ ι)` generated by a family of real functions. -/
def sigmaOfFamily {ι : Type*} (Z : ι → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ i, MeasurableSpace.comap (Z i) inferInstance

lemma sigmaOfFamily_le {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) : sigmaOfFamily Z ≤ mΩ :=
  iSup_le fun i => (hZ i).comap_le

lemma measurable_sigmaOfFamily {ι : Type*} (Z : ι → Ω → ℝ) (i : ι) : Measurable[sigmaOfFamily Z] (Z i) :=
  Measurable.of_comap_le (le_iSup (fun i => MeasurableSpace.comap (Z i) inferInstance) i)

/-- The exponential `ω ↦ exp(i ∑_{k ∈ t} s_k Z_k(ω))`. -/
noncomputable def charExp {ι : Type*} (Z : ι → Ω → ℝ) (t : Finset ι) (s : ι → ℝ) (ω : Ω) : ℂ :=
  cexp (((∑ k ∈ t, s k * Z k ω : ℝ) : ℂ) * I)

lemma norm_charExp {ι : Type*} (Z : ι → Ω → ℝ) (t : Finset ι) (s : ι → ℝ) (ω : Ω) :
    ‖charExp Z t s ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma measurable_charExp {ι : Type*} {m : MeasurableSpace Ω} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable[m] (Z i))
    (t : Finset ι) (s : ι → ℝ) : Measurable[m] (charExp Z t s) :=
  (by fun_prop : Continuous fun x : ℝ => cexp ((x : ℂ) * I)).measurable.comp
    (Finset.measurable_sum t fun k _ => (hZ k).const_mul (s k))

lemma conj_charExp {ι : Type*} (Z : ι → Ω → ℝ) (t : Finset ι) (s : ι → ℝ) (ω : Ω) :
    (starRingEnd ℂ) (charExp Z t s ω) = charExp Z t (-s) ω := by
  simp only [charExp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply,
    neg_mul, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg]

lemma integrable_mul_of_norm_le_one_cond {u g : Ω → ℂ} (hu : AEStronglyMeasurable u P) (hu1 : ∀ ω, ‖u ω‖ ≤ 1)
    (hg : Integrable g P) : Integrable (fun ω => u ω * g ω) P :=
  Integrable.mono' hg.norm (hu.mul hg.1) (ae_of_all _ fun ω => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hu1 ω))

/-- **Uniqueness of Fourier transforms, finite-dimensional step.** If a real integrable `f` is orthogonal to all
`exp(i ⟨s, X⟩)`, then `∫_{X ∈ B} f = 0` for every Borel `B`. -/
lemma setIntegral_preimage_eq_zero_of_charFun_cond {κ : Type*} [Fintype κ] (X : Ω → κ → ℝ) (hX : Measurable X)
    (f : Ω → ℝ) (hfm : Measurable f) (hf : Integrable f P)
    (h : ∀ s : κ → ℝ, ∫ ω, cexp (((∑ k, s k * X ω k : ℝ) : ℂ) * I) * (f ω : ℂ) ∂P = 0)
    {B : Set (κ → ℝ)} (hB : MeasurableSet B) : ∫ ω in X ⁻¹' B, f ω ∂P = 0 := by
  classical
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal hf.2
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (-f ω)) :=
    isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hchar : ∀ (a : Ω → ℝ), Measurable a → ∀ L : StrongDual ℝ (κ → ℝ),
      charFunDual ((P.withDensity fun ω => ENNReal.ofReal (a ω)).map X) L =
        ∫ ω, ((max (a ω) 0 : ℝ) : ℂ) * cexp (((L (X ω) : ℝ) : ℂ) * I) ∂P := by
    intro a ha L
    rw [charFunDual_apply, integral_map hX.aemeasurable
      (by fun_prop : Continuous fun x : κ → ℝ => cexp ((L x : ℂ) * I)).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (f := fun ω => ENNReal.ofReal (a ω))
        (ENNReal.measurable_ofReal.comp ha)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [ENNReal.toReal_ofReal', Complex.real_smul]
  have hint : ∀ (a : Ω → ℝ), Integrable a P → ∀ L : StrongDual ℝ (κ → ℝ),
      Integrable (fun ω => ((max (a ω) 0 : ℝ) : ℂ) * cexp (((L (X ω) : ℝ) : ℂ) * I)) P := by
    intro a ha L
    refine Integrable.mono' ha.norm ?_ (ae_of_all _ fun ω => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (ha.1.sup aestronglyMeasurable_const)).mul
        ((by fun_prop : Continuous fun x : κ → ℝ => cexp ((L x : ℂ) * I)).comp_aestronglyMeasurable
          hX.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      rcases le_total (a ω) 0 with h0 | h0
      · rw [max_eq_right h0]; simp
      · rw [max_eq_left h0]
  have heq : (P.withDensity fun ω => ENNReal.ofReal (f ω)).map X =
      (P.withDensity fun ω => ENNReal.ofReal (-f ω)).map X := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [hchar f hfm, hchar (fun ω => -f ω) hfm.neg, ← sub_eq_zero,
      ← integral_sub (hint f hf L) (hint (fun ω => -f ω) hf.neg L)]
    have hL : ∀ x : κ → ℝ, L x = ∑ k, L (fun j => if k = j then 1 else 0) * x k := by
      intro x
      erw [L.toLinearMap.pi_apply_eq_sum_univ x]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, mul_comm]
      rfl
    rw [← h (fun k => L (fun j => if k = j then 1 else 0))]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self, hL (X ω), mul_comm]
  have hB1 := congrArg (fun ν : Measure (κ → ℝ) => ν B) heq
  rw [Measure.map_apply hX hB, Measure.map_apply hX hB, withDensity_apply _ (hX hB),
    withDensity_apply _ (hX hB)] at hB1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.integrableOn, hB1, sub_self]

/-- **Orthogonality to all exponentials forces zero (real case).** A real integrable `σ(Z)`-measurable `f` with
`E[exp(i ∑ s_k Z_k) f] = 0` for all finite families vanishes a.e. -/
theorem ae_eq_zero_of_integral_charExp_mul_real {ι : Type*} (Z : ι → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (f : Ω → ℝ) (hf : Integrable f P) (hfm : AEStronglyMeasurable[sigmaOfFamily Z] f P)
    (h : ∀ (t : Finset ι) (s : ι → ℝ), ∫ ω, charExp Z t s ω * (f ω : ℂ) ∂P = 0) : f =ᵐ[P] 0 := by
  classical
  have hm := sigmaOfFamily_le hZ
  set f' := hfm.mk f
  have hf'm : StronglyMeasurable[sigmaOfFamily Z] f' := hfm.stronglyMeasurable_mk
  have hff' : f =ᵐ[P] f' := hfm.ae_eq_mk
  have hf'i : Integrable f' P := hf.congr hff'
  have hf'mΩ : Measurable f' := (hf'm.mono hm).measurable
  have h' : ∀ t s, ∫ ω, charExp Z t s ω * (f' ω : ℂ) ∂P = 0 := fun t s => by
    rw [← h t s]
    refine integral_congr_ae ?_
    filter_upwards [hff'] with ω hω
    rw [hω]
  have htot : ∫ ω, f' ω ∂P = 0 := by
    have := h' ∅ 0
    simp only [charExp, Finset.sum_empty, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at this
    rwa [integral_complex_ofReal, Complex.ofReal_eq_zero] at this
  have hset : ∀ A, MeasurableSet[sigmaOfFamily Z] A → ∫ ω in A, f' ω ∂P = 0 := by
    have h_eq : sigmaOfFamily Z = MeasurableSpace.generateFrom
        (piiUnionInter (fun i => {s | MeasurableSet[MeasurableSpace.comap (Z i) inferInstance] s})
          Set.univ) := by
      rw [generateFrom_piiUnionInter_measurableSet
        (fun i => MeasurableSpace.comap (Z i) inferInstance) Set.univ, iSup_univ]
      rfl
    refine MeasurableSpace.induction_on_inter (C := fun A _ => ∫ ω in A, f' ω ∂P = 0) h_eq
      (isPiSystem_piiUnionInter _ (fun i => @MeasurableSpace.isPiSystem_measurableSet Ω
        (MeasurableSpace.comap (Z i) inferInstance)) _)
      (by simp) ?_ ?_ ?_
    · rintro _ ⟨u, -, F, hF, rfl⟩
      have hF' : ∀ x : u, ∃ B : Set ℝ, MeasurableSet B ∧ Z x ⁻¹' B = F x := fun x => hF x x.2
      choose B hB hBF using hF'
      set X : Ω → u → ℝ := fun ω k => Z k ω
      have hX : Measurable X := Measurable.of_eval fun k => hZ k
      have hset : (⋂ x ∈ u, F x) = X ⁻¹' (Set.univ.pi B) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, X,
          Subtype.forall]
        refine forall_congr' fun a => forall_congr' fun ha => ?_
        rw [← hBF ⟨a, ha⟩, Set.mem_preimage]
      rw [hset]
      refine setIntegral_preimage_eq_zero_of_charFun_cond X hX f' hf'mΩ hf'i (fun s => ?_)
        (MeasurableSet.univ_pi hB)
      set s' : ι → ℝ := fun x => if hx : x ∈ u then s ⟨x, hx⟩ else 0
      rw [← h' u s']
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [charExp, X]
      congr 4
      rw [← Finset.sum_coe_sort u]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [s', k.2]
    · intro A hA hAint
      rw [setIntegral_compl (hm _ hA) hf'i, hAint, htot, sub_zero]
    · intro F hd hFm hF
      rw [integral_iUnion (fun i => hm _ (hFm i)) hd hf'i.integrableOn]
      simp [hF]
  have : f' =ᵐ[P] 0 := ae_eq_zero_of_forall_setIntegral_eq_of_finStronglyMeasurable_trim hm
    (fun A _ _ => hf'i.integrableOn) (fun A hA _ => hset A hA) (hf'm.finStronglyMeasurable _)
  exact hff'.trans this

/-- **Orthogonality to all exponentials forces zero.** A complex integrable `σ(Z)`-measurable `g` with
`E[exp(i ∑ s_k Z_k) g] = 0` for all finite families vanishes a.e. -/
theorem ae_eq_zero_of_integral_charExp_mul {ι : Type*} (Z : ι → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (g : Ω → ℂ) (hg : Integrable g P) (hgm : AEStronglyMeasurable[sigmaOfFamily Z] g P)
    (h : ∀ (t : Finset ι) (s : ι → ℝ), ∫ ω, charExp Z t s ω * g ω ∂P = 0) : g =ᵐ[P] 0 := by
  have hint : ∀ t s, Integrable (fun ω => charExp Z t s ω * g ω) P := fun t s =>
    integrable_mul_of_norm_le_one_cond (measurable_charExp hZ t s).aestronglyMeasurable
      (fun ω => (norm_charExp Z t s ω).le) hg
  have hintc : ∀ t s, Integrable (fun ω => (starRingEnd ℂ) (charExp Z t s ω * g ω)) P := fun t s =>
    Integrable.mono' (hint t s).norm (Complex.continuous_conj.comp_aestronglyMeasurable (hint t s).1)
      (ae_of_all _ fun ω => by simp)
  have hre := ae_eq_zero_of_integral_charExp_mul_real Z hZ (fun ω => (g ω).re) hg.re
    (Complex.continuous_re.comp_aestronglyMeasurable hgm) (fun t s => by
      have e1 : ∀ ω, charExp Z t s ω * (((g ω).re : ℝ) : ℂ) =
          (charExp Z t s ω * g ω + (starRingEnd ℂ) (charExp Z t (-s) ω * g ω)) / 2 := by
        intro ω
        rw [map_mul, conj_charExp, neg_neg, Complex.re_eq_add_conj]
        ring
      simp_rw [e1]
      rw [integral_div, integral_add (hint t s) (hintc t (-s)), integral_conj, h, h]
      simp)
  have him := ae_eq_zero_of_integral_charExp_mul_real Z hZ (fun ω => (g ω).im) hg.im
    (Complex.continuous_im.comp_aestronglyMeasurable hgm) (fun t s => by
      have e1 : ∀ ω, charExp Z t s ω * (((g ω).im : ℝ) : ℂ) =
          (charExp Z t s ω * g ω - (starRingEnd ℂ) (charExp Z t (-s) ω * g ω)) / (2 * I) := by
        intro ω
        rw [map_mul, conj_charExp, neg_neg, Complex.im_eq_sub_conj]
        ring
      simp_rw [e1]
      rw [integral_div, integral_sub (hint t s) (hintc t (-s)), integral_conj, h, h]
      simp)
  filter_upwards [hre, him] with ω h1 h2
  exact Complex.ext (by simpa using h1) (by simpa using h2)

lemma memLp_charExp_cond {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (t : Finset ι) (s : ι → ℝ)
    (p : ℝ≥0∞) : MemLp (charExp Z t s) p P :=
  MemLp.of_bound (measurable_charExp hZ t s).aestronglyMeasurable 1
    (ae_of_all _ fun ω => (norm_charExp Z t s ω).le)

/-- The exponential `exp(i ∑_{k ∈ t} s_k Z_k)` as an element of `L²(P; ℂ)`. -/
noncomputable def charExpL2 {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (t : Finset ι)
    (s : ι → ℝ) : Lp ℂ 2 P :=
  (memLp_charExp_cond hZ t s 2).toLp _

/-- The closed (complex) span in `L²(P; ℂ)` of the exponentials `exp(i ∑ s_k Z_k)`. -/
noncomputable def charExpSpanL2 {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) :
    Submodule ℂ (Lp ℂ 2 P) :=
  (Submodule.span ℂ (Set.range fun p : Finset ι × (ι → ℝ) => charExpL2 (P := P) hZ p.1 p.2)).topologicalClosure

/-- The (complex) linear span of the exponentials `exp(i ∑ s_k Z_k)`, as functions. -/
noncomputable def charExpSpan {ι : Type*} (Z : ι → Ω → ℝ) : Submodule ℂ (Ω → ℂ) :=
  Submodule.span ℂ (Set.range fun p : Finset ι × (ι → ℝ) => charExp Z p.1 p.2)

/-- **Density in `L²`.** Every `σ(Z)`-measurable `V ∈ L²(P; ℂ)` lies in the closed span of the exponentials
`exp(i ∑ s_k Z_k)`. -/
theorem mem_charExpSpanL2 {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (V : Lp ℂ 2 P)
    (hV : AEStronglyMeasurable[sigmaOfFamily Z] V P) : V ∈ charExpSpanL2 (P := P) hZ := by
  set N := charExpSpanL2 (P := P) hZ
  have hm := sigmaOfFamily_le hZ
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : CompleteSpace N := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hNle : N ≤ lpMeas ℂ ℂ (sigmaOfFamily Z) 2 P := by
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
      exact (measurable_charExp (measurable_sigmaOfFamily Z) p.1 p.2).stronglyMeasurable.aestronglyMeasurable.congr
        (MemLp.coeFn_toLp _).symm
    · exact isClosed_aestronglyMeasurable hm
  set g := V - N.starProjection V
  have hg : g ∈ Nᗮ := Submodule.sub_starProjection_mem_orthogonal V
  have hgm : AEStronglyMeasurable[sigmaOfFamily Z] (g : Ω → ℂ) P := by
    have : g ∈ lpMeas ℂ ℂ (sigmaOfFamily Z) 2 P :=
      Submodule.sub_mem _ (mem_lpMeas_iff_aestronglyMeasurable.2 hV)
        (hNle (N.starProjection_apply_mem V))
    exact mem_lpMeas_iff_aestronglyMeasurable.1 this
  have hgint : Integrable g P := (Lp.memLp g).integrable (by norm_num)
  have h0 : (g : Ω → ℂ) =ᵐ[P] 0 := by
    refine ae_eq_zero_of_integral_charExp_mul Z hZ g hgint hgm (fun t s => ?_)
    have hin : ⟪charExpL2 (P := P) hZ t (-s), g⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self ((t, -s) : Finset ι × (ι → ℝ))))) hg
    rw [L2.inner_def] at hin
    rw [← hin]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_charExp_cond (P := P) hZ t (-s) 2)] with ω hω
    rw [charExpL2, hω, RCLike.inner_apply', conj_charExp, neg_neg]
  have hg0 : g = 0 := Lp.eq_zero_iff_ae_eq_zero.2 h0
  rw [sub_eq_zero] at hg0
  rw [hg0]
  exact N.starProjection_apply_mem V

lemma exists_mem_charExpSpan_ae_eq {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) {b : Lp ℂ 2 P}
    (hb : b ∈ Submodule.span ℂ (Set.range fun p : Finset ι × (ι → ℝ) => charExpL2 (P := P) hZ p.1 p.2)) :
    ∃ W ∈ charExpSpan Z, (b : Ω → ℂ) =ᵐ[P] W := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨charExp Z p.1 p.2, Submodule.subset_span ⟨p, rfl⟩, MemLp.coeFn_toLp _⟩
  | zero => exact ⟨0, Submodule.zero_mem _, Lp.coeFn_zero _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨W₁, hW₁, h₁⟩ := hx
    obtain ⟨W₂, hW₂, h₂⟩ := hy
    exact ⟨W₁ + W₂, Submodule.add_mem _ hW₁ hW₂, (Lp.coeFn_add x y).trans (h₁.add h₂)⟩
  | smul c x _ hx =>
    obtain ⟨W, hW, h⟩ := hx
    exact ⟨c • W, Submodule.smul_mem _ c hW, (Lp.coeFn_smul c x).trans (h.const_smul c)⟩

lemma integrable_of_mem_charExpSpan {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) {W : Ω → ℂ}
    (hW : W ∈ charExpSpan Z) : Integrable W P := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact (memLp_charExp_cond hZ p.1 p.2 1).integrable le_rfl
  | zero => exact integrable_zero _ _ _
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

lemma integral_norm_le_norm_L2_cond {G : Type*} [NormedAddCommGroup G] (F : Lp G 2 P) : ∫ ω, ‖F ω‖ ∂P ≤ ‖F‖ := by
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable F), Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable F)]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

/-- **Density in `L¹`.** Every integrable `σ(Z)`-measurable `V : Ω → ℂ` is an `L¹(P)` limit of finite linear
combinations of exponentials `exp(i ∑ s_k Z_k)`. -/
theorem exists_mem_charExpSpan_integral_norm_sub_lt {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (V : Ω → ℂ) (hV : Integrable V P) (hVm : AEStronglyMeasurable[sigmaOfFamily Z] V P) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ charExpSpan Z, ∫ ω, ‖V ω - W ω‖ ∂P < ε := by
  have hm := sigmaOfFamily_le hZ
  -- the `L²` case
  have hL2 : ∀ U : Ω → ℂ, ∀ hU : MemLp U 2 P, AEStronglyMeasurable[sigmaOfFamily Z] U P →
      ∀ δ > 0, ∃ W ∈ charExpSpan Z, ∫ ω, ‖U ω - W ω‖ ∂P < δ := by
    intro U hU hUm δ hδ
    have hmem := mem_charExpSpanL2 (P := P) hZ (hU.toLp U) (hUm.congr (MemLp.coeFn_toLp hU).symm)
    rw [charExpSpanL2, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hmem δ hδ
    obtain ⟨W, hW, hbW⟩ := exists_mem_charExpSpan_ae_eq hZ hb
    refine ⟨W, hW, lt_of_le_of_lt ?_ hdist⟩
    rw [dist_eq_norm]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_le_norm_L2_cond _)
    filter_upwards [Lp.coeFn_sub (hU.toLp U) b, MemLp.coeFn_toLp hU, hbW] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  -- truncation
  set V₀ := hVm.mk V
  have hV0m : StronglyMeasurable[sigmaOfFamily Z] V₀ := hVm.stronglyMeasurable_mk
  have hVV0 : V =ᵐ[P] V₀ := hVm.ae_eq_mk
  have hV0i : Integrable V₀ P := hV.congr hVV0
  set Vt : ℕ → Ω → ℂ := fun R => {ω | ‖V₀ ω‖ ≤ R}.indicator V₀
  have hVtm : ∀ R : ℕ, StronglyMeasurable[sigmaOfFamily Z] (Vt R) := fun R =>
    hV0m.indicator (s := {ω | ‖V₀ ω‖ ≤ R}) ((continuous_norm.measurable.comp hV0m.measurable) measurableSet_Iic)
  have hVtb : ∀ R : ℕ, ∀ ω, ‖Vt R ω‖ ≤ R := fun R ω => by
    simp only [Vt, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · exact h
    · simp
  have hVt2 : ∀ R : ℕ, MemLp (Vt R) 2 P := fun R =>
    MemLp.of_bound ((hVtm R).mono hm).aestronglyMeasurable R (ae_of_all _ (hVtb R))
  have hlim : Tendsto (fun R : ℕ => ∫ ω, ‖V₀ ω - Vt R ω‖ ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun ω => ‖V₀ ω‖)
      (F := fun (R : ℕ) ω => ‖V₀ ω - Vt R ω‖) (f := fun _ => (0 : ℝ))
      (fun R => (hV0i.sub ((hVt2 R).integrable (by norm_num))).norm.1) hV0i.norm
      (fun R => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · simpa using this
    · simp only [Vt, Set.indicator_apply, Set.mem_ofPred_eq, norm_norm]
      split_ifs <;> simp
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖V₀ ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with R hR
      have : ‖V₀ ω‖ ≤ R := hN.trans (by exact_mod_cast hR)
      simp [Vt, this]
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hlim).2 (ε / 2) (by positivity)).exists
  obtain ⟨W, hW, hVW⟩ := hL2 (Vt R) (hVt2 R) (hVtm R).aestronglyMeasurable (ε / 2) (by positivity)
  refine ⟨W, hW, ?_⟩
  have hWi := integrable_of_mem_charExpSpan (P := P) hZ hW
  have hVti : Integrable (Vt R) P := (hVt2 R).integrable (by norm_num)
  calc ∫ ω, ‖V ω - W ω‖ ∂P = ∫ ω, ‖V₀ ω - W ω‖ ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hVV0] with ω hω
        rw [hω]
    _ ≤ ∫ ω, (‖V₀ ω - Vt R ω‖ + ‖Vt R ω - W ω‖) ∂P := by
        refine integral_mono (hV0i.sub hWi).norm ((hV0i.sub hVti).norm.add (hVti.sub hWi).norm)
          fun ω => ?_
        simpa using norm_sub_le_norm_sub_add_norm_sub (V₀ ω) (Vt R ω) (W ω)
    _ = ∫ ω, ‖V₀ ω - Vt R ω‖ ∂P + ∫ ω, ‖Vt R ω - W ω‖ ∂P :=
        integral_add (hV0i.sub hVti).norm (hVti.sub hWi).norm
    _ < ε / 2 + ε / 2 := add_lt_add hR hVW
    _ = ε := by ring

end Density

/-! ### Abstract `lem:condexp` -/

section CondExp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma norm_cexp_sub_cexp_le_cond (a b : ℝ) : ‖cexp ((a : ℂ) * I) - cexp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have : cexp ((a : ℂ) * I) - cexp ((b : ℂ) * I) =
      cexp ((b : ℂ) * I) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

/-- `‖e^{ia} - e^{ib}‖_{L¹} ≤ ‖a - b‖_{L²}`. -/
lemma integral_norm_cexp_sub_le_cond (a b : Lp ℝ 2 P) :
    ∫ ω, ‖cexp ((a ω : ℂ) * I) - cexp ((b ω : ℂ) * I)‖ ∂P ≤ ‖a - b‖ := by
  refine le_trans (integral_mono_ae ?_ (Lp.memLp (a - b) |>.integrable (by norm_num)).norm ?_)
    (integral_norm_le_norm_L2_cond (a - b))
  · exact Integrable.mono' (integrable_const (2 : ℝ))
      (((by fun_prop : Continuous fun x : ℝ => cexp ((x : ℂ) * I)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable a)).sub
        ((by fun_prop : Continuous fun x : ℝ => cexp ((x : ℂ) * I)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable b))).norm
      (ae_of_all _ fun ω => by
        rw [norm_norm]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        norm_num)
  · filter_upwards [Lp.coeFn_sub a b] with ω h
    rw [h, Pi.sub_apply, Real.norm_eq_abs]
    exact norm_cexp_sub_cexp_le_cond _ _

lemma integral_norm_sub_le_add_cond {f g h : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P)
    (hh : Integrable h P) : ∫ ω, ‖f ω - h ω‖ ∂P ≤ ∫ ω, ‖f ω - g ω‖ ∂P + ∫ ω, ‖g ω - h ω‖ ∂P := by
  have h1 : Integrable (fun ω => ‖f ω - g ω‖) P := (hf.sub hg).norm
  have h2 : Integrable (fun ω => ‖g ω - h ω‖) P := (hg.sub hh).norm
  rw [← integral_add h1 h2]
  exact integral_mono (hf.sub hh).norm ((hf.sub hg).norm.add (hg.sub hh).norm)
    fun ω => norm_sub_le_norm_sub_add_norm_sub (f ω) (g ω) (h ω)

/-- Each finite combination `W` of exponentials `exp(i ∑ s_k Z_k)` is an `L¹` limit of `F_n`-measurable functions
`W_n` (replace `∑ s_k Z_k` by its projection on `S_n`), as soon as `P_{S_n} Z_k → Z_k` in `L²` for each `k`. -/
lemma exists_condApprox_of_mem_charExpSpan {ι : Type*} {Z : ι → Ω → ℝ} (hZ : ∀ i, Measurable (Z i))
    (hZ2 : ∀ i, MemLp (Z i) 2 P) (S : ℕ → Submodule ℝ (Lp ℝ 2 P)) [∀ n, (S n).HasOrthogonalProjection]
    (hP : ∀ i, Tendsto (fun n => (S n).starProjection ((hZ2 i).toLp (Z i))) atTop (𝓝 ((hZ2 i).toLp (Z i))))
    (F : ℕ → MeasurableSpace Ω) (hSF : ∀ n, ∀ ξ ∈ S n, AEStronglyMeasurable[F n] (ξ : Ω → ℝ) P)
    {W : Ω → ℂ} (hW : W ∈ charExpSpan Z) :
    ∃ Wn : ℕ → Ω → ℂ, (∀ n, AEStronglyMeasurable[F n] (Wn n) P) ∧ (∀ n, Integrable (Wn n) P) ∧
      Tendsto (fun n => ∫ ω, ‖W ω - Wn n ω‖ ∂P) atTop (𝓝 0) := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨t, s⟩, rfl⟩ := hx
    set ξ : Lp ℝ 2 P := ∑ k ∈ t, s k • (hZ2 k).toLp (Z k)
    have hξ : (ξ : Ω → ℝ) =ᵐ[P] fun ω => ∑ k ∈ t, s k * Z k ω := by
      filter_upwards [coeFn_finset_sum t (fun k => s k • (hZ2 k).toLp (Z k)),
        (Filter.eventually_all_finset t).2 fun k _ => Lp.coeFn_smul (s k) ((hZ2 k).toLp (Z k)),
        (Filter.eventually_all_finset t).2 fun k _ => MemLp.coeFn_toLp (hZ2 k)] with ω h1 h2 h3
      rw [h1]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [h2 k hk, Pi.smul_apply, h3 k hk, smul_eq_mul]
    have hcont : Continuous fun x : ℝ => cexp ((x : ℂ) * I) := by fun_prop
    refine ⟨fun n ω => cexp (((S n).starProjection ξ ω : ℂ) * I), fun n => ?_, fun n => ?_, ?_⟩
    · exact hcont.comp_aestronglyMeasurable (hSF n _ ((S n).starProjection_apply_mem ξ))
    · exact (MemLp.of_bound (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) 1
        (ae_of_all _ fun ω => by simp [Complex.norm_exp_ofReal_mul_I])).integrable le_rfl
    · have hlim : Tendsto (fun n => (S n).starProjection ξ) atTop (𝓝 ξ) := by
        simp only [ξ, map_sum, map_smul]
        exact tendsto_finsetSum t fun k _ => (hP k).const_smul (s k)
      have hnorm : Tendsto (fun n => ‖ξ - (S n).starProjection ξ‖) atTop (𝓝 0) := by
        simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
      refine squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) hnorm
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_norm_cexp_sub_le_cond ξ _)
      filter_upwards [hξ] with ω hω
      simp only [charExp, hω]
  | zero =>
    refine ⟨fun _ => 0, fun n => aestronglyMeasurable_const, fun n => integrable_zero _ _ _, ?_⟩
    simp
  | add x y hx hy ihx ihy =>
    obtain ⟨A, hAm, hAi, hA⟩ := ihx
    obtain ⟨B, hBm, hBi, hB⟩ := ihy
    have hxi := integrable_of_mem_charExpSpan (P := P) hZ hx
    have hyi := integrable_of_mem_charExpSpan (P := P) hZ hy
    refine ⟨fun n => A n + B n, fun n => (hAm n).add (hBm n), fun n => (hAi n).add (hBi n), ?_⟩
    refine squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_)
      (by simpa using hA.add hB)
    have h1 : Integrable (fun ω => ‖x ω - A n ω‖) P := (hxi.sub (hAi n)).norm
    have h2 : Integrable (fun ω => ‖y ω - B n ω‖) P := (hyi.sub (hBi n)).norm
    rw [← integral_add h1 h2]
    refine integral_mono ((hxi.add hyi).sub ((hAi n).add (hBi n))).norm
      ((hxi.sub (hAi n)).norm.add (hyi.sub (hBi n)).norm) fun ω => ?_
    simp only [Pi.add_apply]
    rw [add_sub_add_comm]
    exact norm_add_le _ _
  | smul c x hx ihx =>
    obtain ⟨A, hAm, hAi, hA⟩ := ihx
    refine ⟨fun n => c • A n, fun n => (hAm n).const_smul c, fun n => (hAi n).smul c, ?_⟩
    have : Tendsto (fun n => ‖c‖ * ∫ ω, ‖x ω - A n ω‖ ∂P) atTop (𝓝 (‖c‖ * 0)) := hA.const_mul _
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub, norm_mul]

/-- **Abstract `lem:condexp`.** Let `Z_i` be real random variables in `L²(P)`, `S_n ⊆ L²(P)` closed subspaces with
`P_{S_n} Z_i → Z_i` for every `i` (e.g. `P_{S_n} → I` strongly on the closed span `H` of the `Z_i`), and `F_n`
σ-algebras for which every element of `S_n` is (a.e.) `F_n`-measurable. Then `E[V | F_n] → V` in `L¹(P)` for
every integrable `σ(Z)`-measurable `V : Ω → ℂ`. -/
theorem tendsto_integral_norm_condExp_sub_of_tendsto_proj {ι : Type*} {Z : ι → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hZ2 : ∀ i, MemLp (Z i) 2 P)
    (S : ℕ → Submodule ℝ (Lp ℝ 2 P)) [∀ n, (S n).HasOrthogonalProjection]
    (hP : ∀ i, Tendsto (fun n => (S n).starProjection ((hZ2 i).toLp (Z i))) atTop (𝓝 ((hZ2 i).toLp (Z i))))
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ n, F n ≤ mΩ)
    (hSF : ∀ n, ∀ ξ ∈ S n, AEStronglyMeasurable[F n] (ξ : Ω → ℝ) P)
    (V : Ω → ℂ) (hV : Integrable V P) (hVm : AEStronglyMeasurable[sigmaOfFamily Z] V P) :
    Tendsto (fun n => ∫ ω, ‖(P[V | F n]) ω - V ω‖ ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, hVW⟩ := exists_mem_charExpSpan_integral_norm_sub_lt hZ V hV hVm (ε := ε / 4) (by positivity)
  have hWi := integrable_of_mem_charExpSpan (P := P) hZ hW
  obtain ⟨Wn, hWnm, hWni, hWn⟩ := exists_condApprox_of_mem_charExpSpan hZ hZ2 S hP F hSF hW
  filter_upwards [(tendsto_order.1 hWn).2 (ε / 4) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
  have hVn : ∫ ω, ‖V ω - Wn n ω‖ ∂P < ε / 2 := by
    have := integral_norm_sub_le_add_cond hV hWi (hWni n)
    linarith
  have hae : (fun ω => (P[V | F n]) ω - V ω) =ᵐ[P]
      fun ω => (P[fun ω => V ω - Wn n ω | F n]) ω + (Wn n ω - V ω) := by
    filter_upwards [condExp_sub (m := F n) hV (hWni n),
      condExp_of_aestronglyMeasurable' (hF n) (hWnm n) (hWni n)] with ω h1 h2
    have h1' : (P[fun ω => V ω - Wn n ω | F n]) ω = (P[V | F n]) ω - (P[Wn n | F n]) ω := by
      exact h1
    rw [h1', h2]
    ring
  calc ∫ ω, ‖(P[V | F n]) ω - V ω‖ ∂P
      = ∫ ω, ‖(P[fun ω => V ω - Wn n ω | F n]) ω + (Wn n ω - V ω)‖ ∂P :=
        integral_congr_ae (hae.mono fun ω h => by simp only at h ⊢; rw [h])
    _ ≤ ∫ ω, (‖(P[fun ω => V ω - Wn n ω | F n]) ω‖ + ‖Wn n ω - V ω‖) ∂P :=
        integral_mono (integrable_condExp.add ((hWni n).sub hV)).norm
          (integrable_condExp.norm.add ((hWni n).sub hV).norm) fun ω => norm_add_le _ _
    _ = ∫ ω, ‖(P[fun ω => V ω - Wn n ω | F n]) ω‖ ∂P + ∫ ω, ‖Wn n ω - V ω‖ ∂P :=
        integral_add integrable_condExp.norm ((hWni n).sub hV).norm
    _ ≤ ∫ ω, ‖V ω - Wn n ω‖ ∂P + ∫ ω, ‖V ω - Wn n ω‖ ∂P := by
        exact add_le_add (integral_norm_condExp_le _)
          (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => norm_sub_rev _ _)))
    _ < ε := by linarith

/-- `lem:condexp` with the hypothesis of the paper: `P_{S_n} → I` strongly on a subspace `H ⊆ L²(P)` containing
the `Z_i`. -/
theorem tendsto_integral_norm_condExp_sub_of_tendsto_proj_on {ι : Type*} {Z : ι → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hZ2 : ∀ i, MemLp (Z i) 2 P) (H : Submodule ℝ (Lp ℝ 2 P))
    (hZH : ∀ i, (hZ2 i).toLp (Z i) ∈ H)
    (S : ℕ → Submodule ℝ (Lp ℝ 2 P)) [∀ n, (S n).HasOrthogonalProjection]
    (hP : ∀ ξ ∈ H, Tendsto (fun n => (S n).starProjection ξ) atTop (𝓝 ξ))
    (F : ℕ → MeasurableSpace Ω) (hF : ∀ n, F n ≤ mΩ)
    (hSF : ∀ n, ∀ ξ ∈ S n, AEStronglyMeasurable[F n] (ξ : Ω → ℝ) P)
    (V : Ω → ℂ) (hV : Integrable V P) (hVm : AEStronglyMeasurable[sigmaOfFamily Z] V P) :
    Tendsto (fun n => ∫ ω, ‖(P[V | F n]) ω - V ω‖ ∂P) atTop (𝓝 0) :=
  tendsto_integral_norm_condExp_sub_of_tendsto_proj hZ hZ2 S (fun i => hP _ (hZH i)) F hF hSF V hV hVm

end CondExp

/-! ### Gaussian conditioning -/

section GaussianConditioning

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma covariance_congr_right_cond {X Y Y' : Ω → ℝ} (h : Y =ᵐ[P] Y') : cov[X, Y; P] = cov[X, Y'; P] := by
  unfold covariance
  rw [integral_congr_ae h]
  exact integral_congr_ae (h.mono fun ω hω => by simp only [hω])

lemma comap_pi_eq_sigmaOfFamily {κ : Type*} (W : κ → Ω → ℝ) :
    MeasurableSpace.comap (fun ω j => W j ω) MeasurableSpace.pi = sigmaOfFamily W := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- **Gaussian conditioning.** Let `H ⊆ L²(P)` be a subspace of centered Gaussian variables, `W_1, …, W_m` random
variables with classes in `H`, `S = span{W_j}` (finite-dimensional) and `ξ ∈ H`. Then `ξ - P_S ξ` is independent of
`σ(W)` and `E[e^{iξ} | σ(W)] = exp(i P_S ξ - ½‖ξ - P_S ξ‖²)` a.e. -/
theorem condExp_cexp_eq_of_isCenteredGaussianL2 (H : Submodule ℝ (Lp ℝ 2 P))
    (hH : ∀ X ∈ H, IsCenteredGaussianL2 X) {κ : Type*} [Fintype κ] {W : κ → Ω → ℝ}
    (hWm : ∀ j, Measurable (W j)) (hW2 : ∀ j, MemLp (W j) 2 P) (hWH : ∀ j, (hW2 j).toLp (W j) ∈ H)
    (S : Submodule ℝ (Lp ℝ 2 P)) [S.HasOrthogonalProjection]
    (hS : S = Submodule.span ℝ (Set.range fun j => (hW2 j).toLp (W j)))
    {ξ : Lp ℝ 2 P} (hξ : ξ ∈ H) :
    P[fun ω => cexp ((ξ ω : ℂ) * I) | sigmaOfFamily W] =ᵐ[P]
      fun ω => cexp (((S.starProjection ξ) ω : ℂ) * I - ((‖ξ - S.starProjection ξ‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  classical
  have hm := sigmaOfFamily_le hWm
  set Pξ := S.starProjection ξ
  set r : Lp ℝ 2 P := ξ - Pξ
  have hSH : S ≤ H := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hWH j
  have hWS : ∀ j, (hW2 j).toLp (W j) ∈ S := fun j => by
    rw [hS]; exact Submodule.subset_span ⟨j, rfl⟩
  have hr : r ∈ H := H.sub_mem hξ (hSH (S.starProjection_apply_mem ξ))
  have hrperp : r ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
  -- `σ(W)`-measurability of the elements of `S`
  have hSm : ∀ x ∈ S, AEStronglyMeasurable[sigmaOfFamily W] (x : Ω → ℝ) P := by
    have : S ≤ lpMeas ℝ ℝ (sigmaOfFamily W) 2 P := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
      exact (measurable_sigmaOfFamily W j).stronglyMeasurable.aestronglyMeasurable.congr
        (MemLp.coeFn_toLp _).symm
    exact fun x hx => mem_lpMeas_iff_aestronglyMeasurable.1 (this hx)
  -- joint Gaussianity of `(r, W)`
  set Zf : Option κ → Lp ℝ 2 P := fun o => o.elim r fun j => (hW2 j).toLp (W j)
  have hZf : ∀ o, Zf o ∈ H := fun o => by cases o <;> simp [Zf, hr, hWH]
  have hG := hasGaussianLaw_pi_of_forall_mem H hH Zf hZf
  set L : (Option κ → ℝ) →L[ℝ] (Unit → ℝ) × (κ → ℝ) :=
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj none).prod
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (some j))
  have hG' : HasGaussianLaw (fun ω => ((fun _ : Unit => (r : Ω → ℝ) ω), fun j => W j ω)) P := by
    refine (hG.map L).congr ?_
    filter_upwards [ae_all_iff.2 fun j => MemLp.coeFn_toLp (hW2 j)] with ω hω
    simp only [Function.comp_apply, L, ContinuousLinearMap.prod_apply, Zf, Option.elim]
    ext j
    · rfl
    · exact hω j
  have hind : IndepFun (fun ω (_ : Unit) => (r : Ω → ℝ) ω) (fun ω j => W j ω) P := by
    refine HasGaussianLaw.indepFun_of_covariance_eval (X := fun (_ : Unit) => (r : Ω → ℝ)) hG' fun _ j => ?_
    rw [covariance_congr_right_cond (MemLp.coeFn_toLp (hW2 j)).symm,
      covariance_eq_inner (hH r hr) (hH _ (hWH j))]
    exact Submodule.inner_left_of_mem_orthogonal (hWS j) hrperp
  have hind' : IndepFun (r : Ω → ℝ) (fun ω j => W j ω) P :=
    hind.comp (measurable_pi_apply ()) measurable_id
  have hindσ : Indep (MeasurableSpace.comap (r : Ω → ℝ) inferInstance) (sigmaOfFamily W) P := by
    rw [← comap_pi_eq_sigmaOfFamily]
    exact (IndepFun_iff_Indep _ _ _).1 hind'
  -- the conditional expectation
  have hcont : Continuous fun x : ℝ => cexp ((x : ℂ) * I) := by fun_prop
  have hrm : Measurable (r : Ω → ℝ) := (Lp.stronglyMeasurable r).measurable
  have hbdd : ∀ (u : Ω → ℝ), AEStronglyMeasurable u P → Integrable (fun ω => cexp ((u ω : ℂ) * I)) P :=
    fun u hu => (MemLp.of_bound (hcont.comp_aestronglyMeasurable hu) 1
      (ae_of_all _ fun ω => by simp [Complex.norm_exp_ofReal_mul_I])).integrable le_rfl
  have hsplit : (fun ω => cexp ((ξ ω : ℂ) * I)) =ᵐ[P]
      fun ω => (ContinuousLinearMap.mul ℝ ℂ) (cexp ((Pξ ω : ℂ) * I)) (cexp ((r ω : ℂ) * I)) := by
    filter_upwards [Lp.coeFn_sub ξ Pξ] with ω hω
    rw [ContinuousLinearMap.mul_apply', ← Complex.exp_add, hω, Pi.sub_apply]
    congr 1
    push_cast
    ring
  have hPξm : AEStronglyMeasurable[sigmaOfFamily W] (fun ω => cexp ((Pξ ω : ℂ) * I)) P :=
    hcont.comp_aestronglyMeasurable (hSm _ (S.starProjection_apply_mem ξ))
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hPξm
    ((hbdd _ (Lp.aestronglyMeasurable ξ)).congr hsplit) (hbdd _ (Lp.aestronglyMeasurable r))
  have hindep := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap (r : Ω → ℝ) inferInstance)
    (m₂ := sigmaOfFamily W) (f := fun ω => cexp ((r ω : ℂ) * I)) hrm.comap_le hm
    (hcont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable hindσ
  have hchar : ∫ ω, cexp ((r ω : ℂ) * I) ∂P = cexp (-((‖r‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    have h1 := charFun_map_Lp r 1
    rw [hH r hr, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)] at h1
    simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h1
    rw [← h1]
    push_cast
    ring_nf
  filter_upwards [condExp_congr_ae (m := sigmaOfFamily W) hsplit, hpull, hindep] with ω h1 h2 h3
  rw [h1, h2, h3, ContinuousLinearMap.mul_apply', hchar, ← Complex.exp_add]
  congr 1

end GaussianConditioning

end GaussianLean
