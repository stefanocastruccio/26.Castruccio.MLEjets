import Mathlib

/-!
# Poisson summation in `ℝ^d` I: periodization and the torus (route 4 library)

General library (namespace `GaussianLean.Poisson`, no paper notation). Ambient space `ι → ℝ` with `ι` a finite type
(so `ℝ^d` with `d = card ι`, Lebesgue measure `volume = Measure.pi`), integer lattice `ℤ^ι` embedded by `zvec`.

* `pairing ξ x = ∑ᵢ ξᵢ xᵢ`, `piFT f ξ = ∫ e^{-2πi⟨ξ,x⟩} f(x) dx` (Fourier transform, `2π` in the exponent),
  `expn n x = e^{2πi⟨n,x⟩}`.
* The lattice `ℤ^ι` as the additive subgroup `span ℤ (range (Pi.basisFun ℝ ι))` of `ι → ℝ` (`latEquiv`), whose
  fundamental domain `[0,1)^ι` is given by Mathlib's `ZSpan.isAddFundamentalDomain'`.
* **Periodization** (`periodize`): for a continuous `f` whose translates are summable in sup norm on every compact
  (`LocSummable f`), `Pf(x) = ∑_{m∈ℤ^ι} f(x+m)` is continuous and `ℤ^ι`-periodic, and descends to a continuous function on
  the torus `UnitAddTorus ι = (ℝ/ℤ)^ι` (`torusPer`).
* **Fourier coefficients** (`mFourierCoeff_torusPer`): the `n`-th Fourier coefficient of the periodization is
  `piFT f n` (unfolding of the integral over the cube into the integral over `ℝ^ι`).
* **Poisson summation** (`tsum_eq_tsum_piFT`): if moreover `∑_n |piFT f n| < ∞`, then for every `x`,
  `∑_{m∈ℤ^ι} f(x+m) = ∑_{n∈ℤ^ι} piFT f n · e^{2πi⟨n,x⟩}`; in particular (`x = 0`) `∑ f(m) = ∑ piFT f n`.

Mathlib provides the one-dimensional case (`Real.tsum_eq_tsum_fourier`), the multivariate Fourier series on
`UnitAddTorus` with uniform convergence when the coefficients are summable (`hasSum_mFourier_series_of_summable`) and
fundamental domains of lattices; the proof follows Mathlib's one-dimensional proof.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.Poisson
open MeasureTheory Complex Set TopologicalSpace
open scoped Real
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- An integer vector as a real vector. -/
def zvec (m : ι → ℤ) : ι → ℝ := fun i => (m i : ℝ)

@[simp] lemma zvec_apply (m : ι → ℤ) (i : ι) : zvec m i = (m i : ℝ) := rfl

lemma zvec_add (m k : ι → ℤ) : zvec (m + k) = zvec m + zvec k := by
  ext i; simp

lemma zvec_neg (m : ι → ℤ) : zvec (-m) = -zvec m := by
  ext i; simp

lemma zvec_injective : Function.Injective (zvec (ι := ι)) := by
  intro m k h; ext i
  have := congrFun h i
  simp only [zvec_apply, Int.cast_inj] at this
  exact this

/-- The pairing `⟨ξ, x⟩ = ∑ᵢ ξᵢ xᵢ` on `ι → ℝ`. -/
def pairing (ξ x : ι → ℝ) : ℝ := ∑ i, ξ i * x i

lemma pairing_add_right (ξ x y : ι → ℝ) : pairing ξ (x + y) = pairing ξ x + pairing ξ y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

lemma pairing_neg_left (ξ x : ι → ℝ) : pairing (-ξ) x = -pairing ξ x := by
  simp [pairing, Finset.sum_neg_distrib]

lemma pairing_comm (ξ x : ι → ℝ) : pairing ξ x = pairing x ξ := by
  simp [pairing, mul_comm]

lemma continuous_pairing (ξ : ι → ℝ) : Continuous (pairing ξ) := by
  unfold pairing; fun_prop

/-- The exponential `e_n(x) = e^{2πi⟨n,x⟩}`, `n ∈ ℤ^ι`. -/
def expn (n : ι → ℤ) (x : ι → ℝ) : ℂ := Complex.exp (2 * π * (pairing (zvec n) x : ℝ) * I)

lemma norm_expn (n : ι → ℤ) (x : ι → ℝ) : ‖expn n x‖ = 1 := by
  unfold expn
  rw [Complex.norm_exp]; simp

lemma continuous_expn (n : ι → ℤ) : Continuous (expn n) := by
  unfold expn
  have := continuous_pairing (zvec n)
  fun_prop

lemma expn_add (n : ι → ℤ) (x y : ι → ℝ) : expn n (x + y) = expn n x * expn n y := by
  unfold expn
  rw [← Complex.exp_add, pairing_add_right]; push_cast; ring_nf

lemma expn_zvec (n m : ι → ℤ) : expn n (zvec m) = 1 := by
  unfold expn
  have : pairing (zvec n) (zvec m) = ((∑ i, n i * m i : ℤ) : ℝ) := by
    simp [pairing]
  rw [this]
  convert Complex.exp_int_mul_two_pi_mul_I (∑ i, n i * m i) using 2
  push_cast; ring

lemma expn_add_zvec (n m : ι → ℤ) (x : ι → ℝ) : expn n (zvec m + x) = expn n x := by
  rw [expn_add, expn_zvec, one_mul]

/-- Fourier transform on `ι → ℝ`, `piFT f ξ = ∫ e^{-2πi⟨ξ,x⟩} f(x) dx`. -/
def piFT (f : (ι → ℝ) → ℂ) (ξ : ι → ℝ) : ℂ :=
  ∫ x, Complex.exp (-(2 * π * (pairing ξ x : ℝ) * I)) * f x

lemma expn_neg_eq (n : ι → ℤ) (x : ι → ℝ) :
    expn (-n) x = Complex.exp (-(2 * π * (pairing (zvec n) x : ℝ) * I)) := by
  unfold expn
  rw [zvec_neg, pairing_neg_left]; push_cast; ring_nf

/-! ### The lattice as a subgroup -/

/-- The lattice `ℤ^ι ⊂ ℝ^ι` as an additive subgroup. -/
abbrev Lat (ι : Type*) [Fintype ι] : AddSubgroup (ι → ℝ) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))).toAddSubgroup

lemma zvec_mem (m : ι → ℤ) : zvec m ∈ Lat ι := by
  show zvec m ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  rw [Module.Basis.mem_span_iff_repr_mem]
  intro i
  rw [Pi.basisFun_repr]
  exact ⟨m i, by simp⟩

/-- `ℤ^ι ≃ Lat ι`. -/
def latEquiv : (ι → ℤ) ≃ Lat ι :=
  Equiv.ofBijective (fun m => ⟨zvec m, zvec_mem m⟩) (by
    constructor
    · intro m k h
      exact zvec_injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      have hx' : x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := hx
      rw [Module.Basis.mem_span_iff_repr_mem] at hx'
      choose m hm using hx'
      refine ⟨m, Subtype.ext ?_⟩
      ext i
      have := hm i
      simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at this
      simpa using this)

@[simp] lemma latEquiv_coe (m : ι → ℤ) : ((latEquiv m : Lat ι) : ι → ℝ) = zvec m := rfl

instance : Countable (Lat ι) := (latEquiv (ι := ι)).symm.injective.countable

/-- The unit cube `[0,1]^ι`. -/
abbrev cube01 (ι : Type*) [Fintype ι] : Set (ι → ℝ) := Set.Icc 0 1

lemma isCompact_cube01 : IsCompact (cube01 ι) := isCompact_Icc

lemma volume_cube01 : volume (cube01 ι) = 1 := by
  rw [Real.volume_Icc_pi]; simp

lemma fundamentalDomain_ae_eq :
    ZSpan.fundamentalDomain (Pi.basisFun ℝ ι) =ᵐ[volume] cube01 ι := by
  rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : ι → ℝ)) (g := 1)

/-- **Unfolding** a lattice-periodic integrand: for an integrable `g`,
`∫ g = ∑_{m ∈ ℤ^ι} ∫_{[0,1]^ι} g(x + m) dx`. -/
theorem integral_eq_tsum_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ι → ℝ) → E) (hg : Integrable g) :
    ∫ x, g x = ∑' m : ι → ℤ, ∫ x in cube01 ι, g (zvec m + x) := by
  have h := (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ ι) volume).integral_eq_tsum'' g hg
  rw [h, ← (latEquiv (ι := ι)).tsum_eq]
  congr 1; ext m
  rw [setIntegral_congr_set fundamentalDomain_ae_eq]
  rfl

theorem lintegral_eq_tsum_cube (g : (ι → ℝ) → ENNReal) :
    ∫⁻ x, g x = ∑' m : ι → ℤ, ∫⁻ x in cube01 ι, g (zvec m + x) := by
  have h := (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ ι) volume).lintegral_eq_tsum'' g
  rw [h, ← (latEquiv (ι := ι)).tsum_eq]
  congr 1; ext m
  rw [setLIntegral_congr fundamentalDomain_ae_eq]
  rfl

/-! ### Periodization -/

/-- Translate of a continuous function by a lattice vector, `x ↦ f(x + m)`. -/
def transl (f : C(ι → ℝ, ℂ)) (m : ι → ℤ) : C(ι → ℝ, ℂ) :=
  f.comp (ContinuousMap.addRight (zvec m))

@[simp] lemma transl_apply (f : C(ι → ℝ, ℂ)) (m : ι → ℤ) (x : ι → ℝ) :
    transl f m x = f (x + zvec m) := rfl

/-- Translates summable in sup norm on every compact (Mathlib's hypothesis in `Real.tsum_eq_tsum_fourier`). -/
def LocSummable (f : C(ι → ℝ, ℂ)) : Prop :=
  ∀ K : Compacts (ι → ℝ), Summable fun m : ι → ℤ => ‖(transl f m).restrict K‖

/-- The periodization `Pf = ∑_m f(· + m)` as a continuous function. -/
def periodize (f : C(ι → ℝ, ℂ)) : C(ι → ℝ, ℂ) := ∑' m : ι → ℤ, transl f m

lemma LocSummable.summable {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) : Summable (transl f) :=
  ContinuousMap.summable_of_locally_summable_norm hf

lemma periodize_apply {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) (x : ι → ℝ) :
    periodize f x = ∑' m : ι → ℤ, f (x + zvec m) := by
  unfold periodize
  rw [tsum_apply hf.summable]
  rfl

lemma LocSummable.summable_apply {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) (x : ι → ℝ) :
    Summable fun m : ι → ℤ => f (x + zvec m) := by
  have := (ContinuousMap.evalCLM ℂ x).summable hf.summable
  exact this

lemma periodize_add_zvec {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) (x : ι → ℝ) (k : ι → ℤ) :
    periodize f (x + zvec k) = periodize f x := by
  rw [periodize_apply hf, periodize_apply hf]
  conv_rhs => rw [← (Equiv.addLeft k).tsum_eq]
  congr 1; ext m
  simp [zvec_add, add_assoc]

/-! ### Descent to the torus -/

/-- The projection `ℝ^ι → (ℝ/ℤ)^ι`. -/
def proj (ι : Type*) [Fintype ι] : C(ι → ℝ, UnitAddTorus ι) :=
  ⟨fun x i => ((x i : ℝ) : UnitAddCircle), by
    apply continuous_pi; intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_apply i)⟩

@[simp] lemma proj_apply (x : ι → ℝ) (i : ι) : proj ι x i = ((x i : ℝ) : UnitAddCircle) := rfl

lemma isQuotientMap_proj : Topology.IsQuotientMap (proj ι) := by
  have : IsOpenQuotientMap (Pi.map fun (_ : ι) (t : ℝ) => (t : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact this.isQuotientMap

lemma coe_eq_coe_iff (a b : ℝ) : ((a : ℝ) : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ k : ℤ, b = a + k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simp at hk; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by simp; linarith⟩

lemma proj_eq_iff (x y : ι → ℝ) : proj ι x = proj ι y ↔ ∃ m : ι → ℤ, y = x + zvec m := by
  constructor
  · intro h
    have : ∀ i, ∃ k : ℤ, y i = x i + k := fun i => (coe_eq_coe_iff _ _).1 (congrFun h i)
    choose m hm using this
    exact ⟨m, funext fun i => by simp [hm i]⟩
  · rintro ⟨m, rfl⟩
    funext i
    exact (coe_eq_coe_iff _ _).2 ⟨m i, by simp⟩

/-- The periodization descended to the torus `(ℝ/ℤ)^ι`. -/
def torusPer {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) : C(UnitAddTorus ι, ℂ) :=
  isQuotientMap_proj.lift (periodize f) (by
    intro a b hab
    obtain ⟨m, rfl⟩ := (proj_eq_iff a b).1 hab
    exact (periodize_add_zvec hf a m).symm)

lemma torusPer_proj {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) (x : ι → ℝ) :
    torusPer hf (proj ι x) = periodize f x := by
  have := isQuotientMap_proj.lift_comp (periodize f) (by
    intro a b hab
    obtain ⟨m, rfl⟩ := (proj_eq_iff a b).1 hab
    exact (periodize_add_zvec hf a m).symm)
  exact ContinuousMap.congr_fun this x

lemma mFourier_proj (n : ι → ℤ) (x : ι → ℝ) : UnitAddTorus.mFourier n (proj ι x) = expn n x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, proj_apply, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]
  unfold expn pairing
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 1; ext i; simp; ring

lemma ioc_cube_ae_eq :
    {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume] cube01 ι := by
  have : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =
      Set.univ.pi fun i => Set.Ioc ((0 : ι → ℝ) i) ((1 : ι → ℝ) i) := by
    ext x; simp
  rw [this, volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc

/-- The cube as a compact set. -/
def K01 (ι : Type*) [Fintype ι] : Compacts (ι → ℝ) := ⟨cube01 ι, isCompact_cube01⟩

lemma norm_le_restrict {f : C(ι → ℝ, ℂ)} (m : ι → ℤ) {x : ι → ℝ} (hx : x ∈ cube01 ι) :
    ‖f (x + zvec m)‖ ≤ ‖(transl f m).restrict (K01 ι)‖ := by
  exact ContinuousMap.norm_coe_le_norm ((transl f m).restrict (K01 ι)) ⟨x, hx⟩

lemma LocSummable.integrable {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) : Integrable f := by
  refine ⟨f.continuous.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_eq_tsum_cube]
  set S := fun m : ι → ℤ => ‖(transl f m).restrict (K01 ι)‖
  have hS : Summable S := hf (K01 ι)
  calc ∑' m, ∫⁻ x in cube01 ι, ‖f (zvec m + x)‖ₑ ≤ ∑' m, ENNReal.ofReal (S m) := by
        refine tsum_le_tsum fun m => ?_
        calc ∫⁻ x in cube01 ι, ‖f (zvec m + x)‖ₑ ≤ ∫⁻ _ in cube01 ι, ENNReal.ofReal (S m) := by
              refine setLIntegral_mono measurable_const fun x hx => ?_
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (by rw [add_comm]; exact norm_le_restrict m hx)
          _ = ENNReal.ofReal (S m) := by
              rw [setLIntegral_const, volume_cube01, mul_one]
    _ = ENNReal.ofReal (∑' m, S m) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) hS).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Fourier coefficients of the periodization**: `ĉ_n(Pf) = piFT f n`. -/
theorem mFourierCoeff_torusPer {f : C(ι → ℝ, ℂ)} (hf : LocSummable f) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPer hf) n = piFT f (zvec n) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
  have h1 : ∀ x : ι → ℝ, (UnitAddTorus.mFourier (-n) fun i => ((x i : ℝ) : UnitAddCircle)) •
      torusPer hf (fun i => ((x i : ℝ) : UnitAddCircle)) = expn (-n) x * periodize f x := by
    intro x
    have := torusPer_proj hf x
    have h2 := mFourier_proj (-n) x
    rw [smul_eq_mul]
    exact congrArg₂ (· * ·) h2 this
  simp_rw [h1]
  rw [setIntegral_congr_set ioc_cube_ae_eq]
  -- the integrable integrand on ℝ^ι
  set g : (ι → ℝ) → ℂ := fun x => expn (-n) x * f x
  have hg : Integrable g := by
    refine hf.integrable.bdd_mul (c := 1) ((continuous_expn _).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun x => (norm_expn _ _).le
  have hpi : piFT f (zvec n) = ∫ x, g x := by
    unfold piFT; congr 1; ext x; simp only [g, expn_neg_eq]
  rw [hpi, integral_eq_tsum_cube g hg]
  have h3 : ∀ m : ι → ℤ, ∀ x, g (zvec m + x) = expn (-n) x * f (x + zvec m) := by
    intro m x; simp only [g]; rw [expn_add_zvec, add_comm]
  simp_rw [h3]
  have h4 : ∀ x, expn (-n) x * periodize f x = ∑' m : ι → ℤ, expn (-n) x * f (x + zvec m) := by
    intro x; rw [periodize_apply hf, tsum_mul_left]
  simp_rw [h4]
  refine (integral_tsum_of_summable_integral_norm (fun m => ?_) ?_).symm
  · have hc : Continuous fun x => expn (-n) x * f (x + zvec m) :=
      (continuous_expn _).mul (f.continuous.comp (continuous_id.add continuous_const))
    exact ContinuousOn.integrableOn_compact isCompact_cube01 hc.continuousOn
  · refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun x => norm_nonneg _) (fun m => ?_)
      (hf (K01 ι))
    calc ∫ x in cube01 ι, ‖expn (-n) x * f (x + zvec m)‖
        ≤ ∫ _ in cube01 ι, ‖(transl f m).restrict (K01 ι)‖ := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by rw [volume_cube01]; simp))
            measurableSet_Icc fun x hx => ?_
          · have hc : Continuous fun x => ‖expn (-n) x * f (x + zvec m)‖ :=
              ((continuous_expn _).mul (f.continuous.comp (continuous_id.add continuous_const))).norm
            exact ContinuousOn.integrableOn_compact isCompact_cube01 hc.continuousOn
          · rw [norm_mul, norm_expn, one_mul]; exact norm_le_restrict m hx
      _ = ‖(transl f m).restrict (K01 ι)‖ := by
          rw [setIntegral_const]; simp [Measure.real, volume_cube01]

/-- **Poisson summation formula on `ℝ^ι`** (general form): for a continuous `f` whose integer translates are summable
in sup norm on compacts and whose Fourier transform is summable on `ℤ^ι`,
`∑_{m∈ℤ^ι} f(x+m) = ∑_{n∈ℤ^ι} piFT f n e^{2πi⟨n,x⟩}`. -/
theorem hasSum_piFT {f : C(ι → ℝ, ℂ)} (hf : LocSummable f)
    (hF : Summable fun n : ι → ℤ => piFT f (zvec n)) (x : ι → ℝ) :
    HasSum (fun n : ι → ℤ => piFT f (zvec n) * expn n x) (∑' m : ι → ℤ, f (x + zvec m)) := by
  have hs : Summable (UnitAddTorus.mFourierCoeff (torusPer hf)) := by
    have : UnitAddTorus.mFourierCoeff (torusPer hf) = fun n => piFT f (zvec n) :=
      funext (mFourierCoeff_torusPer hf)
    rw [this]; exact hF
  have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (proj ι x)
  simp only [mFourierCoeff_torusPer hf, mFourier_proj, smul_eq_mul, torusPer_proj hf] at this
  rwa [periodize_apply hf] at this

theorem tsum_eq_tsum_piFT {f : C(ι → ℝ, ℂ)} (hf : LocSummable f)
    (hF : Summable fun n : ι → ℤ => piFT f (zvec n)) (x : ι → ℝ) :
    ∑' m : ι → ℤ, f (x + zvec m) = ∑' n : ι → ℤ, piFT f (zvec n) * expn n x :=
  (hasSum_piFT hf hF x).tsum_eq.symm

end GaussianLean.Poisson
