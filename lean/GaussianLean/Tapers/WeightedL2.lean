import GaussianLean.Tapers.CloseCoefficients
import GaussianLean.Tapers.BandLemmas

/-!
# The weighted space `L²(g dμ)` and the test vectors `q_k`, `p_k` in it

General part (`GaussianLean.WeightedL2`): `L²(g dμ)` realised as Mathlib's `Lp ℂ 2 (μ.withDensity (ofReal ∘ g))`
(`wμ`), the class `vec g F` of a function (zero outside `L²(g)`), and

* `memLp_of_bound`: bounded measurable functions lie in `L²(g)` when `g` is integrable;
* `inner_vec`: `⟪[F₁], [F₂]⟫ = ∫ g conj(F₁) F₂ dμ`;
* `ofReal_norm_sq`: `‖v‖² = ∫⁻ g |φ|² dμ` for any a.e. representative `φ` of `v`;
* `coeFn_finset_sum`: finite sums in `Lp` are computed pointwise a.e.

Taper part (`GaussianLean.Taper`): `q_k = 𝓕χ(· - k)` (`qVec`) and `p_k = 𝓜(χe^{-i⟨k,·⟩})` (`pVec`) as elements of
`L²(g)`, with `⟪q_k, q_l⟫ = qinner g (𝓕χ) k l` (`inner_qVec`) and the realisation of the synthesis norm
`‖∑ c_i r_i (p_{k_i} - q_{k_i})‖²_g = ∫⁻ g |∑ c_i r_i (𝓜 - 𝓕)(χe^{-i⟨k_i,·⟩})|²` (`ofReal_norm_sq_sum_pq`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GaussianLean.WeightedL2

variable {α : Type*} [MeasurableSpace α]

/-- The measure `g dμ` (with `g` truncated at `0`). -/
def wμ (μ : Measure α) (g : α → ℝ) : Measure α := μ.withDensity fun x => ENNReal.ofReal (g x)

variable {μ : Measure α}

/-- The class of `F` in `L²(g dμ)`, and `0` if `F ∉ L²(g dμ)`. -/
def vec (μ : Measure α) (g : α → ℝ) (F : α → ℂ) : Lp ℂ 2 (wμ μ g) :=
  open scoped Classical in if h : MemLp F 2 (wμ μ g) then h.toLp F else 0

lemma vec_eq {g : α → ℝ} {F : α → ℂ} (h : MemLp F 2 (wμ μ g)) : vec μ g F = h.toLp F := by
  classical
  rw [vec]; exact dite_eq_left_of_eq_true (eq_true h)

lemma coeFn_vec {g : α → ℝ} {F : α → ℂ} (h : MemLp F 2 (wμ μ g)) : ⇑(vec μ g F) =ᵐ[wμ μ g] F := by
  rw [vec_eq h]; exact h.coeFn_toLp

lemma wμ_ac (g : α → ℝ) : wμ μ g ≪ μ := withDensity_absolutelyContinuous μ _

/-- Bounded measurable functions are in `L²(g dμ)` for integrable `g`. -/
lemma memLp_of_bound {g : α → ℝ} (hg : Integrable g μ) {F : α → ℂ} (hF : AEStronglyMeasurable F μ) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) : MemLp F 2 (wμ μ g) := by
  have : IsFiniteMeasure (wμ μ g) := isFiniteMeasure_withDensity_ofReal hg.2
  exact (memLp_top_of_bound (hF.mono_ac (wμ_ac g)) C (Filter.Eventually.of_forall hC)).mono_exponent le_top

/-- **Inner product in `L²(g dμ)`**: `⟪[F₁], [F₂]⟫ = ∫ g conj(F₁) F₂ dμ`. -/
theorem inner_vec {g : α → ℝ} (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {F₁ F₂ : α → ℂ}
    (h₁ : MemLp F₁ 2 (wμ μ g)) (h₂ : MemLp F₂ 2 (wμ μ g)) :
    ⟪vec μ g F₁, vec μ g F₂⟫_ℂ = ∫ x, ((g x : ℝ) : ℂ) * (conj (F₁ x) * F₂ x) ∂μ := by
  rw [L2.inner_def]
  have hae : (fun x => ⟪vec μ g F₁ x, vec μ g F₂ x⟫_ℂ) =ᵐ[wμ μ g] fun x => conj (F₁ x) * F₂ x := by
    filter_upwards [coeFn_vec h₁, coeFn_vec h₂] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, wμ, integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hg0 x), Complex.real_smul]

/-- **Norm in `L²(g dμ)`**: `‖v‖² = ∫⁻ g |φ|² dμ` for an a.e. representative `φ` of `v`. -/
theorem ofReal_norm_sq {g : α → ℝ} (hg : Measurable g) (v : Lp ℂ 2 (wμ μ g)) {φ : α → ℂ}
    (hv : ⇑v =ᵐ[wμ μ g] φ) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (g x) * ‖φ x‖ₑ ^ 2 ∂μ := by
  have hlt := Lp.eLpNorm_lt_top v
  rw [eLpNorm_congr_ae hv] at hlt
  rw [Lp.norm_def, eLpNorm_congr_ae hv, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal (by
    exact ENNReal.pow_ne_top hlt.ne), eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    ((Lp.aestronglyMeasurable v).congr hv)]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rw [wμ, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hg.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- Finite sums in `Lp` are computed pointwise almost everywhere. -/
lemma coeFn_finset_sum {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {ν : Measure α} {ι : Type*}
    (s : Finset ι) (f : ι → Lp E p ν) : ⇑(∑ i ∈ s, f i) =ᵐ[ν] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E p ν
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

end GaussianLean.WeightedL2

namespace GaussianLean.Taper

open GaussianLean.WeightedL2

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `q_k = 𝓕χ(· - k)` in `L²(g)`. -/
def qVec (g χ : E → ℝ) (k : E) : Lp ℂ 2 (wμ volume g) := vec volume g fun ω => angFT (cplx χ) (ω - k)

/-- `p_k = 𝓜(χe^{-i⟨k,·⟩})` in `L²(g)`. -/
def pVec {ι : Type*} [Fintype ι] (g χ : E → ℝ) (t : ι → E) (u : ι → E → ℝ) (k : E) : Lp ℂ 2 (wμ volume g) :=
  vec volume g (lprM t u (modul k (cplx χ)))

lemma norm_lprM_le {ι : Type*} [Fintype ι] (t : ι → E) (u : ι → E → ℝ) (G : E → ℂ) (ω : E) :
    ‖lprM t u G ω‖ ≤ ∑ j, ‖lprCoef u G j‖ := by
  unfold lprM
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma memLp_q {g χ : E → ℝ} (hg : Integrable g) (hχ : IsTaper χ) (k : E) :
    MemLp (fun ω => angFT (cplx χ) (ω - k)) 2 (wμ volume g) := by
  obtain ⟨C, -, hC⟩ := hχ.cplx.decay 0
  refine memLp_of_bound hg (hχ.cplx.continuous_angFT.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (C := C) fun ω => ?_
  simpa using hC (ω - k)

lemma memLp_p {ι : Type*} [Fintype ι] {g : E → ℝ} (hg : Integrable g) (χ : E → ℝ) (t : ι → E) (u : ι → E → ℝ)
    (k : E) : MemLp (lprM t u (modul k (cplx χ))) 2 (wμ volume g) :=
  memLp_of_bound hg (continuous_lprM t u _).aestronglyMeasurable (norm_lprM_le t u _)

/-- **`⟪q_k, q_l⟫_{L²(g)} = qinner g (𝓕χ) k l`**. -/
theorem inner_qVec {g χ : E → ℝ} (hgm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hg : Integrable g)
    (hχ : IsTaper χ) (k l : E) : ⟪qVec g χ k, qVec g χ l⟫_ℂ = qinner g (angFT (cplx χ)) k l :=
  inner_vec hgm hg0 (memLp_q hg hχ k) (memLp_q hg hχ l)

/-- **Realisation of the synthesis norm in `L²(g)`**: for frequencies `k_i` and coefficients `c_i r_i`,
`‖∑ c_i r_i (p_{k_i} - q_{k_i})‖² = ∫⁻ g |∑ c_i r_i (𝓜 - 𝓕)(χe^{-i⟨k_i,·⟩})|²`. -/
theorem ofReal_norm_sq_sum_pq {ι : Type*} [Fintype ι] {g χ : E → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hχ : IsTaper χ) (t : ι → E) (u : ι → E → ℝ) {κ : Type*} [Fintype κ] (k : κ → E) (r c : κ → ℂ) :
    ENNReal.ofReal (‖∑ i, c i • (r i • (pVec g χ t u (k i) - qVec g χ (k i)))‖ ^ 2) =
      ∫⁻ ω, ENNReal.ofReal (g ω) * ‖∑ i, c i * r i *
        (lprM t u (modul (k i) (cplx χ)) ω - angFT (modul (k i) (cplx χ)) ω)‖ₑ ^ 2 := by
  refine ofReal_norm_sq hgm _ ?_
  have hi : ∀ i, ⇑(c i • (r i • (pVec g χ t u (k i) - qVec g χ (k i)))) =ᵐ[wμ volume g]
      fun ω => c i * r i * (lprM t u (modul (k i) (cplx χ)) ω - angFT (modul (k i) (cplx χ)) ω) := by
    intro i
    filter_upwards [Lp.coeFn_smul (c i) (r i • (pVec g χ t u (k i) - qVec g χ (k i))),
      Lp.coeFn_smul (r i) (pVec g χ t u (k i) - qVec g χ (k i)),
      Lp.coeFn_sub (pVec g χ t u (k i)) (qVec g χ (k i)),
      coeFn_vec (memLp_p hg χ t u (k i)), coeFn_vec (memLp_q hg hχ (k i))] with ω h1 h2 h3 h4 h5
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, h3, Pi.sub_apply]
    simp only [pVec, qVec] at h4 h5 ⊢
    rw [h4, h5, angFT_modul, mul_assoc]
  filter_upwards [coeFn_finset_sum Finset.univ
    (fun i => c i • (r i • (pVec g χ t u (k i) - qVec g χ (k i)))), ae_all_iff.2 hi] with ω h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i _ => h2 i

/-- Densities with an integrable power upper bound `g ≤ C(1+|ω|)^{-s}`, `s > d`, are integrable. -/
lemma integrable_of_power_le {g : E → ℝ} (hgm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) {C s : ℝ} (hs : (d : ℝ) < s)
    (hgu : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) : Integrable g := by
  refine ((integrable_one_add_norm (r := s) (by simpa using hs)).const_mul C).mono'
    hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (hg0 ω)]; exact hgu ω

/-- Extension by zero of a coefficient vector on `S`. -/
def extS (S : Finset (Fin d → ℤ)) (c : S → ℂ) : (Fin d → ℤ) → ℂ := fun n => if h : n ∈ S then c ⟨n, h⟩ else 0

lemma sum_extS_sq (S : Finset (Fin d → ℤ)) (c : S → ℂ) :
    ∑ n ∈ S, ‖extS S c n‖ ^ 2 = ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [extS]

/-- **Synthesis bound from a weighted integral bound** (the form of `gd-lem:close`(b), `lem:quclose`(b)): if
`∫⁻ g |∑_{n∈S} (c_n/‖q_n‖)(𝓜 - 𝓕)(χe^{-i⟨k_n,·⟩})|² ≤ A ∑|c_n|²` for all `c` (`k_n = (2π/L)n`), then in `L²(g)`
`‖∑ c_n (p_{k_n} - q_{k_n})/‖q_{k_n}‖‖ ≤ √A |c|`. -/
theorem synth_le_of_lintegral {ι : Type*} [Fintype ι] {g χ : E → ℝ} (hgm : Measurable g) (hg : Integrable g)
    (hχ : IsTaper χ) (t : ι → E) (u : ι → E → ℝ) (L : ℝ) (S : Finset (Fin d → ℤ)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (g ω) * ‖∑ n ∈ S, tvCoef g χ L c n *
        (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2 ≤
      ENNReal.ofReal (A * ∑ n ∈ S, ‖c n‖ ^ 2)) (c : S → ℂ) :
    ‖∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (lat L n)) : ℝ) : ℂ) •
        (pVec g χ t u (lat L n) - qVec g χ (lat L n)))‖ ≤
      Real.sqrt A * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
  have h1 := ofReal_norm_sq_sum_pq hgm hg hχ t u (fun n : S => lat L n)
    (fun n => ((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (lat L n)) : ℝ) : ℂ)) c
  have e : ∀ ω, ∑ n ∈ S, tvCoef g χ L (extS S c) n *
        (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω) =
      ∑ n : S, c n * ((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (lat L n)) : ℝ) : ℂ) *
        (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω) := by
    intro ω
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [tvCoef, extS, n.2, dite_true, Subtype.coe_eta]
    push_cast; ring
  have h2 := (h1.trans (lintegral_congr fun ω => by rw [e ω])).le.trans (h (extS S c))
  rw [sum_extS_sq] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  calc _ = Real.sqrt (‖∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (lat L n)) : ℝ) : ℂ) •
        (pVec g χ t u (lat L n) - qVec g χ (lat L n)))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (A * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ ^ 2) := Real.sqrt_le_sqrt h3
    _ = _ := by rw [Real.sqrt_mul hA, Real.sqrt_sq (norm_nonneg _)]

open scoped Pointwise in
/-- The reflection `S ≃ -S`, `n ↦ -n`. -/
def negS (S : Finset (Fin d → ℤ)) : S ≃ ↥(-S) :=
  Equiv.subtypeEquiv (Equiv.neg _) fun n => by simp

open scoped Pointwise in
/-- **The reflected synthesis bound**: the hypothesis of `synth_le_of_lintegral` on `-S` gives the bound at the
reflected frequencies `-k_n`, `n ∈ S`. -/
theorem synth_le_of_lintegral_neg {ι : Type*} [Fintype ι] {g χ : E → ℝ} (hgm : Measurable g)
    (hg : Integrable g) (hχ : IsTaper χ) (t : ι → E) (u : ι → E → ℝ) (L : ℝ) (S : Finset (Fin d → ℤ)) {A : ℝ}
    (hA : 0 ≤ A)
    (h : ∀ c : (Fin d → ℤ) → ℂ, ∫⁻ ω, ENNReal.ofReal (g ω) * ‖∑ n ∈ -S, tvCoef g χ L c n *
        (lprM t u (modul (lat L n) (cplx χ)) ω - angFT (modul (lat L n) (cplx χ)) ω)‖ₑ ^ 2 ≤
      ENNReal.ofReal (A * ∑ n ∈ -S, ‖c n‖ ^ 2)) (c : S → ℂ) :
    ‖∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (-lat L n)) : ℝ) : ℂ) •
        (pVec g χ t u (-lat L n) - qVec g χ (-lat L n)))‖ ≤
      Real.sqrt A * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
  have h1 := synth_le_of_lintegral hgm hg hχ t u L (-S) hA h (c ∘ (negS S).symm)
  have e1 : ∑ n, c n • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (-lat L n)) : ℝ) : ℂ) •
        (pVec g χ t u (-lat L n) - qVec g χ (-lat L n))) =
      ∑ m : ↥(-S), (c ∘ (negS S).symm) m • (((1 / Real.sqrt (qnorm g (angFT (cplx χ)) (lat L m)) : ℝ) : ℂ) •
        (pVec g χ t u (lat L m) - qVec g χ (lat L m))) := by
    refine Fintype.sum_equiv (negS S) _ _ fun n => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simp [negS, lat_neg]
  have e2 : ‖(WithLp.toLp 2 (c ∘ (negS S).symm) : EuclideanSpace ℂ ↥(-S))‖ =
      ‖(WithLp.toLp 2 c : EuclideanSpace ℂ S)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact (Fintype.sum_equiv (negS S) _ _ fun n => by simp).symm
  rw [e1]; rw [e2] at h1; exact h1

end GaussianLean.Taper
