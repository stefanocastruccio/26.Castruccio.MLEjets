import GaussianLean.Tapers.Fourier

/-!
# Fourier tapers III: exponentials on a cube, the Laurent bound and Bessel (route 3 library)

On `ℝ^d = EuclideanSpace ℝ (Fin d)`, with the cube `Q = ∏[aᵢ, aᵢ+L]` and the dual lattice `Λ = (2π/L)ℤ^d`
(`lat L n = (2π/L) n`):

* `∫_Q e^{-i⟨m,x⟩} dx = L^d 1{m=0}` for `m ∈ Λ` (`integral_cube_emi`), by Fubini and the one-dimensional period
  integral; the exponentials are orthogonal in `L²(Q)` (`inner_Ecube`);
* Pythagoras `∫_Q |∑ c_n e^{-i⟨(2π/L)n,x⟩}|² = L^d ∑|c_n|²` (`cube_pythagoras`), the "orthogonality on `Q_L`" used in
  `gd-lem:close`(b), `lem:tv-noise`, `lem:quclose`(b), `lem:nlsparse`;
* **Laurent bound** (`gd-lem:taperc`(3)): for a real `χ` supported in `Q`, `|χ| ≤ B`,
  `∑_{k,l} conj(c_k) c_l ĉ(l-k) = ∫ χ² |∑ c_n e_n|² ∈ [0, B² L^d |c|²]` (`taper_laurent`, `taper_laurent_normalized`);
* **Bessel** (`lem:taper`(3)): `∑_{m∈S} |ĉ(m)|² ≤ L^d ∫χ⁴` (`taper_bessel`, `taper_bessel_normalized`);
* the constants of `lem:tv-sum`(d), `lem:tv-gridsum`(c) and the efficiency remark (`tvsum_constant`,
  `gridsum_constant`, `eff_ge`).

The `L²(Q)` computations go through Mathlib's `BoundedContinuousFunction.toLp` and `inner_toLp`, with an abstract
Pythagoras/Bessel for families with `⟪eᵢ,eⱼ⟫ = c δᵢⱼ` (`norm_sq_sum_of_orth`, `bessel_of_orth`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace GaussianLean.Taper
open MeasureTheory Complex
open scoped RealInnerProductSpace

lemma integral_Icc_exp_lat (b L : ℝ) (hL : 0 < L) (n : ℤ) :
    ∫ t in Set.Icc b (b + L), Complex.exp (-(((2 * Real.pi / L * n * t : ℝ)) : ℂ) * I) =
      if n = 0 then (L : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hn
  · subst hn; simp
  · set c : ℂ := -(((2 * Real.pi / L * n : ℝ)) : ℂ) * I
    have hc : c ≠ 0 := by
      simp [c, hL.ne', hn, Complex.I_ne_zero, Real.pi_ne_zero]
    have hfun : (fun t : ℝ => Complex.exp (-(((2 * Real.pi / L * n * t : ℝ)) : ℂ) * I)) =
        fun t : ℝ => Complex.exp (c * t) := by
      ext t; congr 1; simp only [c]; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    have h1 : Complex.exp (c * ↑(b + L)) = Complex.exp (c * b) := by
      have : c * ↑(b + L) = c * b + (-n : ℤ) * (2 * Real.pi * I) := by
        simp only [c]; push_cast; field_simp; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h1, sub_self, zero_div]


variable {d : ℕ}

/-- The closed cube `Q = ∏ [aᵢ, aᵢ + L]` in `ℝ^d`. -/
def cube (a : Fin d → ℝ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}

/-- The dual lattice `Λ = (2π/L) ℤ^d`: `lat L n = (2π/L) n`. -/
def lat (L : ℝ) (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => 2 * Real.pi / L * n i)

/-- The exponential `e^{-i⟨m,x⟩}`. -/
def emi (m x : EuclideanSpace ℝ (Fin d)) : ℂ := Complex.exp (-(((⟪x, m⟫ : ℝ)) : ℂ) * I)

lemma inner_lat (L : ℝ) (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, lat L n⟫ = ∑ i, 2 * Real.pi / L * n i * x i := by
  simp [lat, PiLp.inner_apply, mul_comm]

/-- **Orthogonality of the exponentials on the cube**: `∫_Q e^{-i⟨m,x⟩} dx = L^d 1{m = 0}`, `m ∈ Λ`. -/
theorem integral_cube_emi (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (n : Fin d → ℤ) :
    ∫ x in cube a L, emi (lat L n) x = if n = 0 then (L : ℂ) ^ d else 0 := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding]
  have hpre : e ⁻¹' cube a L = Set.pi Set.univ (fun i => Set.Icc (a i) (a i + L)) := by
    ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, cube, Set.mem_ofPred_eq]; rfl
  rw [hpre]
  have hprod : ∀ y : Fin d → ℝ, emi (lat L n) (e y) =
      ∏ i, Complex.exp (-(((2 * Real.pi / L * n i * y i : ℝ)) : ℂ) * I) := by
    intro y
    rw [emi, inner_lat, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]; rfl
  simp_rw [hprod]
  rw [volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) => Complex.exp (-(((2 * Real.pi / L * n i * t : ℝ)) : ℂ) * I))]
  simp_rw [integral_Icc_exp_lat _ L hL]
  split_ifs with hn
  · subst hn; simp
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h; push Not at h; exact hn (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])


section Orth
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [DecidableEq ι]

/-- Pythagoras for an orthogonal family with `⟪e i, e j⟫ = c δᵢⱼ`. -/
theorem norm_sq_sum_of_orth (e : ι → H) (c : ℝ)
    (he : ∀ i j, inner ℂ (e i) (e j) = if i = j then (c : ℂ) else 0) (S : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ S, a i • e i‖ ^ 2 = c * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  have h : inner ℂ (∑ i ∈ S, a i • e i) (∑ i ∈ S, a i • e i) = ((c * ∑ i ∈ S, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, he]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (fun h => absurd hi h)]
    simp only [ite_true]
    rw [Complex.ofReal_pow, ← Complex.conj_mul']; ring
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [← h2, ← @inner_self_eq_norm_sq ℂ]; rfl

/-- Bessel's inequality for an orthogonal family with `⟪e i, e j⟫ = c δᵢⱼ`, `c > 0`. -/
theorem bessel_of_orth (e : ι → H) {c : ℝ} (hc : 0 < c)
    (he : ∀ i j, inner ℂ (e i) (e j) = if i = j then (c : ℂ) else 0) (S : Finset ι) (v : H) :
    ∑ i ∈ S, ‖inner ℂ (e i) v‖ ^ 2 ≤ c * ‖v‖ ^ 2 := by
  set s : ℝ := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  have hss : s * s = c := Real.mul_self_sqrt hc.le
  let u : ι → H := fun i => ((s⁻¹ : ℝ) : ℂ) • e i
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [u, inner_smul_left, inner_smul_right, he, Complex.conj_ofReal]
    split_ifs
    · rw [← hss]; push_cast; field_simp
    · simp
  have hb := hu.sum_inner_products_le (s := S) (x := v)
  have hterm : ∀ i, ‖inner ℂ (u i) v‖ ^ 2 = c⁻¹ * ‖inner ℂ (e i) v‖ ^ 2 := by
    intro i
    simp only [u, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hs), mul_pow, inv_pow, sq s, hss]
  simp only [hterm, ← Finset.mul_sum] at hb
  have := mul_le_mul_of_nonneg_left hb hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

end Orth


section CubeLp

open BoundedContinuousFunction

lemma isCompact_cube (a : Fin d → ℝ) (L : ℝ) : IsCompact (cube a L) := by
  have hc := (isCompact_univ_pi (fun i => isCompact_Icc (a := a i) (b := a i + L))).image
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  convert hc using 1
  ext x
  simp only [cube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · intro h; exact ⟨x.ofLp, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

lemma measurableSet_cube (a : Fin d → ℝ) (L : ℝ) : MeasurableSet (cube a L) :=
  (isCompact_cube a L).isClosed.measurableSet

instance (a : Fin d → ℝ) (L : ℝ) : IsFiniteMeasure (volume.restrict (cube a L)) :=
  isFiniteMeasure_restrict.2 (isCompact_cube a L).measure_lt_top.ne

lemma norm_emi (m x : EuclideanSpace ℝ (Fin d)) : ‖emi m x‖ = 1 := by
  rw [emi, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_emi (m : EuclideanSpace ℝ (Fin d)) : Continuous (emi m) := by
  unfold emi
  fun_prop

/-- `e^{-i⟨m,·⟩}` as a bounded continuous function. -/
def emiB (m : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  ofNormedAddCommGroup (emi m) (continuous_emi m) 1 (fun x => (norm_emi m x).le)

@[simp] lemma emiB_apply (m x : EuclideanSpace ℝ (Fin d)) : emiB m x = emi m x := rfl

lemma emi_mul_conj (m m' x : EuclideanSpace ℝ (Fin d)) :
    emi m x * (starRingEnd ℂ) (emi m' x) = emi (m - m') x := by
  simp only [emi, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  simp [Complex.conj_ofReal]
  ring

lemma lat_sub (L : ℝ) (k l : Fin d → ℤ) : lat L (l - k) = lat L l - lat L k := by
  ext i; simp [lat]; ring

lemma lat_neg (L : ℝ) (k : Fin d → ℤ) : lat L (-k) = -lat L k := by
  ext i; simp [lat]

/-- The squared `L²` norm of a bounded continuous function as an integral. -/
lemma norm_toLp_sq {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    ‖toLp (E := ℂ) 2 μ ℂ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := BoundedContinuousFunction.inner_toLp (𝕜 := ℂ) μ f f
  have h2 : ∫ x, f x * (starRingEnd ℂ) (f x) ∂μ = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1; ext x; rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [h2] at h
  have h3 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h3
  rw [← h3, ← @inner_self_eq_norm_sq ℂ]; rfl

/-- The exponential `e^{-i⟨(2π/L)n,·⟩}` in `L²(Q)`. -/
def Ecube (a : Fin d → ℝ) (L : ℝ) (n : Fin d → ℤ) : Lp ℂ 2 (volume.restrict (cube a L)) :=
  toLp (E := ℂ) 2 (volume.restrict (cube a L)) ℂ (emiB (lat L n))

/-- **Orthogonality in `L²(Q)`**: `⟪e_k, e_l⟫ = L^d δ_{kl}`. -/
theorem inner_Ecube (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (k l : Fin d → ℤ) :
    inner ℂ (Ecube a L k) (Ecube a L l) = if k = l then (((L ^ d : ℝ)) : ℂ) else 0 := by
  unfold Ecube
  rw [BoundedContinuousFunction.inner_toLp]
  simp only [emiB_apply, emi_mul_conj, ← lat_sub]
  rw [integral_cube_emi a hL]
  by_cases h : k = l
  · subst h; simp
  · have : l - k ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp [h, this]

/-- **Pythagoras on the cube**: `∫_Q |∑_{n∈S} c_n e^{-i⟨(2π/L)n,x⟩}|² dx = L^d ∑ |c_n|²`. -/
theorem cube_pythagoras (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (S : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    ∫ x in cube a L, ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2 = L ^ d * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  set P : EuclideanSpace ℝ (Fin d) →ᵇ ℂ := ∑ n ∈ S, c n • emiB (lat L n)
  have hP : ∀ x, P x = ∑ n ∈ S, c n * emi (lat L n) x := by
    intro x; simp [P]
  have h1 := norm_toLp_sq (μ := volume.restrict (cube a L)) P
  simp only [hP] at h1
  rw [← h1]
  have h2 : toLp (E := ℂ) 2 (volume.restrict (cube a L)) ℂ P = ∑ n ∈ S, c n • Ecube a L n := by
    simp [P, Ecube, map_sum, map_smul]
  rw [h2]
  exact norm_sq_sum_of_orth (Ecube a L) (L ^ d) (inner_Ecube a hL) S c

end CubeLp


section Weighted

open BoundedContinuousFunction

/-- A bounded continuous real function as a complex bounded continuous function. -/
def realB (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous χ) (B : ℝ) (hB : ∀ x, |χ x| ≤ B) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  ofNormedAddCommGroup (fun x => (χ x : ℂ)) (Complex.continuous_ofReal.comp hc) B
    (fun x => by simpa [Complex.norm_real] using hB x)

@[simp] lemma realB_apply (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous χ) (B : ℝ)
    (hB : ∀ x, |χ x| ≤ B) (x) : realB χ hc B hB x = (χ x : ℂ) := rfl

lemma chat_eq_setIntegral (a : Fin d → ℝ) (L : ℝ) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : Function.support χ ⊆ cube a L) (m : EuclideanSpace ℝ (Fin d)) :
    chat χ m = ∫ x in cube a L, ((χ x ^ 2 : ℝ) : ℂ) * emi m x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold chat emi; congr 1; ext x; rw [neg_mul]
  · intro x hx
    have : χ x = 0 := by
      by_contra h; exact hx (hsupp h)
    simp [this]

/-- **The Laurent form of a taper on the dual lattice** (`gd-lem:taperc`(3), core): if `χ` is real, continuous,
`|χ| ≤ B` and supported in a cube `Q` of side `L`, then for every finite `S ⊂ ℤ^d` and `c`,
`∑_{k,l∈S} conj(c_k) c_l ĉ(l-k) = ∫ χ² |∑_n c_n e^{-i⟨(2π/L)n,x⟩}|² ∈ [0, B² L^d ∑|c_n|²]` (frequencies
`(2π/L)n`). So the section `(ĉ(l-k))_{k,l∈S}` of the Laurent operator is Hermitian, positive semidefinite, with
operator norm at most `L^d sup χ²`. -/
theorem taper_laurent (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) (hsupp : Function.support χ ⊆ cube a L)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    (∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * chat χ (lat L l - lat L k)) =
        ((∫ x, χ x ^ 2 * ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2 : ℝ) : ℂ) ∧
      0 ≤ ∫ x, χ x ^ 2 * ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2 ∧
      ∫ x, χ x ^ 2 * ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2 ≤ B ^ 2 * (L ^ d * ∑ n ∈ S, ‖c n‖ ^ 2) := by
  set μ := volume.restrict (cube a L)
  set χB := realB χ hc B hB
  let X : (Fin d → ℤ) → Lp ℂ 2 μ := fun n => toLp (E := ℂ) 2 μ ℂ (χB * emiB (lat L n))
  have hX : ∀ k l, inner ℂ (X k) (X l) = chat χ (lat L l - lat L k) := by
    intro k l
    simp only [X]
    rw [BoundedContinuousFunction.inner_toLp, chat_eq_setIntegral a L hsupp]
    congr 1; ext x
    simp only [FunLike.coe_mul, Pi.mul_apply, realB_apply, emiB_apply, χB, map_mul,
      Complex.conj_ofReal]
    rw [← emi_mul_conj]; push_cast; ring
  set P : EuclideanSpace ℝ (Fin d) →ᵇ ℂ := ∑ n ∈ S, c n • emiB (lat L n)
  have hP : ∀ x, P x = ∑ n ∈ S, c n * emi (lat L n) x := by intro x; simp [P]
  have hY : ∑ n ∈ S, c n • X n = toLp (E := ℂ) 2 μ ℂ (χB * P) := by
    simp only [X, P, Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  -- the integral identity
  have hint : ∫ x, χ x ^ 2 * ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2 =
      ‖∑ n ∈ S, c n • X n‖ ^ 2 := by
    rw [hY, norm_toLp_sq]
    simp only [FunLike.coe_mul, Pi.mul_apply, χB, realB_apply, hP, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    have : χ x = 0 := by by_contra h; exact hx (hsupp h)
    simp [this]
  refine ⟨?_, ?_, ?_⟩
  · have hYY : inner ℂ (∑ n ∈ S, c n • X n) (∑ n ∈ S, c n • X n) =
        ((‖∑ n ∈ S, c n • X n‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hint, ← hYY]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    ring
  · rw [hint]; positivity
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube a L) (μ := volume) ?_ |>.symm]
    · rw [← cube_pythagoras a hL S c, ← integral_const_mul]
      have hPc : Continuous (fun x => ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2) := by
        have : Continuous (fun x => ∑ n ∈ S, c n * emi (lat L n) x) :=
          continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_emi _))
        exact this.norm.pow 2
      apply integral_mono
      · exact ((hc.pow 2).mul hPc).continuousOn.integrableOn_compact (isCompact_cube a L)
      · exact (continuous_const.mul hPc).continuousOn.integrableOn_compact (isCompact_cube a L)
      · intro x
        have h1 : χ x ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · intro x hx
      have : χ x = 0 := by by_contra h; exact hx (hsupp h)
      simp [this]

/-- `ĉ(0) = ∫ χ²`. -/
theorem chat_zero (χ : EuclideanSpace ℝ (Fin d) → ℝ) : chat χ 0 = ((∫ x, χ x ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold chat; congr 1; ext x; simp

/-- **Bessel for the taper coefficients** (`lem:taper`(3), proof): if `χ` is real, continuous, bounded and
supported in a cube `Q` of side `L`, then `∑_{m∈S} |ĉ(m)|² ≤ L^d ∫ χ⁴` for every finite `S ⊂ Λ = (2π/L)ℤ^d`
(with equality over all of `Λ` by Parseval; the inequality is what the proof uses). -/
theorem taper_bessel (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) (hsupp : Function.support χ ⊆ cube a L)
    (S : Finset (Fin d → ℤ)) :
    ∑ n ∈ S, ‖chat χ (lat L n)‖ ^ 2 ≤ L ^ d * ∫ x, χ x ^ 4 := by
  set μ := volume.restrict (cube a L)
  have hB2 : ∀ x, |χ x ^ 2| ≤ B ^ 2 := by
    intro x; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  set F := toLp (E := ℂ) 2 μ ℂ (realB (fun x => χ x ^ 2) (hc.pow 2) (B ^ 2) hB2)
  let e : (Fin d → ℤ) → Lp ℂ 2 μ := fun n => Ecube a L (-n)
  have he : ∀ i j, inner ℂ (e i) (e j) = if i = j then (((L ^ d : ℝ)) : ℂ) else 0 := by
    intro i j; simp only [e]; rw [inner_Ecube a hL]; simp [neg_inj]
  have hb := bessel_of_orth e (by positivity : (0 : ℝ) < L ^ d) he S F
  have hconj : ∀ (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)), (starRingEnd ℂ) (emi (lat L (-n)) x) = emi (lat L n) x := by
    intro n x
    rw [lat_neg, emi, emi, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, inner_neg_right]
  have hcoef : ∀ n, inner ℂ (e n) F = chat χ (lat L n) := by
    intro n
    have h1 : inner ℂ (e n) F = ∫ x, ((χ x ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (emi (lat L (-n)) x) ∂μ :=
      BoundedContinuousFunction.inner_toLp _ _ _
    rw [h1, chat_eq_setIntegral a L hsupp]
    simp only [hconj]
    rfl
  simp only [hcoef] at hb
  have hF : ‖F‖ ^ 2 = ∫ x, χ x ^ 4 := by
    simp only [F]
    rw [norm_toLp_sq]
    simp only [realB_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1; ext x; ring
    · intro x hx
      have : χ x = 0 := by by_contra h; exact hx (hsupp h)
      simp [this]
  rw [hF] at hb
  exact hb

end Weighted


section Normalized

/-- **`gd-lem:taperc`(3), Laurent part**: for a real taper `χ` supported in a cube of side `L` with `|χ| ≤ B`
and `∫χ² > 0`, the section `T_{kl} = ĉ(l-k)/ĉ(0)` (`k,l ∈ S ⊂ Λ` finite) satisfies
`0 ≤ c*Tc ≤ (L^d B² / ∫χ²) |c|²` (and `c*Tc` is real). With `B = sup|χ|` this is
`‖T‖_op ≤ L^d sup χ² / ∫χ²`, the bound the paper states for `‖T‖_op`. -/
theorem taper_laurent_normalized (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) (hsupp : Function.support χ ⊆ cube a L)
    (hpos : 0 < ∫ x, χ x ^ 2) (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∃ r : ℝ, (∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * (chat χ (lat L l - lat L k) / chat χ 0)) =
        (r : ℂ) ∧ 0 ≤ r ∧ r ≤ L ^ d * B ^ 2 / (∫ x, χ x ^ 2) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := taper_laurent a hL hc hB hsupp S c
  set Q := ∫ x, χ x ^ 2 * ‖∑ n ∈ S, c n * emi (lat L n) x‖ ^ 2
  set I := ∫ x, χ x ^ 2
  refine ⟨Q / I, ?_, div_nonneg h2 hpos.le, ?_⟩
  · rw [chat_zero]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [h1]; push_cast; rfl
  · rw [div_le_iff₀ hpos]
    calc Q ≤ B ^ 2 * (L ^ d * ∑ n ∈ S, ‖c n‖ ^ 2) := h3
      _ = L ^ d * B ^ 2 / I * (∑ n ∈ S, ‖c n‖ ^ 2) * I := by field_simp

/-- **`lem:taper`(3), main term**: `∑_{m ∈ S} |ĉ(m)|²/ĉ(0)² ≤ L^d ∫χ⁴ / (∫χ²)²` for every finite `S ⊂ Λ`. -/
theorem taper_bessel_normalized (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) {χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B) (hsupp : Function.support χ ⊆ cube a L)
    (hpos : 0 < ∫ x, χ x ^ 2) (S : Finset (Fin d → ℤ)) :
    ∑ n ∈ S, ‖chat χ (lat L n) / chat χ 0‖ ^ 2 ≤ L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 := by
  have h := taper_bessel a hL hc hB hsupp S
  rw [chat_zero]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_pow]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

end Normalized

section Constants

/-- The efficiency `eff(χ) = (∫χ²)² / (|D| ∫χ⁴)` of `lem:tv-gridsum`(c). -/
def eff (I2 I4 volD : ℝ) : ℝ := I2 ^ 2 / (volD * I4)

/-- `lem:tv-gridsum`(c), constant: with `ν = (2π/L)^d`, `ν⁻¹ (L^d ∫χ⁴/(∫χ²)²)⁻¹ = |D| eff(χ)/(2π)^d`. -/
theorem gridsum_constant {L I2 I4 volD : ℝ} (hL : 0 < L) (hI2 : 0 < I2) (hI4 : 0 < I4) (hD : 0 < volD) :
    ((2 * Real.pi / L) ^ d)⁻¹ * (L ^ d * I4 / I2 ^ 2)⁻¹ = volD * eff I2 I4 volD / (2 * Real.pi) ^ d := by
  unfold eff
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_pow]
  field_simp

/-- `lem:tv-sum`(d), constant: `ϖ⁻¹ (L^d sup χ²/∫χ²)⁻¹ = ∫χ² / ((2π)^d sup χ²)`, `ϖ = (2π/L)^d`. -/
theorem tvsum_constant {L I2 S2 : ℝ} (hL : 0 < L) (hI2 : 0 < I2) (hS2 : 0 < S2) :
    ((2 * Real.pi / L) ^ d)⁻¹ * (L ^ d * S2 / I2)⁻¹ = I2 / ((2 * Real.pi) ^ d * S2) := by
  have : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_pow]
  field_simp

/-- Remark after `lem:tv-gridsum`: if `0 ≤ χ ≤ 1` is supported in `D` and `χ = 1` on `K' ⊂ D`, then
`eff(χ) ≥ |K'|²/|D|²`. Here in integral form: `∫χ² ≥ |K'|`, `∫χ⁴ ≤ ∫χ²`, `|K'| ≤ |D|`. -/
theorem eff_ge {I2 I4 volD volK : ℝ} (hK : 0 < volK) (hKD : volK ≤ volD) (hI2 : volK ≤ I2)
    (hI4 : 0 < I4) (hI42 : I4 ≤ I2) :
    volK ^ 2 / volD ^ 2 ≤ eff I2 I4 volD := by
  unfold eff
  have hD : 0 < volD := lt_of_lt_of_le hK hKD
  have hI2p : 0 < I2 := lt_of_lt_of_le hK hI2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : volK ^ 2 * (volD * I4) ≤ volK * volD * (volD * I4) := by
    have : volK ^ 2 ≤ volK * volD := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2 : volK * volD * (volD * I4) ≤ I2 * volD * (volD * I2) := by
    have := mul_le_mul hI2 hI42 hI4.le hI2p.le
    nlinarith [mul_pos hD hD]
  nlinarith

/-- Pointwise facts behind `eff_ge`: for `0 ≤ χ ≤ 1`, `χ⁴ ≤ χ²`. -/
theorem pow_four_le_sq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ^ 4 ≤ t ^ 2 := by
  have : t ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg t]

end Constants

end GaussianLean.Taper
