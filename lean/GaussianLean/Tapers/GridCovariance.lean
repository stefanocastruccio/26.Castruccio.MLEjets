import GaussianLean.Tapers.GridTaperBounds
import GaussianLean.Fourier.ChristoffelPeriodic

/-!
# Grid covariance matrices on a finite design and tapered exponentials (Construction 1)

On `E = ℝ^d`, a grid step `h > 0` and a finite design `J ⊂ ℤ^d` (the points `t_j = hj`), the complex covariance matrix
of a weight `w` on `C_h = [-π/h, π/h]^d` is
`Σ[w]_{jl} = ∫_{C_h} w(ω) conj(e_j(ω)) e_l(ω)`, `e_j(ω) = e^{-i⟨ω, hj⟩}` (`gridCovC`); for the folded spectral density
`w = F_h` this is the covariance `∫_{C_h} F_h(ω)e^{i⟨ω,t_j - t_l⟩}dω` of the grid observations.

* `quad_gridCovC`: `a*Σ[w]b = ∫_{C_h} w conj(p_a) p_b`, `p_a = ∑_j a_je_j` (`gridPoly`);
* `gridCovC_isHermitian`; `gridCovC_posDef`: `Σ[w] ≻ 0` for `w > 0` integrable on `C_h` (a trigonometric
  polynomial with frequencies in `hℤ^d` vanishing a.e. on `C_h` vanishes everywhere by `Λ_h^*`-periodicity, and the
  plane waves are linearly independent characters, Dedekind's lemma `linearIndependent_monoidHom`);
* `gridFT_eq_gridPoly`: when the taper `χ` vanishes at the grid points outside `J`, `\widehat{a^k} = p_{a^k}` with
  `a^k = gridVec h χ k` restricted to `J` (`gridVecJ`);
* `quad_gridCovC_gridVec`, `quad_gridCovC_gridVec_self`, `quad_gridCovC_gridVec_s`: `a^{k*}Σ[F]a^l = P_{kl}`,
  `a^{k*}Σ[F]a^k = N_k`, `a^{k*}Σ[sF]a^k = sQ(F,s)(k)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set Matrix GaussianLean.Poisson
open scoped Real RealInnerProductSpace ComplexConjugate ComplexOrder
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The plane wave `e_m(ω) = e^{-i⟨ω, hm⟩}`. -/
def gwave (h : ℝ) (m : Fin d → ℤ) (ω : E) : ℂ := Complex.exp (-((((⟪ω, h • zE m⟫ : ℝ)) : ℂ) * I))

/-- The trigonometric polynomial `p_a = ∑_{j∈J} a_j e_j`. -/
def gridPoly (h : ℝ) (J : Finset (Fin d → ℤ)) (a : J → ℂ) (ω : E) : ℂ := ∑ j : J, a j * gwave h j ω

/-- The complex grid covariance `Σ[w]_{jl} = ∫_{C_h} w conj(e_j) e_l` on the design `J`. -/
def gridCovC (h : ℝ) (w : E → ℝ) (J : Finset (Fin d → ℤ)) : Matrix J J ℂ :=
  Matrix.of fun j l => ∫ ω in Ch h, ((w ω : ℝ) : ℂ) * (conj (gwave h j ω) * gwave h l ω)

lemma norm_gwave (h : ℝ) (m : Fin d → ℤ) (ω : E) : ‖gwave h m ω‖ = 1 := by
  unfold gwave
  rw [← neg_mul, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_gwave (h : ℝ) (m : Fin d → ℤ) : Continuous (gwave (d := d) h m) := by
  unfold gwave
  fun_prop

lemma continuous_gridPoly (h : ℝ) (J : Finset (Fin d → ℤ)) (a : J → ℂ) : Continuous (gridPoly h J a) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_gwave h (j : Fin d → ℤ))

lemma integrableOn_w_mul {h : ℝ} {w : E → ℝ} (hw : IntegrableOn w (Ch h)) {g : E → ℂ} (hg : Continuous g) :
    IntegrableOn (fun ω => ((w ω : ℝ) : ℂ) * g ω) (Ch h) :=
  hw.ofReal.mul_continuousOn hg.continuousOn (isCompact_Ch h)

/-- **`a*Σ[w]b = ∫_{C_h} w conj(p_a) p_b`.** -/
theorem quad_gridCovC {h : ℝ} {w : E → ℝ} (hw : IntegrableOn w (Ch h)) (J : Finset (Fin d → ℤ))
    (a b : J → ℂ) :
    star a ⬝ᵥ gridCovC h w J *ᵥ b =
      ∫ ω in Ch h, ((w ω : ℝ) : ℂ) * (conj (gridPoly h J a ω) * gridPoly h J b ω) := by
  have hi : ∀ j l : J, IntegrableOn
      (fun ω => ((w ω : ℝ) : ℂ) * (conj (a j * gwave h j ω) * (b l * gwave h l ω))) (Ch h) := fun j l =>
    integrableOn_w_mul hw ((Complex.continuous_conj.comp
      (continuous_const.mul (continuous_gwave h (j : Fin d → ℤ)))).mul
      (continuous_const.mul (continuous_gwave h (l : Fin d → ℤ))))
  have e : ∀ ω, ((w ω : ℝ) : ℂ) * (conj (gridPoly h J a ω) * gridPoly h J b ω) =
      ∑ j : J, ∑ l : J, ((w ω : ℝ) : ℂ) * (conj (a j * gwave h j ω) * (b l * gwave h l ω)) := by
    intro ω
    simp only [gridPoly, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hi j l]
  simp only [dotProduct, mulVec, Pi.star_apply, gridCovC, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => hi j l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [map_mul, RCLike.star_def]
  ring

/-- `Σ[w]` is Hermitian. -/
theorem gridCovC_isHermitian (h : ℝ) (w : E → ℝ) (J : Finset (Fin d → ℤ)) : (gridCovC h w J).IsHermitian := by
  ext j l
  simp only [conjTranspose_apply, gridCovC, of_apply, RCLike.star_def]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-! ### Positive definiteness -/

lemma latticePt_neg_eq (h : ℝ) (m : Fin d → ℤ) : GaussianLean.latticePt d h (-m) = -(h • zE m) := by
  ext i
  simp [GaussianLean.latticePt, zE, zvec]

lemma gwave_eq_wave (h : ℝ) (m : Fin d → ℤ) (ω : E) :
    gwave h m ω = GaussianLean.Christoffel.wave (GaussianLean.latticePt d h (-m)) ω := by
  unfold gwave GaussianLean.Christoffel.wave
  rw [latticePt_neg_eq, inner_neg_left, real_inner_comm]
  push_cast; ring_nf

lemma gwave_add_dual {h : ℝ} (hh : h ≠ 0) (m q : Fin d → ℤ) (ω : E) :
    gwave h m (ω + GaussianLean.Christoffel.dualPt h q) = gwave h m ω := by
  rw [gwave_eq_wave, gwave_eq_wave, GaussianLean.Christoffel.wave_add_dual hh]

lemma gridPoly_add_dual {h : ℝ} (hh : h ≠ 0) (J : Finset (Fin d → ℤ)) (a : J → ℂ) (q : Fin d → ℤ) (ω : E) :
    gridPoly h J a (ω + GaussianLean.Christoffel.dualPt h q) = gridPoly h J a ω := by
  simp only [gridPoly, gwave_add_dual hh]

/-- A continuous `Λ_h^*`-periodic function vanishing a.e. on `C_h` vanishes everywhere. -/
lemma eq_zero_of_ae_Ch {h : ℝ} (hh : 0 < h) {p : E → ℂ} (hp : Continuous p)
    (hper : ∀ q ω, p (ω + GaussianLean.Christoffel.dualPt h q) = p ω)
    (hae : ∀ᵐ ω ∂(volume.restrict (Ch h : Set E)), p ω = 0) : p = 0 := by
  set Z : Set E := {ω | p ω ≠ 0}
  have hZm : MeasurableSet Z := (measurableSet_eq_fun hp.measurable measurable_const).compl
  have hZC : volume (Z ∩ Ch h) = 0 := by
    rw [ae_restrict_iff' (measurableSet_Ch h)] at hae
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae] with ω hω hmem
    exact hmem.1 (hω hmem.2)
  have hcov : Z ⊆ ⋃ q : Fin d → ℤ,
      (fun y => y + (-GaussianLean.Christoffel.dualPt h q)) ⁻¹' (Z ∩ Ch h) := by
    intro x hx
    obtain ⟨q, hq⟩ := GaussianLean.Christoffel.exists_sub_dual_mem_Ch hh x
    refine mem_iUnion.2 ⟨q, ?_⟩
    simp only [mem_preimage, ← sub_eq_add_neg]
    refine ⟨?_, hq⟩
    have := hper q (x - GaussianLean.Christoffel.dualPt h q)
    rw [sub_add_cancel] at this
    simp only [Z, mem_ofPred_eq] at hx ⊢
    rwa [← this]
  have hZ : volume Z = 0 := measure_mono_null hcov (measure_iUnion_null fun q => by
    rw [measure_preimage_add_right]; exact hZC)
  have hae' : p =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    simpa [Z] using hZ
  exact (hp.ae_eq_iff_eq volume continuous_const).1 hae'

/-- The plane wave as a character of `(E, +)`. -/
def gchar (h : ℝ) (m : Fin d → ℤ) : Multiplicative E →* ℂ where
  toFun ω := gwave h m (Multiplicative.toAdd ω)
  map_one' := by simp [gwave]
  map_mul' a b := by
    simp only [gwave, toAdd_mul, inner_add_left]
    rw [← Complex.exp_add]
    push_cast; ring_nf

lemma gchar_injective {h : ℝ} (hh : h ≠ 0) : Function.Injective (gchar (d := d) h) := by
  intro m l hml
  funext i
  have key : ∀ t : ℝ, gwave h m (EuclideanSpace.single i t) = gwave h l (EuclideanSpace.single i t) :=
    fun t => DFunLike.congr_fun hml (Multiplicative.ofAdd (EuclideanSpace.single i t))
  by_contra hne
  set c : ℝ := h * ((m i : ℝ) - l i)
  have hc : c ≠ 0 := mul_ne_zero hh (sub_ne_zero.2 (by exact_mod_cast hne))
  have := key (π / c)
  simp only [gwave, EuclideanSpace.inner_single_left] at this
  have hzm : ∀ n : Fin d → ℤ, (h • zE n : E) i = h * n i := fun n => by simp [zE, zvec]
  rw [hzm, hzm] at this
  have e2 := congrArg (fun z => z * Complex.exp ((((π / c * (h * l i) : ℝ)) : ℂ) * I)) this
  simp only [← Complex.exp_add] at e2
  have h1 : -((((starRingEnd ℝ) (π / c) * (h * (m i : ℝ)) : ℝ) : ℂ) * I) + (((π / c * (h * l i) : ℝ)) : ℂ) * I =
      -(π * I) := by
    have : (starRingEnd ℝ) (π / c) * (h * (m i : ℝ)) - π / c * (h * l i) = π := by
      simp only [starRingEnd_apply, star_trivial]; field_simp; simp only [c]
    rw [show -((((starRingEnd ℝ) (π / c) * (h * (m i : ℝ)) : ℝ) : ℂ) * I) + (((π / c * (h * l i) : ℝ)) : ℂ) * I =
      -((((starRingEnd ℝ) (π / c) * (h * (m i : ℝ)) - π / c * (h * l i) : ℝ) : ℂ) * I) by push_cast; ring, this]
  have h2 : -((((starRingEnd ℝ) (π / c) * (h * (l i : ℝ)) : ℝ) : ℂ) * I) + (((π / c * (h * l i) : ℝ)) : ℂ) * I =
      0 := by simp only [starRingEnd_apply, star_trivial]; ring
  rw [h1, h2, Complex.exp_zero, Complex.exp_neg, Complex.exp_pi_mul_I] at e2
  norm_num at e2

/-- Linear independence of the plane waves: `p_a ≡ 0 ⇒ a = 0`. -/
lemma eq_zero_of_gridPoly_eq_zero {h : ℝ} (hh : h ≠ 0) {J : Finset (Fin d → ℤ)} {a : J → ℂ}
    (ha : gridPoly h J a = 0) : a = 0 := by
  have hli := (linearIndependent_monoidHom (Multiplicative E) ℂ).comp (fun j : J => gchar h (j : Fin d → ℤ))
    ((gchar_injective hh).comp Subtype.val_injective)
  rw [Fintype.linearIndependent_iff] at hli
  funext j
  refine hli a ?_ j
  funext ω
  have := congrFun ha (Multiplicative.toAdd ω)
  simpa [gridPoly, gchar, Finset.sum_apply] using this

/-- **`Σ[w] ≻ 0`** for a weight `w > 0` integrable on `C_h`. -/
theorem gridCovC_posDef {h : ℝ} (hh : 0 < h) {w : E → ℝ} (hpos : ∀ ω, 0 < w ω)
    (hw : IntegrableOn w (Ch h)) (J : Finset (Fin d → ℤ)) : (gridCovC h w J).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (gridCovC_isHermitian h w J) fun x hx => ?_
  rw [quad_gridCovC hw]
  set p := gridPoly h J x
  have hp : Continuous p := continuous_gridPoly h J x
  have e : ∀ ω, ((w ω : ℝ) : ℂ) * (conj (p ω) * p ω) = ((w ω * ‖p ω‖ ^ 2 : ℝ) : ℂ) := fun ω => by
    rw [Complex.conj_mul']; push_cast; ring
  simp_rw [e]
  rw [integral_complex_ofReal, Complex.zero_lt_real]
  have hint : IntegrableOn (fun ω => w ω * ‖p ω‖ ^ 2) (Ch h) :=
    hw.mul_continuousOn (hp.norm.pow 2).continuousOn (isCompact_Ch h)
  refine lt_of_le_of_ne (setIntegral_nonneg (measurableSet_Ch h) fun ω _ => by
    have := (hpos ω).le; positivity) fun h0 => hx ?_
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω => by
    have := (hpos ω).le; positivity) hint).1 h0.symm
  have hp0 : ∀ᵐ ω ∂(volume.restrict (Ch h : Set E)), p ω = 0 := by
    filter_upwards [hae] with ω hω
    have := mul_eq_zero.1 hω
    rcases this with h1 | h1
    · exact absurd h1 (hpos ω).ne'
    · simpa using h1
  exact eq_zero_of_gridPoly_eq_zero hh.ne'
    (eq_zero_of_ae_Ch hh hp (fun q ω => gridPoly_add_dual hh.ne' J x q ω) hp0)

/-! ### Tapered exponentials on the design -/

/-- The grid vector `a^k` restricted to the design `J`. -/
def gridVecJ (h : ℝ) (χ : E → ℝ) (J : Finset (Fin d → ℤ)) (k : E) : J → ℂ := fun j => gridVec h χ k j

/-- When `χ` vanishes at the grid points outside `J`, `\widehat{a^k} = p_{a^k}`. -/
theorem gridFT_eq_gridPoly {h : ℝ} {χ : E → ℝ} {J : Finset (Fin d → ℤ)}
    (hJ : ∀ m, m ∉ J → χ (h • zE m) = 0) (k ω : E) :
    gridFT h χ k ω = gridPoly h J (gridVecJ h χ J k) ω := by
  unfold gridFT gridPoly gridVecJ gwave
  rw [tsum_eq_sum (s := J) fun m hm => by simp [gridVec, hJ m hm]]
  exact (Finset.sum_coe_sort J (fun m => gridVec h χ k m *
    Complex.exp (-((((⟪ω, h • zE m⟫ : ℝ)) : ℂ) * I)))).symm

/-- `a^{k*}Σ[F]a^l = P_{kl}`. -/
theorem quad_gridCovC_gridVec {h : ℝ} {F χ : E → ℝ} (hF : IntegrableOn F (Ch h)) {J : Finset (Fin d → ℤ)}
    (hJ : ∀ m, m ∉ J → χ (h • zE m) = 0) (k l : E) :
    star (gridVecJ h χ J k) ⬝ᵥ gridCovC h F J *ᵥ gridVecJ h χ J l = Pkl F h χ k l := by
  rw [quad_gridCovC hF, Pkl]
  simp only [gridFT_eq_gridPoly hJ]

/-- `a^{k*}Σ[sF]a^k = sQ(F,s)(k)` (`F`, `sF` integrable on `C_h`). -/
theorem quad_gridCovC_gridVec_s {h : ℝ} {F s χ : E → ℝ} (hsF : IntegrableOn (fun ω => s ω * F ω) (Ch h))
    {J : Finset (Fin d → ℤ)} (hJ : ∀ m, m ∉ J → χ (h • zE m) = 0) (k : E) :
    star (gridVecJ h χ J k) ⬝ᵥ gridCovC h (fun ω => s ω * F ω) J *ᵥ gridVecJ h χ J k =
      ((sQ F s h χ k : ℝ) : ℂ) := by
  rw [quad_gridCovC hsF, sQ, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [← gridFT_eq_gridPoly hJ]
  rw [Complex.conj_mul']; push_cast; ring

/-- `a^{k*}Σ[F]a^k = N_k`. -/
theorem quad_gridCovC_gridVec_self {h : ℝ} {F χ : E → ℝ} (hF : IntegrableOn F (Ch h))
    {J : Finset (Fin d → ℤ)} (hJ : ∀ m, m ∉ J → χ (h • zE m) = 0) (k : E) :
    star (gridVecJ h χ J k) ⬝ᵥ gridCovC h F J *ᵥ gridVecJ h χ J k = ((Nk F h χ k : ℝ) : ℂ) := by
  rw [quad_gridCovC hF, Nk, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [← gridFT_eq_gridPoly hJ]
  rw [Complex.conj_mul']; push_cast; ring

end GaussianLean.TaperGrid
