import GaussianLean.Tapers.GridCovariance
import GaussianLean.Traces.GramBessel

/-!
# The complex grid covariance `Σ[w]` and the real `specCov` of `w1_{C_h}`

Two constructions of the grid covariance of a weight `w` on `C_h = [-π/h, π/h]^d` at grid points `t_j = hm_j`:
the complex `gridCovC h w J` (`Σ[w]_{jl} = ∫_{C_h} w conj(e_j)e_l`, `GridCovariance.lean`) and the real
`specCov volume x (1_{C_h}w)` (`Σ_{jk} = ∫ cos⟨ω, x_j - x_k⟩ 1_{C_h}w`, `GramBessel.lean`). Here:

* `re_gridCovC_apply`: `Re Σ[w]_{jl} = ∫ cos⟨ω, hj - hl⟩ 1_{C_h}w` (no evenness needed: the imaginary part is the
  sine integral, which vanishes for even `w`; only the real part enters `specCov`);
* `specCov_grid_eq_re`: `specCov volume (h m_·) (1_{C_h}w) = Re Σ[w]` reindexed along `j ↦ m_j` (injective `m`);
* `specCov_grid_posDef`: **`specCov volume (h m_·) (1_{C_h}w) ≻ 0`** for injective `m` and `w > 0` integrable on
  `C_h`, from `gridCovC_posDef` (`aᵀ Re Σ a = Re(a*Σa)` for real `a`);
* `im_gridCovC_eq_zero`, `gridCovC_eq_ofReal_re`: for even `w`, `Σ[w]` is real (`C_h` symmetric, `e_j(-ω) = conj e_j(ω)`);
* `re_trace_gridCovC_eq_specCov`: **for even `w, w'`, `Re tr(Σ[w]⁻¹Σ[w']Σ[w]⁻¹Σ[w']) = tr(Σ⁻¹Σ'Σ⁻¹Σ')`** with the real
  `Σ = specCov(1_{C_h}w)`, `Σ' = specCov(1_{C_h}w')` (reindexing `designEquiv`, `inv_map_ofReal`).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set Matrix GaussianLean.Poisson
open scoped Real RealInnerProductSpace ComplexConjugate ComplexOrder
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma re_wave_prod (w : ℝ) (h : ℝ) (j l : Fin d → ℤ) (ω : E) :
    (((w : ℝ) : ℂ) * (conj (gwave h j ω) * gwave h l ω)).re =
      Real.cos ⟪ω, h • zE j - h • zE l⟫ * w := by
  unfold gwave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have e : conj (-(((⟪ω, h • zE j⟫ : ℝ) : ℂ) * I)) + -(((⟪ω, h • zE l⟫ : ℝ) : ℂ) * I) =
      ((⟪ω, h • zE j - h • zE l⟫ : ℝ) : ℂ) * I := by
    rw [inner_sub_right]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-- **`Re Σ[w]_{jl} = ∫ cos⟨ω, hj - hl⟩ 1_{C_h}w`.** -/
theorem re_gridCovC_apply {h : ℝ} {w : E → ℝ} (hw : IntegrableOn w (Ch h)) (J : Finset (Fin d → ℤ))
    (j l : J) :
    (gridCovC h w J j l).re =
      ∫ ω, Real.cos ⟪ω, h • zE (j : Fin d → ℤ) - h • zE (l : Fin d → ℤ)⟫ * (Ch h : Set E).indicator w ω := by
  have hi : IntegrableOn (fun ω => ((w ω : ℝ) : ℂ) * (conj (gwave h j ω) * gwave h l ω)) (Ch h) :=
    integrableOn_w_mul hw ((Complex.continuous_conj.comp (continuous_gwave h _)).mul (continuous_gwave h _))
  simp only [gridCovC, of_apply]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi]
  have e : (fun ω => Real.cos ⟪ω, h • zE (j : Fin d → ℤ) - h • zE (l : Fin d → ℤ)⟫ *
      (Ch h : Set E).indicator w ω) = (Ch h : Set E).indicator
        (fun ω => Real.cos ⟪ω, h • zE (j : Fin d → ℤ) - h • zE (l : Fin d → ℤ)⟫ * w ω) := by
    funext ω; by_cases hω : ω ∈ (Ch h : Set E)
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  rw [e, integral_indicator (measurableSet_Ch h)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  beta_reduce
  rw [Complex.reCLM_apply, re_wave_prod]

lemma gwave_neg (h : ℝ) (m : Fin d → ℤ) (ω : E) : gwave h m (-ω) = conj (gwave h m ω) := by
  unfold gwave
  rw [← Complex.exp_conj]
  congr 1
  simp only [inner_neg_left, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma neg_mem_Ch {h : ℝ} {ω : E} : -ω ∈ (Ch h : Set E) ↔ ω ∈ (Ch h : Set E) := by
  simp only [Ch, Set.mem_ofPred_eq, PiLp.neg_apply, abs_neg]

/-- **`Im Σ[w] = 0` for even `w`** (`C_h` is symmetric, `e_j(-ω) = conj e_j(ω)`). -/
theorem im_gridCovC_eq_zero {h : ℝ} {w : E → ℝ} (hw : IntegrableOn w (Ch h)) (hev : ∀ ω, w (-ω) = w ω)
    (J : Finset (Fin d → ℤ)) (j l : J) : (gridCovC h w J j l).im = 0 := by
  have hi : IntegrableOn (fun ω => ((w ω : ℝ) : ℂ) * (conj (gwave h j ω) * gwave h l ω)) (Ch h) :=
    integrableOn_w_mul hw ((Complex.continuous_conj.comp (continuous_gwave h _)).mul (continuous_gwave h _))
  simp only [gridCovC, of_apply]
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi,
    ← integral_indicator (measurableSet_Ch h)]
  set g := (Ch h : Set E).indicator
    (fun ω => Complex.imCLM (((w ω : ℝ) : ℂ) * (conj (gwave h j ω) * gwave h l ω)))
  have hodd : ∀ ω, g (-ω) = -g ω := by
    intro ω
    by_cases hω : ω ∈ (Ch h : Set E)
    · simp only [g, Set.indicator_of_mem hω, Set.indicator_of_mem (neg_mem_Ch.2 hω), Complex.imCLM_apply,
        gwave_neg, hev]
      rw [show conj (conj (gwave h j ω)) * conj (gwave h l ω) = conj (conj (gwave h j ω) * gwave h l ω) by
        simp, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.conj_im, mul_neg]
    · have h2 : -ω ∉ (Ch h : Set E) := fun h' => hω (neg_mem_Ch.1 h')
      simp only [g, Set.indicator_of_notMem hω, Set.indicator_of_notMem h2, neg_zero]
  have e := integral_neg_eq_self g volume
  simp only [hodd, integral_neg] at e
  linarith

/-- For even `w`, `Σ[w]` is real: `Σ[w]_{jl} = Re Σ[w]_{jl}`. -/
theorem gridCovC_eq_ofReal_re {h : ℝ} {w : E → ℝ} (hw : IntegrableOn w (Ch h)) (hev : ∀ ω, w (-ω) = w ω)
    (J : Finset (Fin d → ℤ)) (j l : J) : gridCovC h w J j l = (((gridCovC h w J j l).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simp [im_gridCovC_eq_zero hw hev])

/-- The design `J = {m_j}` of an injective index map. -/
def designOf {N : ℕ} (m : Fin N → (Fin d → ℤ)) : Finset (Fin d → ℤ) := Finset.univ.image m

/-- `j ↦ m_j ∈ J`, a bijection for injective `m`. -/
def designEquiv {N : ℕ} {m : Fin N → (Fin d → ℤ)} (hm : Function.Injective m) : Fin N ≃ designOf m :=
  Equiv.ofBijective (fun j => ⟨m j, Finset.mem_image_of_mem m (Finset.mem_univ j)⟩)
    ⟨fun _ _ hjk => hm (congrArg Subtype.val hjk), fun ⟨l, hl⟩ => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl; exact ⟨j, rfl⟩⟩

/-- **`specCov (h m_·) (1_{C_h}w) = Re Σ[w]`** (reindexed along `j ↦ m_j`). -/
theorem specCov_grid_eq_re {h : ℝ} {w : E → ℝ} (hw : IntegrableOn w (Ch h)) {N : ℕ}
    {m : Fin N → (Fin d → ℤ)} (hm : Function.Injective m) (j k : Fin N) :
    specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w) j k =
      (gridCovC h w (designOf m) (designEquiv hm j) (designEquiv hm k)).re := by
  rw [re_gridCovC_apply hw]
  rfl

/-- **`specCov (h m_·) (1_{C_h}w) ≻ 0`** for injective `m` and `w > 0` integrable on `C_h`. -/
theorem specCov_grid_posDef {h : ℝ} (hh : 0 < h) {w : E → ℝ} (hpos : ∀ ω, 0 < w ω)
    (hw : IntegrableOn w (Ch h)) {N : ℕ} {m : Fin N → (Fin d → ℤ)} (hm : Function.Injective m) :
    (specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w)).PosDef := by
  set M := specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w)
  set e := designEquiv hm
  have hP := gridCovC_posDef hh hpos hw (designOf m)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun a ha => ?_
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      specCov_symm (μ := volume) (fun j => h • zE (m j)) ((Ch h : Set E).indicator w)
  · set b : designOf m → ℂ := fun l => ((a (e.symm l) : ℝ) : ℂ)
    have hb : b ≠ 0 := by
      intro h0; apply ha; funext j
      have := congrFun h0 (e j)
      simpa [b] using this
    have h1 := hP.dotProduct_mulVec_pos hb
    have key : star a ⬝ᵥ (M *ᵥ a) = (star b ⬝ᵥ (gridCovC h w (designOf m) *ᵥ b)).re := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, re_sum]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [M, b, Equiv.symm_apply_apply, specCov_grid_eq_re hw hm, RCLike.star_def,
        Complex.conj_ofReal]
      rw [Complex.re_ofReal_mul, mul_comm (gridCovC h w (designOf m) (e j) (e k)), Complex.re_ofReal_mul]
      ring
    rw [key]
    exact (RCLike.pos_iff.1 h1).1

lemma inv_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : IsUnit A.det) :
    (A.map ((↑) : ℝ → ℂ))⁻¹ = A⁻¹.map ((↑) : ℝ → ℂ) := by
  refine inv_eq_right_inv ?_
  have := Matrix.map_mul (L := A) (M := A⁻¹) (f := Complex.ofRealHom)
  rw [show (Complex.ofRealHom : ℝ → ℂ) = ((↑) : ℝ → ℂ) from rfl] at this
  rw [← this, mul_nonsing_inv A hA]
  exact Matrix.map_one _ (by simp) (by simp)

lemma trace_submatrix_equiv' {n n' : Type*} [Fintype n] [Fintype n'] (A : Matrix n n ℂ) (e : n' ≃ n) :
    (A.submatrix e e).trace = A.trace := by
  simp only [trace, diag, submatrix_apply]
  exact e.sum_comp (fun i => A i i)

/-- **The trace identification** (hSig/hdSig for the lower half, round-28 merge): for even `w, w'` integrable on `C_h`
and grid points `hm_j` (injective `m`), `Re tr(Σ[w]⁻¹Σ[w']Σ[w]⁻¹Σ[w'])` of the complex grid covariances on the design
`J = {m_j}` equals `tr(Σ⁻¹Σ'Σ⁻¹Σ')` of the real `Σ = specCov (hm_·)(1_{C_h}w)`, `Σ' = specCov (hm_·)(1_{C_h}w')`. -/
theorem re_trace_gridCovC_eq_specCov {h : ℝ} {w w' : E → ℝ} (hw : IntegrableOn w (Ch h))
    (hw' : IntegrableOn w' (Ch h)) (hev : ∀ ω, w (-ω) = w ω) (hev' : ∀ ω, w' (-ω) = w' ω) {N : ℕ}
    {m : Fin N → (Fin d → ℤ)} (hm : Function.Injective m)
    (hdet : IsUnit (specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w)).det) :
    (((gridCovC h w (designOf m))⁻¹ * gridCovC h w' (designOf m) * (gridCovC h w (designOf m))⁻¹ *
        gridCovC h w' (designOf m)).trace).re =
      ((specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w))⁻¹ *
        specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w') *
        (specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w))⁻¹ *
        specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w')).trace := by
  set e := designEquiv hm
  set A := specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w)
  set B := specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator w')
  have hsub : ∀ {v : E → ℝ}, IntegrableOn v (Ch h) → (∀ ω, v (-ω) = v ω) →
      gridCovC h v (designOf m) =
        ((specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator v)).map ((↑) : ℝ → ℂ)).submatrix
          e.symm e.symm := by
    intro v hv hvev
    ext j l
    simp only [submatrix_apply, map_apply]
    rw [specCov_grid_eq_re hv hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← gridCovC_eq_ofReal_re hv hvev]
  rw [hsub hw hev, hsub hw' hev', inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_mul_equiv, trace_submatrix_equiv', inv_map_ofReal A hdet]
  have h1 := Matrix.map_mul (L := A⁻¹) (M := B) (f := Complex.ofRealHom)
  have h2 := Matrix.map_mul (L := A⁻¹ * B) (M := A⁻¹) (f := Complex.ofRealHom)
  have h3 := Matrix.map_mul (L := A⁻¹ * B * A⁻¹) (M := B) (f := Complex.ofRealHom)
  rw [show (Complex.ofRealHom : ℝ → ℂ) = ((↑) : ℝ → ℂ) from rfl] at h1 h2 h3
  rw [← h1, ← h2, ← h3]
  have := AddMonoidHom.map_trace (f := Complex.ofRealHom.toAddMonoidHom) (A⁻¹ * B * A⁻¹ * B)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at this
  rw [show (Complex.ofRealHom : ℝ → ℂ) = ((↑) : ℝ → ℂ) from rfl] at this
  rw [← this, Complex.ofReal_re]

end GaussianLean.TaperGrid
