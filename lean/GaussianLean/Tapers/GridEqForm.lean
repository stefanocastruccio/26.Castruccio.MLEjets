import GaussianLean.Tapers.GridCovarianceReal
import GaussianLean.Traces.GramFoldingEq
import GaussianLean.Lattice.GridGeometry

/-!
# `eq:form` on grids: the real covariance matrix as a Hermitian form of the folded density

For a design `t_i = h m_i` (`m : ι → ℤ^d`, any finite index type) and an even, nonnegative, integrable spectral
density `g` with convergent folded series, the real covariance matrix
`Σ[g]_{ij} = ∫_{ℝ^d} g(ω) cos(ω·(t_i - t_j)) dω` (`covMat`, dot product) satisfies

* `covMat_grid_entry`: `Σ[g]_{ij} = ∫_{C_h} g_h(ω) conj(e_{m_i}(ω)) e_{m_j}(ω) dω` (as complex numbers), with the plane
  waves `e_m(ω) = e^{-i⟨ω, hm⟩}` (`gwave`) and `g_h = foldE h g`: folding (`integral_cos_mul_eq_foldSum`) and, as `g_h`
  is even and `C_h` symmetric, `∫_{C_h} g_h sin = 0`;
* `covMat_grid_quad`: `∑_{ij} conj(u_i) v_j Σ[g]_{ij} = ∫_{C_h} g_h conj(p_u) p_v`, `p_u = ∑_i u_i e_{m_i}`;
* `covMat_grid_quad_gridVec`: for the tapered vectors `a^k_i = h^d χ(t_i) e^{i⟨k,t_i⟩}` (`gridVec`), when `m` is
  injective and `χ` vanishes at the grid points outside the design, `a^{k*}Σ[g]a^l = P_{kl}(g_h)` (`Pkl`): this is
  `E X_k \bar X_l = ⟨Φa^k, Φa^l⟩_{g_h}` for `X_k = ∑_i conj(a^k_i) Y(t_i) = h^d∑_t χ(t)e^{-ik·t}Y(t)`;
  and `conj(a^l) = a^{-l}` (`conj_gridVec`), so `E X_k X_l = a^{k*}Σ[g]a^{-l} = P_{k,-l}(g_h)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set Matrix GaussianLean.Poisson
open scoped Real RealInnerProductSpace ComplexConjugate
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Set integrals over `C_h` (Euclidean coordinates) are set integrals over the closed cell `ccell h`. -/
lemma setIntegral_Ch_eq_ccell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ) (φ : E → F) :
    ∫ ω in Ch h, φ ω = ∫ y in ccell (d := d) h, φ (WithLp.toLp 2 y) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding]
  rfl

lemma integrableOn_Ch_iff_ccell (h : ℝ) (φ : E → ℝ) :
    IntegrableOn φ (Ch h) ↔ IntegrableOn (fun y => φ (WithLp.toLp 2 y)) (ccell (d := d) h) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← hmp.integrableOn_comp_preimage e.measurableEmbedding]
  rfl

/-- An odd function integrates to `0` over the symmetric cube `C_h`. -/
lemma setIntegral_Ch_odd {h : ℝ} {φ : E → ℝ} (hφ : ∀ ω, φ (-ω) = -φ ω) : ∫ ω in Ch h, φ ω = 0 := by
  rw [← integral_indicator (measurableSet_Ch h)]
  have hodd : ∀ ω, (Ch h).indicator φ (-ω) = -(Ch h).indicator φ ω := by
    intro ω
    by_cases hω : ω ∈ Ch h
    · rw [indicator_of_mem (neg_mem_Ch.2 hω), indicator_of_mem hω, hφ]
    · have : -ω ∉ Ch h := fun h' => hω (neg_mem_Ch.1 h')
      rw [indicator_of_notMem this, indicator_of_notMem hω, neg_zero]
  have h1 := integral_neg_eq_self ((Ch h).indicator φ) (volume : Measure E)
  simp_rw [hodd, integral_neg] at h1
  linarith

/-- `⟨ω, h m⟩ = ∑_j ω_j (h m_j)`. -/
lemma inner_smul_zE (h : ℝ) (m : Fin d → ℤ) (ω : E) :
    ⟪ω, h • zE m⟫ = ∑ j, ω j * (h • intVec m) j := by
  simp [PiLp.inner_apply, zE, intVec, mul_comm]

/-- `conj(e_a) e_b = e^{i⟨ω, h(a - b)⟩}`. -/
lemma conj_gwave_mul (h : ℝ) (a b : Fin d → ℤ) (ω : E) :
    conj (gwave h a ω) * gwave h b ω =
      ((Real.cos (∑ j, ω j * (h • intVec (a - b)) j) : ℝ) : ℂ) +
        ((Real.sin (∑ j, ω j * (h • intVec (a - b)) j) : ℝ) : ℂ) * I := by
  have hsub : ∑ j, ω j * (h • intVec (a - b)) j = ⟪ω, h • zE a⟫ - ⟪ω, h • zE b⟫ := by
    rw [inner_smul_zE, inner_smul_zE, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [intVec]; ring
  rw [hsub, gwave, gwave, ← Complex.exp_conj, ← Complex.exp_add]
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

variable (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) {ι : Type*} [Fintype ι]

/-- Hypotheses on the spectral density used for `eq:form` on the grid of step `h`. -/
structure FoldDens (h : ℝ) (g : (Fin d → ℝ) → ℝ) : Prop where
  integrable : Integrable g
  measurable : Measurable g
  nonneg : ∀ ω, 0 ≤ g ω
  even : ∀ ω, g (-ω) = g ω
  summable : ∀ ω, Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q)
  intFold : IntegrableOn (foldSum h g) (ccell h)

lemma FoldDens.integrableOn_foldE {h : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) :
    IntegrableOn (foldE h g) (Ch (d := d) h) :=
  (integrableOn_Ch_iff_ccell h _).2 hg.intFold

/-- The real part of `eq:form`: folding of `∫ g cos`. -/
lemma covMat_grid_entry_re {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    (m : ι → Fin d → ℤ) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) (i j : ι) :
    covMat volume B (fun i => h • intVec (m i)) g i j =
      ∫ ω in Ch h, foldE h g ω * Real.cos (∑ k, ω k * (h • intVec (m i - m j)) k) := by
  have hz : ∀ k, ∃ n : ℤ, (h • intVec (m i - m j)) k = h * n := fun k => ⟨(m i - m j) k, by simp [intVec]⟩
  have hzt : h • intVec (m i) - h • intVec (m j) = h • intVec (m i - m j) := by
    ext k; simp [intVec]; ring
  have h1 : covMat volume B (fun i => h • intVec (m i)) g i j =
      ∫ ω, Real.cos (∑ k, ω k * (h • intVec (m i - m j)) k) * g ω := by
    show ∫ ω, g ω * Real.cos (B ω (h • intVec (m i) - h • intVec (m j))) = _
    rw [hzt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hBdot]; ring
  rw [h1, integral_cos_mul_eq_foldSum hh hg.integrable hg.measurable hg.nonneg hg.summable hg.intFold hz,
    setIntegral_Ch_eq_ccell]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [foldE]
  ring

/-- The imaginary part of `eq:form` vanishes (`g_h` even, `C_h` symmetric). -/
lemma setIntegral_foldE_sin {h : ℝ} {g : (Fin d → ℝ) → ℝ} (hg : ∀ ω, g (-ω) = g ω) (z : Fin d → ℝ) :
    ∫ ω in Ch h, foldE h g ω * Real.sin (∑ k, (ω : E) k * z k) = 0 := by
  refine setIntegral_Ch_odd fun ω => ?_
  rw [foldE_neg_of_even hg]
  have : ∑ k, (-ω) k * z k = -∑ k, ω k * z k := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; simp
  rw [this, Real.sin_neg, mul_neg]

/-- **`eq:form`, entries.** `Σ[g]_{ij} = ∫_{C_h} g_h conj(e_{m_i}) e_{m_j}` on the grid design `t_i = h m_i`. -/
theorem covMat_grid_entry {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    (m : ι → Fin d → ℤ) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) (i j : ι) :
    ((covMat volume B (fun i => h • intVec (m i)) g i j : ℝ) : ℂ) =
      ∫ ω in Ch h, ((foldE h g ω : ℝ) : ℂ) * (conj (gwave h (m i) ω) * gwave h (m j) ω) := by
  have hre := covMat_grid_entry_re B hh hBdot m hg i j
  have him := setIntegral_foldE_sin (h := h) hg.even (h • intVec (m i - m j))
  have e : ∀ ω : E, ((foldE h g ω : ℝ) : ℂ) * (conj (gwave h (m i) ω) * gwave h (m j) ω) =
      (((foldE h g ω * Real.cos (∑ k, ω k * (h • intVec (m i - m j)) k)) : ℝ) : ℂ) +
        (((foldE h g ω * Real.sin (∑ k, ω k * (h • intVec (m i - m j)) k)) : ℝ) : ℂ) * I := by
    intro ω; rw [conj_gwave_mul]; push_cast; ring
  generalize h • intVec (m i - m j) = z at hre him e
  have hc : Continuous fun ω : E => Real.cos (∑ k, ω k * z k) := by fun_prop
  have hs : Continuous fun ω : E => Real.sin (∑ k, ω k * z k) := by fun_prop
  have hF := hg.integrableOn_foldE (d := d)
  have i1 : IntegrableOn (fun ω => foldE h g ω * Real.cos (∑ k, ω k * z k)) (Ch h) :=
    hF.mul_continuousOn hc.continuousOn (isCompact_Ch h)
  have i2 : IntegrableOn (fun ω => foldE h g ω * Real.sin (∑ k, ω k * z k)) (Ch h) :=
    hF.mul_continuousOn hs.continuousOn (isCompact_Ch h)
  have h2 : ∫ ω in Ch h, (((foldE h g ω * Real.sin (∑ k, ω k * z k)) : ℝ) : ℂ) * I =
      (((∫ ω in Ch h, foldE h g ω * Real.sin (∑ k, ω k * z k)) : ℝ) : ℂ) * I := by
    rw [integral_mul_const, integral_complex_ofReal]
  have h1 : ∫ ω in Ch h, (((foldE h g ω * Real.cos (∑ k, ω k * z k)) : ℝ) : ℂ) =
      (((∫ ω in Ch h, foldE h g ω * Real.cos (∑ k, ω k * z k)) : ℝ) : ℂ) := integral_complex_ofReal
  have j1 : Integrable (fun ω : E => (((foldE h g ω * Real.cos (∑ k, ω k * z k)) : ℝ) : ℂ))
      (volume.restrict (Ch h)) := i1.ofReal
  have j2 : Integrable (fun ω : E => (((foldE h g ω * Real.sin (∑ k, ω k * z k)) : ℝ) : ℂ) * I)
      (volume.restrict (Ch h)) := i2.ofReal.mul_const I
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add j1 j2, h1, h2, him, ← hre,
    Complex.ofReal_zero, zero_mul, add_zero]

/-- **`eq:form`.** `∑_{ij} conj(u_i) v_j Σ[g]_{ij} = ∫_{C_h} g_h conj(p_u) p_v`, `p_u = ∑_i u_i e_{m_i}`. -/
theorem covMat_grid_quad {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    (m : ι → Fin d → ℤ) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) (u v : ι → ℂ) :
    ∑ i, ∑ j, conj (u i) * v j * ((covMat volume B (fun i => h • intVec (m i)) g i j : ℝ) : ℂ) =
      ∫ ω in Ch h, ((foldE h g ω : ℝ) : ℂ) *
        (conj (∑ i, u i * gwave h (m i) ω) * ∑ j, v j * gwave h (m j) ω) := by
  have hw := hg.integrableOn_foldE (d := d)
  have hi : ∀ i j : ι, IntegrableOn
      (fun ω => ((foldE h g ω : ℝ) : ℂ) * (conj (u i * gwave h (m i) ω) * (v j * gwave h (m j) ω))) (Ch h) :=
    fun i j => integrableOn_w_mul hw ((Complex.continuous_conj.comp
      (continuous_const.mul (continuous_gwave h (m i)))).mul (continuous_const.mul (continuous_gwave h (m j))))
  have e : ∀ ω, ((foldE h g ω : ℝ) : ℂ) * (conj (∑ i, u i * gwave h (m i) ω) * ∑ j, v j * gwave h (m j) ω) =
      ∑ i, ∑ j, ((foldE h g ω : ℝ) : ℂ) * (conj (u i * gwave h (m i) ω) * (v j * gwave h (m j) ω)) := by
    intro ω
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covMat_grid_entry B hh hBdot m hg i j, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [map_mul]
  ring

/-- `conj(a^l) = a^{-l}` for a real taper. -/
lemma conj_gridVec (h : ℝ) (χ : E → ℝ) (k : E) (n : Fin d → ℤ) :
    conj (gridVec h χ k n) = gridVec h χ (-k) n := by
  unfold gridVec
  rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
  push_cast; ring

/-- When the taper vanishes at the grid points outside the (injective) design, `∑_i a_i e_{m_i} = \widehat{a}`. -/
lemma sum_gridVec_gwave {h : ℝ} {χ : E → ℝ} {m : ι → Fin d → ℤ} (hm : Function.Injective m)
    (hχ : ∀ n, n ∉ Set.range m → χ (h • zE n) = 0) (k ω : E) :
    ∑ i, gridVec h χ k (m i) * gwave h (m i) ω = gridFT h χ k ω := by
  classical
  unfold gridFT
  rw [tsum_eq_sum (s := Finset.univ.image m) fun n hn => by
    rw [gridVec, hχ n (by simpa using hn)]; simp]
  rw [Finset.sum_image fun x _ y _ hxy => hm hxy]
  rfl

/-- **`eq:form` for the tapered coefficients.** With `a^k_i = gridVec h χ k (m_i)`,
`a^{k*}Σ[g]a^l = P_{kl}(g_h)`, i.e. `E X_k \bar X_l = ⟨Φa^k, Φa^l⟩_{g_h}`. -/
theorem covMat_grid_quad_gridVec {h : ℝ} (hh : 0 < h) (hBdot : ∀ ω x, B ω x = ∑ j, ω j * x j)
    {m : ι → Fin d → ℤ} (hm : Function.Injective m) {χ : E → ℝ}
    (hχ : ∀ n, n ∉ Set.range m → χ (h • zE n) = 0) {g : (Fin d → ℝ) → ℝ} (hg : FoldDens h g) (k l : E) :
    ∑ i, ∑ j, conj (gridVec h χ k (m i)) * gridVec h χ l (m j) *
        ((covMat volume B (fun i => h • intVec (m i)) g i j : ℝ) : ℂ) = Pkl (foldE h g) h χ k l := by
  rw [covMat_grid_quad B hh hBdot m hg, Pkl]
  simp only [sum_gridVec_gwave hm hχ]

end GaussianLean.TaperGrid
