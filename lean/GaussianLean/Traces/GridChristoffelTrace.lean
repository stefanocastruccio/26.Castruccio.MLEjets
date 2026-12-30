import GaussianLean.Traces.GramChristoffel
import GaussianLean.Tapers.GridCovarianceReal
import GaussianLean.Fourier.ChristoffelPeriodic
import GaussianLean.Fourier.TaperChristoffel

/-!
# The Christoffel function equals the Gram density; the trace identity on grids

For a positive definite `Σ = specCov x f` (`f ≥ 0` even, integrable) and distinct points `x_j`:
* `cs_two`: the Cauchy–Schwarz step `|∑ w_j e^{i⟨x_j,ω⟩}|² ≤ (w*Σw)(c*Σ⁻¹c + s*Σ⁻¹s)` in real form;
* `christDens_le_gramDens`: **upper half of `eq:christoffel`**, `christDens f T ω ≤ f(ω)e*Σ⁻¹e`
  (the lower half is `gramDens_le_christDens_of_posDef`), so `christDens_eq_gramDens`;
* `gridChrist_eq_gramDens`: on `C_h`, the grid Christoffel density of `F_h` with design `T = {hm_j}` equals
  the Gram density of `F_h 1_{C_h}`;
* `trace_specCov_eq_integral_gridChrist`: **`lem:pc-facts`(i), trace form**:
  `tr(Σ[F]⁻¹Σ[gF]) = ∫_{C_h} g(ω) Π(ω,ω) dω` with `Π(ω,ω) = gridChrist F h T (-ω)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.GridChristoffelTrace

open MeasureTheory Matrix Complex Finset GaussianLean.TaperGrid GaussianLean.Poisson
open scoped RealInnerProductSpace ENNReal ComplexConjugate

variable {n : ℕ}

/-- **Cauchy–Schwarz for two orthogonal test vectors**: for `S ≻ 0`,
`(α·c - β·s)² + (α·s + β·c)² ≤ (αᵀSα + βᵀSβ)(cᵀS⁻¹c + sᵀS⁻¹s)`. -/
theorem cs_two {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (α β c s : Fin n → ℝ) :
    (α ⬝ᵥ c - β ⬝ᵥ s) ^ 2 + (α ⬝ᵥ s + β ⬝ᵥ c) ^ 2 ≤
      (α ⬝ᵥ (S *ᵥ α) + β ⬝ᵥ (S *ᵥ β)) * (c ⬝ᵥ (S⁻¹ *ᵥ c) + s ⬝ᵥ (S⁻¹ *ᵥ s)) := by
  set A := S⁻¹ with hA
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hSA : S * A = 1 := Matrix.mul_nonsing_inv S hdet
  have hST : Sᵀ = S := by
    have := hS.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hAT : Aᵀ = A := by rw [hA, Matrix.transpose_nonsing_inv, hST]
  have hsym : ∀ u v : Fin n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := fun u v => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]
  set ur := α ⬝ᵥ c - β ⬝ᵥ s
  set ui := α ⬝ᵥ s + β ⬝ᵥ c
  set v1 : Fin n → ℝ := ur • c + ui • s
  set v2 : Fin n → ℝ := ui • c - ur • s
  set x1 := A *ᵥ v1
  set x2 := A *ᵥ v2
  have hS1 : S *ᵥ x1 = v1 := by rw [Matrix.mulVec_mulVec, hSA, Matrix.one_mulVec]
  have hS2 : S *ᵥ x2 = v2 := by rw [Matrix.mulVec_mulVec, hSA, Matrix.one_mulVec]
  set Q := c ⬝ᵥ (A *ᵥ c) + s ⬝ᵥ (A *ᵥ s)
  set N := α ⬝ᵥ (S *ᵥ α) + β ⬝ᵥ (S *ᵥ β)
  set U := ur ^ 2 + ui ^ 2
  have ha : α ⬝ᵥ (S *ᵥ x1) + β ⬝ᵥ (S *ᵥ x2) = U := by
    rw [hS1, hS2]
    simp only [v1, v2, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, U]
    ring
  have hX : x1 ⬝ᵥ (S *ᵥ x1) + x2 ⬝ᵥ (S *ᵥ x2) = U * Q := by
    rw [hS1, hS2, dotProduct_comm x1, dotProduct_comm x2]
    simp only [x1, x2, v1, v2, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, U, Q]
    rw [hsym s c]
    ring
  have cs1 := Matrix.PosDef.star_dotProduct_mulVec_mul_le hS α x1
  have cs2 := Matrix.PosDef.star_dotProduct_mulVec_mul_le hS β x2
  simp only [star_trivial] at cs1 cs2
  have hP1 : 0 ≤ α ⬝ᵥ (S *ᵥ α) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg α
  have hP2 : 0 ≤ β ⬝ᵥ (S *ᵥ β) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg β
  have hX1 : 0 ≤ x1 ⬝ᵥ (S *ᵥ x1) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg x1
  have hX2 : 0 ≤ x2 ⬝ᵥ (S *ᵥ x2) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg x2
  have hQ : 0 ≤ Q := by
    have h1 := hS.inv.posSemidef.dotProduct_mulVec_nonneg c
    have h2 := hS.inv.posSemidef.dotProduct_mulVec_nonneg s
    simp only [star_trivial] at h1 h2
    exact add_nonneg h1 h2
  have hN : 0 ≤ N := add_nonneg hP1 hP2
  set a1 := α ⬝ᵥ (S *ᵥ x1)
  set a2 := β ⬝ᵥ (S *ᵥ x2)
  set P1 := α ⬝ᵥ (S *ᵥ α)
  set P2 := β ⬝ᵥ (S *ᵥ β)
  set X1 := x1 ⬝ᵥ (S *ᵥ x1)
  set X2 := x2 ⬝ᵥ (S *ᵥ x2)
  have cross : 2 * (a1 * a2) ≤ P1 * X2 + P2 * X1 := by
    have h4 : (2 * (a1 * a2)) ^ 2 ≤ (P1 * X2 + P2 * X1) ^ 2 := by
      have e1 : (a1 * a2) ^ 2 ≤ (P1 * X1) * (P2 * X2) := by
        rw [mul_pow]; exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg (P1 * X2 - P2 * X1)]
    have := abs_le_of_sq_le_sq' h4 (by positivity)
    exact this.2
  have hU2 : U ^ 2 ≤ N * (U * Q) := by
    calc U ^ 2 = (a1 + a2) ^ 2 := by rw [ha]
      _ ≤ (P1 + P2) * (X1 + X2) := by nlinarith [cross]
      _ = N * (U * Q) := by rw [hX]
  have hU : 0 ≤ U := by positivity
  rcases hU.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hN hQ
  · have : U * U ≤ U * (N * Q) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- `gramDens = f(ω)(cᵀΣ⁻¹c + sᵀΣ⁻¹s)` with `c_j = cos⟨ω,x_j⟩`, `s_j = sin⟨ω,x_j⟩`. -/
lemma gramDens_eq_quad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    (μ : Measure V) (x : Fin n → V) (f : V → ℝ) (ω : V) :
    gramDens μ x f ω = f ω * ((fun j => Real.cos ⟪ω, x j⟫) ⬝ᵥ ((specCov μ x f)⁻¹ *ᵥ fun j => Real.cos ⟪ω, x j⟫) +
      (fun j => Real.sin ⟪ω, x j⟫) ⬝ᵥ ((specCov μ x f)⁻¹ *ᵥ fun j => Real.sin ⟪ω, x j⟫)) := by
  unfold gramDens
  congr 1
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [inner_sub_right, Real.cos_sub]; ring

lemma gramDens_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    {μ : Measure V} {x : Fin n → V} {f : V → ℝ} (hS : (specCov μ x f).PosDef) (hf0 : ∀ ω, 0 ≤ f ω) (ω : V) :
    0 ≤ gramDens μ x f ω := by
  rw [gramDens_eq_quad]
  have h1 := hS.inv.posSemidef.dotProduct_mulVec_nonneg (fun j => Real.cos ⟪ω, x j⟫)
  have h2 := hS.inv.posSemidef.dotProduct_mulVec_nonneg (fun j => Real.sin ⟪ω, x j⟫)
  simp only [star_trivial] at h1 h2
  exact mul_nonneg (hf0 ω) (add_nonneg h1 h2)

lemma gramDens_neg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
    (μ : Measure V) (x : Fin n → V) {f : V → ℝ} (hfe : ∀ ω, f (-ω) = f ω) (ω : V) :
    gramDens μ x f (-ω) = gramDens μ x f ω := by
  simp [gramDens, inner_neg_left, Real.cos_neg, hfe]

variable {d : ℕ}

/-- **`eq:christoffel`, upper half**: for even integrable `f ≥ 0` with `Σ = specCov x f ≻ 0` and injective `x`,
`christDens f T ω ≤ f(ω)e*Σ⁻¹e`, `T = {x_j}` (the extremal polynomial is the Cauchy–Schwarz maximiser). -/
theorem christDens_le_gramDens [DecidableEq (Freq d)] {x : Fin n → Freq d} (hx : Function.Injective x)
    {f : Freq d → ℝ} (hf : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfe : ∀ ω, f (-ω) = f ω)
    (hS : (specCov volume x f).PosDef) (ω : Freq d) :
    Christoffel.christDens f (Finset.univ.image x) ω ≤ ENNReal.ofReal (gramDens volume x f ω) := by
  unfold Christoffel.christDens
  rw [ENNReal.mul_iSup]
  refine iSup_le fun a => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ha => ?_
  set S := specCov volume x f
  set w : Fin n → ℂ := fun j => a (x j)
  have hp : ∀ ω', Christoffel.trigPoly (Finset.univ.image x) a ω' = ∑ j, w j * Christoffel.wave (x j) ω' := by
    intro ω'
    unfold Christoffel.trigPoly
    rw [Finset.sum_image fun i _ j _ hij => hx hij]
  set α : Fin n → ℝ := fun j => (w j).re
  set β : Fin n → ℝ := fun j => (w j).im
  set c : Fin n → ℝ := fun j => Real.cos ⟪ω, x j⟫
  set sn : Fin n → ℝ := fun j => Real.sin ⟪ω, x j⟫
  -- the norm
  have hbd : ∀ ω', ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ≤ ∑ j, ‖w j‖ := fun ω' =>
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_mul, Christoffel.norm_wave, mul_one]))
  have hcont : Continuous fun ω' => ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2 := by
    unfold Christoffel.wave; fun_prop
  have hint : Integrable fun ω' => f ω' * ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2 :=
    hf.mul_bdd (c := (∑ j, ‖w j‖) ^ 2) hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω' => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd ω') 2)
  have hre : ∀ j k, (w j * conj (w k)).re = α j * α k + β j * β k := by
    intro j k; simp only [mul_re, conj_re, conj_im, α, β]; ring
  have hNeq : ∫ ω', f ω' * ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2 = α ⬝ᵥ (S *ᵥ α) + β ⬝ᵥ (S *ᵥ β) := by
    rw [integral_norm_sq_trig hf hfe]
    simp_rw [hre]
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hN1 : α ⬝ᵥ (S *ᵥ α) + β ⬝ᵥ (S *ᵥ β) ≤ 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω' => by have := hf0 ω'; positivity)
    have h2 : Christoffel.wnorm f (Christoffel.trigPoly (Finset.univ.image x) a) =
        ∫⁻ ω', ENNReal.ofReal (f ω' * ‖∑ j, w j * Christoffel.wave (x j) ω'‖ ^ 2) := by
      unfold Christoffel.wnorm
      refine lintegral_congr fun ω' => ?_
      rw [hp, ENNReal.ofReal_mul (hf0 ω'), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), mul_comm]
    rw [h2, ← h1, hNeq] at ha
    exact (ENNReal.ofReal_le_one).1 ha
  -- the point value
  have hval : ‖∑ j, w j * Christoffel.wave (x j) ω‖ ^ 2 =
      (α ⬝ᵥ c - β ⬝ᵥ sn) ^ 2 + (α ⬝ᵥ sn + β ⬝ᵥ c) ^ 2 := by
    have hwv : ∀ j, Christoffel.wave (x j) ω = ((c j : ℝ) : ℂ) + ((sn j : ℝ) : ℂ) * I := by
      intro j
      simp only [Christoffel.wave, real_inner_comm (x j) ω, c, sn]
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp_rw [hwv]
    simp only [re_sum, im_sum, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, dotProduct, α, β]
    have e1 : ∑ j, ((w j).re * (c j + (sn j * 0 - 0 * 1)) - (w j).im * (0 + (sn j * 1 + 0 * 0))) =
        ∑ j, (w j).re * c j - ∑ j, (w j).im * sn j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, ((w j).re * (0 + (sn j * 1 + 0 * 0)) + (w j).im * (c j + (sn j * 0 - 0 * 1))) =
        ∑ j, (w j).re * sn j + ∑ j, (w j).im * c j := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; ring
  have hcs := cs_two hS α β c sn
  rw [← hval] at hcs
  have hQ : 0 ≤ c ⬝ᵥ (S⁻¹ *ᵥ c) + sn ⬝ᵥ (S⁻¹ *ᵥ sn) := by
    have h1 := hS.inv.posSemidef.dotProduct_mulVec_nonneg c
    have h2 := hS.inv.posSemidef.dotProduct_mulVec_nonneg sn
    simp only [star_trivial] at h1 h2
    exact add_nonneg h1 h2
  have hle : ‖∑ j, w j * Christoffel.wave (x j) ω‖ ^ 2 ≤ c ⬝ᵥ (S⁻¹ *ᵥ c) + sn ⬝ᵥ (S⁻¹ *ᵥ sn) :=
    hcs.trans (by nlinarith)
  rw [gramDens_eq_quad, hp, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hf0 ω)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle (hf0 ω))

/-- **`eq:christoffel`**: `christDens f T ω = f(ω)e*Σ⁻¹e` for even integrable `f ≥ 0`, `Σ ≻ 0`, injective `x`. -/
theorem christDens_eq_gramDens [DecidableEq (Freq d)] {x : Fin n → Freq d} (hx : Function.Injective x)
    {f : Freq d → ℝ} (hf : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfe : ∀ ω, f (-ω) = f ω)
    (hS : (specCov volume x f).PosDef) (ω : Freq d) :
    Christoffel.christDens f (Finset.univ.image x) ω = ENNReal.ofReal (gramDens volume x f ω) :=
  le_antisymm (christDens_le_gramDens hx hf hf0 hfe hS ω)
    (gramDens_le_christDens_of_posDef hf hf0 hS hfe ω)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On `C_h` the grid Christoffel density is the Christoffel density of `F_h1_{C_h}`. -/
lemma gridChrist_eq_christDens_indicator (F : ℝ → E → ℝ) (h : ℝ) (T : Finset E) {ω : E}
    (hω : ω ∈ (Ch h : Set E)) :
    Christoffel.gridChrist F h T ω = Christoffel.christDens ((Ch h : Set E).indicator (F h)) T ω := by
  unfold Christoffel.gridChrist Christoffel.christDens
  rw [Set.indicator_of_mem hω]
  simp_rw [Christoffel.wnorm_indicator_Ch]

/-- **The grid Christoffel density is the Gram density** (`lem:christoffel`, equality): for `F_h > 0` even and
integrable on `C_h`, an injective design `m` and `T = {hm_j}`, on `C_h`
`gridChrist F h T ω = F_h(ω)e(ω)*Σ⁻¹e(ω)`, `Σ = specCov (h m_·) (F_h1_{C_h})`. -/
theorem gridChrist_eq_gramDens [DecidableEq E] {F : ℝ → E → ℝ} {h : ℝ} (hh : 0 < h)
    (hpos : ∀ ω, 0 < F h ω) (hev : ∀ ω, F h (-ω) = F h ω) (hint : IntegrableOn (F h) (Ch h))
    {m : Fin n → (Fin d → ℤ)} (hm : Function.Injective m) {ω : E} (hω : ω ∈ (Ch h : Set E)) :
    Christoffel.gridChrist F h (Finset.univ.image fun j => h • zE (m j)) ω =
      ENNReal.ofReal (gramDens volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator (F h)) ω) := by
  rw [gridChrist_eq_christDens_indicator F h _ hω]
  have hx : Function.Injective fun j => h • zE (m j) :=
    (TaperChristoffel.smul_zE_injective hh.ne').comp hm
  refine christDens_eq_gramDens hx ((integrable_indicator_iff (measurableSet_Ch h)).2 hint)
    (fun ω => Set.indicator_nonneg (fun ω _ => (hpos ω).le) ω) (fun ω => ?_)
    (specCov_grid_posDef hh hpos hint hm) ω
  by_cases h1 : ω ∈ (Ch h : Set E)
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (neg_mem_Ch.2 h1), hev]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 => h1 (neg_mem_Ch.1 h2))]

/-- **`lem:pc-facts`(i), trace identity on grids**: for `F_h > 0` even, integrable on `C_h`, `g` with `gF_h`
integrable on `C_h`, an injective design `m`, `T = {hm_j}` and `Σ[w] = specCov (h m_·) (w1_{C_h})`:
`tr(Σ[F_h]⁻¹Σ[gF_h]) = ∫_{C_h} g(ω)Π(ω,ω)dω` with `Π(ω,ω) = gridChrist F h T (-ω)` (real). -/
theorem trace_specCov_eq_integral_gridChrist [DecidableEq E] {F : ℝ → E → ℝ} {h : ℝ} (hh : 0 < h)
    (hpos : ∀ ω, 0 < F h ω) (hev : ∀ ω, F h (-ω) = F h ω) (hint : IntegrableOn (F h) (Ch h))
    {g : E → ℝ} (hgF : IntegrableOn (fun ω => g ω * F h ω) (Ch h))
    {m : Fin n → (Fin d → ℤ)} (hm : Function.Injective m) :
    ((specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator (F h)))⁻¹ *
        specCov volume (fun j => h • zE (m j)) ((Ch h : Set E).indicator fun ω => g ω * F h ω)).trace =
      ∫ ω in Ch h, g ω * (Christoffel.gridChrist F h (Finset.univ.image fun j => h • zE (m j)) (-ω)).toReal := by
  set x : Fin n → E := fun j => h • zE (m j)
  set f := (Ch h : Set E).indicator (F h)
  have hmCh := measurableSet_Ch (d := d) h
  have hfe : ∀ ω, f (-ω) = f ω := fun ω => by
    by_cases h1 : ω ∈ (Ch h : Set E)
    · simp only [f]; rw [Set.indicator_of_mem h1, Set.indicator_of_mem (neg_mem_Ch.2 h1), hev]
    · simp only [f]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 => h1 (neg_mem_Ch.1 h2))]
  have hS := specCov_grid_posDef hh hpos hint hm
  have hgf : (fun ω => g ω * f ω) = (Ch h : Set E).indicator fun ω => g ω * F h ω := by
    funext ω
    by_cases h1 : ω ∈ (Ch h : Set E)
    · simp [f, Set.indicator_of_mem h1]
    · simp [f, Set.indicator_of_notMem h1]
  have hI : Integrable (fun ω => g ω * f ω) := by rw [hgf]; exact (integrable_indicator_iff hmCh).2 hgF
  have key := integral_mul_gramDens (μ := volume) x hI
  rw [hgf] at key
  rw [← key]
  have hz : (fun ω => g ω * gramDens volume x f ω) =
      (Ch h : Set E).indicator fun ω => g ω * gramDens volume x f ω := by
    funext ω
    by_cases h1 : ω ∈ (Ch h : Set E)
    · rw [Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem h1, gramDens]
      simp [f, Set.indicator_of_notMem h1]
  rw [hz, integral_indicator hmCh]
  refine setIntegral_congr_fun hmCh fun ω hω => ?_
  rw [gridChrist_eq_gramDens hh hpos hev hint hm (neg_mem_Ch.2 hω), gramDens_neg volume x hfe,
    ENNReal.toReal_ofReal (gramDens_nonneg hS (fun ω => Set.indicator_nonneg (fun ω _ => (hpos ω).le) ω) ω)]

end GaussianLean.GridChristoffelTrace
