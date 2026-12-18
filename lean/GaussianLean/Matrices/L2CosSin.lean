import GaussianLean.Matrices.L2Compression
import GaussianLean.Traces.DesignInfoSet

/-!
# The cosine/sine `L²` representation of a spectral covariance

For a measure `μ` on a real inner product space `V`, points `x : Fin N → V` and a weight `w ≥ 0`, the spectral
covariance `Σ[w]_{st} = ∫ cos⟨ω, x_s − x_t⟩ w(ω) dμ` (`specCov`) is the Gram matrix in `L²(ν)`, `ν = μ ⊗ count` on
`V × Fin 2` (`csMeas`), of the functions `ψ_s(ω,0) = w(ω)^{1/2}cos⟨ω,x_s⟩`, `ψ_s(ω,1) = w(ω)^{1/2}sin⟨ω,x_s⟩`
(`csWave`), since `cos(a − b) = cos a cos b + sin a sin b`. More generally, for a symbol `g` on `V`,
`∫ g ψ_s ψ_t dν = Σ[g w]_{st}` (`integral_symb_csWave`). Hence, for `B` with rows `B_i`, `φ_i = ∑_s B_{is}ψ_s`:

* `l2Mat_csBasis`: `l2Mat ν φ g = B Σ[g w] Bᵀ`;
* `l2Ortho_csBasis`: `BΣ[w]Bᵀ = 1` ⇒ `φ` is orthonormal in `L²(ν)` (take `B = W⁻¹`, `WWᵀ = Σ[w]`);
* `whiten_csBasis`: `W⁻¹Σ[F]W⁻ᵀ = 1 + l2Mat ν φ (F/w − 1)` for `WWᵀ = Σ[w]`, `w > 0`;
* `lin_csBasis_sq`: `(∑ᵢcᵢφᵢ)(ω,0)² + (∑ᵢcᵢφᵢ)(ω,1)² = w(ω)|∑ₛaₛe^{i⟨x_s,ω⟩}|²`, `a = Bᵀc`
  (the link with the Christoffel function of trigonometric polynomials).
No evenness of `w` is needed: `specCov` is the real part of the complex spectral covariance.
-/

namespace GaussianLean.L2CosSin

open MeasureTheory Matrix GaussianLean.L2Compression
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

/-- `ν = μ ⊗ count` on `V × Fin 2`, as `μ∘(·,0)⁻¹ + μ∘(·,1)⁻¹`. -/
noncomputable def csMeas (μ : Measure V) : Measure (V × Fin 2) :=
  μ.map (fun ω => (ω, (0 : Fin 2))) + μ.map (fun ω => (ω, (1 : Fin 2)))

lemma emb (i : Fin 2) : MeasurableEmbedding (fun ω : V => (ω, i)) := measurableEmbedding_prod_mk_right i

lemma integrable_csMeas {f : V × Fin 2 → ℝ} (h0 : Integrable (fun ω => f (ω, 0)) μ)
    (h1 : Integrable (fun ω => f (ω, 1)) μ) : Integrable f (csMeas μ) :=
  ((emb 0).integrable_map_iff.2 h0).add_measure ((emb 1).integrable_map_iff.2 h1)

lemma integral_csMeas {f : V × Fin 2 → ℝ} (h0 : Integrable (fun ω => f (ω, 0)) μ)
    (h1 : Integrable (fun ω => f (ω, 1)) μ) : ∫ x, f x ∂csMeas μ = ∫ ω, (f (ω, 0) + f (ω, 1)) ∂μ := by
  rw [csMeas, integral_add_measure ((emb 0).integrable_map_iff.2 h0) ((emb 1).integrable_map_iff.2 h1),
    (emb 0).integral_map, (emb 1).integral_map, integral_add h0 h1]

lemma memLp_csMeas {f : V × Fin 2 → ℝ} (h0 : MemLp (fun ω => f (ω, 0)) 2 μ) (h1 : MemLp (fun ω => f (ω, 1)) 2 μ) :
    MemLp f 2 (csMeas μ) :=
  ((emb 0).memLp_map_measure_iff.2 h0).add_measure ((emb 1).memLp_map_measure_iff.2 h1)

/-- `ψ_x(ω,0) = w(ω)^{1/2}cos⟨ω,x⟩`, `ψ_x(ω,1) = w(ω)^{1/2}sin⟨ω,x⟩`. -/
noncomputable def csWave (w : V → ℝ) (x : V) (p : V × Fin 2) : ℝ :=
  Real.sqrt (w p.1) * (if p.2 = 0 then Real.cos ⟪p.1, x⟫_ℝ else Real.sin ⟪p.1, x⟫_ℝ)

lemma csWave_zero (w : V → ℝ) (x ω : V) : csWave w x (ω, 0) = Real.sqrt (w ω) * Real.cos ⟪ω, x⟫_ℝ := by
  simp [csWave]

lemma csWave_one (w : V → ℝ) (x ω : V) : csWave w x (ω, 1) = Real.sqrt (w ω) * Real.sin ⟪ω, x⟫_ℝ := by
  simp [csWave]

lemma continuous_sin_inner (y : V) : Continuous fun ω : V => Real.sin ⟪ω, y⟫_ℝ :=
  Real.continuous_sin.comp (continuous_id.inner continuous_const)

variable {w : V → ℝ}

lemma csWave_pair (hw : ∀ ω, 0 ≤ w ω) (x y ω : V) :
    csWave w x (ω, 0) * csWave w y (ω, 0) + csWave w x (ω, 1) * csWave w y (ω, 1) =
      Real.cos ⟪ω, x - y⟫_ℝ * w ω := by
  rw [csWave_zero, csWave_zero, csWave_one, csWave_one, inner_sub_right, Real.cos_sub]
  have := Real.mul_self_sqrt (hw ω)
  linear_combination (Real.cos ⟪ω, x⟫_ℝ * Real.cos ⟪ω, y⟫_ℝ + Real.sin ⟪ω, x⟫_ℝ * Real.sin ⟪ω, y⟫_ℝ) * this

lemma abs_csWave_mul_le (hw : ∀ ω, 0 ≤ w ω) (x y : V) (p : V × Fin 2) :
    |csWave w x p * csWave w y p| ≤ w p.1 := by
  have hs := Real.mul_self_sqrt (hw p.1)
  have hc : ∀ t : ℝ, |(if p.2 = 0 then Real.cos t else Real.sin t)| ≤ 1 := fun t => by
    split_ifs
    · exact Real.abs_cos_le_one t
    · exact Real.abs_sin_le_one t
  unfold csWave
  rw [show Real.sqrt (w p.1) * (if p.2 = 0 then Real.cos ⟪p.1, x⟫_ℝ else Real.sin ⟪p.1, x⟫_ℝ) *
      (Real.sqrt (w p.1) * (if p.2 = 0 then Real.cos ⟪p.1, y⟫_ℝ else Real.sin ⟪p.1, y⟫_ℝ)) =
      (Real.sqrt (w p.1) * Real.sqrt (w p.1)) * ((if p.2 = 0 then Real.cos ⟪p.1, x⟫_ℝ else Real.sin ⟪p.1, x⟫_ℝ) *
        (if p.2 = 0 then Real.cos ⟪p.1, y⟫_ℝ else Real.sin ⟪p.1, y⟫_ℝ)) by ring, hs, abs_mul, abs_of_nonneg (hw _),
    abs_mul]
  exact mul_le_of_le_one_right (hw _) (mul_le_one₀ (hc _) (abs_nonneg _) (hc _))

lemma norm_symb_csWave_le (hw : ∀ ω, 0 ≤ w ω) {g : V → ℝ} (x y : V) (p : V × Fin 2) :
    ‖g p.1 * (csWave w x p * csWave w y p)‖ ≤ ‖g p.1 * w p.1‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul (g p.1) (w p.1), abs_of_nonneg (hw p.1)]
  exact mul_le_mul_of_nonneg_left (abs_csWave_mul_le hw x y p) (abs_nonneg _)

lemma measurable_csWave (hwm : Measurable w) (x : V) : Measurable (csWave w x) := by
  unfold csWave
  refine (hwm.comp measurable_fst).sqrt.mul ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) ?_ ?_
  · exact (continuous_cos_inner x).measurable.comp measurable_fst
  · exact (continuous_sin_inner x).measurable.comp measurable_fst

/-- **`∫ g ψ_x ψ_y dν = ∫ cos⟨ω, x − y⟩ g w dμ`.** -/
lemma integral_symb_csWave (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) {g : V → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hgw : Integrable (fun ω => g ω * w ω) μ) (x y : V) :
    ∫ p, g p.1 * (csWave w x p * csWave w y p) ∂csMeas μ = ∫ ω, Real.cos ⟪ω, x - y⟫_ℝ * (g ω * w ω) ∂μ := by
  have hi : ∀ i : Fin 2, Integrable (fun ω => g ω * (csWave w x (ω, i) * csWave w y (ω, i))) μ := fun i =>
    hgw.mono (hgm.mul (((measurable_csWave hwm x).comp (emb i).measurable).mul
      ((measurable_csWave hwm y).comp (emb i).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => norm_symb_csWave_le hw x y (ω, i))
  rw [integral_csMeas (f := fun p => g p.1 * (csWave w x p * csWave w y p)) (hi 0) (hi 1)]
  congr 1; funext ω
  have := csWave_pair hw x y ω
  simp only
  linear_combination g ω * this

lemma integrable_symb_csWave (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) {g : V → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hgw : Integrable (fun ω => g ω * w ω) μ) (x y : V) :
    Integrable (fun p => g p.1 * (csWave w x p * csWave w y p)) (csMeas μ) := by
  refine integrable_csMeas (f := fun p => g p.1 * (csWave w x p * csWave w y p)) ?_ ?_ <;>
  exact hgw.mono (hgm.mul (((measurable_csWave hwm x).comp (emb _).measurable).mul
      ((measurable_csWave hwm y).comp (emb _).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => norm_symb_csWave_le hw x y (ω, _))

variable {N : ℕ}

/-- The whitened basis `φ_i = ∑_s B_{is}ψ_{x_s}`. -/
noncomputable def csBasis (w : V → ℝ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    V × Fin 2 → ℝ :=
  fun p => ∑ s, B i s * csWave w (x s) p

/-- **`l2Mat ν φ (g∘fst) = B Σ[g w] Bᵀ`.** -/
theorem l2Mat_csBasis (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) {g : V → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hgw : Integrable (fun ω => g ω * w ω) μ) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) :
    l2Mat (csMeas μ) (csBasis w x B) (fun p => g p.1) = B * specCov μ x (fun ω => g ω * w ω) * Bᵀ := by
  ext i l
  simp only [l2Mat, of_apply, csBasis, specCov]
  have hexp : ∀ p : V × Fin 2, g p.1 * ((∑ s, B i s * csWave w (x s) p) * ∑ t, B l t * csWave w (x t) p) =
      ∑ t, ∑ s, B i s * B l t * (g p.1 * (csWave w (x s) p * csWave w (x t) p)) := fun p => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ =>
    (integrable_symb_csWave hw hwm hgm hgw (x s) (x t)).const_mul _]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun s _ => (integrable_symb_csWave hw hwm hgm hgw (x s) (x t)).const_mul _]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, integral_symb_csWave hw hwm hgm hgw]; ring

lemma memLp_csWave (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : V) :
    MemLp (csWave w x) 2 (csMeas μ) := by
  refine (memLp_two_iff_integrable_sq (measurable_csWave hwm x).aestronglyMeasurable).2 ?_
  have := integrable_symb_csWave (μ := μ) hw hwm (g := fun _ => 1) aestronglyMeasurable_const
    (by simpa using hwi) x x
  simpa [sq] using this

/-- **Orthonormality**: `BΣ[w]Bᵀ = 1` ⇒ `(φ_i)` orthonormal in `L²(ν)`. -/
theorem l2Ortho_csBasis (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (B : Matrix (Fin N) (Fin N) ℝ) (hB : B * specCov μ x w * Bᵀ = 1) : L2Ortho (csMeas μ) (csBasis w x B) where
  memLp i := by
    unfold csBasis
    exact memLp_finsetSum _ fun s _ => (memLp_csWave hw hwm hwi (x s)).const_mul _
  orth i l := by
    have h := l2Mat_csBasis (μ := μ) hw hwm (g := fun _ => 1) aestronglyMeasurable_const (by simpa using hwi) x B
    simp only [one_mul] at h
    have := congrFun (congrFun h i) l
    simp only [l2Mat, of_apply, one_mul] at this
    rw [this, show (fun ω => w ω) = w from rfl, hB, Matrix.one_apply]

/-- **Whitening**: for `WWᵀ = Σ[w]`, `w > 0`, `W⁻¹Σ[F]W⁻ᵀ = 1 + l2Mat ν φ (F/w − 1)`, `φ = csBasis w x W⁻¹`. -/
theorem whiten_csBasis (hw : ∀ ω, 0 < w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (W : Matrix (Fin N) (Fin N) ℝ) (hW : IsUnit W.det) (hWW : W * Wᵀ = specCov μ x w)
    {F : V → ℝ} (hFi : Integrable F μ) :
    W⁻¹ * specCov μ x F * W⁻¹ᵀ = 1 + l2Mat (csMeas μ) (csBasis w x W⁻¹) (fun p => F p.1 / w p.1 - 1) := by
  have hgw : (fun ω => (F ω / w ω - 1) * w ω) = fun ω => F ω - w ω := by
    funext ω; field_simp [(hw ω).ne']
  have hl := l2Mat_csBasis (μ := μ) (fun ω => (hw ω).le) hwm (g := fun ω => F ω / w ω - 1)
    ((hFi.1.aemeasurable.div hwm.aemeasurable).aestronglyMeasurable.sub aestronglyMeasurable_const) (by rw [hgw]; exact hFi.sub hwi) x W⁻¹
  rw [hl, hgw, specCov_sub' x hFi hwi, Matrix.mul_sub, Matrix.sub_mul, ← hWW]
  have h1 : W⁻¹ * (W * Wᵀ) * W⁻¹ᵀ = 1 := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hW, Matrix.one_mul, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ hW, Matrix.transpose_one]
  rw [h1]; abel

/-- **Value identity**: `(∑cᵢφᵢ)(ω,0)² + (∑cᵢφᵢ)(ω,1)² = w(ω)·|∑ₛ aₛ e^{i⟨x_s,ω⟩}|²` with `a = Bᵀc`. -/
theorem lin_csBasis_sq (hw : ∀ ω, 0 ≤ w ω) (x : Fin N → V) (B : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) (ω : V) :
    lin (csBasis w x B) c (ω, 0) ^ 2 + lin (csBasis w x B) c (ω, 1) ^ 2 =
      w ω * ‖∑ s, ((Bᵀ *ᵥ c) s : ℂ) * Complex.exp ((⟪x s, ω⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 := by
  have hlin : ∀ i : Fin 2, lin (csBasis w x B) c (ω, i) = ∑ s, (Bᵀ *ᵥ c) s * csWave w (x s) (ω, i) := fun i => by
    simp only [lin, csBasis, mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, hlin]
  simp only [csWave_zero, csWave_one]
  set a := Bᵀ *ᵥ c
  have hexp : ∑ s, (a s : ℂ) * Complex.exp ((⟪x s, ω⟫_ℝ : ℂ) * Complex.I) =
      ⟨∑ s, a s * Real.cos ⟪ω, x s⟫_ℝ, ∑ s, a s * Real.sin ⟪ω, x s⟫_ℝ⟩ := by
    apply Complex.ext
    · simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [real_inner_comm, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    · simp only [Complex.im_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [real_inner_comm, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [hexp, Complex.sq_norm, Complex.normSq_mk]
  have hs := Real.mul_self_sqrt (hw ω)
  have hc : ∑ s, a s * (Real.sqrt (w ω) * Real.cos ⟪ω, x s⟫_ℝ) =
      Real.sqrt (w ω) * ∑ s, a s * Real.cos ⟪ω, x s⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have hsn : ∑ s, a s * (Real.sqrt (w ω) * Real.sin ⟪ω, x s⟫_ℝ) =
      Real.sqrt (w ω) * ∑ s, a s * Real.sin ⟪ω, x s⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [hc, hsn]
  linear_combination ((∑ s, a s * Real.cos ⟪ω, x s⟫_ℝ) ^ 2 + (∑ s, a s * Real.sin ⟪ω, x s⟫_ℝ) ^ 2) * hs

/-- **Christoffel bound for the cosine/sine basis**: if every trigonometric polynomial `p_a = ∑ₛaₛe^{i⟨x_s,·⟩}`
with `∫ w|p_a|² dμ ≤ 1` satisfies `w(ω)|p_a(ω)|² ≤ κ`, then `Π(x,x) = ∑ᵢφᵢ(x)² ≤ κ` at `x = (ω,ε)`. -/
theorem chrW_csBasis_le (hw : ∀ ω, 0 ≤ w ω) (hwm : Measurable w) (hwi : Integrable w μ) (x : Fin N → V)
    (B : Matrix (Fin N) (Fin N) ℝ) (hB : B * specCov μ x w * Bᵀ = 1) (ω : V) (ε : Fin 2) {κ : ℝ}
    (h : ∀ a : Fin N → ℝ,
      ∫ ω', w ω' * ‖∑ s, (a s : ℂ) * Complex.exp ((⟪x s, ω'⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 ∂μ ≤ 1 →
        w ω * ‖∑ s, (a s : ℂ) * Complex.exp ((⟪x s, ω⟫_ℝ : ℂ) * Complex.I)‖ ^ 2 ≤ κ) :
    chrW (csBasis w x B) (ω, ε) ≤ κ := by
  have hO := l2Ortho_csBasis hw hwm hwi x B hB
  refine chrW_le_of_unit _ _ fun c hc => ?_
  have hL := memLp_lin hO c
  have hLi : ∀ i : Fin 2, Integrable (fun ω' => lin (csBasis w x B) c (ω', i) ^ 2) μ := fun i => by
    have h1 : MemLp (lin (csBasis w x B) c) 2 (μ.map fun ω' => (ω', i)) := by
      fin_cases i
      · exact hL.left_of_add_measure
      · exact hL.right_of_add_measure
    exact ((emb i).memLp_map_measure_iff.1 h1).integrable_sq
  have hint := integral_lin_sq hO c
  rw [integral_csMeas (f := fun p => lin (csBasis w x B) c p ^ 2) (hLi 0) (hLi 1)] at hint
  simp_rw [lin_csBasis_sq hw] at hint
  have hk := h _ (hint.le.trans hc)
  have hsq := lin_csBasis_sq hw x B c ω
  have h0 := sq_nonneg (lin (csBasis w x B) c (ω, 0))
  have h1 := sq_nonneg (lin (csBasis w x B) c (ω, 1))
  fin_cases ε
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith

end GaussianLean.L2CosSin
