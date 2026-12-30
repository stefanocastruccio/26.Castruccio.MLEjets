import GaussianLean.Tapers.WeightedL2
import GaussianLean.Traces.GramChristoffel
import GaussianLean.Matrices.ModelCoords
import GaussianLean.Tapers.GramUniform

/-!
# Whitened exponentials in `L²(f)` and complex coordinates

For an even, integrable, nonnegative spectral density `f` on `ℝ^d` and points `x : Fin N → ℝ^d`:
* `inner_vec_wave`: `⟪[e^{i⟨x,·⟩}], [e^{i⟨y,·⟩}]⟫_{L²(f)} = ∫ cos⟨ω, x − y⟩ f(ω) dω` (`f` even);
* `orthonormal_whiten_wave`: if `BΣBᵀ = 1`, `Σ = specCov x f`, then `φ_i = ∑_s B_{is}[e^{i⟨x_s,·⟩}]` is orthonormal;
* `synth_whiten`: with `B = W⁻¹`, `∑_i (Wᵀa)_i φ_i = ∑_s a_s [e^{i⟨x_s,·⟩}]` (complex coordinates of a trigonometric
  polynomial in the whitened basis);
* `star_whiten_quad`: `(Wᵀa)^*(W⁻¹SW⁻ᵀ)(Wᵀa) = a^*Sa`;
* `specCov_symmetrize`: `specCov x h = specCov x h_sym`, `h_sym(ω) = (h(ω) + h(−ω))/2`;
* `re_star_specCov_quad`: for even `h`, `Re(a^*Σ[h]a) = ∫ h |∑_s a_s e^{i⟨x_s,ω⟩}|² dω`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Matrix Complex GaussianLean.WeightedL2 GaussianLean.Taper
open scoped InnerProductSpace ComplexConjugate

namespace GaussianLean.WaveCoords

variable {d N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma memLp_wave {f : E → ℝ} (hf : Integrable f) (x : E) :
    MemLp (Christoffel.wave x) 2 (wμ volume f) :=
  memLp_of_bound hf (by unfold Christoffel.wave; fun_prop) (C := 1) fun ω => by
    simp [Christoffel.wave, Complex.norm_exp_ofReal_mul_I]

/-- **`⟪[e^{i⟨x,·⟩}], [e^{i⟨y,·⟩}]⟫ = ∫ cos⟨ω, x − y⟩ f`** for even `f`. -/
theorem inner_vec_wave {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f)
    (hfe : ∀ ω, f (-ω) = f ω) (x y : E) :
    ⟪vec volume f (Christoffel.wave x), vec volume f (Christoffel.wave y)⟫_ℂ =
      ((∫ ω, Real.cos ⟪ω, x - y⟫_ℝ * f ω : ℝ) : ℂ) := by
  rw [inner_vec hfm hf0 (memLp_wave hf x) (memLp_wave hf y)]
  have hpt : ∀ ω : E, ((f ω : ℝ) : ℂ) * (conj (Christoffel.wave x ω) * Christoffel.wave y ω) =
      ((f ω * Real.cos ⟪ω, x - y⟫_ℝ : ℝ) : ℂ) - ((f ω * Real.sin ⟪ω, x - y⟫_ℝ : ℝ) : ℂ) * I := by
    intro ω
    simp only [Christoffel.wave, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ← Complex.exp_add]
    have : (((⟪x, ω⟫_ℝ : ℝ) : ℂ) * -I + ((⟪y, ω⟫_ℝ : ℝ) : ℂ) * I) = (((-⟪ω, x - y⟫_ℝ : ℝ)) : ℂ) * I := by
      rw [inner_sub_right, real_inner_comm ω x, real_inner_comm ω y]; push_cast; ring
    rw [this, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp_rw [hpt]
  have h1 : Integrable (fun ω : E => ((f ω * Real.cos ⟪ω, x - y⟫_ℝ : ℝ) : ℂ)) :=
    (integrable_mul_cos' hf (x - y)).ofReal
  have h2 : Integrable (fun ω : E => ((f ω * Real.sin ⟪ω, x - y⟫_ℝ : ℝ) : ℂ) * I) :=
    ((integrable_mul_sin' hf (x - y)).ofReal).mul_const I
  rw [integral_sub h1 h2, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_sin_even hfe, ofReal_zero, zero_mul, sub_zero]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

/-- **Whitened exponentials are orthonormal in `L²(f)`.** -/
theorem orthonormal_whiten_wave {f : E → ℝ} (hfm : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f)
    (hfe : ∀ ω, f (-ω) = f ω) (x : Fin N → E) (B : Matrix (Fin N) (Fin N) ℝ)
    (hB : B * specCov volume x f * Bᵀ = 1) :
    Orthonormal ℂ (fun i => ∑ s, ((B i s : ℝ) : ℂ) • vec volume f (Christoffel.wave (x s))) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrFun (congrFun hB i) j
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_ofReal]
  simp_rw [inner_vec_wave hfm hf0 hf hfe]
  rw [Matrix.one_apply] at h
  have h' : ((B * specCov volume x f * Bᵀ) i j : ℂ) = ((if i = j then 1 else 0 : ℝ) : ℂ) := by rw [h]
  rw [show ((if i = j then (1 : ℂ) else 0)) = ((if i = j then 1 else 0 : ℝ) : ℂ) by split_ifs <;> simp, ← h']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, specCov, Matrix.of_apply, ofReal_sum, ofReal_mul,
    Finset.sum_mul]
  have hc : ∀ s t, (∫ ω, Real.cos ⟪ω, x s - x t⟫_ℝ * f ω) = ∫ ω, Real.cos ⟪ω, x t - x s⟫_ℝ * f ω := by
    intro s t
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [← neg_sub, inner_neg_right, Real.cos_neg]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hc]; ring

/-- **Complex coordinates in the whitened basis**: `∑_i (Wᵀa)_i φ_i = ∑_s a_s e_s`, `φ_i = ∑_s (W⁻¹)_{is}e_s`. -/
theorem synth_whiten {M : Type*} [AddCommGroup M] [Module ℂ M] (e : Fin N → M) (W : Matrix (Fin N) (Fin N) ℝ)
    (hW : IsUnit W.det) (a : Fin N → ℂ) :
    ∑ i, ((Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a) i • ∑ s, ((W⁻¹ i s : ℝ) : ℂ) • e s = ∑ s, a s • e s := by
  have hWB : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv _ hW
  have hco : ∀ s, ∑ i, ((Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a) i * ((W⁻¹ i s : ℝ) : ℂ) = a s := by
    intro s
    have hs : ∀ t, ∑ i, ((W t i : ℝ) : ℂ) * ((W⁻¹ i s : ℝ) : ℂ) = if t = s then 1 else 0 := by
      intro t
      have := congrFun (congrFun hWB t) s
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← ofReal_one, ← ofReal_zero, ← apply_ite (fun r : ℝ => (r : ℂ)), ← this]
      push_cast; rfl
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, mul_comm (a _), ← mul_assoc, ← Finset.sum_mul, hs]
    simp
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_smul, hco]

lemma map_ofReal_mul (M P : Matrix (Fin N) (Fin N) ℝ) :
    (M * P).map (fun r : ℝ => (r : ℂ)) = M.map (fun r : ℝ => (r : ℂ)) * P.map (fun r : ℝ => (r : ℂ)) :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- **`(Wᵀa)^*(W⁻¹SW⁻ᵀ)(Wᵀa) = a^*Sa`.** -/
theorem star_whiten_quad (W S : Matrix (Fin N) (Fin N) ℝ) (hW : IsUnit W.det) (a : Fin N → ℂ) :
    star ((Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a) ⬝ᵥ
        (((W⁻¹ * S * W⁻¹ᵀ).map (fun r : ℝ => (r : ℂ))) *ᵥ ((Wᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ a)) =
      star a ⬝ᵥ ((S.map (fun r : ℝ => (r : ℂ))) *ᵥ a) := by
  have hWB : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv _ hW
  have hct : (Wᵀ.map (fun r : ℝ => (r : ℂ)))ᴴ = W.map (fun r : ℝ => (r : ℂ)) := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [Matrix.star_mulVec, hct, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← map_ofReal_mul, ← map_ofReal_mul]
  congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWB, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
    hWB, Matrix.transpose_one, Matrix.mul_one]

/-- **`specCov x h = specCov x h_sym`**, `h_sym(ω) = (h(ω) + h(−ω))/2`. -/
theorem specCov_symmetrize {h : E → ℝ} (hh : Integrable h) (x : Fin N → E) :
    specCov volume x h = specCov volume x (fun ω => (h ω + h (-ω)) / 2) := by
  ext j k
  simp only [specCov, Matrix.of_apply]
  have h1 := integrable_mul_cos' hh (x j - x k)
  have h2 : Integrable fun ω : E => h (-ω) * Real.cos ⟪ω, x j - x k⟫_ℝ := by
    have := (integrable_mul_cos' hh (x j - x k)).comp_neg
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [inner_neg_left, Real.cos_neg]
  have hneg : ∫ ω : E, h (-ω) * Real.cos ⟪ω, x j - x k⟫_ℝ = ∫ ω : E, h ω * Real.cos ⟪ω, x j - x k⟫_ℝ := by
    have := integral_neg_eq_self (fun ω : E => h ω * Real.cos ⟪ω, x j - x k⟫_ℝ) volume
    simpa [inner_neg_left, Real.cos_neg] using this
  have e : (fun ω : E => Real.cos ⟪ω, x j - x k⟫_ℝ * ((h ω + h (-ω)) / 2)) =
      fun ω => (h ω * Real.cos ⟪ω, x j - x k⟫_ℝ + h (-ω) * Real.cos ⟪ω, x j - x k⟫_ℝ) / 2 := by
    funext ω; ring
  rw [e, integral_div, integral_add h1 h2, hneg]
  have e2 : (fun ω : E => Real.cos ⟪ω, x j - x k⟫_ℝ * h ω) = fun ω => h ω * Real.cos ⟪ω, x j - x k⟫_ℝ := by
    funext ω; ring
  rw [e2]; ring

/-- **`Re(a^*Σ[h]a) = ∫ h|∑_s a_s e^{i⟨x_s,ω⟩}|²`** for even integrable `h`. -/
theorem re_star_specCov_quad {h : E → ℝ} (hh : Integrable h) (hhe : ∀ ω, h (-ω) = h ω) (x : Fin N → E)
    (a : Fin N → ℂ) :
    (star a ⬝ᵥ (((specCov volume x h).map (fun r : ℝ => (r : ℂ))) *ᵥ a)).re =
      ∫ ω, h ω * ‖∑ s, a s * Christoffel.wave (x s) ω‖ ^ 2 := by
  rw [integral_norm_sq_trig hh hhe a x]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.star_def, mul_re, conj_re, conj_im, ofReal_re, ofReal_im, mul_im]
  ring

/-- **`⟪q_k/‖q_k‖, q_l/‖q_l‖⟫_{L²(f)} = G̃_{kl}`** (`gramT`; the computation inside `norm_sum_nrmz_qVec_le`). -/
theorem inner_nrmz_qVec {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hfi : Integrable f)
    {χ : E → ℝ} (hχ : IsTaper χ) (k l : E) :
    ⟪GaussianLean.ModelClose.nrmz ℂ (qVec f χ k), GaussianLean.ModelClose.nrmz ℂ (qVec f χ l)⟫_ℂ =
      TaperGrid.gramT f χ k l := by
  simp only [GaussianLean.ModelClose.nrmz, inner_smul_left, inner_smul_right, TaperGrid.norm_qVec hf hfi hχ,
    inner_qVec hf.meas (fun ω => (hf.pos ω).le) hfi hχ, TaperGrid.gramT]
  have hq : ∀ k, 0 ≤ qnorm f (angFT (cplx χ)) k := fun k =>
    integral_nonneg fun ω => mul_nonneg (hf.pos ω).le (sq_nonneg _)
  rw [Real.sqrt_mul (hq _), Complex.ofReal_mul]
  simp only [RCLike.conj_ofReal, Complex.conj_ofReal]
  field_simp
  rw [map_div₀, map_one, RCLike.conj_ofReal]
  simp only [show ∀ x : ℝ, (RCLike.ofReal x : ℂ) = (x : ℂ) from fun x => rfl]
  ring

end GaussianLean.WaveCoords
