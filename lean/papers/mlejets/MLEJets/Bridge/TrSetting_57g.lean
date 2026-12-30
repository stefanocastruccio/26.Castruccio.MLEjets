import MLEJets.Bridge.HilbertTrace_56g
import MLEJets.WendlandGauss
import GaussianLean.Traces.GramChristoffel
import GaussianLean.Traces.NoisyDesign
import GaussianLean.Matrices.Whitening

/-!
# The trace framework of `sec:tr-rep`, general designs, with and without noise

Paper: `supp/tool_trace.tex`, Section `sec:tr-rep`. True spectral density `f₀` (`Dens_57g`: measurable, integrable, even,
positive), noise standard deviation `s = σ_ε` (`s = 0`: no measurement error), locations `t₁,…,tₙ ∈ ℝ^d`
(`GoodPts_57g`: distinct if `s = 0`, arbitrary if `s ≠ 0`).

* `HE_57g f₀ n = L²(f₀dω) ⊕ ℂⁿ`, a complex Hilbert space (for `s = 0` all vectors used have second component `0`, so this is
  `L²(f₀dω)`);
* `obs_57g k = v_k = (e^{i⟨t_k,·⟩}, σ_ε e_k)`; `V = span{v_k}`; `Pi_57g` the orthogonal projection onto `V`;
* `G = g ⊕ cI`: `act_57g g c (u₁,u₂) = (g u₁, c u₂)`, the multiplication operator, for `g` real, even, `∫g²f₀ < ∞`
  (`Symb_57g`; `g` need not be bounded, `act_57g` is only used on `V`);
* `GPi_57g g c = GΠ` and `cmp_57g g c = ΠGΠ` as bounded operators on `H` (`GPi_apply_57g`, `cmp_apply_57g`);
* `Mmat_57g g c = M[G]`, `M[G]_{kl} = ∫e^{i⟨t_k-t_l,ω⟩}g f₀ + cσ_ε²δ_{kl}` (real, as `gf₀` is even), `Sig0_57g = Σ₀ = M[1]`;
* `phi_57g i = ∑_k(Σ₀^{-1/2})_{ik}v_k`.
Traces and Hilbert–Schmidt norms are `HasTr_56g`, `HasHS_56g` (sums over every Hilbert basis of `H`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TrR57g

open MeasureTheory Matrix GaussianLean MLEJets.TraceR56g
open scoped InnerProductSpace ComplexConjugate ENNReal

/-! ### Abstract part -/
section Abstract

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- `x ↦ ∑_{kl}W_{kl}⟨v_l,x⟩u_k`. -/
def genOp_57g (v u : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) : H →L[ℂ] H :=
  ∑ k, ∑ l, (W k l : ℂ) • (innerSL ℂ (v l)).smulRight (u k)

lemma genOp_apply_57g (v u : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) (x : H) :
    genOp_57g v u W x = ∑ k, ∑ l, ((W k l : ℂ) * ⟪v l, x⟫_ℂ) • u k := by
  simp only [genOp_57g, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

lemma genOp_self_57g (v : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) : genOp_57g v v W = projOp_56g v W := rfl

lemma comp_genOp_57g (T : H →L[ℂ] H) (v u : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) :
    T ∘L genOp_57g v u W = genOp_57g v (fun k => T (u k)) W := by
  ext x; simp only [ContinuousLinearMap.comp_apply, genOp_apply_57g, map_sum, map_smul]

lemma hasTr_genOp_57g (v u : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) :
    HasTr_56g (genOp_57g v u W) (∑ k, ∑ l, (W k l : ℂ) * ⟪v l, u k⟫_ℂ) := by
  intro ι b
  have h := hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun k _ =>
    hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun l _ =>
      (b.hasSum_inner_mul_inner (v l) (u k)).mul_left (W k l : ℂ)
  refine h.congr_fun fun i => ?_
  rw [genOp_apply_57g]
  simp only [inner_sum, inner_smul_right, mul_assoc]

/-- `∑‖Tb_i‖²` for `T = genOp v u W`, `v` with Gram matrix `G = W⁻¹` (`W` symmetric). -/
lemma hasHS_genOp_57g {v : Fin n → H} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) (hGT : Gᵀ = G)
    (hv : ∀ k l, ⟪v k, v l⟫_ℂ = (G k l : ℂ)) (u : Fin n → H) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : ∀ k l, ⟪u k, u l⟫_ℂ = (Q k l : ℂ)) :
    HasHS_56g (genOp_57g v u G⁻¹) (G⁻¹ * Q).trace := by
  -- `T*T = genOp v (T*u) W`, `T* = genOp u v W`
  have hWT : ∀ k l, G⁻¹ k l = G⁻¹ l k := fun k l => by
    have : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGT]
    exact (congrFun (congrFun this k) l).symm
  have hadj : ∀ x y, ⟪x, genOp_57g u v G⁻¹ y⟫_ℂ = ⟪genOp_57g v u G⁻¹ x, y⟫_ℂ := by
    intro x y
    simp only [genOp_apply_57g, inner_sum, sum_inner, inner_smul_right, inner_smul_left, map_mul, Complex.conj_ofReal,
      inner_conj_symm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hWT l k]; ring
  refine hasHS_of_hasTr_56g (A := genOp_57g u v G⁻¹ ∘L genOp_57g v u G⁻¹)
    (fun x => by rw [ContinuousLinearMap.comp_apply, hadj]) ?_
  rw [comp_genOp_57g]
  convert hasTr_genOp_57g v (fun k => genOp_57g u v G⁻¹ (u k)) G⁻¹ using 1
  have e : ∀ l k, ⟪v l, genOp_57g u v G⁻¹ (u k)⟫_ℂ = (Q l k : ℂ) := by
    intro l k
    rw [genOp_apply_57g]
    simp only [inner_sum, inner_smul_right, hv, hQ]
    have h1 : G * (G⁻¹ * Q) = Q := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
    have h2 := congrFun (congrFun h1 l) k
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.mul_apply] at h2
    rw [← h2]; push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [e, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  push_cast; rfl

end Abstract

/-! ### The concrete setting -/

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A spectral density: measurable, integrable, even, positive. -/
structure Dens_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  measurable : Measurable f₀
  integrable : Integrable f₀
  even : ∀ ω, f₀ (-ω) = f₀ ω
  pos : ∀ ω, 0 < f₀ ω

/-- A symbol of the paper: `g` real, even, (measurable,) `∫g²f₀ < ∞`. -/
structure Symb_57g (f₀ g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  measurable : Measurable g
  even : ∀ ω, g (-ω) = g ω
  sq : Integrable fun ω => g ω ^ 2 * f₀ ω

/-- The locations are distinct if there is no noise; no condition with noise. -/
def GoodPts_57g (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) : Prop := s ≠ 0 ∨ Function.Injective t

/-- `f₀(ω)dω`. -/
def nuF_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)

/-- `L²(f₀) ⊕ ℓ²(T_n)`. -/
abbrev HE_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) : Type :=
  WithLp 2 (Lp ℂ 2 (nuF_57g f₀) × EuclideanSpace ℂ (Fin n))

/-- `e^{i⟨t_k,ω⟩}`. -/
def ek_57g (t : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) (ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * (⟪t k, ω⟫_ℝ : ℂ))

/-- The class of a function in `L²(f₀)` (`0` if it is not square integrable). -/
def cls_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℂ) : Lp ℂ 2 (nuF_57g f₀) :=
  open Classical in if h : MemLp u 2 (nuF_57g f₀) then h.toLp u else 0

/-- `Gv_k = (g e^{i⟨t_k,·⟩}, cσ_ε e_k)`, `G = g ⊕ cI`. -/
def Gobs_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (k : Fin n) : HE_57g f₀ n :=
  WithLp.toLp 2 (cls_57g f₀ fun ω => (g ω : ℂ) * ek_57g t k ω, EuclideanSpace.single k ((c * s : ℝ) : ℂ))

/-- `v_k = (e^{i⟨t_k,·⟩}, σ_ε e_k)`. -/
def obs_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) :
    HE_57g f₀ n :=
  WithLp.toLp 2 (cls_57g f₀ (ek_57g t k), EuclideanSpace.single k ((s : ℝ) : ℂ))

/-- `M[G] = (⟨Gv_k,v_l⟩)_{kl} = (∫e^{i⟨t_k-t_l,ω⟩}g f₀ dω + cσ_ε²δ_{kl})_{kl}`, `G = g ⊕ cI`. -/
def Mmat_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  specCov volume t (fun ω => g ω * f₀ ω) + (c * s ^ 2) • 1

/-- `Σ₀ = (K₀(t_k-t_l) + σ_ε²δ_{kl})_{kl}`, `K₀(x) = ∫e^{i⟨x,ω⟩}f₀`. -/
def Sig0_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  specCov volume t f₀ + (s ^ 2) • 1

/-- `V = span{v_k}`. -/
def VE_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) :
    Submodule ℂ (HE_57g f₀ n) := Submodule.span ℂ (Set.range (obs_57g f₀ s t))

instance (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) :
    (VE_57g f₀ s t).HasOrthogonalProjection := hasProj_span_56g _

/-- `Π`, the orthogonal projection onto `V`. -/
def Pi_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) :
    HE_57g f₀ n →L[ℂ] HE_57g f₀ n := (VE_57g f₀ s t).starProjection

/-- The multiplication operator `G = g ⊕ cI`: `(u₁,u₂) ↦ (g u₁, c u₂)` (first component `0` if `g u₁ ∉ L²(f₀)`). -/
def act_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (u : HE_57g f₀ n) :
    HE_57g f₀ n :=
  WithLp.toLp 2 (cls_57g f₀ fun ω => (g ω : ℂ) * u.fst ω, (c : ℂ) • u.snd)

/-- `GΠ`. -/
def GPi_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) : HE_57g f₀ n →L[ℂ] HE_57g f₀ n :=
  genOp_57g (obs_57g f₀ s t) (Gobs_57g f₀ s t g c) (Sig0_57g f₀ s t)⁻¹

/-- `ΠGΠ`. -/
def cmp_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) : HE_57g f₀ n →L[ℂ] HE_57g f₀ n :=
  Pi_57g f₀ s t ∘L GPi_57g f₀ s t g c

/-- `φ_i = ∑_k(Σ₀^{-1/2})_{ik}v_k`. -/
def phi_57g (f₀ : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    HE_57g f₀ n :=
  ∑ k, ((invSqrt (Sig0_57g f₀ s t) i k : ℝ) : ℂ) • obs_57g f₀ s t k

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

lemma continuous_ek_57g (k : Fin n) : Continuous (ek_57g t k) := by unfold ek_57g; fun_prop

lemma norm_ek_57g (k : Fin n) (ω : E) : ‖ek_57g t k ω‖ = 1 := by
  unfold ek_57g; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma symb_const_57g (hf : Dens_57g f₀) (a : ℝ) : Symb_57g f₀ fun _ => a :=
  ⟨measurable_const, fun _ => rfl, hf.integrable.const_mul _⟩

lemma symb_mul_integrable_57g (hf : Dens_57g f₀) {g g' : E → ℝ} (hg : Symb_57g f₀ g) (hg' : Symb_57g f₀ g') :
    Integrable fun ω => g ω * g' ω * f₀ ω := by
  refine (hg.sq.add hg'.sq).mono' ((hg.measurable.mul hg'.measurable).mul hf.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have h0 := (hf.pos ω).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, Pi.add_apply, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [abs_mul, ← sq_abs (g ω), ← sq_abs (g' ω)]
  nlinarith [sq_nonneg (|g ω| - |g' ω|), abs_nonneg (g ω), abs_nonneg (g' ω)]

lemma symb_integrable_57g (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) : Integrable fun ω => g ω * f₀ ω := by
  simpa using symb_mul_integrable_57g hf hg (symb_const_57g hf 1)

/-- Integrals against `f₀dω`. -/
lemma integral_nuF_57g (hf : Dens_57g f₀) (u : E → ℂ) : ∫ ω, u ω ∂(nuF_57g f₀) = ∫ ω, ((f₀ ω : ℝ) : ℂ) * u ω := by
  rw [nuF_57g, integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (hf.pos ω).le, Complex.real_smul]

lemma integrable_nuF_iff_57g (hf : Dens_57g f₀) (u : E → ℝ) :
    Integrable u (nuF_57g f₀) ↔ Integrable fun ω => u ω * f₀ ω := by
  rw [nuF_57g, integrable_withDensity_iff hf.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (hf.pos ω).le]

lemma memLp_Gek_57g (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) (k : Fin n) :
    MemLp (fun ω => (g ω : ℂ) * ek_57g t k ω) 2 (nuF_57g f₀) := by
  have hm : Measurable fun ω => (g ω : ℂ) * ek_57g t k ω :=
    (Complex.measurable_ofReal.comp hg.measurable).mul (continuous_ek_57g k).measurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, integrable_nuF_iff_57g hf]
  refine hg.sq.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [norm_mul, norm_ek_57g, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma cls_coe_57g {u : E → ℂ} (h : MemLp u 2 (nuF_57g f₀)) : cls_57g f₀ u =ᵐ[nuF_57g f₀] u := by
  rw [cls_57g, dite_eq_left h]; exact h.coeFn_toLp

lemma obs_eq_Gobs_57g : obs_57g f₀ s t = Gobs_57g f₀ s t (fun _ => 1) 1 := by
  funext k; simp [obs_57g, Gobs_57g]

lemma Mmat_one_57g : Mmat_57g f₀ s t (fun _ => 1) 1 = Sig0_57g f₀ s t := by simp [Mmat_57g, Sig0_57g]

lemma Mmat_transpose_57g (g : E → ℝ) (c : ℝ) : (Mmat_57g f₀ s t g c)ᵀ = Mmat_57g f₀ s t g c := by
  simp [Mmat_57g, specCov_symm]

lemma Sig0_transpose_57g : (Sig0_57g f₀ s t)ᵀ = Sig0_57g f₀ s t := by simp [Sig0_57g, specCov_symm]

/-- `∫ u e^{i⟨t_k-t_l,ω⟩} = ∫ u cos` for even integrable `u`. -/
lemma integral_even_ek_57g {u : E → ℝ} (hu : Integrable u) (hue : ∀ ω, u (-ω) = u ω) (l k : Fin n) :
    ∫ ω, ((u ω : ℝ) : ℂ) * (conj (ek_57g t l ω) * ek_57g t k ω) = ((specCov volume t u l k : ℝ) : ℂ) := by
  have e : ∀ ω : E, ((u ω : ℝ) : ℂ) * (conj (ek_57g t l ω) * ek_57g t k ω) =
      ((u ω * Real.cos ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) + ((u ω * Real.sin ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    intro ω
    have h1 : conj (ek_57g t l ω) * ek_57g t k ω = Complex.exp ((⟪ω, t k - t l⟫_ℝ : ℝ) * Complex.I) := by
      unfold ek_57g
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_sub_right, real_inner_comm ω]
      push_cast; ring
    rw [h1, Complex.exp_mul_I]; push_cast; ring
  have i1 : Integrable fun ω : E => ((u ω * Real.cos ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) := (integrable_mul_cos' hu _).ofReal
  have i2 : Integrable fun ω : E => ((u ω * Real.sin ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) * Complex.I :=
    (integrable_mul_sin' hu (t k - t l)).ofReal.mul_const Complex.I
  have h2 : ∫ ω : E, ((u ω * Real.sin ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) * Complex.I = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_sin_even hue, Complex.ofReal_zero, zero_mul]
  have h1 : ∫ ω : E, ((u ω * Real.cos ⟪ω, t k - t l⟫_ℝ : ℝ) : ℂ) = ((specCov volume t u l k : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, specCov_comm]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add i1 i2, h1, h2, add_zero]

/-- `⟨g e_l, g' e_k⟩_{L²(f₀)} = ∫ gg'f₀ e^{i⟨t_k-t_l,ω⟩}`. -/
lemma inner_cls_57g (hf : Dens_57g f₀) {g g' : E → ℝ} (hg : Symb_57g f₀ g) (hg' : Symb_57g f₀ g') (l k : Fin n) :
    ⟪cls_57g f₀ (fun ω => (g ω : ℂ) * ek_57g t l ω), cls_57g f₀ (fun ω => (g' ω : ℂ) * ek_57g t k ω)⟫_ℂ =
      ((specCov volume t (fun ω => g ω * g' ω * f₀ ω) l k : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_even_ek_57g (symb_mul_integrable_57g hf hg hg')
    (fun ω => by simp only [hg.even, hg'.even, hf.even])]
  refine Eq.trans (b := ∫ ω, ((g ω * g' ω : ℝ) : ℂ) * (conj (ek_57g t l ω) * ek_57g t k ω) ∂(nuF_57g f₀)) ?_
    ((integral_nuF_57g hf _).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [cls_coe_57g (memLp_Gek_57g (t := t) hf hg l), cls_coe_57g (memLp_Gek_57g (t := t) hf hg' k)] with ω h1 h2
    rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; push_cast; ring
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only; push_cast; ring

/-- `⟨Gv_l, G'v_k⟩ = M[GG']_{lk}`. -/
lemma inner_Gobs_57g (hf : Dens_57g f₀) {g g' : E → ℝ} (hg : Symb_57g f₀ g) (hg' : Symb_57g f₀ g') (c c' : ℝ)
    (l k : Fin n) : ⟪Gobs_57g f₀ s t g c l, Gobs_57g f₀ s t g' c' k⟫_ℂ =
      ((Mmat_57g f₀ s t (fun ω => g ω * g' ω) (c * c') l k : ℝ) : ℂ) := by
  rw [WithLp.prod_inner_apply]
  simp only [Gobs_57g, WithLp.ofLp_toLp]
  rw [inner_cls_57g hf hg hg', EuclideanSpace.inner_single_left]
  simp only [Mmat_57g, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, PiLp.single_apply,
    Complex.conj_ofReal, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

lemma inner_obs_Gobs_57g (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) (l k : Fin n) :
    ⟪obs_57g f₀ s t l, Gobs_57g f₀ s t g c k⟫_ℂ = ((Mmat_57g f₀ s t g c l k : ℝ) : ℂ) := by
  rw [obs_eq_Gobs_57g, inner_Gobs_57g hf (symb_const_57g hf 1) hg]; simp

lemma inner_Gobs_obs_57g (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) (l k : Fin n) :
    ⟪Gobs_57g f₀ s t g c l, obs_57g f₀ s t k⟫_ℂ = ((Mmat_57g f₀ s t g c l k : ℝ) : ℂ) := by
  rw [obs_eq_Gobs_57g, inner_Gobs_57g hf hg (symb_const_57g hf 1)]; simp

/-- **The Gram matrix of the `v_k` is `Σ₀`.** -/
lemma gram_obs_57g (hf : Dens_57g f₀) (l k : Fin n) :
    ⟪obs_57g f₀ s t l, obs_57g f₀ s t k⟫_ℂ = ((Sig0_57g f₀ s t l k : ℝ) : ℂ) := by
  have h := inner_obs_Gobs_57g (s := s) (t := t) hf (symb_const_57g hf 1) 1 l k
  rwa [← obs_eq_Gobs_57g, Mmat_one_57g] at h

lemma specCov_add_noise_posDef_57g {f : E → ℝ} (hI : Integrable f) (hp : ∀ ω, 0 < f ω) (ht : GoodPts_57g s t) :
    (specCov volume t f + (s ^ 2) • 1).PosDef := by
  by_cases hs : s = 0
  · have hi : Function.Injective t := ht.resolve_left (fun h => h hs)
    simpa [hs] using specCov_posDef hi hI hp
  · exact posDef_add_noise (specCov_posSemidef t (fun ω => (hp ω).le) hI) (by positivity)

lemma Sig0_posDef_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) : (Sig0_57g f₀ s t).PosDef :=
  specCov_add_noise_posDef_57g hf.integrable hf.pos ht

lemma Sig0_unit_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) : IsUnit (Sig0_57g f₀ s t).det :=
  isUnit_iff_ne_zero.2 (Sig0_posDef_57g hf ht).det_pos.ne'

lemma Pi_eq_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) :
    Pi_57g f₀ s t = projOp_56g (obs_57g f₀ s t) (Sig0_57g f₀ s t)⁻¹ :=
  (projOp_eq_56g _ _ (Sig0_unit_57g hf ht) (gram_obs_57g hf)).symm

lemma Pi_obs_57g (k : Fin n) : Pi_57g f₀ s t (obs_57g f₀ s t k) = obs_57g f₀ s t k :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨k, rfl⟩)

lemma inner_Pi_57g (x y : HE_57g f₀ n) : ⟪Pi_57g f₀ s t x, y⟫_ℂ = ⟪x, Pi_57g f₀ s t y⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right _ x y

lemma inner_obs_Pi_57g (l : Fin n) (y : HE_57g f₀ n) :
    ⟪obs_57g f₀ s t l, Pi_57g f₀ s t y⟫_ℂ = ⟪obs_57g f₀ s t l, y⟫_ℂ := by rw [← inner_Pi_57g, Pi_obs_57g]

/-- **`G` acts on `V` as `∑a_kv_k ↦ ∑a_kGv_k`.** -/
lemma act_sum_57g (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) (a : Fin n → ℂ) :
    act_57g f₀ g c (∑ k, a k • obs_57g f₀ s t k) = ∑ k, a k • Gobs_57g f₀ s t g c k := by
  have hek : ∀ k, MemLp (ek_57g t k) 2 (nuF_57g f₀) := fun k => by
    simpa using memLp_Gek_57g (t := t) hf (symb_const_57g hf 1) k
  have fsts : ∀ (w : Fin n → HE_57g f₀ n), (∑ k, a k • w k).fst = ∑ k, a k • (w k).fst := fun w => by
    change (WithLp.ofLp (∑ k, a k • w k)).1 = _
    rw [WithLp.ofLp_sum, Prod.fst_sum]; rfl
  have snds : ∀ (w : Fin n → HE_57g f₀ n), (∑ k, a k • w k).snd = ∑ k, a k • (w k).snd := fun w => by
    change (WithLp.ofLp (∑ k, a k • w k)).2 = _
    rw [WithLp.ofLp_sum, Prod.snd_sum]; rfl
  have hsum : ∀ (u : Fin n → E → ℂ), (∀ k, MemLp (u k) 2 (nuF_57g f₀)) →
      ⇑(∑ k, a k • cls_57g f₀ (u k)) =ᵐ[nuF_57g f₀] fun ω => ∑ k, a k * u k ω := by
    intro u hu
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have : ∀ᵐ ω ∂(nuF_57g f₀), ∀ k : Fin n, (a k • cls_57g f₀ (u k) : Lp ℂ 2 (nuF_57g f₀)) ω = a k * u k ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_smul (a k) (cls_57g f₀ (u k)), cls_coe_57g (hu k)] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [this] with ω h
    exact Finset.sum_congr rfl fun k _ => h k
  have hL : MemLp (fun ω => (g ω : ℂ) * (∑ k, a k • cls_57g f₀ (ek_57g t k) : Lp ℂ 2 (nuF_57g f₀)) ω) 2
      (nuF_57g f₀) := by
    have := memLp_finsetSum' Finset.univ fun k _ => (memLp_Gek_57g (t := t) hf hg k).const_mul (a k)
    refine this.ae_eq ?_
    filter_upwards [hsum _ hek] with ω h
    rw [h, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change cls_57g f₀ (fun ω => (g ω : ℂ) * (∑ k, a k • obs_57g f₀ s t k).fst ω) =
      (∑ k, a k • Gobs_57g f₀ s t g c k).fst
    rw [fsts, fsts]
    refine Lp.ext ((cls_coe_57g hL).trans ?_)
    filter_upwards [hsum _ hek, hsum _ fun k => memLp_Gek_57g (t := t) hf hg k] with ω h1 h2
    refine Eq.trans ?_ h2.symm
    change (g ω : ℂ) * (∑ k, a k • cls_57g f₀ (ek_57g t k) : Lp ℂ 2 (nuF_57g f₀)) ω = _
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · change (c : ℂ) • (∑ k, a k • obs_57g f₀ s t k).snd = (∑ k, a k • Gobs_57g f₀ s t g c k).snd
    rw [snds, snds, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (c : ℂ) • a k • EuclideanSpace.single k ((s : ℝ) : ℂ) = a k • EuclideanSpace.single k ((c * s : ℝ) : ℂ)
    ext i
    simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring

/-- **`GPi_57g = GΠ`.** -/
lemma GPi_apply_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ)
    (x : HE_57g f₀ n) : GPi_57g f₀ s t g c x = act_57g f₀ g c (Pi_57g f₀ s t x) := by
  rw [Pi_eq_57g hf ht, projOp_apply_56g, GPi_57g, genOp_apply_57g]
  simp only [← Finset.sum_smul]
  rw [act_sum_57g hf hg]

/-- **`cmp_57g = ΠGΠ`.** -/
lemma cmp_apply_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ)
    (x : HE_57g f₀ n) : cmp_57g f₀ s t g c x = Pi_57g f₀ s t (act_57g f₀ g c (Pi_57g f₀ s t x)) := by
  rw [cmp_57g, ContinuousLinearMap.comp_apply, GPi_apply_57g hf ht hg]

/-- `⟨x, GΠy⟩` for `x ∈ V`: `ΠGΠ` is self-adjoint. -/
lemma cmp_symm_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ)
    (x y : HE_57g f₀ n) : ⟪cmp_57g f₀ s t g c x, y⟫_ℂ = ⟪x, cmp_57g f₀ s t g c y⟫_ℂ := by
  simp only [cmp_57g, ContinuousLinearMap.comp_apply]
  rw [inner_Pi_57g, ← inner_Pi_57g x, Pi_eq_57g hf ht]
  simp only [GPi_57g, ← genOp_self_57g, genOp_apply_57g, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    inner_obs_Gobs_57g hf hg, inner_Gobs_obs_57g hf hg]

/-- `tr(ΠGΠ) = tr(Σ₀⁻¹M[G])`. -/
lemma hasTr_cmp_57g (hf : Dens_57g f₀) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) :
    HasTr_56g (cmp_57g f₀ s t g c) (((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c).trace : ℝ) := by
  have key := hasTr_genOp_57g (obs_57g f₀ s t) (fun k => Pi_57g f₀ s t (Gobs_57g f₀ s t g c k)) (Sig0_57g f₀ s t)⁻¹
  rw [cmp_57g, GPi_57g, comp_genOp_57g]
  convert key using 1
  simp only [inner_obs_Pi_57g, inner_obs_Gobs_57g hf hg, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  push_cast; rfl

/-- `tr(ΠGΠ·ΠG'Π) = tr(Σ₀⁻¹M[G]Σ₀⁻¹M[G'])`. -/
lemma hasTr_cmp_cmp_57g (hf : Dens_57g f₀) {g g' : E → ℝ} (hg : Symb_57g f₀ g) (hg' : Symb_57g f₀ g') (c c' : ℝ) :
    HasTr_56g (cmp_57g f₀ s t g c ∘L cmp_57g f₀ s t g' c')
      (((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g' c').trace : ℝ) := by
  have h0 : cmp_57g f₀ s t g c ∘L cmp_57g f₀ s t g' c' =
      genOp_57g (obs_57g f₀ s t) (fun k => cmp_57g f₀ s t g c (Pi_57g f₀ s t (Gobs_57g f₀ s t g' c' k)))
        (Sig0_57g f₀ s t)⁻¹ := by
    rw [show cmp_57g f₀ s t g' c' = Pi_57g f₀ s t ∘L genOp_57g (obs_57g f₀ s t) (Gobs_57g f₀ s t g' c')
      (Sig0_57g f₀ s t)⁻¹ from rfl, comp_genOp_57g, comp_genOp_57g]
  have key := hasTr_genOp_57g (obs_57g f₀ s t)
    (fun k => cmp_57g f₀ s t g c (Pi_57g f₀ s t (Gobs_57g f₀ s t g' c' k))) (Sig0_57g f₀ s t)⁻¹
  rw [h0]
  convert key using 1
  have e : ∀ l k, ⟪obs_57g f₀ s t l, cmp_57g f₀ s t g c (Pi_57g f₀ s t (Gobs_57g f₀ s t g' c' k))⟫_ℂ =
      (((Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g' c') l k : ℝ) : ℂ) := by
    intro l k
    simp only [cmp_57g, ContinuousLinearMap.comp_apply]
    rw [inner_obs_Pi_57g, GPi_57g, genOp_apply_57g]
    simp only [inner_sum, inner_smul_right, inner_obs_Pi_57g, inner_obs_Gobs_57g hf hg, inner_obs_Gobs_57g hf hg',
      Matrix.mul_apply, Finset.sum_mul]
    push_cast
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e]
  rw [show (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g' c' =
    (Sig0_57g f₀ s t)⁻¹ * (Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g' c') by
      simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := (Sig0_57g f₀ s t)⁻¹)]
  push_cast; rfl

/-- `‖ΠGΠ‖²_HS = tr(ΠGΠ·ΠGΠ)`. -/
lemma hasHS_cmp_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) :
    HasHS_56g (cmp_57g f₀ s t g c)
      ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c * (Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t g c).trace :=
  hasHS_of_hasTr_56g (fun x => by rw [ContinuousLinearMap.comp_apply, ← cmp_symm_57g hf ht hg])
    (hasTr_cmp_cmp_57g hf hg hg c c)

/-- `‖GΠ‖²_HS = tr(Σ₀⁻¹M[G²])`. -/
lemma hasHS_GPi_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ) :
    HasHS_56g (GPi_57g f₀ s t g c) ((Sig0_57g f₀ s t)⁻¹ * Mmat_57g f₀ s t (fun ω => g ω * g ω) (c * c)).trace :=
  hasHS_genOp_57g (Sig0_unit_57g hf ht) Sig0_transpose_57g (gram_obs_57g hf) _ (inner_Gobs_57g hf hg hg c c)

lemma norm_cmp_le_GPi_57g (g : E → ℝ) (c : ℝ) (x : HE_57g f₀ n) :
    ‖cmp_57g f₀ s t g c x‖ ≤ ‖GPi_57g f₀ s t g c x‖ := by
  rw [cmp_57g, ContinuousLinearMap.comp_apply]; exact Submodule.norm_starProjection_apply_le _ _

/-- `⟨φ_i, ΠGΠφ_j⟩ = (Σ₀^{-1/2}M[G]Σ₀^{-1/2})_{ij}`. -/
lemma inner_phi_cmp_57g (hf : Dens_57g f₀) (ht : GoodPts_57g s t) {g : E → ℝ} (hg : Symb_57g f₀ g) (c : ℝ)
    (i j : Fin n) : ⟪phi_57g f₀ s t i, cmp_57g f₀ s t g c (phi_57g f₀ s t j)⟫_ℂ =
      (((invSqrt (Sig0_57g f₀ s t) * Mmat_57g f₀ s t g c * invSqrt (Sig0_57g f₀ s t)) i j : ℝ) : ℂ) := by
  have hR : ∀ a b, invSqrt (Sig0_57g f₀ s t) a b = invSqrt (Sig0_57g f₀ s t) b a := fun a b => by
    have : (invSqrt (Sig0_57g f₀ s t))ᵀ = invSqrt (Sig0_57g f₀ s t) := by
      rw [invSqrt, transpose_nonsing_inv, transpose_sqrt]
    exact (congrFun (congrFun this a) b).symm
  have hP : ∀ a : Fin n → ℂ, Pi_57g f₀ s t (∑ k, a k • obs_57g f₀ s t k) = ∑ k, a k • obs_57g f₀ s t k := fun a => by
    simp only [map_sum, map_smul, Pi_obs_57g]
  rw [cmp_apply_57g hf ht hg, ← inner_Pi_57g, phi_57g, phi_57g, hP, hP, act_sum_57g hf hg]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, inner_obs_Gobs_57g hf hg, Matrix.mul_apply,
    Finset.sum_mul, Complex.conj_ofReal]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hR j a]; ring

end MLEJets.TrR57g
