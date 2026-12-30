import MLEJets.Bridge.L2Symb_57b
import MLEJets.Bridge.VerKL_56b
import MLEJets.Bridge.LemTrSigmaPaper_55e

/-!
# General designs: `V = span{v_k}`, `v_k = (e^{i⟨t_k,·⟩}, σ_εe_k)` in `L²(f₀) ⊕ ℂⁿ`

* `nuF_57b f₀ = f₀dω`; `vD_57b f₀ s t k = v_k` (`s = σ_ε`, `s = 0` without noise), `VD_57b` their span;
* `Mmat_57b f₀ s t g c = Σ[gf₀] + cσ_ε²I = M[g ⊕ c]`; `Sig_57b f s t = Σ[f] + σ²I`, the covariance matrix;
* `adm_design_57b`: `∫g²f₀ < ∞` suffices for `gV₁ ⊂ L²(f₀)`;
* `finrank_VD_57b`: `dim V = n`; **`trSq_design_57b`**: `tr((ΠGΠ)²) = tr(Σ₀⁻¹M[G]Σ₀⁻¹M[G])`;
* **`specMeas_design_57b`**: the spectral measure is `μ_T = k f₀dω`, `k(ω) = sup{|w₁(ω)|² : w ∈ V, ‖w‖ ≤ 1}` (`muT_55e`);
* **`kl_two_sided_57b`** (`lem:tr-kl`, `lem:kl-main`(a)): if the spectrum of `I + E_p` on `V` lies in `[c₀,C₀]`, both divergences
  are between `c tr(E_p²)` and `C tr(E_p²)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TV57b

open MeasureTheory Matrix GaussianLean ProbabilityTheory
open MLEJets.Wendland (trig)
open MLEJets.TrSigmaR55e (muT_55e christK_55e vNormSq_55e continuous_trig_55e measurable_christK_55e)
open scoped InnerProductSpace ComplexConjugate ENNReal

/-! ### A basis with real Gram matrix -/

section Basis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

instance fd_span_57b (v : Fin n → H) : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range v)

lemma quad_gram_57b {v : Fin n → H} {G : Matrix (Fin n) (Fin n) ℝ} (hv : ∀ k l, ⟪v k, v l⟫_ℂ = (G k l : ℂ)) (x : Fin n → ℝ) :
    ‖∑ k, ((x k : ℝ) : ℂ) • v k‖ ^ 2 = x ⬝ᵥ (G *ᵥ x) := by
  have h : ((‖∑ k, ((x k : ℝ) : ℂ) • v k‖ ^ 2 : ℝ) : ℂ) = ((x ⬝ᵥ (G *ᵥ x) : ℝ) : ℂ) := by
    have h1 : ((‖∑ k, ((x k : ℝ) : ℂ) • v k‖ ^ 2 : ℝ) : ℂ) = ⟪∑ k, ((x k : ℝ) : ℂ) • v k, ∑ k, ((x k : ℝ) : ℂ) • v k⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hv, dotProduct, mulVec,
      Finset.mul_sum]
    push_cast
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  exact_mod_cast h

/-- `v_k` are independent if their Gram matrix is invertible. -/
lemma linInd_57b {v : Fin n → H} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    (hv : ∀ k l, ⟪v k, v l⟫_ℂ = (G k l : ℂ)) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h1 : (G.map ((↑) : ℝ → ℂ)) *ᵥ a = 0 := by
    funext k
    have h2 : ⟪v k, ∑ l, a l • v l⟫_ℂ = 0 := by rw [ha, inner_zero_right]
    simp only [inner_sum, inner_smul_right, hv] at h2
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← h2]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h3 : IsUnit (G.map ((↑) : ℝ → ℂ)).det := by
    have : (G.map ((↑) : ℝ → ℂ)).det = ((G.det : ℝ) : ℂ) := by
      have := (RingHom.map_det Complex.ofRealHom G).symm; exact this
    rw [this, isUnit_iff_ne_zero]; exact_mod_cast isUnit_iff_ne_zero.1 hG
  have h4 := congrArg (fun y => (G.map ((↑) : ℝ → ℂ))⁻¹ *ᵥ y) h1
  simp only [mulVec_mulVec, nonsing_inv_mul _ h3, one_mulVec, mulVec_zero] at h4
  exact fun i => congrFun h4 i

/-- `tr(ΠSΠ) = tr(G⁻¹M)`, `tr((ΠSΠ)²) = tr(G⁻¹MG⁻¹M)`, `M_{kl} = ⟨v_k,Sv_l⟩`, `G_{kl} = ⟨v_k,v_l⟩`. -/
theorem trace_basis_57b {v : Fin n → H} {G M : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det)
    (hv : ∀ k l, ⟪v k, v l⟫_ℂ = (G k l : ℂ)) (S : Submodule.span ℂ (Set.range v) →ₗ[ℂ] H)
    (hM : ∀ k l, ⟪v k, S ⟨v l, Submodule.subset_span ⟨l, rfl⟩⟩⟫_ℂ = (M k l : ℂ)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = n ∧ trC_57b S = (G⁻¹ * M).trace ∧
      trSq_57b S = (G⁻¹ * M * (G⁻¹ * M)).trace := by
  have hli := linInd_57b hG hv
  set b := Module.Basis.span hli with hb
  have hbv : ∀ l, b l = ⟨v l, Submodule.subset_span ⟨l, rfl⟩⟩ := fun l => Module.Basis.span_apply hli l
  set T := cmp_57b S
  set A := LinearMap.toMatrix b b T with hA
  have h1 : G.map ((↑) : ℝ → ℂ) * A = M.map ((↑) : ℝ → ℂ) := by
    ext k l
    have h2 : T (b l) = ∑ j, A j l • b j := by
      rw [← b.sum_repr (T (b l))]; simp only [hA, LinearMap.toMatrix_apply]
    have h3 : ⟪b k, T (b l)⟫_ℂ = (M k l : ℂ) := by rw [inner_cmp_57b, hbv, hbv]; exact hM k l
    rw [h2, inner_sum] at h3
    rw [Matrix.mul_apply, Matrix.map_apply, ← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, hbv, hbv]
    show (G k j : ℂ) * A j l = A j l * ⟪v k, v j⟫_ℂ
    rw [hv, mul_comm]
  have h4 : A = (G⁻¹ * M).map ((↑) : ℝ → ℂ) := by
    have h5 : (G⁻¹).map ((↑) : ℝ → ℂ) * G.map ((↑) : ℝ → ℂ) = 1 := by
      have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X.map Complex.ofRealHom) (nonsing_inv_mul G hG)
      simp only [Matrix.map_mul] at this
      rw [Matrix.map_one _ (map_zero _) (map_one _)] at this
      exact this
    calc A = (G⁻¹).map ((↑) : ℝ → ℂ) * G.map ((↑) : ℝ → ℂ) * A := by rw [h5, Matrix.one_mul]
      _ = (G⁻¹).map ((↑) : ℝ → ℂ) * M.map ((↑) : ℝ → ℂ) := by rw [Matrix.mul_assoc, h1]
      _ = _ := (Matrix.map_mul (f := Complex.ofRealHom)).symm
  have htr : ∀ X : Matrix (Fin n) (Fin n) ℝ, (X.map ((↑) : ℝ → ℂ)).trace.re = X.trace := fun X => by
    simp [Matrix.trace]
  refine ⟨by rw [Module.finrank_eq_card_basis b, Fintype.card_fin], ?_, ?_⟩
  · unfold trC_57b
    rw [LinearMap.trace_eq_matrix_trace ℂ b, ← hA, h4, htr]
  · unfold trSq_57b
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_comp b b b, ← hA, h4]
    rw [show (G⁻¹ * M).map ((↑) : ℝ → ℂ) * (G⁻¹ * M).map ((↑) : ℝ → ℂ) = (G⁻¹ * M * (G⁻¹ * M)).map ((↑) : ℝ → ℂ) from
      (Matrix.map_mul (f := Complex.ofRealHom)).symm, htr]

end Basis

/-! ### The spectrum of `I + E` -/

section Spectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Submodule ℂ H} [FiniteDimensional ℂ V]

/-- The spectrum of `I + ΠSΠ` on `V` lies in `[c,C]`. -/
def SpecV_57b (S : V →ₗ[ℂ] H) (c C : ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (LinearMap.id + cmp_57b S : V →ₗ[ℂ] V), ∃ x : ℝ, c ≤ x ∧ x ≤ C ∧ z = x

/-- The spectrum lies in `[c,C]` iff `c‖w‖² ≤ ⟨(I+S)w,w⟩ ≤ C‖w‖²` on `V`. -/
theorem specV_iff_57b {S : V →ₗ[ℂ] H} (hS : Symm_57b S) (c C : ℝ) : SpecV_57b S c C ↔
    ∀ w : V, c * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + (⟪(w : H), S w⟫_ℂ).re ∧ ‖w‖ ^ 2 + (⟪(w : H), S w⟫_ℂ).re ≤ C * ‖w‖ ^ 2 := by
  set T : V →ₗ[ℂ] V := LinearMap.id + cmp_57b S with hT
  have hsym : T.IsSymmetric := fun x y => by
    simp only [hT, LinearMap.add_apply, LinearMap.id_apply, inner_add_left, inner_add_right]
    rw [cmp_symm_57b hS]
  have hq : ∀ w : V, (⟪w, T w⟫_ℂ).re = ‖w‖ ^ 2 + (⟪(w : H), S w⟫_ℂ).re := fun w => by
    simp only [hT, LinearMap.add_apply, LinearMap.id_apply, inner_add_right, Complex.add_re]
    rw [inner_cmp_57b, inner_self_eq_norm_sq_to_K]
    congr 1; norm_cast
  constructor
  · intro h w
    set φ := hsym.eigenvectorBasis rfl
    set l := hsym.eigenvalues rfl
    have hl : ∀ i, c ≤ l i ∧ l i ≤ C := fun i => by
      obtain ⟨x, h1, h2, h3⟩ := h _ (hsym.hasEigenvalue_eigenvalues rfl i).mem_spectrum
      have : l i = x := Complex.ofReal_injective h3
      rw [this]; exact ⟨h1, h2⟩
    have h1 : (⟪w, T w⟫_ℂ).re = ∑ i, l i * ‖⟪φ i, w⟫_ℂ‖ ^ 2 := by
      have h2 : ⟪w, T w⟫_ℂ = ∑ i, ((l i * ‖⟪φ i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← φ.sum_inner_mul_inner w (T w)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hsym (φ i) w, hsym.apply_eigenvectorBasis rfl i, inner_smul_left]
        have : ⟪w, φ i⟫_ℂ = conj ⟪φ i, w⟫_ℂ := (inner_conj_symm _ _).symm
        rw [this]
        have h3 : conj ⟪φ i, w⟫_ℂ * ⟪φ i, w⟫_ℂ = ((‖⟪φ i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h4 : conj (((hsym.eigenvalues rfl i : ℝ)) : ℂ) = ((l i : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [Complex.ofReal_mul, ← h3]
        calc _ = conj ⟪φ i, w⟫_ℂ * (conj (((hsym.eigenvalues rfl i : ℝ)) : ℂ) * ⟪φ i, w⟫_ℂ) := rfl
          _ = _ := by rw [h4]; ring
      rw [h2, ← Complex.ofReal_sum, Complex.ofReal_re]
    have h4 : ‖w‖ ^ 2 = ∑ i, ‖⟪φ i, w⟫_ℂ‖ ^ 2 := (φ.sum_sq_norm_inner_right w).symm
    rw [← hq, h1, h4, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i).2 (sq_nonneg _)⟩
  · intro h z hz
    have hz' : Module.End.HasEigenvalue T z := Module.End.hasEigenvalue_iff_mem_spectrum.2 hz
    obtain ⟨w, hw⟩ := hz'.exists_hasEigenvector
    have h0 : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 hw.2; positivity
    have h1 : z = ((z.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 (hsym.conj_eigenvalue_eq_self hz')).symm
    have h2 : (⟪w, T w⟫_ℂ).re = z.re * ‖w‖ ^ 2 := by
      have h5 : ⟪w, w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hw.apply_eq_smul, inner_smul_right, h5, Complex.re_mul_ofReal]
    have h3 := h w
    rw [← hq, h2] at h3
    exact ⟨z.re, le_of_mul_le_mul_right h3.1 h0, le_of_mul_le_mul_right h3.2 h0, h1⟩

end Spectrum

/-! ### The design space -/

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `f₀dω`. -/
def nuF_57b (f₀ : E → ℝ) : Measure E := volume.withDensity fun ω => ENNReal.ofReal (f₀ ω)

/-- `e^{i⟨t,ω⟩}`. -/
def expo_57b (t : E) (ω : E) : ℂ := Complex.exp (Complex.I * (⟪t, ω⟫_ℝ : ℂ))

lemma norm_expo_57b (t ω : E) : ‖expo_57b t ω‖ = 1 := by
  rw [expo_57b, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma continuous_expo_57b (t : E) : Continuous (expo_57b t) := by unfold expo_57b; fun_prop

/-- `e^{i⟨t,·⟩} ∈ L²(f₀)`. -/
def expoL_57b (f₀ : E → ℝ) (t : E) : Lp ℂ 2 (nuF_57b f₀) :=
  open Classical in if h : MemLp (expo_57b t) 2 (nuF_57b f₀) then h.toLp _ else 0

/-- `v_k = (e^{i⟨t_k,·⟩}, σ_εe_k)`. -/
def vD_57b (f₀ : E → ℝ) (s : ℝ) (t : Fin n → E) (k : Fin n) : HS_57b (nuF_57b f₀) (Fin n) :=
  WithLp.toLp 2 (expoL_57b f₀ (t k), EuclideanSpace.single k ((s : ℝ) : ℂ))

/-- `V = span{v_k}`. -/
abbrev VD_57b (f₀ : E → ℝ) (s : ℝ) (t : Fin n → E) : Submodule ℂ (HS_57b (nuF_57b f₀) (Fin n)) :=
  Submodule.span ℂ (Set.range (vD_57b f₀ s t))

/-- `M[g ⊕ c] = Σ[gf₀] + cσ_ε²I`. -/
def Mmat_57b (f₀ : E → ℝ) (s : ℝ) (t : Fin n → E) (g : E → ℝ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  specCov volume t (fun ω => g ω * f₀ ω) + (c * s ^ 2) • 1

/-- The covariance matrix `Σ[f] + σ²I`. -/
def Sig_57b (f : E → ℝ) (s : ℝ) (t : Fin n → E) : Matrix (Fin n) (Fin n) ℝ := specCov volume t f + (s ^ 2) • 1

section Design

variable {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω) (hev : ∀ ω, f₀ (-ω) = f₀ ω) (hfm : Measurable f₀)
  {s : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)}

include hI hpos in
lemma nuF_fin_57b : IsFiniteMeasure (nuF_57b f₀) := by
  refine ⟨?_⟩
  rw [nuF_57b, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun ω => (hpos ω).le)]
  exact ENNReal.ofReal_lt_top

include hI hpos in
lemma expoL_coe_57b (x : E) : expoL_57b f₀ x =ᵐ[nuF_57b f₀] expo_57b x := by
  have := nuF_fin_57b hI hpos
  have h : MemLp (expo_57b x) 2 (nuF_57b f₀) :=
    MemLp.of_bound (continuous_expo_57b x).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => (norm_expo_57b x ω).le)
  rw [expoL_57b, dite_eq_left h]; exact h.coeFn_toLp

include hfm hpos in
lemma int_nuF_57b {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E → F) :
    ∫ ω, h ω ∂(nuF_57b f₀) = ∫ ω, f₀ ω • h ω := by
  unfold nuF_57b
  rw [integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; rw [ENNReal.toReal_ofReal (hpos ω).le])

include hfm hpos in
lemma integrable_nuF_57b {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E → F) :
    Integrable h (nuF_57b f₀) ↔ Integrable (fun ω => f₀ ω • h ω) := by
  unfold nuF_57b
  rw [integrable_withDensity_iff_integrable_smul' hfm.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integrable_congr (Filter.Eventually.of_forall fun ω => by simp only; rw [ENNReal.toReal_ofReal (hpos ω).le])

include hI hpos in
/-- The elements of `V`: `w₁ = ∑a_ke^{i⟨t_k,·⟩}`, `w₂ = σ_εa`. -/
lemma mem_VD_57b {w : HS_57b (nuF_57b f₀) (Fin n)} (hw : w ∈ VD_57b f₀ s t) :
    ∃ a : Fin n → ℂ, w = ∑ k, a k • vD_57b f₀ s t k ∧ w.fst =ᵐ[nuF_57b f₀] trig t a ∧ ∀ k, w.snd k = (s : ℂ) * a k := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  refine ⟨a, rfl, ?_, fun k => ?_⟩
  · have e : (∑ k, a k • vD_57b f₀ s t k).fst = ∑ k, a k • expoL_57b f₀ (t k) := by
      rw [show (∑ k, a k • vD_57b f₀ s t k).fst = ∑ k, (a k • vD_57b f₀ s t k).fst from
        map_sum (WithLp.fstₗ 2 ℂ (Lp ℂ 2 (nuF_57b f₀)) (EuclideanSpace ℂ (Fin n))) _ _]
      rfl
    rw [e]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ ω ∂(nuF_57b f₀), ∀ k, (a k • expoL_57b f₀ (t k) : Lp ℂ 2 (nuF_57b f₀)) ω = a k * expo_57b (t k) ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_smul (a k) (expoL_57b f₀ (t k)), expoL_coe_57b hI hpos (t k)] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [h1] with ω h1
    simp only [h1]; rfl
  · rw [show (∑ k, a k • vD_57b f₀ s t k).snd = ∑ k, (a k • vD_57b f₀ s t k).snd from
      map_sum (WithLp.sndₗ 2 ℂ (Lp ℂ 2 (nuF_57b f₀)) (EuclideanSpace ℂ (Fin n))) _ _]
    have : ∀ j, ((a j • vD_57b f₀ s t j).snd) k = a j * (if k = j then (s : ℂ) else 0) := fun j => by
      show (a j • EuclideanSpace.single j ((s : ℝ) : ℂ)) k = _
      simp
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_congr rfl fun j _ => this j]
    simp [mul_comm]

lemma trig_bdd_57b (a : Fin n → ℂ) (ω : E) : ‖trig t a ω‖ ≤ ∑ k, ‖a k‖ := by
  unfold trig
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  have := norm_expo_57b (t k) ω
  unfold expo_57b at this
  rw [this, mul_one]

include hI hpos hfm in
/-- **`∫g²f₀ < ∞ ⇒ gV₁ ⊂ L²(f₀)`.** -/
lemma adm_design_57b {g : E → ℝ} (hg : Measurable g) (hg2 : Integrable fun ω => g ω ^ 2 * f₀ ω) :
    Adm_57b (VD_57b f₀ s t) g := by
  intro w hw
  obtain ⟨a, -, h1, -⟩ := mem_VD_57b hI hpos hw
  have hg' : MemLp (fun ω => ((g ω : ℝ) : ℂ)) 2 (nuF_57b f₀) := by
    have hm : AEStronglyMeasurable (fun ω => ((g ω : ℝ) : ℂ)) (nuF_57b f₀) :=
      (Complex.measurable_ofReal.comp hg).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm,
      integrable_nuF_57b hpos hfm]
    refine hg2.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul]; ring
  have h2 : MemLp (mulF_57b g (trig t a)) 2 (nuF_57b f₀) := by
    refine hg'.of_le_mul (c := ∑ k, ‖a k‖) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Complex.measurable_ofReal.comp hg).mul (continuous_trig_55e a).measurable).aestronglyMeasurable
    · rw [mulF_57b, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (trig_bdd_57b a ω) (norm_nonneg _)
  refine h2.ae_eq ?_
  filter_upwards [h1] with ω h1
  simp only [mulF_57b, h1]

include hI hpos hev hfm in
/-- `⟨v_k,Gv_l⟩ = M[G]_{kl}`. -/
lemma inner_vD_57b {g : E → ℝ} (hg : Measurable g) (hge : ∀ ω, g (-ω) = g ω)
    (hg2 : Integrable fun ω => g ω ^ 2 * f₀ ω) (c : ℝ) (k l : Fin n) :
    ⟪vD_57b f₀ s t k, symOp_57b (VD_57b f₀ s t) g c ⟨vD_57b f₀ s t l, Submodule.subset_span ⟨l, rfl⟩⟩⟫_ℂ =
      ((Mmat_57b f₀ s t g c k l : ℝ) : ℂ) := by
  have hA := adm_design_57b (s := s) (t := t) hI hpos hfm hg hg2
  have hg1 : Integrable fun ω => g ω * f₀ ω := by
    refine (hg2.add hI).mono' (hg.mul hfm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos ω), Pi.add_apply]
    have h1 := hpos ω
    have h2 : |g ω| ≤ g ω ^ 2 + 1 := by rw [← sq_abs]; nlinarith [sq_nonneg (|g ω| - 1), abs_nonneg (g ω)]
    nlinarith
  rw [inner_symOp_57b hA]
  have e1 : ∫ ω, (g ω : ℂ) * (conj ((vD_57b f₀ s t k).fst ω) * (vD_57b f₀ s t l).fst ω) ∂(nuF_57b f₀) =
      ((specCov volume t (fun ω => g ω * f₀ ω) k l : ℝ) : ℂ) := by
    have h1 : ∫ ω, (g ω : ℂ) * (conj ((vD_57b f₀ s t k).fst ω) * (vD_57b f₀ s t l).fst ω) ∂(nuF_57b f₀) =
        ∫ ω, (g ω : ℂ) * Complex.exp (Complex.I * (⟪ω, t l - t k⟫_ℝ : ℂ)) ∂(nuF_57b f₀) := by
      refine integral_congr_ae ?_
      filter_upwards [expoL_coe_57b hI hpos (t k), expoL_coe_57b hI hpos (t l)] with ω h1 h2
      show (g ω : ℂ) * (conj (expoL_57b f₀ (t k) ω) * expoL_57b f₀ (t l) ω) = _
      rw [h1, h2, expo_57b, expo_57b, ← Complex.exp_conj, ← Complex.exp_add]
      congr 2
      have i1 : ⟪t k, ω⟫_ℝ = ⟪ω, t k⟫_ℝ := real_inner_comm _ _
      have i2 : ⟪t l, ω⟫_ℝ = ⟪ω, t l⟫_ℝ := real_inner_comm _ _
      rw [i1, i2, inner_sub_right, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    rw [h1, int_nuF_57b hpos hfm]
    -- the sine part vanishes
    have h2 : ∀ ω, f₀ ω • ((g ω : ℂ) * Complex.exp (Complex.I * (⟪ω, t l - t k⟫_ℝ : ℂ))) =
        ((Real.cos ⟪ω, t k - t l⟫_ℝ * (g ω * f₀ ω) : ℝ) : ℂ) +
          ((Real.sin ⟪ω, t l - t k⟫_ℝ * (g ω * f₀ ω) : ℝ) : ℂ) * Complex.I := fun ω => by
      have h3 : ⟪ω, t k - t l⟫_ℝ = -⟪ω, t l - t k⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      rw [h3, Real.cos_neg, mul_comm Complex.I, Complex.exp_mul_I, Complex.real_smul]
      push_cast; ring
    have hcos : Integrable fun ω => Real.cos ⟪ω, t k - t l⟫_ℝ * (g ω * f₀ ω) :=
      hg1.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hsin : Integrable fun ω => Real.sin ⟪ω, t l - t k⟫_ℝ * (g ω * f₀ ω) :=
      hg1.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    have hc2 : Integrable fun ω => ((Real.cos ⟪ω, t k - t l⟫_ℝ * (g ω * f₀ ω) : ℝ) : ℂ) := hcos.ofReal
    have hs2 : Integrable fun ω => ((Real.sin ⟪ω, t l - t k⟫_ℝ * (g ω * f₀ ω) : ℝ) : ℂ) * Complex.I :=
      hsin.ofReal.mul_const _
    have h6 := integral_add hc2 hs2
    rw [integral_congr_ae (Filter.Eventually.of_forall h2), h6, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal]
    have h4 : ∫ ω, Real.sin ⟪ω, t l - t k⟫_ℝ * (g ω * f₀ ω) = 0 := by
      have h5 := integral_neg_eq_self (fun ω => Real.sin ⟪ω, t l - t k⟫_ℝ * (g ω * f₀ ω)) (volume : Measure E)
      simp only [inner_neg_left, Real.sin_neg, hge, hev, neg_mul, integral_neg] at h5
      linarith
    rw [h4]; simp [specCov]
  have e2 : (c : ℂ) * ⟪(vD_57b f₀ s t k).snd, (vD_57b f₀ s t l).snd⟫_ℂ = (((c * s ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) k l : ℝ) := by
    show (c : ℂ) * ⟪EuclideanSpace.single k ((s : ℝ) : ℂ), EuclideanSpace.single l ((s : ℝ) : ℂ)⟫_ℂ = _
    rw [EuclideanSpace.inner_single_left]
    by_cases h : k = l
    · subst h; simp; exact Or.inl (by ring)
    · simp [h]
  rw [Mmat_57b, Matrix.add_apply, Complex.ofReal_add, ← e2]
  congr 1

include hI hpos hev hfm in
/-- `⟨v_k,v_l⟩ = (Σ₀)_{kl}`. -/
lemma gram_vD_57b (k l : Fin n) : ⟪vD_57b f₀ s t k, vD_57b f₀ s t l⟫_ℂ = ((Sig_57b f₀ s t k l : ℝ) : ℂ) := by
  have h := inner_vD_57b (s := s) (t := t) hI hpos hev hfm (g := fun _ => 1) measurable_const (fun _ => rfl)
    (by simpa using hI) 1 k l
  rw [symOp_const_57b] at h
  simp only [Complex.ofReal_one, one_smul, Submodule.subtype_apply] at h
  rw [h]; simp [Mmat_57b, Sig_57b]

include hI hpos hev hfm in
/-- `Σ₀` is positive definite, with noise, or with distinct locations. -/
lemma Sig_posDef_57b (h : s ≠ 0 ∨ Function.Injective t) : (Sig_57b f₀ s t).PosDef := by
  by_cases hs : s = 0
  · subst hs
    have ht : Function.Injective t := h.resolve_left (by simp)
    have := specCov_posDef ht hI hpos
    simpa [Sig_57b] using this
  · have hS : (specCov volume t f₀).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact specCov_symm _ _
      · have h1 := quad_gram_57b (gram_vD_57b (s := 0) (t := t) hI hpos hev hfm) x
        have e : Sig_57b f₀ 0 t = specCov volume t f₀ := by simp [Sig_57b]
        rw [e] at h1
        rw [star_trivial, ← h1]; positivity
    unfold Sig_57b
    exact Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul (by positivity))

include hI hpos hfm in
/-- `‖∑c_kv_k‖² = ∫|∑c_ke^{i⟨t_k,·⟩}|²f₀ + σ_ε²|c|²`. -/
lemma vNorm_57b (c : Fin n → ℂ) :
    vNormSq_55e f₀ s t c = ENNReal.ofReal (‖∑ k, c k • vD_57b f₀ s t k‖ ^ 2) := by
  have hw : ∑ k, c k • vD_57b f₀ s t k ∈ VD_57b f₀ s t :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hw1 : (∑ k, c k • vD_57b f₀ s t k).fst =ᵐ[nuF_57b f₀] trig t c := by
    rw [show (∑ k, c k • vD_57b f₀ s t k).fst = ∑ k, c k • expoL_57b f₀ (t k) from
      map_sum (WithLp.fstₗ 2 ℂ (Lp ℂ 2 (nuF_57b f₀)) (EuclideanSpace ℂ (Fin n))) _ _]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ ω ∂(nuF_57b f₀), ∀ k, (c k • expoL_57b f₀ (t k) : Lp ℂ 2 (nuF_57b f₀)) ω = c k * expo_57b (t k) ω := by
      refine ae_all_iff.2 fun k => ?_
      filter_upwards [Lp.coeFn_smul (c k) (expoL_57b f₀ (t k)), expoL_coe_57b hI hpos (t k)] with ω h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [h1] with ω h1
    simp only [h1]; rfl
  have hw2 : ‖(∑ k, c k • vD_57b f₀ s t k).snd‖ ^ 2 = s ^ 2 * ∑ k, ‖c k‖ ^ 2 := by
    rw [show (∑ k, c k • vD_57b f₀ s t k).snd = ∑ k, c k • EuclideanSpace.single k ((s : ℝ) : ℂ) from
      map_sum (WithLp.sndₗ 2 ℂ (Lp ℂ 2 (nuF_57b f₀)) (EuclideanSpace ℂ (Fin n))) _ _, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp [mul_pow, mul_comm]
  have hint : Integrable (fun ω => ‖trig t c ω‖ ^ 2) (nuF_57b f₀) :=
    ((Lp.memLp (∑ k, c k • vD_57b f₀ s t k).fst).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr
      (hw1.mono fun ω h => by simp only [h])
  rw [norm_sq_57b, hw2, ENNReal.ofReal_add (integral_nonneg fun ω => sq_nonneg _) (by positivity), vNormSq_55e]
  congr 1
  have h9 : ∫ ω, ‖(∑ k, c k • vD_57b f₀ s t k).fst ω‖ ^ 2 ∂(nuF_57b f₀) = ∫ ω, ‖trig t c ω‖ ^ 2 ∂(nuF_57b f₀) :=
    integral_congr_ae (hw1.mono fun ω h => by simp only [h])
  rw [h9, int_nuF_57b hpos hfm,
    ofReal_integral_eq_lintegral_ofReal ((integrable_nuF_57b hpos hfm _).1 hint)
      (Filter.Eventually.of_forall fun ω => mul_nonneg (hpos ω).le (sq_nonneg _))]
  exact lintegral_congr fun ω => by rw [smul_eq_mul, mul_comm]

include hI hpos hev hfm in
/-- **The spectral measure is `μ_T = k f₀dω`**, `k(ω) = sup{|w₁(ω)|² : w ∈ V, ‖w‖ ≤ 1}`. -/
theorem specMeas_design_57b (h : s ≠ 0 ∨ Function.Injective t) :
    specMeas_57b (VD_57b f₀ s t) = muT_55e f₀ s t := by
  have hli := linInd_57b (isUnit_iff_ne_zero.2 (Sig_posDef_57b hI hpos hev hfm h).det_pos.ne')
    (gram_vD_57b (s := s) (t := t) hI hpos hev hfm)
  set φ := stdOrthonormalBasis ℂ (VD_57b f₀ s t) with hφ
  choose A hA1 hA2 _ using fun i => mem_VD_57b hI hpos (φ i).2
  -- synthesis in the basis
  have hsyn : ∀ b : Fin (Module.finrank ℂ (VD_57b f₀ s t)) → ℂ,
      ∑ k, (∑ i, b i * A i k) • vD_57b f₀ s t k = ((∑ i, b i • φ i : VD_57b f₀ s t) : HS_57b (nuF_57b f₀) (Fin n)) := by
    intro b
    push_cast
    simp only [hA1, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  have hnb : ∀ b : Fin (Module.finrank ℂ (VD_57b f₀ s t)) → ℂ, ‖(∑ i, b i • φ i : VD_57b f₀ s t)‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 := by
    intro b
    rw [← φ.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [φ.orthonormal.inner_right_fintype]
  have htr : ∀ (b : Fin (Module.finrank ℂ (VD_57b f₀ s t)) → ℂ) ω, trig t (fun k => ∑ i, b i * A i k) ω = ∑ i, b i * trig t (A i) ω := by
    intro b ω
    simp only [trig, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hk : ∀ ω, christK_55e f₀ s t ω = ENNReal.ofReal (∑ i, ‖trig t (A i) ω‖ ^ 2) := by
    intro ω
    set S := ∑ i, ‖trig t (A i) ω‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine le_antisymm (iSup₂_le fun c hc => ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [vNorm_57b hI hpos hfm, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hc
      set w : VD_57b f₀ s t := ⟨∑ k, c k • vD_57b f₀ s t k,
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩ with hw
      set b := fun i => ⟪φ i, w⟫_ℂ with hb
      have h1 : ∑ i, b i • φ i = w := φ.sum_repr' w
      have h2 : ∀ k, c k = ∑ i, b i * A i k := by
        have h3 := hsyn b
        rw [h1] at h3
        have h4 : ∑ k, (c k - ∑ i, b i * A i k) • vD_57b f₀ s t k = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib]; rw [h3, sub_self]
        exact fun k => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h4 k)
      have h5 : ∑ i, ‖b i‖ ^ 2 ≤ 1 := by rw [← hnb b, h1]; exact hc
      rw [show c = fun k => ∑ i, b i * A i k from funext h2, htr]
      calc ‖∑ i, b i * trig t (A i) ω‖ ^ 2 ≤ (∑ i, ‖b i‖ * ‖trig t (A i) ω‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2
        _ ≤ (∑ i, ‖b i‖ ^ 2) * S := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ 1 * S := mul_le_mul_of_nonneg_right h5 hS0
        _ = S := one_mul _
    · rcases hS0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      set b : Fin (Module.finrank ℂ (VD_57b f₀ s t)) → ℂ := fun i => (((√S)⁻¹ : ℝ) : ℂ) * conj (trig t (A i) ω) with hb
      have hsS : √S ^ 2 = S := Real.sq_sqrt hS0
      have hs0 : √S ≠ 0 := (Real.sqrt_pos.2 h0).ne'
      have h1 : ∑ i, ‖b i‖ ^ 2 = 1 := by
        simp only [hb, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.norm_conj]
        rw [← Finset.mul_sum, inv_pow, hsS, ← hS, inv_mul_cancel₀ h0.ne']
      have h2 : ∑ i, b i * trig t (A i) ω = ((√S : ℝ) : ℂ) := by
        have : ∀ i, b i * trig t (A i) ω = (((√S)⁻¹ * ‖trig t (A i) ω‖ ^ 2 : ℝ) : ℂ) := fun i => by
          simp only [hb]
          rw [mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        simp only [this]
        rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← hS]
        congr 1
        rw [inv_mul_eq_div, div_eq_iff hs0, ← sq, hsS]
      have h3 : vNormSq_55e f₀ s t (fun k => ∑ i, b i * A i k) ≤ 1 := by
        rw [vNorm_57b hI hpos hfm, hsyn b]
        have : ‖((∑ i, b i • φ i : VD_57b f₀ s t) : HS_57b (nuF_57b f₀) (Fin n))‖ ^ 2 = 1 := by
          rw [← h1, ← hnb b]; rfl
        rw [this, ENNReal.ofReal_one]
      refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (c : Fin n → ℂ) (_ : vNormSq_55e f₀ s t c ≤ 1) =>
        ENNReal.ofReal (‖trig t c ω‖ ^ 2)) _ h3)
      rw [htr, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs, hsS]
  unfold specMeas_57b muT_55e
  refine withDensity_congr_ae ?_
  have h1 : ∀ᵐ ω ∂(nuF_57b f₀), ∀ i, ((φ i : VD_57b f₀ s t) : HS_57b (nuF_57b f₀) (Fin n)).fst ω = trig t (A i) ω :=
    ae_all_iff.2 fun i => hA2 i
  filter_upwards [h1] with ω h1
  rw [hk, chrD_57b]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← h1 i]

include hI hpos hev hfm in
/-- **`dim V = n`, `tr(ΠGΠ) = tr(Σ₀⁻¹M[G])`, `tr((ΠGΠ)²) = tr(Σ₀⁻¹M[G]Σ₀⁻¹M[G])`** (`lem:tr-rep`(a)). -/
theorem trSq_design_57b (h : s ≠ 0 ∨ Function.Injective t) {g : E → ℝ} (hg : Measurable g) (hge : ∀ ω, g (-ω) = g ω)
    (hg2 : Integrable fun ω => g ω ^ 2 * f₀ ω) (c : ℝ) :
    Module.finrank ℂ (VD_57b f₀ s t) = n ∧
      trC_57b (symOp_57b (VD_57b f₀ s t) g c) = ((Sig_57b f₀ s t)⁻¹ * Mmat_57b f₀ s t g c).trace ∧
      trSq_57b (symOp_57b (VD_57b f₀ s t) g c) =
        ((Sig_57b f₀ s t)⁻¹ * Mmat_57b f₀ s t g c * ((Sig_57b f₀ s t)⁻¹ * Mmat_57b f₀ s t g c)).trace :=
  trace_basis_57b (isUnit_iff_ne_zero.2 (Sig_posDef_57b hI hpos hev hfm h).det_pos.ne')
    (gram_vD_57b hI hpos hev hfm) _ (inner_vD_57b hI hpos hev hfm hg hge hg2 c)

end Design

/-! ### The divergences -/

/-- `r_p = f_p/f₀ - 1`. -/
def rP_57b (f₀ fp : E → ℝ) (ω : E) : ℝ := fp ω / f₀ ω - 1

/-- `r_n = σ_ε²(p)/σ_ε² - 1`, and `r_n = 0` without noise. -/
def rN_57b (s sp : ℝ) : ℝ := if s = 0 then 0 else sp ^ 2 / s ^ 2 - 1

/-- The density `f_p` of a parameter value with `∫f_p²/f₀ < ∞`. -/
structure DensP_57b (f₀ fp : E → ℝ) : Prop where
  meas : Measurable fp
  nonneg : ∀ ω, 0 ≤ fp ω
  int : Integrable fp
  even : ∀ ω, fp (-ω) = fp ω
  sq : Integrable fun ω => fp ω ^ 2 / f₀ ω

lemma DensP_57b.rP_facts {f₀ fp : E → ℝ} (h : DensP_57b f₀ fp) (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω)
    (hev : ∀ ω, f₀ (-ω) = f₀ ω) (hfm : Measurable f₀) :
    Measurable (rP_57b f₀ fp) ∧ (∀ ω, rP_57b f₀ fp (-ω) = rP_57b f₀ fp ω) ∧
      Integrable fun ω => rP_57b f₀ fp ω ^ 2 * f₀ ω := by
  refine ⟨(h.meas.div hfm).sub_const _, fun ω => by simp only [rP_57b, h.even, hev], ?_⟩
  refine ((h.sq.sub (h.int.const_mul 2)).add hI).congr (Filter.Eventually.of_forall fun ω => ?_)
  have := (hpos ω).ne'
  simp only [Pi.add_apply, Pi.sub_apply, rP_57b]; field_simp; ring

/-- `Σ_p = Σ₀ + M[R_p]`. -/
lemma Sig_add_57b {f₀ fp : E → ℝ} (h : DensP_57b f₀ fp) (hI : Integrable f₀) (hpos : ∀ ω, 0 < f₀ ω) {s sp : ℝ}
    (hs : s = 0 → sp = 0) (t : Fin n → E) :
    Sig_57b fp sp t = Sig_57b f₀ s t + Mmat_57b f₀ s t (rP_57b f₀ fp) (rN_57b s sp) := by
  have e1 : specCov volume t (fun ω => rP_57b f₀ fp ω * f₀ ω) = specCov volume t fp - specCov volume t f₀ := by
    ext j k
    simp only [specCov, Matrix.of_apply, Matrix.sub_apply]
    have hb : ∀ {u : E → ℝ}, Integrable u → Integrable fun ω => Real.cos ⟪ω, t j - t k⟫_ℝ * u ω := fun hu =>
      hu.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [← integral_sub (hb h.int) (hb hI)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have := (hpos ω).ne'
    simp only [rP_57b]; field_simp
  have e2 : rN_57b s sp * s ^ 2 = sp ^ 2 - s ^ 2 := by
    unfold rN_57b
    split_ifs with h0
    · rw [hs h0, h0]; ring
    · field_simp
  unfold Sig_57b Mmat_57b
  rw [e1, e2]; module

/-- **`lem:tr-kl`, last claims; `lem:kl-main`(a).** `P_p = N(0, Σ[f_p] + σ_ε²(p)I)`, `P₀ = N(0, Σ[f₀] + σ_ε²I)`; if the spectrum
of `I + E_p` on `V` lies in `[c₀,C₀]`, both divergences lie between `c tr(E_p²)` and `C tr(E_p²)`, `c, C` depending only on
`c₀, C₀`. -/
theorem kl_two_sided_57b {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {d n : ℕ} {f₀ fp : EuclideanSpace ℝ (Fin d) → ℝ} {s sp : ℝ} {t : Fin n → EuclideanSpace ℝ (Fin d)},
      Integrable f₀ → (∀ ω, 0 < f₀ ω) → (∀ ω, f₀ (-ω) = f₀ ω) → Measurable f₀ → DensP_57b f₀ fp →
      (s = 0 → sp = 0) → (s ≠ 0 ∨ Function.Injective t) →
      SpecV_57b (symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp)) c₀ C₀ →
      let T := trSq_57b (symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp))
      let K₁ := (InformationTheory.klDiv (multivariateGaussian 0 (Sig_57b fp sp t))
        (multivariateGaussian 0 (Sig_57b f₀ s t))).toReal
      let K₂ := (InformationTheory.klDiv (multivariateGaussian 0 (Sig_57b f₀ s t))
        (multivariateGaussian 0 (Sig_57b fp sp t))).toReal
      c * T ≤ K₁ ∧ K₁ ≤ C * T ∧ c * T ≤ K₂ ∧ K₂ ≤ C * T := by
  set b := max C₀ c₀
  have hb : 0 < b := hc₀.trans_le (le_max_right _ _)
  set l₁ := 1 / 2 / (√b + 1) ^ 2
  set l₂ := 1 / 2 / (b ^ 2 * (√c₀⁻¹ + 1) ^ 2)
  set m₁ := 1 / 2 / c₀
  set m₂ := 1 / 2 / (c₀ ^ 2 * b⁻¹)
  have hl₁ : 0 < l₁ := by positivity
  have hl₂ : 0 < l₂ := by positivity
  have hm₁ : 0 < m₁ := by positivity
  refine ⟨min l₁ l₂, max m₁ m₂, lt_min hl₁ hl₂, lt_max_of_lt_left hm₁, ?_⟩
  intro d n f₀ fp s sp t hI hpos hev hfm hp hs hst hspec T K₁ K₂
  obtain ⟨hrm, hre, hr2⟩ := hp.rP_facts hI hpos hev hfm
  have hA := adm_design_57b (s := s) (t := t) hI hpos hfm hrm hr2
  set M := Mmat_57b f₀ s t (rP_57b f₀ fp) (rN_57b s sp) with hM
  have hSig : Sig_57b fp sp t = Sig_57b f₀ s t + M := Sig_add_57b hp hI hpos hs t
  have h₀ := Sig_posDef_57b (s := s) hI hpos hev hfm hst
  -- the quadratic forms
  have hq : ∀ x : Fin n → ℝ, c₀ * (x ⬝ᵥ (Sig_57b f₀ s t *ᵥ x)) ≤ x ⬝ᵥ (Sig_57b fp sp t *ᵥ x) ∧
      x ⬝ᵥ (Sig_57b fp sp t *ᵥ x) ≤ b * (x ⬝ᵥ (Sig_57b f₀ s t *ᵥ x)) := fun x => by
    set w : VD_57b f₀ s t := ∑ k, ((x k : ℝ) : ℂ) • ⟨vD_57b f₀ s t k, Submodule.subset_span ⟨k, rfl⟩⟩ with hw
    have hwc : (w : HS_57b (nuF_57b f₀) (Fin n)) = ∑ k, ((x k : ℝ) : ℂ) • vD_57b f₀ s t k := by simp [hw]
    have h1 : ‖w‖ ^ 2 = x ⬝ᵥ (Sig_57b f₀ s t *ᵥ x) := by
      rw [← quad_gram_57b (gram_vD_57b (s := s) (t := t) hI hpos hev hfm) x, ← hwc]; rfl
    have h2 : (⟪(w : HS_57b (nuF_57b f₀) (Fin n)), symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp) w⟫_ℂ).re =
        x ⬝ᵥ (M *ᵥ x) := by
      have h3 : ⟪(w : HS_57b (nuF_57b f₀) (Fin n)), symOp_57b (VD_57b f₀ s t) (rP_57b f₀ fp) (rN_57b s sp) w⟫_ℂ =
          ((x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
        rw [hwc, hw, map_sum]
        simp only [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          inner_vD_57b hI hpos hev hfm hrm hre hr2, dotProduct, mulVec, Finset.mul_sum]
        push_cast
        first
          | exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by simp only [hM]; ring1
          | (rw [Finset.sum_comm]
             exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by simp only [hM]; ring1)
      rw [h3, Complex.ofReal_re]
    have h4 := (specV_iff_57b (symm_symOp_57b hA _) c₀ C₀).1 hspec w
    rw [h2, h1] at h4
    have h5 : x ⬝ᵥ (Sig_57b fp sp t *ᵥ x) = x ⬝ᵥ (Sig_57b f₀ s t *ᵥ x) + x ⬝ᵥ (M *ᵥ x) := by
      rw [hSig, Matrix.add_mulVec, dotProduct_add]
    have h6 : 0 ≤ x ⬝ᵥ (Sig_57b f₀ s t *ᵥ x) := by rw [← h1]; positivity
    rw [h5]
    exact ⟨h4.1, h4.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h6)⟩
  have h₁ : (Sig_57b fp sp t).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [Sig_57b, specCov_symm]
    · have := h₀.dotProduct_mulVec_pos hx
      rw [star_trivial] at this ⊢
      exact lt_of_lt_of_le (mul_pos hc₀ this) (hq x).1
  obtain ⟨B, lam, hB, hB0, hB1, hl⟩ := MLEJets.Verify56b.simdiag_56b h₀ h₁ hq
  obtain ⟨k1, k2, k3, k4⟩ := klDiv_multivariateGaussian_comparable _ _ B h₀ h₁ hB lam hc₀ hl hB0 hB1
  -- `tr(E²) = ∑(λ_i-1)²`
  have hT : T = ∑ i, (lam i - 1) ^ 2 := by
    have e0 : T = _ := (trSq_design_57b (s := s) (t := t) hI hpos hev hfm hst hrm hre hr2 (rN_57b s sp)).2.2
    have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).1 hB
    have e1 : (Sig_57b f₀ s t)⁻¹ = Bᵀ * B := by
      refine Matrix.inv_eq_left_inv ?_
      have e2 : B * (Sig_57b f₀ s t * Bᵀ) = 1 := by rw [← Matrix.mul_assoc]; exact hB0
      have e3 : (Sig_57b f₀ s t * Bᵀ) * B = 1 := _root_.mul_eq_one_comm.1 e2
      rw [Matrix.mul_assoc] at e3
      exact _root_.mul_eq_one_comm.1 e3
    have e4 : B * M * Bᵀ = diagonal fun i => lam i - 1 := by
      have : M = Sig_57b fp sp t - Sig_57b f₀ s t := by rw [hSig, add_sub_cancel_left]
      rw [this, Matrix.mul_sub, Matrix.sub_mul, hB0, hB1, ← diagonal_one, diagonal_sub]
    rw [e0, ← hM, e1]
    have e5 : (Bᵀ * B * M * (Bᵀ * B * M)).trace = ((B * M * Bᵀ) * (B * M * Bᵀ)).trace := by
      rw [show Bᵀ * B * M * (Bᵀ * B * M) = Bᵀ * (B * M * (Bᵀ * B * M)) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [e5, e4, diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hT] at k1 k2 k3 k4
  have q1 : l₁ * T = 1 / 2 * T / (√b + 1) ^ 2 := by simp only [l₁]; ring
  have q2 : l₂ * T = 1 / 2 * T / (b ^ 2 * (√c₀⁻¹ + 1) ^ 2) := by simp only [l₂]; ring
  have q3 : m₁ * T = 1 / 2 * T / c₀ := by simp only [m₁]; ring
  have q4 : m₂ * T = 1 / 2 * T / (c₀ ^ 2 * b⁻¹) := by simp only [m₂]; ring
  exact ⟨((mul_le_mul_of_nonneg_right (min_le_left _ _) hT0).trans_eq q1).trans k1,
    (k2.trans_eq q3.symm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0),
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hT0).trans_eq q2).trans k3,
    (k4.trans_eq q4.symm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0)⟩

end MLEJets.TV57b
