import Mathlib

/-!
# Traces of compressions in a complex Hilbert space

`H` is a complex Hilbert space, `v₁,…,vₙ ∈ H` with real Gram matrix `G`, `W = G⁻¹`.
* `projOp_56g v W x = ∑_{kl} W_{kl}⟨v_l,x⟩v_k` (`= ΦG⁻¹Φ*x` for `Φa = ∑a_kv_k`); `projOp_eq_56g`: it is the orthogonal
  projection onto `span{v_k}`;
* `HasTr_56g T c`: `∑_i⟨b_i,Tb_i⟩ = c` for EVERY Hilbert basis `b` of `H`; `HasHS_56g T c`: `∑_i‖Tb_i‖² = c` for every one;
* `hasTr_mul_proj_56g`: `tr(AΠ) = ∑_{kl}W_{kl}⟨v_l,Av_k⟩` for bounded `A`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.TraceR56g

open Matrix
open scoped InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- `T` has trace `c`: the diagonal sum in every Hilbert basis converges to `c`. -/
def HasTr_56g (T : H →L[ℂ] H) (c : ℂ) : Prop :=
  ∀ (ι : Type) (b : HilbertBasis ι ℂ H), HasSum (fun i => ⟪b i, T (b i)⟫_ℂ) c

/-- `T` has squared Hilbert–Schmidt norm `c`: `∑‖Tb_i‖² = c` in every Hilbert basis. -/
def HasHS_56g (T : H →L[ℂ] H) (c : ℝ) : Prop :=
  ∀ (ι : Type) (b : HilbertBasis ι ℂ H), HasSum (fun i => ‖T (b i)‖ ^ 2) c

/-- `Π = ΦWΦ*`, `Φa = ∑a_kv_k`. -/
def projOp_56g (v : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) : H →L[ℂ] H :=
  ∑ k, ∑ l, (W k l : ℂ) • (innerSL ℂ (v l)).smulRight (v k)

lemma projOp_apply_56g (v : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) (x : H) :
    projOp_56g v W x = ∑ k, ∑ l, ((W k l : ℂ) * ⟪v l, x⟫_ℂ) • v k := by
  simp only [projOp_56g, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul]

instance hasProj_span_56g (v : Fin n → H) : (Submodule.span ℂ (Set.range v)).HasOrthogonalProjection := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  infer_instance

/-- **`ΦG⁻¹Φ*` is the orthogonal projection onto `span{v_k}`.** -/
theorem projOp_eq_56g (v : Fin n → H) (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (hv : ∀ k l, ⟪v k, v l⟫_ℂ = (G k l : ℂ)) :
    projOp_56g v G⁻¹ = (Submodule.span ℂ (Set.range v)).starProjection := by
  ext x
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [projOp_apply_56g]
    exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have h0 : ∀ p, ⟪v p, x - projOp_56g v G⁻¹ x⟫_ℂ = 0 := by
      intro p
      rw [inner_sub_right, projOp_apply_56g]
      simp only [inner_sum, inner_smul_right, hv]
      have e : ∀ l, ∑ k, (G p k : ℂ) * ((G⁻¹ k l : ℝ) : ℂ) = if p = l then 1 else 0 := by
        intro l
        have := congrFun (congrFun (Matrix.mul_nonsing_inv G hG) p) l
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        have h2 := congrArg (fun r : ℝ => (r : ℂ)) this
        push_cast at h2
        rw [h2]; split_ifs <;> simp
      rw [Finset.sum_comm]
      have : ∀ l, ∑ k, ((G⁻¹ k l : ℝ) : ℂ) * ⟪v l, x⟫_ℂ * (G p k : ℂ) = (if p = l then 1 else 0) * ⟪v l, x⟫_ℂ := by
        intro l
        rw [← e l, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [this]
      simp
    intro w hw
    refine Submodule.span_induction (p := fun w _ => ⟪x - projOp_56g v G⁻¹ x, w⟫_ℂ = 0) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨p, rfl⟩
      rw [← inner_conj_symm, h0 p, map_zero]
    · simp
    · intro a c _ _ ha hc; rw [inner_add_right, ha, hc, add_zero]
    · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]

/-- **`tr(AΠ) = ∑_{kl}W_{kl}⟨v_l,Av_k⟩`.** -/
theorem hasTr_mul_proj_56g (v : Fin n → H) (W : Matrix (Fin n) (Fin n) ℝ) (A : H →L[ℂ] H) :
    HasTr_56g (A ∘L projOp_56g v W) (∑ k, ∑ l, (W k l : ℂ) * ⟪v l, A (v k)⟫_ℂ) := by
  intro ι b
  have h := hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun k _ =>
    hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun l _ =>
      (b.hasSum_inner_mul_inner (v l) (A (v k))).mul_left (W k l : ℂ)
  refine h.congr_fun fun i => ?_
  rw [ContinuousLinearMap.comp_apply, projOp_apply_56g]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, mul_assoc]

lemma hasTr_unique_56g {T : H →L[ℂ] H} {c c' : ℂ} (h : HasTr_56g T c) (h' : HasTr_56g T c') :
    c = c' := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  exact (h _ b).unique (h' _ b)

lemma HasHS_le_56g {T T' : H →L[ℂ] H} {c c' : ℝ} (h : HasHS_56g T c) (h' : HasHS_56g T' c')
    (hle : ∀ x, ‖T x‖ ≤ ‖T' x‖) : c ≤ c' := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  exact hasSum_le (fun i => pow_le_pow_left₀ (norm_nonneg _) (hle _) 2) (h _ b) (h' _ b)

/-- `‖T‖²_HS = tr(T*T)`. -/
lemma hasHS_of_hasTr_56g {T A : H →L[ℂ] H} {c : ℝ} (hA : ∀ x, ⟪x, A x⟫_ℂ = ⟪T x, T x⟫_ℂ) (h : HasTr_56g A (c : ℂ)) :
    HasHS_56g T c := by
  intro ι b
  have := Complex.hasSum_re (h ι b)
  rw [Complex.ofReal_re] at this
  refine this.congr_fun fun i => ?_
  rw [hA, inner_self_eq_norm_sq_to_K]
  norm_cast

end MLEJets.TraceR56g
