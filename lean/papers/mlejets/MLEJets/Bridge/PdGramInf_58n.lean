import MLEJets.Bridge.LemPd_58f
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GaussianLean GaussianLean.Taper GaussianLean.TaperGrid GaussianLean.WeightedL2 MLEJets.DensityR56f
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace RvJ

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open scoped Matrix.Norms.L2Operator in
/-- Bessel bound from the norm of a finite Gram matrix. -/
theorem bessel_fin {I : Type*} [Fintype I] [DecidableEq I] (v : I → H) {B : ℝ}
    (hB : ‖(Matrix.of fun p q => ⟪v p, v q⟫_ℂ : Matrix I I ℂ)‖ ≤ B) (x : H) : ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  set G : Matrix I I ℂ := Matrix.of fun p q => ⟪v p, v q⟫_ℂ
  set c : EuclideanSpace ℂ I := WithLp.toLp 2 fun p => ⟪v p, x⟫_ℂ with hc
  set T := ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2 with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hcn : ‖c‖ ^ 2 = T := by rw [EuclideanSpace.norm_sq_eq]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  set y : H := ∑ p, c p • v p with hy
  have h1 : ⟪y, x⟫_ℂ = (T : ℂ) := by
    rw [hy, sum_inner, hT]; push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h2 : ‖y‖ ^ 2 ≤ B * T := by
    have e1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪c, WithLp.toLp 2 (G.mulVec c.ofLp)⟫_ℂ := by
      have : ⟪y, y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← this, hy, sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_smul_left, inner_sum, RCLike.inner_apply, mul_comm]
      congr 1
      simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply]
      exact Finset.sum_congr rfl fun q _ => by rw [inner_smul_right, mul_comm]
    have e2 : ‖y‖ ^ 2 ≤ ‖c‖ * (‖G‖ * ‖c‖) := by
      have h3 : ‖((‖y‖ ^ 2 : ℝ) : ℂ)‖ = ‖y‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [← h3, e1]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec G c) (norm_nonneg _))
    calc _ ≤ ‖G‖ * ‖c‖ ^ 2 := by rw [show ‖G‖ * ‖c‖ ^ 2 = ‖c‖ * (‖G‖ * ‖c‖) by ring]; exact e2
      _ ≤ _ := by rw [hcn]; exact mul_le_mul_of_nonneg_right hB hT0
  have h3 : T ≤ ‖y‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) y x
    rwa [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0] at this
  rcases hT0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h4 : T * T ≤ T * (B * ‖x‖ ^ 2) := by
      calc T * T ≤ (‖y‖ * ‖x‖) * (‖y‖ * ‖x‖) := mul_self_le_mul_self hT0 h3
        _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ (B * T) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 h0

variable [CompleteSpace H]

/-- **The Gram operator on `ℓ²(I)`, `I` arbitrary**: if all finite Bessel sums are bounded by `B`, there is a unique bounded operator with the
matrix `⟪v_p, v_q⟫`, and its norm is at most `B`. -/
theorem gram_op {I : Type*} [DecidableEq I] (v : I → H) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (F : Finset I) (x : H), ∑ p ∈ F, ‖⟪v p, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ∃! G : lp (fun _ : I => ℂ) 2 →L[ℂ] lp (fun _ : I => ℂ) 2,
      (∀ p q, ⟪lp.single 2 p (1 : ℂ), G (lp.single 2 q (1 : ℂ))⟫_ℂ = ⟪v p, v q⟫_ℂ) ∧ ‖G‖ ≤ B := by
  have hmem : ∀ x : H, Memℓp (fun p => ⟪v p, x⟫_ℂ) 2 := fun x => by
    refine memℓp_gen' (C := B * ‖x‖ ^ 2) fun F => ?_
    simpa using hB F x
  let A0 : H →ₗ[ℂ] lp (fun _ : I => ℂ) 2 :=
    { toFun := fun x => ⟨fun p => ⟪v p, x⟫_ℂ, hmem x⟩
      map_add' := fun x y => by ext p; simp [inner_add_right]
      map_smul' := fun c x => by ext p; simp [inner_smul_right] }
  have hA0 : ∀ x, ‖A0 x‖ ≤ √B * ‖x‖ := fun x => by
    refine lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun F => ?_
    have h1 := hB F x
    have e : (√B * ‖x‖) ^ (2 : ℝ≥0∞).toReal = B * ‖x‖ ^ 2 := by
      simp [mul_pow, Real.sq_sqrt hB0]
    rw [e]; simpa [A0] using h1
  let A : H →L[ℂ] lp (fun _ : I => ℂ) 2 := A0.mkContinuous √B hA0
  have hA : ‖A‖ ≤ √B := A0.mkContinuous_norm_le (Real.sqrt_nonneg _) hA0
  have hAv : ∀ p x, ⟪lp.single 2 p (1 : ℂ), A x⟫_ℂ = ⟪v p, x⟫_ℂ := fun p x => by
    rw [lp.inner_single_left]; simp [A, A0]
  have hAd : ∀ q, ContinuousLinearMap.adjoint A (lp.single 2 q (1 : ℂ)) = v q := fun q =>
    ext_inner_right ℂ fun x => by rw [ContinuousLinearMap.adjoint_inner_left, hAv]
  refine ⟨A ∘L ContinuousLinearMap.adjoint A, ⟨fun p q => ?_, ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hAv, hAd]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    calc _ ≤ √B * √B := mul_le_mul hA hA (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt hB0
  · rintro G' ⟨h1, -⟩
    refine lp.ext_continuousLinearMap (by norm_num) fun q => ContinuousLinearMap.ext_ring ?_
    refine lp.ext (funext fun p => ?_)
    have h2 := h1 p q
    rw [lp.inner_single_left] at h2
    have h3 : ⟪lp.single 2 p (1 : ℂ), (A ∘L ContinuousLinearMap.adjoint A) (lp.single 2 q (1 : ℂ))⟫_ℂ = ⟪v p, v q⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, hAv, hAd]
    rw [lp.inner_single_left, ← h2] at h3
    simpa using h3.symm
end Abstract

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`lem:pd-gram` for every `𝒦 ⊂ Λ ∩ {|k| ≥ ρ₀}`, finite or infinite**: with `ũ_{ik} = q_{ik}/‖q_{ik}‖`, there is a unique bounded operator on
`ℓ²({1,…,I₀} × 𝒦)` with matrix `⟪ũ_{ik}, ũ_{jl}⟫`, and its operator norm is at most `L^d sup χ²/∫χ² + η`, `ρ₀` depending on `η` only, not on `𝒦`. -/
theorem lem_pd_gram_inf {ι : Type*} [Fintype ι] [DecidableEq ι] {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hfi : Integrable f) (hii : SlowVar f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ y, χ y ≠ 0) {L : ℝ} (hL : 0 < L)
    (hsupp : tsupport χ ⊆ interior (Taper.cube (fun _ => 0) L)) (x : ι → E)
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (Taper.cube (fun a => x i a) L)) (interior (Taper.cube (fun a => x j a) L))) :
    ∀ η > 0, ∃ ρ₀ : ℝ, ∀ K : Set (Fin d → ℤ), (∀ n ∈ K, ρ₀ ≤ ‖lat L n‖) →
      ∃! G : lp (fun _ : ι × K => ℂ) 2 →L[ℂ] lp (fun _ : ι × K => ℂ) 2,
        (∀ p p' : ι × K, ⟪lp.single 2 p (1 : ℂ), G (lp.single 2 p' (1 : ℂ))⟫_ℂ =
          ⟪ModelClose.nrmz ℂ (qVec f (tap_58f χ (x p.1)) (lat L p.2)), ModelClose.nrmz ℂ (qVec f (tap_58f χ (x p'.1)) (lat L p'.2))⟫_ℂ) ∧
        ‖G‖ ≤ L ^ d * (⨆ y, χ y ^ 2) / (∫ y, χ y ^ 2) + η := by
  classical
  intro η hη
  obtain ⟨ρ₀, h⟩ := (lem_pd_gram_paper_58f hf hfi hii hχ hne hL hsupp x hdis).2 η hη
  refine ⟨ρ₀, fun K hK => ?_⟩
  set B := L ^ d * (⨆ y, χ y ^ 2) / (∫ y, χ y ^ 2) + η with hBd
  have hB0 : 0 ≤ B := by
    have h1 : 0 ≤ ⨆ y, χ y ^ 2 := Real.iSup_nonneg fun y => sq_nonneg _
    have h2 : 0 ≤ ∫ y, χ y ^ 2 := integral_nonneg fun y => sq_nonneg _
    positivity
  refine gram_op _ hB0 fun F y => ?_
  set S : Finset (Fin d → ℤ) := F.image fun p => (p.2 : Fin d → ℤ)
  have hS : ∀ n ∈ S, ρ₀ ≤ ‖lat L n‖ := fun n hn => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn; exact hK _ p.2.2
  set g : ι × (Fin d → ℤ) → ℝ := fun p => ‖⟪ModelClose.nrmz ℂ (qVec f (tap_58f χ (x p.1)) (lat L p.2)), y⟫_ℂ‖ ^ 2
  have h1 := bessel_fin (fun p : ι × S => ModelClose.nrmz ℂ (qVec f (tap_58f χ (x p.1)) (lat L p.2))) (h S hS) y
  refine le_trans ?_ h1
  have hinj : Function.Injective fun p : ι × K => (p.1, (p.2 : Fin d → ℤ)) := fun p q hpq => by
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (Subtype.ext hpq.2)
  have e1 : ∑ p ∈ F, g (p.1, (p.2 : Fin d → ℤ)) = ∑ q ∈ F.image fun p : ι × K => (p.1, (p.2 : Fin d → ℤ)), g q :=
    (Finset.sum_image fun p _ q _ hpq => hinj hpq).symm
  have e2 : ∑ p : ι × S, g (p.1, (p.2 : Fin d → ℤ)) = ∑ q ∈ Finset.univ ×ˢ S, g q := by
    rw [Finset.sum_product, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort S fun n => g (i, n)
  show ∑ p ∈ F, g (p.1, (p.2 : Fin d → ℤ)) ≤ ∑ p : ι × S, g (p.1, (p.2 : Fin d → ℤ))
  rw [e1, e2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => sq_nonneg _
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨p, hp, rfl⟩⟩
end RvJ
#check @MLEJets.DensityR56f.lem_pd_mono_paper_58f
