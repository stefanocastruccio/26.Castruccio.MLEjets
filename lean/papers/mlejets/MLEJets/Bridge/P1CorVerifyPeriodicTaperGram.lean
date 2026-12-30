import MLEJets.Bridge.P1CorVerifyPeriodicTaper

/-!
# `cor:verify`(b), periodic designs, part 16: the Gram matrix of complex test vectors in fibre form

Paper: `supp/part1.tex`, proof of `thm:gdperiodic` (l.452-456, 465-470): `‖φ‖² = ∫_{C_{h,Λ}}c^*G_hc` for complex
coefficient vectors (the tapered vectors carry the phases `e^{ik·hλ}`): `Re(a^*Σ[f]b) = ∫_{C_{h,Λ}}Re(φ_a^*G_hφ_b)`
for even `f`, the imaginary parts of the fibre forms integrating to `∫ sin(ω·(t_j - t_k))f = 0`.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* `form_single`: `(Pi.single r a)^*X(Pi.single s b) = \bar aX_{rs}b`;
* **`im_form_G_cf`**: `Im(c_j^*G_h[f]c_k) = Σ_q sin(ω_q·(t_j - t_k))f(ω_q)`;
* `integral_sin_mul_even`: `∫ sin(v·y)f(v)dv = 0` for even `f`;
* **`integral_im_form_cell`**: `∫_{C_{h,Λ}}Im(c_j^*G_h[f]c_k) = 0` for even `f`;
* **`complexGram_cell`**: `Re(a^*Σ[f]b) = ∫_{C_{h,Λ}}Re(φ_a^*G_h[f]φ_b)`, `φ_a = Σ_ja_jc_j`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma form_single (X : Matrix (Fin p) (Fin p) ℂ) (r s : Fin p) (a b : ℂ) :
    star (Pi.single r a : Fin p → ℂ) ⬝ᵥ (X *ᵥ Pi.single s b) = (starRingEnd ℂ) a * X r s * b := by
  classical
  simp only [dotProduct, mulVec, Pi.star_apply, Pi.single_apply, RCLike.star_def, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite (starRingEnd ℂ), map_zero]
  rw [mul_assoc]

namespace PerPattern

variable (P : PerPattern d p)

set_option maxHeartbeats 400000 in
/-- **The imaginary part of the fibre form**: `Im(c_j^*G_h[f]c_k) = Σ_q sin(ω_q·(t_j - t_k))f(ω_q)`. -/
theorem im_form_G_cf {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => |f (P.als h ω k)|) (r s : Fin p) (lam mu : Fin d → ℤ) :
    (star (P.cf h r lam ω) ⬝ᵥ (P.G h f ω *ᵥ P.cf h s mu ω)).im =
      ∑' k, Real.sin (P.als h ω k ⬝ᵥ (P.tpt h r lam - P.tpt h s mu)) * f (P.als h ω k) := by
  rw [cf, cf, form_single]
  set θ := ω ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec lam)) - ω ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec mu))
  have hph : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec lam)) : ℝ) : ℂ)))) *
      Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec mu)) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [θ, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  have hsc : Summable fun k => (f (P.als h ω k) : ℂ) *
      Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ)) := by
    refine Summable.of_norm (hs.congr fun k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have e : (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec lam)) : ℝ) : ℂ)))) *
      P.G h f ω r s * Complex.exp (-(Complex.I * ((ω ⬝ᵥ (h • (P.B *ᵥ GaussianLean.intVec mu)) : ℝ) : ℂ))) =
      ∑' k, Complex.exp (Complex.I * θ) * ((f (P.als h ω k) : ℂ) *
        Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ))) := by
    have hG : P.G h f ω r s = ∑' k, (f (P.als h ω k) : ℂ) *
        Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ)) := by
      simp only [G, Matrix.of_apply]
    rw [hG, mul_right_comm, hph, tsum_mul_left]
  rw [e, Complex.im_tsum (hsc.mul_left _)]
  refine tsum_congr fun k => ?_
  obtain ⟨m, hm⟩ := P.als_dot_sub hh ω k r s lam mu
  have him : (Complex.exp (Complex.I * θ) * ((f (P.als h ω k) : ℂ) *
      Complex.exp (Complex.I * ((P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) : ℝ) : ℂ)))).im =
      f (P.als h ω k) * Real.sin (θ + P.als h ω k ⬝ᵥ (h • (P.x r - P.x s))) := by
    rw [mul_left_comm, ← Complex.exp_add, ← mul_add, Complex.im_ofReal_mul, ← Complex.ofReal_add,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [him, hm, mul_comm (f _)]
  rw [show P.als h ω k ⬝ᵥ (h • (P.x r - P.x s)) + θ + 2 * π * (m : ℝ) =
    (θ + P.als h ω k ⬝ᵥ (h • (P.x r - P.x s))) + (m : ℝ) * (2 * π) by ring, Real.sin_add_int_mul_two_pi]

end PerPattern

/-- `∫ sin(v·y)f(v)dv = 0` for even `f`. -/
lemma integral_sin_mul_even {f : (Fin d → ℝ) → ℝ} (hfe : ∀ v, f (-v) = f v) (y : Fin d → ℝ) :
    ∫ v, Real.sin (v ⬝ᵥ y) * f v = 0 := by
  have h := integral_neg_eq_self (fun v : Fin d → ℝ => Real.sin (v ⬝ᵥ y) * f v) volume
  simp only [neg_dotProduct, Real.sin_neg, hfe, neg_mul, integral_neg] at h
  linarith

namespace PerPattern

variable (P : PerPattern d p)

/-- **The imaginary parts of the fibre forms integrate to zero** over the cell, for even `f`. -/
theorem integral_im_form_cell {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} (hfe : ∀ v, f (-v) = f v)
    (hF : ∀ y : Fin d → ℝ, Integrable fun v => Real.sin (v ⬝ᵥ y) * f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) (r s : Fin p) (lam mu : Fin d → ℤ) :
    ∫ ω in P.cell h, (star (P.cf h r lam ω) ⬝ᵥ (P.G h f ω *ᵥ P.cf h s mu ω)).im = 0 := by
  have e := P.integral_periodise hh (hF (P.tpt h r lam - P.tpt h s mu))
  rw [integral_sin_mul_even hfe] at e
  rw [e]
  refine setIntegral_congr_fun (P.cell_measurable h) fun ω _ => ?_
  rw [P.im_form_G_cf hh (hs ω)]

/-- **The Gram matrix of complex test vectors in fibre form**: for even `f`,
`Re(a^*Σ[f]b) = ∫_{C_{h,Λ}}Re(φ_a^*G_h[f]φ_b)`, `φ_a = Σ_ja_jc_j`. -/
theorem complexGram_cell {h : ℝ} (hh : h ≠ 0) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfe : ∀ v, f (-v) = f v)
    (hFc : ∀ y : Fin d → ℝ, Integrable fun v => Real.cos (v ⬝ᵥ y) * f v)
    (hFs : ∀ y : Fin d → ℝ, Integrable fun v => Real.sin (v ⬝ᵥ y) * f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|)
    (hre : ∀ j k, Integrable (fun ω => bil (P.G h f ω) (P.cf h (r j) (lam j) ω) (P.cf h (r k) (lam k) ω))
      (volume.restrict (P.cell h)))
    (him : ∀ j k, Integrable (fun ω => (star (P.cf h (r j) (lam j) ω) ⬝ᵥ
      (P.G h f ω *ᵥ P.cf h (r k) (lam k) ω)).im) (volume.restrict (P.cell h)))
    (a b : Fin n → ℂ) :
    (∑ j, ∑ k, (starRingEnd ℂ) (a j) * b k *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j k : ℂ)).re =
      ∫ ω in P.cell h, bil (P.G h f ω) (∑ j, a j • P.cf h (r j) (lam j) ω)
        (∑ k, b k • P.cf h (r k) (lam k) ω) := by
  have hpt : ∀ ω, bil (P.G h f ω) (∑ j, a j • P.cf h (r j) (lam j) ω) (∑ k, b k • P.cf h (r k) (lam k) ω) =
      ∑ j, ∑ k, (((starRingEnd ℂ) (a j) * b k).re *
          bil (P.G h f ω) (P.cf h (r j) (lam j) ω) (P.cf h (r k) (lam k) ω) -
        ((starRingEnd ℂ) (a j) * b k).im *
          (star (P.cf h (r j) (lam j) ω) ⬝ᵥ (P.G h f ω *ᵥ P.cf h (r k) (lam k) ω)).im) := by
    intro ω
    simp only [bil, star_sum, star_smul, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.re_sum, RCLike.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm (b j), Complex.mul_re]
  have hint : ∀ j k, Integrable (fun ω => ((starRingEnd ℂ) (a j) * b k).re *
      bil (P.G h f ω) (P.cf h (r j) (lam j) ω) (P.cf h (r k) (lam k) ω) -
      ((starRingEnd ℂ) (a j) * b k).im *
        (star (P.cf h (r j) (lam j) ω) ⬝ᵥ (P.G h f ω *ᵥ P.cf h (r k) (lam k) ω)).im)
      (volume.restrict (P.cell h)) := fun j k => ((hre j k).const_mul _).sub ((him j k).const_mul _)
  simp only [hpt]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint j k, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sub ((hre j k).const_mul _) ((him j k).const_mul _), integral_const_mul, integral_const_mul,
    P.integral_im_form_cell hh hfe hFs hs, ← P.specCov_cell hh r lam hFc hs j k, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]

end PerPattern

lemma measurable_form {α : Type*} [MeasurableSpace α] {X : α → Matrix (Fin p) (Fin p) ℂ} {u v : α → Fin p → ℂ}
    (hX : Measurable X) (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω => star (u ω) ⬝ᵥ (X ω *ᵥ v ω) := by
  have hXe : ∀ r s, Measurable fun ω => X ω r s := fun r s =>
    measurable_pi_iff.1 (measurable_pi_iff.1 hX r) s
  have hue : ∀ r, Measurable fun ω => u ω r := fun r => measurable_pi_iff.1 hu r
  have hve : ∀ r, Measurable fun ω => v ω r := fun r => measurable_pi_iff.1 hv r
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
  refine Finset.measurable_sum _ fun r _ => ?_
  refine (Complex.continuous_conj.measurable.comp (hue r)).mul ?_
  exact Finset.measurable_sum _ fun s _ => (hXe r s).mul (hve s)

namespace PerPattern

variable (P : PerPattern d p)

/-- `|Im(c_j^*G_h[f]c_k)| ≤ Σ_q|f(ω_q)|`. -/
lemma abs_im_form_G_cf_le {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => |f (P.als h ω k)|) (r s : Fin p) (lam mu : Fin d → ℤ) :
    |(star (P.cf h r lam ω) ⬝ᵥ (P.G h f ω *ᵥ P.cf h s mu ω)).im| ≤ ∑' k, |f (P.als h ω k)| := by
  rw [P.im_form_G_cf hh hs]
  have hb : ∀ k, ‖Real.sin (P.als h ω k ⬝ᵥ (P.tpt h r lam - P.tpt h s mu)) * f (P.als h ω k)‖ ≤
      |f (P.als h ω k)| := fun k => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsn : Summable fun k => ‖Real.sin (P.als h ω k ⬝ᵥ (P.tpt h r lam - P.tpt h s mu)) *
      f (P.als h ω k)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hs)

/-- **The complex Gram identity with the integrability side conditions discharged**: for even measurable `f` with
`f ∈ L¹(ℝ^d)` and `Σ_q|f(ω_q)| < ∞`, `Re(a^*Σ[f]b) = ∫_{C_{h,Λ}}Re(φ_a^*G_h[f]φ_b)`. -/
theorem complexGram_cell' {h : ℝ} (hh : h ≠ 0) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) (a b : Fin n → ℂ) :
    (∑ j, ∑ k, (starRingEnd ℂ) (a j) * b k *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j k : ℂ)).re =
      ∫ ω in P.cell h, bil (P.G h f ω) (∑ j, a j • P.cf h (r j) (lam j) ω)
        (∑ k, b k • P.cf h (r k) (lam k) ω) := by
  have htrig : ∀ (t : ℝ → ℝ), Continuous t → (∀ x, |t x| ≤ 1) → ∀ y : Fin d → ℝ,
      Integrable fun v => t (v ⬝ᵥ y) * f v := by
    intro t ht ht1 y
    refine hfi.norm.mono' ((ht.comp (continuous_id.dotProduct continuous_const)).measurable.aestronglyMeasurable.mul
      hfi.1) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (ht1 _)
  have hGm : Measurable fun ω => P.G h f ω := P.measurable_G h hfm
  refine P.complexGram_cell hh r lam hfe (htrig _ Real.continuous_cos Real.abs_cos_le_one)
    (htrig _ Real.continuous_sin Real.abs_sin_le_one) hs (fun j k => ?_) (fun j k => ?_) a b
  · exact P.integrableOn_cell_of_le hh
      (measurable_bil hGm (P.measurable_cf h _ _) (P.measurable_cf h _ _)).aestronglyMeasurable hfi hs
      fun ω _ => P.abs_bil_G_cf_le hh (hs ω) _ _ _ _
  · exact P.integrableOn_cell_of_le hh
      (Complex.measurable_im.comp (measurable_form hGm (P.measurable_cf h _ _)
        (P.measurable_cf h _ _))).aestronglyMeasurable hfi hs
      fun ω _ => P.abs_im_form_G_cf_le hh (hs ω) _ _ _ _

end PerPattern

end MLEJets.Periodic
