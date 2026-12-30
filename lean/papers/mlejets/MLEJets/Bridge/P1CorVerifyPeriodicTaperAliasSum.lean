import MLEJets.Bridge.P1CorVerifyPeriodicTaperBand

/-!
# `cor:verify`(b), periodic designs, part 29: the per-alias scalar forms and their sum over aliases

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.466-476). By `bil_Gp`,
`G'_h(ω) = Σ_q f(ω_q)u_qu_q^*`, so the main term of the test-matrix Gram form splits alias by alias into scalar forms
`∫ f(ω+v_q)|Σ_l c_{l,q}𝓕χ(-(ω-λ_l))|²`, `c_{l,q} = a_l u_q(y'_l)`. Each is the quadratic form of the scalar
Gram matrix `⟨q_l,q_k⟩_f` on the shifted lattice `λ_l + v_q` (after `ω ↦ ω - v_q` and the reflection
`𝓕χ(-ξ) = conj 𝓕χ(ξ)` of a real taper), hence bounded by `(L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·Σ_l|c_{l,q}|²f(λ_l+v_q)`
(`qinner_form_le_shift`, `qnorm_asymp`), with one `ρ` for all shifts. Summed over `q`, the right side is
`(…)(2π)^d∫χ²·Σ_l|a_l|²Q_l`, `Q_l = Σ_qf((λ_l)_q)|u_q(y'_l)|² = y'_l^*G'_h(λ_l)y'_l`.

General (namespace `MLEJets.Periodic`):
* **`angFT_cplx_neg`**: `𝓕χ(-ξ) = conj 𝓕χ(ξ)` for a real `χ` (the sign convention of `taperMain_cross_quad`);
* `integrable_qinner_integrand`: the integrand of `qinner` is integrable;
* **`sum_qinner_eq_integral`**: `Σ_{k,l∈S}\bar c_kc_l⟨q_{κ_l},q_{κ_k}⟩_f = ∫ f|Σ_l c_lF(·-κ_l)|²` (exact);
* `integral_shift_sum`: `∫ f(ω+v)|Σ_lc_lF(ω-κ_l)|² = ∫ f|Σ_lc_lF(·-(κ_l+v))|²`;
* **`alias_integral_le`**: the per-alias bound on the shifted lattice, `ρ` uniform in the shift;
* **`alias_shift_integral_le`**: the same in the form of the main term, `∫ f(ω+v)|Σ_lc_l𝓕χ(-(ω-λ_l))|²`;
* **`alias_tsum_integral_le`**: summed over a countable family of shifts.

Pattern-level (`MLEJets.Periodic.PerPattern`):
* `uq_sum`: `u_q` is linear;
* **`cross_Gp_eq_tsum`**: `Σ_{k,l∈S}\bar w_kw_l·y_k^*G'_h(ω)y_l = Σ_q f(ω_q)|Σ_lw_lu_q(y_l)|²` (pointwise alias split of the
  main-term integrand, `w_l = a_l A^{-1}𝓕χ(-(ω-λ_l))`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Finset Real GaussianLean GaussianLean.Taper MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Reflection of the Fourier transform of a real taper**: `𝓕χ(-ξ) = conj 𝓕χ(ξ)`. -/
theorem angFT_cplx_neg (χ : E → ℝ) (ξ : E) :
    angFT (cplx χ) (-ξ) = (starRingEnd ℂ) (angFT (cplx χ) ξ) := by
  unfold angFT
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [cplx]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_right]
  push_cast; ring_nf

/-- The integrand of `qinner` is integrable. -/
lemma integrable_qinner_integrand {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : E → ℂ}
    (hF : Taper.RapidDecay F) (hc : Continuous F) (k l : E) :
    Integrable (fun ω => ((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (F (ω - k)) * F (ω - l))) := by
  refine ((hf.integrable_qnorm hF hc k).add (hf.integrable_qnorm hF hc l)).mono' ?_ ?_
  · exact (Complex.measurable_ofReal.comp hf.meas).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp (hc.comp (continuous_id.sub continuous_const))).mul
        (hc.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    have h0 := (hf.pos ω).le
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg h0]
    have h1 := norm_nonneg (F (ω - k))
    have h2 := norm_nonneg (F (ω - l))
    have h3 : ‖F (ω - k)‖ * ‖F (ω - l)‖ ≤ ‖F (ω - k)‖ ^ 2 + ‖F (ω - l)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖F (ω - k)‖ - ‖F (ω - l)‖)]
    show f ω * (‖F (ω - k)‖ * ‖F (ω - l)‖) ≤ f ω * ‖F (ω - k)‖ ^ 2 + f ω * ‖F (ω - l)‖ ^ 2
    nlinarith [mul_le_mul_of_nonneg_left h3 h0]

/-- **The scalar Gram form as an integral**: `Σ_{k,l∈S}\bar c_kc_l⟨q_{κ_l},q_{κ_k}⟩_f = ∫ f|Σ_l c_lF(·-κ_l)|²`. -/
theorem sum_qinner_eq_integral {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : E → ℂ}
    (hF : Taper.RapidDecay F) (hc : Continuous F) {ι : Type*} (S : Finset ι) (κ : ι → E) (c : ι → ℂ) :
    ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l * qinner f F (κ k) (κ l) =
      ((∫ ω, f ω * ‖∑ l ∈ S, c l * F (ω - κ l)‖ ^ 2 : ℝ) : ℂ) := by
  have hI : ∀ k l, Integrable (fun ω => (starRingEnd ℂ) (c k) * c l *
      (((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (F (ω - κ k)) * F (ω - κ l)))) := fun k l =>
    (integrable_qinner_integrand hf hF hc (κ k) (κ l)).const_mul _
  simp only [qinner, ← integral_const_mul]
  rw [← integral_complex_ofReal]
  rw [Finset.sum_congr rfl fun k _ => (integral_finsetSum S fun l _ => hI k l).symm,
    ← integral_finsetSum S fun k _ => integrable_finsetSum S fun l _ => hI k l]
  congr 1; funext ω
  push_cast
  rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [map_mul]; ring

/-- Translation: `∫ f(ω+v)|Σ_lc_lF(ω-κ_l)|² = ∫ f|Σ_lc_lF(·-(κ_l+v))|²`. -/
theorem integral_shift_sum (f : E → ℝ) (F : E → ℂ) {ι : Type*} (S : Finset ι) (κ : ι → E) (c : ι → ℂ)
    (v : E) :
    ∫ ω, f (ω + v) * ‖∑ l ∈ S, c l * F (ω - κ l)‖ ^ 2 =
      ∫ ω, f ω * ‖∑ l ∈ S, c l * F (ω - (κ l + v))‖ ^ 2 := by
  rw [← integral_add_right_eq_self (fun ω => f ω * ‖∑ l ∈ S, c l * F (ω - (κ l + v))‖ ^ 2) v]
  simp only [add_sub_add_right_eq_sub]

/-- **The per-alias bound on the shifted lattice**: for every `η > 0` there is `ρ` such that for every shift `v`,
finite `S` with `|λ_n + v| ≥ ρ` on `S`, and coefficients `c`,
`∫ f|Σ_lc_l𝓕χ(·-(λ_l+v))|² ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·Σ_n|c_n|²f(λ_n+v)`. -/
theorem alias_integral_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ v : E, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n + v‖) →
      ∀ c : (Fin d → ℤ) → ℂ,
      ∫ ω, f ω * ‖∑ l ∈ S, c l * angFT (cplx χ) (ω - (lat L l + v))‖ ^ 2 ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ∑ n ∈ S, ‖c n‖ ^ 2 * f (lat L n + v) := by
  intro η hη
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  obtain ⟨ρ1, hρ1⟩ := qinner_form_le_shift hf hii hχ hne a hL hsupp hB η hη
  obtain ⟨ρ2, hρ2⟩ := qnorm_asymp hf hii hχ.cplx hne' η hη
  refine ⟨max ρ1 ρ2, fun v S hS c => ?_⟩
  have hn2 : (∫ x, ‖cplx χ x‖ ^ 2) = ∫ x, χ x ^ 2 := by
    congr 1; funext x; simp [cplx, Complex.norm_real, sq_abs]
  set K : ℝ := (2 * π) ^ d * ∫ x, χ x ^ 2
  have hK : 0 ≤ K := by
    have : 0 ≤ ∫ x, χ x ^ 2 := integral_nonneg fun x => sq_nonneg _
    positivity
  have he : 0 ≤ L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η := by
    have : 0 ≤ ∫ x, χ x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have : 0 ≤ L ^ d * B ^ 2 / (∫ x, χ x ^ 2) := by positivity
    linarith
  have H1 := hρ1 v S (fun n hn => (le_max_left _ _).trans (hS n hn)) c
  rw [sum_qinner_eq_integral hf hχ.cplx.rapidDecay hχ.cplx.continuous_angFT S (fun l => lat L l + v) c,
    Complex.ofReal_re] at H1
  refine H1.trans ?_
  rw [mul_assoc _ K, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ he
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have h2 := hρ2 (lat L n + v) ((le_max_right _ _).trans (hS n hn))
  rw [finrank_euclideanSpace_fin, hn2] at h2
  have h3 : qnorm f (angFT (cplx χ)) (lat L n + v) ≤ (1 + η) * (K * f (lat L n + v)) := by
    simp only [K] at h2 ⊢
    have := (abs_le.1 h2).2
    nlinarith
  calc ‖c n‖ ^ 2 * qnorm f (angFT (cplx χ)) (lat L n + v)
      ≤ ‖c n‖ ^ 2 * ((1 + η) * (K * f (lat L n + v))) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **The per-alias bound in the form of the main term**: with the paper's convention `χ̂(ξ) = 𝓕χ(-ξ)` and the
density of alias `v`, `ω ↦ f(ω+v)`:
`∫ f(ω+v)|Σ_lc_l𝓕χ(-(ω-λ_l))|² ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·Σ_n|c_n|²f(λ_n+v)`, `ρ` uniform in `v`. -/
theorem alias_shift_integral_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ v : E, ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, ρ ≤ ‖lat L n + v‖) →
      ∀ c : (Fin d → ℤ) → ℂ,
      ∫ ω, f (ω + v) * ‖∑ l ∈ S, c l * angFT (cplx χ) (-(ω - lat L l))‖ ^ 2 ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ∑ n ∈ S, ‖c n‖ ^ 2 * f (lat L n + v) := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := alias_integral_le hf hii hχ hne a hL hsupp hB η hη
  refine ⟨ρ, fun v S hS c => ?_⟩
  have e : ∀ ω, ‖∑ l ∈ S, c l * angFT (cplx χ) (-(ω - lat L l))‖ =
      ‖∑ l ∈ S, (starRingEnd ℂ) (c l) * angFT (cplx χ) (ω - lat L l)‖ := fun ω => by
    refine (Complex.norm_conj _).symm.trans (congrArg _ ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, angFT_cplx_neg, Complex.conj_conj]
  have e2 : (fun ω => f (ω + v) * ‖∑ l ∈ S, c l * angFT (cplx χ) (-(ω - lat L l))‖ ^ 2) =
      fun ω => f (ω + v) * ‖∑ l ∈ S, (starRingEnd ℂ) (c l) * angFT (cplx χ) (ω - lat L l)‖ ^ 2 :=
    funext fun ω => by rw [e ω]
  rw [e2, integral_shift_sum f (angFT (cplx χ)) S (lat L) (fun l => (starRingEnd ℂ) (c l)) v]
  refine le_of_le_of_eq (hρ v S hS (fun l => (starRingEnd ℂ) (c l))) ?_
  simp only [Complex.norm_conj]

/-- **Sum over the aliases**: for a countable family of shifts `v_q` (all `|λ_n + v_q| ≥ ρ` on `S`) and coefficients
`c_{q,n}`, if `Σ_q Σ_n|c_{q,n}|²f(λ_n+v_q)` converges then
`Σ_q ∫ f(ω+v_q)|Σ_lc_{q,l}𝓕χ(-(ω-λ_l))|² ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·Σ_qΣ_n|c_{q,n}|²f(λ_n+v_q)`. -/
theorem alias_tsum_integral_le {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf)
    (hii : SlowVar f) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {ι : Type*} (v : ι → E) (S : Finset (Fin d → ℤ)),
      (∀ q, ∀ n ∈ S, ρ ≤ ‖lat L n + v q‖) → ∀ c : ι → (Fin d → ℤ) → ℂ,
      Summable (fun q => ∑ n ∈ S, ‖c q n‖ ^ 2 * f (lat L n + v q)) →
      ∑' q, ∫ ω, f (ω + v q) * ‖∑ l ∈ S, c q l * angFT (cplx χ) (-(ω - lat L l))‖ ^ 2 ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ∑' q, ∑ n ∈ S, ‖c q n‖ ^ 2 * f (lat L n + v q) := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := alias_shift_integral_le hf hii hχ hne a hL hsupp hB η hη
  refine ⟨ρ, fun {ι} v S hS c hsum => ?_⟩
  have hb := fun q => hρ (v q) S (hS q) (c q)
  have h0 : ∀ q, 0 ≤ ∫ ω, f (ω + v q) * ‖∑ l ∈ S, c q l * angFT (cplx χ) (-(ω - lat L l))‖ ^ 2 :=
    fun q => integral_nonneg fun ω => mul_nonneg (hf.pos _).le (sq_nonneg _)
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le h0 hb (hsum.mul_left _)) (hsum.mul_left _)

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open Matrix

variable {d p : ℕ} (P : PerPattern d p)

/-- `u_q` is linear. -/
lemma uq_sum {ι : Type*} (S : Finset ι) (k : Fin d → ℤ) (w : ι → ℂ) (y : ι → Fin p → ℂ) :
    P.uq k (∑ l ∈ S, w l • y l) = ∑ l ∈ S, w l * P.uq k (y l) := by
  simp only [uq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring

/-- **Pointwise alias split of the main-term integrand**:
`Σ_{k,l∈S}\bar w_kw_l·y_k^*G'_h(ω)y_l = Σ_q f(ω_q)|Σ_lw_lu_q(y_l)|²`. -/
theorem cross_Gp_eq_tsum {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ}
    (hs : Summable fun k => f (P.als h ω k)) {ι : Type*} (S : Finset ι) (w : ι → ℂ) (y : ι → Fin p → ℂ) :
    ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (w k) * w l * (star (y k) ⬝ᵥ (P.Gp h f ω *ᵥ y l)) =
      ((∑' q, f (P.als h ω q) * ‖∑ l ∈ S, w l * P.uq q (y l)‖ ^ 2 : ℝ) : ℂ) := by
  have e : ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (w k) * w l * (star (y k) ⬝ᵥ (P.Gp h f ω *ᵥ y l)) =
      star (∑ l ∈ S, w l • y l) ⬝ᵥ (P.Gp h f ω *ᵥ ∑ l ∈ S, w l • y l) := by
    rw [mulVec_sum, star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, RCLike.star_def]
    ring
  rw [e, P.quad_Gp hh hs]
  simp only [P.uq_sum, Complex.normSq_eq_norm_sq]

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic

open Finset Real GaussianLean GaussianLean.Taper MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Pointwise: `f|Σ_lc_lF(ω-κ_l)|² = Σ_{k,l}\bar c_kc_l f\bar F_kF_l` (as complex numbers). -/
lemma ofReal_normSq_sum (f : E → ℝ) (F : E → ℂ) {ι : Type*} (S : Finset ι) (κ : ι → E) (c : ι → ℂ) (ω : E) :
    (((f ω * ‖∑ l ∈ S, c l * F (ω - κ l)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l *
        (((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (F (ω - κ k)) * F (ω - κ l))) := by
  push_cast
  rw [← Complex.conj_mul', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [map_mul]; ring

/-- `ω ↦ f(ω)|Σ_lc_lF(ω-κ_l)|²` is integrable. -/
lemma integrable_normSq_sum {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {F : E → ℂ}
    (hF : Taper.RapidDecay F) (hc : Continuous F) {ι : Type*} (S : Finset ι) (κ : ι → E) (c : ι → ℂ) :
    Integrable (fun ω => f ω * ‖∑ l ∈ S, c l * F (ω - κ l)‖ ^ 2) := by
  have h : Integrable (fun ω => ∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (c k) * c l *
      (((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (F (ω - κ k)) * F (ω - κ l)))) :=
    integrable_finsetSum S fun k _ => integrable_finsetSum S fun l _ =>
      (integrable_qinner_integrand hf hF hc (κ k) (κ l)).const_mul _
  refine h.re.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [← ofReal_normSq_sum]; exact Complex.ofReal_re _

/-- `|Σ_lc_l𝓕χ(-ξ_l)| = |Σ_l\bar c_l𝓕χ(ξ_l)|` for a real taper. -/
lemma norm_sum_angFT_neg (χ : E → ℝ) {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → E) :
    ‖∑ l ∈ S, c l * angFT (cplx χ) (-ξ l)‖ = ‖∑ l ∈ S, (starRingEnd ℂ) (c l) * angFT (cplx χ) (ξ l)‖ := by
  refine (Complex.norm_conj _).symm.trans (congrArg _ ?_)
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, angFT_cplx_neg, Complex.conj_conj]

/-- The shifted, reflected integrand `x ↦ f(x+v)|Σ_lc_l𝓕χ(-(x-κ_l))|²` is integrable. -/
lemma integrable_shift_neg {f : E → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {χ : E → ℝ} (hχ : IsTaper χ)
    {ι : Type*} (S : Finset ι) (κ : ι → E) (c : ι → ℂ) (v : E) :
    Integrable (fun x => f (x + v) * ‖∑ l ∈ S, c l * angFT (cplx χ) (-(x - κ l))‖ ^ 2) := by
  have h := (integrable_normSq_sum hf hχ.cplx.rapidDecay hχ.cplx.continuous_angFT S (fun l => κ l + v)
    (fun l => (starRingEnd ℂ) (c l))).comp_add_right v
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [add_sub_add_right_eq_sub]
  rw [norm_sum_angFT_neg χ S c (fun l => x - κ l)]

/-- Transport from `ℝ^d = Fin d → ℝ` to `EuclideanSpace`: integrals. -/
lemma integral_pi_eq (f : (Fin d → ℝ) → ℝ) (F : E → ℂ) {ι : Type*} (S : Finset ι) (κ : ι → E) (c : ι → ℂ)
    (v : Fin d → ℝ) :
    ∫ ω, f (ω + v) * ‖∑ l ∈ S, c l * F (-WithLp.toLp 2 (ω - WithLp.ofLp (κ l)))‖ ^ 2 =
      ∫ x : E, f (WithLp.ofLp (x + WithLp.toLp 2 v)) * ‖∑ l ∈ S, c l * F (-(x - κ l))‖ ^ 2 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [WithLp.ofLp_add, WithLp.toLp_sub, WithLp.toLp_ofLp]

/-- Transport from `ℝ^d = Fin d → ℝ` to `EuclideanSpace`: integrability. -/
lemma integrable_pi_iff (f : (Fin d → ℝ) → ℝ) (F : E → ℂ) {ι : Type*} (S : Finset ι) (κ : ι → E)
    (c : ι → ℂ) (v : Fin d → ℝ) :
    Integrable (fun ω => f (ω + v) * ‖∑ l ∈ S, c l * F (-WithLp.toLp 2 (ω - WithLp.ofLp (κ l)))‖ ^ 2) ↔
      Integrable (fun x : E => f (WithLp.ofLp (x + WithLp.toLp 2 v)) * ‖∑ l ∈ S, c l * F (-(x - κ l))‖ ^ 2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine integrable_congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Function.comp, WithLp.ofLp_add, WithLp.toLp_sub, WithLp.toLp_ofLp]

/-- **Set integral of a series of nonnegative integrable functions**: if `∫ g_q ≤ K·Y_q` with `Σ Y_q < ∞`, then
`∫_s Σ_q g_q ≤ K Σ_q Y_q`. -/
lemma setIntegral_tsum_le {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α} (s : Set α)
    {g : ι → α → ℝ} (hg0 : ∀ q x, 0 ≤ g q x) (hgi : ∀ q, Integrable (g q) μ) {K : ℝ} {Y : ι → ℝ}
    (hY : Summable Y) (hb : ∀ q, ∫ x, g q x ∂μ ≤ K * Y q) :
    ∫ x in s, ∑' q, g q x ∂μ ≤ K * ∑' q, Y q := by
  have hs : ∀ q, ∫ x in s, g q x ∂μ ≤ K * Y q := fun q =>
    (setIntegral_le_integral (hgi q) (Filter.Eventually.of_forall (hg0 q))).trans (hb q)
  have h0 : ∀ q, 0 ≤ ∫ x in s, g q x ∂μ := fun q => integral_nonneg (hg0 q)
  have hsum : Summable fun q => ∫ x in s, g q x ∂μ := Summable.of_nonneg_of_le h0 hs (hY.mul_left K)
  have hn : ∀ q, ∫ x in s, ‖g q x‖ ∂μ = ∫ x in s, g q x ∂μ := fun q =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => Real.norm_of_nonneg (hg0 q x))
  rw [← integral_tsum_of_summable_integral_norm (fun q => (hgi q).integrableOn) (by simpa only [hn] using hsum),
    ← tsum_mul_left]
  exact Summable.tsum_le_tsum hs hsum (hY.mul_left K)

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open Finset Real GaussianLean GaussianLean.Taper MeasureTheory Matrix

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Summability of `q ↦ f(κ_q)|u_q(y)|²`. -/
lemma summable_quad_uq {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {κ : Fin d → ℝ}
    (hs : Summable fun q => f (P.als h κ q)) (y : Fin p → ℂ) :
    Summable fun q => f (P.als h κ q) * Complex.normSq (P.uq q y) := by
  simpa only [P.zq_Dph hh] using P.summable_quad hs (P.Dph h κ *ᵥ y)

/-- `Re(y^*G'_h(κ)y) = Σ_q f(κ_q)|u_q(y)|²`. -/
lemma re_quad_Gp {h : ℝ} (hh : h ≠ 0) {f : (Fin d → ℝ) → ℝ} {κ : Fin d → ℝ}
    (hs : Summable fun q => f (P.als h κ q)) (y : Fin p → ℂ) :
    (star y ⬝ᵥ (P.Gp h f κ *ᵥ y)).re = ∑' q, f (P.als h κ q) * Complex.normSq (P.uq q y) := by
  rw [P.quad_Gp hh hs, Complex.ofReal_re]

/-- **The main term of the test-matrix Gram form, alias by alias** (`thm:gdperiodic`, lower bound, l.466-476): for a
taper `χ` (`|χ| ≤ B`, support in a cube of side `L`) and a density `f` with `ass:tr-density`(i)-(ii), for every
`η > 0` there is `ρ` such that, whenever all shifted frequencies `λ_n + (2π/h)B^{-⊤}q` (`n ∈ S`, all `q`) have norm
`≥ ρ`, for all coefficients `a_n` and vectors `y_n ∈ ℂ^p`,
`∫_{C_h} Re Σ_{k,l∈S}\bar w_k w_l·y_k^*G'_h(ω)y_l ≤ (L^dB²/∫χ² + η)(1+η)(2π)^d∫χ²·Σ_n|a_n|²·Re(y_n^*G'_h(λ_n)y_n)`,
`w_l(ω) = a_l𝓕χ(-(ω-λ_l))`. The cell integral is bounded by the full-space integral of each alias (no `O(h^{N-r})`
cell error is needed for this upper bound), then `alias_shift_integral_le` applies alias by alias and the sum over
the aliases recombines into `Re(y_n^*G'_h(λ_n)y_n) = Σ_qf((λ_n)_q)|u_q(y_n)|²`. -/
theorem main_cell_le {f : (Fin d → ℝ) → ℝ} {Cf Mf : ℝ}
    (hf : DensityRatio (fun x : E => f (WithLp.ofLp x)) Cf Mf) (hii : SlowVar (fun x : E => f (WithLp.ofLp x)))
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) {B : ℝ}
    (hB : ∀ x, |χ x| ≤ B) :
    ∀ η > 0, ∃ ρ : ℝ, ∀ {h : ℝ}, h ≠ 0 → ∀ S : Finset (Fin d → ℤ),
      (∀ q : Fin d → ℤ, ∀ n ∈ S, ρ ≤ ‖lat L n + WithLp.toLp 2 ((2 * π / h) • P.dual q)‖) →
      (∀ ω, Summable fun q => f (P.als h ω q)) →
      ∀ (aa : (Fin d → ℤ) → ℂ) (y : (Fin d → ℤ) → Fin p → ℂ),
      ∫ ω in P.cell h, (∑ k ∈ S, ∑ l ∈ S,
          (starRingEnd ℂ) (aa k * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L k)))) *
            (aa l * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))) *
            (star (y k) ⬝ᵥ (P.Gp h f ω *ᵥ y l))).re ≤
        (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2) *
          ∑ n ∈ S, ‖aa n‖ ^ 2 * (star (y n) ⬝ᵥ (P.Gp h f (WithLp.ofLp (lat L n)) *ᵥ y n)).re := by
  intro η hη
  obtain ⟨ρ, hρ⟩ := alias_shift_integral_le hf hii hχ hne a hL hsupp hB η hη
  refine ⟨ρ, fun {h} hh S hS hs aa y => ?_⟩
  set Fw : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun l ω =>
    angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l))) with hFw
  set v : (Fin d → ℤ) → (Fin d → ℝ) := fun q => (2 * π / h) • P.dual q with hv
  set c : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun q l => aa l * P.uq q (y l) with hc
  set g : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun q ω =>
    f (ω + v q) * ‖∑ l ∈ S, c q l * Fw l ω‖ ^ 2 with hg
  set K : ℝ := (L ^ d * B ^ 2 / (∫ x, χ x ^ 2) + η) * (1 + η) * ((2 * π) ^ d * ∫ x, χ x ^ 2)
  set Y : (Fin d → ℤ) → ℝ := fun q =>
    ∑ n ∈ S, ‖aa n‖ ^ 2 * (f (P.als h (WithLp.ofLp (lat L n)) q) * Complex.normSq (P.uq q (y n))) with hY
  have hpt : ∀ ω, (∑ k ∈ S, ∑ l ∈ S, (starRingEnd ℂ) (aa k * Fw k ω) * (aa l * Fw l ω) *
      (star (y k) ⬝ᵥ (P.Gp h f ω *ᵥ y l))).re = ∑' q, g q ω := by
    intro ω
    rw [P.cross_Gp_eq_tsum hh (hs ω) S (fun l => aa l * Fw l ω) y, Complex.ofReal_re]
    refine tsum_congr fun q => ?_
    have e : ∑ l ∈ S, aa l * Fw l ω * P.uq q (y l) = ∑ l ∈ S, c q l * Fw l ω :=
      Finset.sum_congr rfl fun l _ => by simp only [c]; ring
    rw [e]; rfl
  have hgE : ∀ q, (fun ω => g q ω) = fun ω => f (ω + v q) *
      ‖∑ l ∈ S, c q l * angFT (cplx χ) (-WithLp.toLp 2 (ω - WithLp.ofLp (lat L l)))‖ ^ 2 := fun q => rfl
  have hgi : ∀ q, Integrable (g q) := fun q => by
    rw [show g q = fun ω => g q ω from rfl, hgE q, integrable_pi_iff]
    exact integrable_shift_neg hf hχ S (lat L) (c q) (WithLp.toLp 2 (v q))
  have hb : ∀ q, ∫ ω, g q ω ≤ K * Y q := fun q => by
    rw [hgE q, integral_pi_eq]
    refine (hρ (WithLp.toLp 2 (v q)) S (hS q) (c q)).trans (le_of_eq ?_)
    simp only [K, Y]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [c, norm_mul, mul_pow, Complex.normSq_eq_norm_sq, WithLp.ofLp_add]
    rw [show P.als h (WithLp.ofLp (lat L n)) q = WithLp.ofLp (lat L n) + v q from rfl]
    ring
  have hsY : Summable Y := summable_sum fun n _ =>
    (P.summable_quad_uq hh (hs (WithLp.ofLp (lat L n))) (y n)).mul_left _
  have hg0 : ∀ q ω, 0 ≤ g q ω := fun q ω => mul_nonneg ((hf.pos (WithLp.toLp 2 (ω + v q))).le) (sq_nonneg _)
  refine (setIntegral_congr_fun (P.cell_measurable h) fun ω _ => hpt ω).trans_le
    ((setIntegral_tsum_le (P.cell h) hg0 hgi hsY hb).trans (le_of_eq ?_))
  congr 1
  rw [Summable.tsum_finsetSum fun n _ => (P.summable_quad_uq hh (hs (WithLp.ofLp (lat L n))) (y n)).mul_left _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [tsum_mul_left, P.re_quad_Gp hh (hs _)]

end MLEJets.Periodic.PerPattern
