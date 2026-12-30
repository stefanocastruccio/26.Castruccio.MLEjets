import Mathlib

/-!
# A Wendland-type lower bound for the spectral quadratic form at separated points (`lem:tr-sigma`(d))

Paper: `supp/tool_trace.tex` l.191-200, `lem:tr-sigma`(d): "let `c(1+|ω|)^{-2β₀} ≤ f₀`, `2β₀ > d`, and the points of
`T_n` be at least `ϱ ≤ 1` apart. Then `λ_min(Σ₀) ≥ cϱ^{2β₀-d}`" (the paper cites Wendland 2005, Thm 12.3). Here with
a Gaussian kernel instead of Wendland's compactly supported one (general, no paper content):

* `gauss_quad_eq`: `∫ e^{-t|ω|²}|∑_j c_j e^{i⟨x_j,ω⟩}|² dω = (π/t)^{d/2} ∑_{j,k} Re(c_j c̄_k) e^{-|x_j-x_k|²/(4t)}`
  (Gaussian Fourier transform, Mathlib's `integral_cexp_neg_mul_sq_norm_add`).
* `gram_lower`: for a symmetric matrix `G ≥ 0` with unit diagonal and off-diagonal row sums `≤ S`,
  `∑ Re(c_j c̄_k)G_{jk} ≥ (1-S)∑|c_j|²`.
* `sep_rowsum_le`: for `ϱ`-separated points, `∑_{k≠j} e^{-|x_j-x_k|²/(4κϱ²)} ≤ B(κ)` with `B(κ) → 0` as `κ → 0`
  (disjoint balls `B(x_k,ϱ/2)` and a Gaussian tail integral).
* **`wendland_gauss`**: there is `c_W > 0` (depending on `d`, `β`) such that for every integrable `f ≥
  c₀(1+|ω|)^{-2β}`, every `ϱ ∈ (0,1]`, all `ϱ`-separated points `x_1,…,x_n` and all `c ∈ ℂⁿ`,
  `∫ f(ω)|∑_j c_j e^{i⟨x_j,ω⟩}|² dω ≥ c_W c₀ ϱ^{2β-d}∑_j|c_j|²`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.Wendland

open MeasureTheory Filter Topology Set Metric Complex
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The trigonometric polynomial `w(ω) = ∑_j c_j e^{i⟨x_j,ω⟩}`. -/
def trig {n : ℕ} (x : Fin n → E) (c : Fin n → ℂ) (ω : E) : ℂ :=
  ∑ j, c j * cexp (I * (⟪x j, ω⟫_ℝ : ℂ))

lemma norm_trig_sq {n : ℕ} (x : Fin n → E) (c : Fin n → ℂ) (ω : E) :
    ‖trig x c ω‖ ^ 2 = ∑ j, ∑ k, (c j * conj (c k) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))).re := by
  have h : ((‖trig x c ω‖ ^ 2 : ℝ) : ℂ) = trig x c ω * conj (trig x c ω) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : trig x c ω * conj (trig x c ω) =
      ∑ j, ∑ k, c j * conj (c k) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ)) := by
    unfold trig
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, inner_sub_left]
    have : cexp (I * (⟪x j, ω⟫_ℝ : ℂ)) * cexp (-I * (⟪x k, ω⟫_ℝ : ℂ)) =
        cexp (I * ((⟪x j, ω⟫_ℝ - ⟪x k, ω⟫_ℝ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← this]; ring
  have h3 := congrArg Complex.re (h.trans h2)
  rw [Complex.ofReal_re] at h3
  rw [h3, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_sum _ _

/-- The Gaussian characteristic function: `∫ e^{-t|ω|²}e^{i⟨z,ω⟩} dω = (π/t)^{d/2}e^{-|z|²/(4t)}`. -/
lemma gauss_char {t : ℝ} (ht : 0 < t) (z : E) :
    ∫ ω : E, (Real.exp (-t * ‖ω‖ ^ 2) : ℂ) * cexp (I * (⟪z, ω⟫_ℝ : ℂ)) =
      (((Real.pi / t) ^ ((d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have hb : 0 < ((t : ℂ)).re := by simpa using ht
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) hb I z
  have e1 : (fun ω : E => (Real.exp (-t * ‖ω‖ ^ 2) : ℂ) * cexp (I * (⟪z, ω⟫_ℝ : ℂ))) =
      fun ω : E => cexp (-(t : ℂ) * ‖ω‖ ^ 2 + I * ⟪z, ω⟫_ℝ) := by
    funext ω; rw [Complex.ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
  rw [e1, h, finrank_euclideanSpace_fin]
  have e2 : (I ^ 2 * (‖z‖ : ℂ) ^ 2 / (4 * t)) = ((-‖z‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by
    rw [Complex.I_sq]; push_cast; ring
  rw [e2, ← Complex.ofReal_exp, Complex.ofReal_mul]
  congr 1
  rw [show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    show ((Real.pi : ℂ) / (t : ℂ)) = ((Real.pi / t : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.ofReal_cpow (by positivity)]

lemma gauss_char_integrable {t : ℝ} (ht : 0 < t) (z : E) :
    Integrable fun ω : E => (Real.exp (-t * ‖ω‖ ^ 2) : ℂ) * cexp (I * (⟪z, ω⟫_ℝ : ℂ)) := by
  have hb : 0 < ((t : ℂ)).re := by simpa using ht
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb I z
  have e1 : (fun ω : E => (Real.exp (-t * ‖ω‖ ^ 2) : ℂ) * cexp (I * (⟪z, ω⟫_ℝ : ℂ))) =
      fun ω : E => cexp (-(t : ℂ) * ‖ω‖ ^ 2 + I * ⟪z, ω⟫_ℝ) := by
    funext ω; rw [Complex.ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
  rw [e1]; exact h

/-- **The Gaussian quadratic form**: `∫ e^{-t|ω|²}|w(ω)|² = (π/t)^{d/2}∑_{j,k}Re(c_jc̄_k)e^{-|x_j-x_k|²/(4t)}`. -/
lemma gauss_quad_eq {t : ℝ} (ht : 0 < t) {n : ℕ} (x : Fin n → E) (c : Fin n → ℂ) :
    ∫ ω : E, Real.exp (-t * ‖ω‖ ^ 2) * ‖trig x c ω‖ ^ 2 =
      (Real.pi / t) ^ ((d : ℝ) / 2) *
        ∑ j, ∑ k, (c j * conj (c k)).re * Real.exp (-‖x j - x k‖ ^ 2 / (4 * t)) := by
  have hterm : ∀ j k, ∫ ω : E, Real.exp (-t * ‖ω‖ ^ 2) *
      (c j * conj (c k) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))).re =
      (Real.pi / t) ^ ((d : ℝ) / 2) * ((c j * conj (c k)).re * Real.exp (-‖x j - x k‖ ^ 2 / (4 * t))) := by
    intro j k
    have e : (fun ω : E => Real.exp (-t * ‖ω‖ ^ 2) * (c j * conj (c k) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))).re) =
        fun ω : E => (c j * conj (c k) * ((Real.exp (-t * ‖ω‖ ^ 2) : ℂ) *
          cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ)))).re := by
      funext ω
      rw [show c j * conj (c k) * ((Real.exp (-t * ‖ω‖ ^ 2) : ℂ) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))) =
        ((Real.exp (-t * ‖ω‖ ^ 2) : ℝ) : ℂ) * (c j * conj (c k) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))) by ring,
        Complex.re_ofReal_mul]
    have hre : ∫ ω : E, (c j * conj (c k) * ((Real.exp (-t * ‖ω‖ ^ 2) : ℂ) *
        cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ)))).re = (∫ ω : E, c j * conj (c k) * ((Real.exp (-t * ‖ω‖ ^ 2) : ℂ) *
        cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ)))).re :=
      integral_re ((gauss_char_integrable ht _).const_mul _)
    rw [e, hre, integral_const_mul, gauss_char ht, Complex.re_mul_ofReal]
    ring
  have hint : ∀ j k, Integrable fun ω : E => Real.exp (-t * ‖ω‖ ^ 2) *
      (c j * conj (c k) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))).re := by
    intro j k
    have h := ((gauss_char_integrable ht (x j - x k)).const_mul (c j * conj (c k))).re
    refine h.congr (Eventually.of_forall fun ω => ?_)
    show (_ : ℂ).re = _
    rw [show c j * conj (c k) * ((Real.exp (-t * ‖ω‖ ^ 2) : ℂ) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))) =
      ((Real.exp (-t * ‖ω‖ ^ 2) : ℝ) : ℂ) * (c j * conj (c k) * cexp (I * (⟪x j - x k, ω⟫_ℝ : ℂ))) by ring,
      Complex.re_ofReal_mul]
  simp_rw [norm_trig_sq, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint j k]
  exact Finset.sum_congr rfl fun k _ => hterm j k

/-- **Gram lower bound** (diagonal dominance): `G` symmetric, nonnegative, unit diagonal, off-diagonal row sums
`≤ S` give `∑_{j,k}Re(c_jc̄_k)G_{jk} ≥ (1-S)∑_j|c_j|²`. -/
lemma gram_lower {n : ℕ} (G : Fin n → Fin n → ℝ) (hG0 : ∀ j k, 0 ≤ G j k) (hsym : ∀ j k, G j k = G k j)
    (hdiag : ∀ j, G j j = 1) {S : ℝ} (hrow : ∀ j, ∑ k, (if k = j then 0 else G j k) ≤ S) (c : Fin n → ℂ) :
    (1 - S) * ∑ j, ‖c j‖ ^ 2 ≤ ∑ j, ∑ k, (c j * conj (c k)).re * G j k := by
  have hpt : ∀ j k, (if k = j then ‖c j‖ ^ 2 else 0) -
      (if k = j then 0 else (‖c j‖ ^ 2 * G j k + ‖c k‖ ^ 2 * G j k) / 2) ≤ (c j * conj (c k)).re * G j k := by
    intro j k
    by_cases hkj : k = j
    · subst hkj
      simp only [ite_true, hdiag, mul_one, sub_zero]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    · simp only [hkj, ite_false, zero_sub]
      have h1 : -(‖c j‖ * ‖c k‖) ≤ (c j * conj (c k)).re := by
        have := Complex.abs_re_le_norm (c j * conj (c k))
        rw [norm_mul, Complex.norm_conj] at this
        linarith [neg_abs_le (c j * conj (c k)).re]
      have h2 : ‖c j‖ * ‖c k‖ ≤ (‖c j‖ ^ 2 + ‖c k‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖c j‖ - ‖c k‖)]
      have := hG0 j k
      nlinarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    hpt j k
  refine le_trans ?_ hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- the off-diagonal part
  have hA : ∑ j, ∑ k, (if k = j then (0 : ℝ) else (‖c j‖ ^ 2 * G j k + ‖c k‖ ^ 2 * G j k) / 2) =
      (∑ j, ‖c j‖ ^ 2 * ∑ k, (if k = j then 0 else G j k)) / 2 +
      (∑ k, ‖c k‖ ^ 2 * ∑ j, (if j = k then 0 else G k j)) / 2 := by
    have e1 : ∀ j k, (if k = j then (0 : ℝ) else (‖c j‖ ^ 2 * G j k + ‖c k‖ ^ 2 * G j k) / 2) =
        (‖c j‖ ^ 2 * (if k = j then 0 else G j k)) / 2 + (‖c k‖ ^ 2 * (if j = k then 0 else G k j)) / 2 := by
      intro j k
      by_cases h : k = j
      · subst h; simp
      · have h' : j ≠ k := fun e => h e.symm
        simp only [h, h', ite_false, hsym k j]; ring
    simp_rw [e1, Finset.sum_add_distrib, ← Finset.sum_div, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  rw [hA]
  have hB : ∀ (j : Fin n), ‖c j‖ ^ 2 * ∑ k, (if k = j then 0 else G j k) ≤ ‖c j‖ ^ 2 * S :=
    fun j => mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg _)
  have hB' : ∀ (k : Fin n), ‖c k‖ ^ 2 * ∑ j, (if j = k then 0 else G k j) ≤ ‖c k‖ ^ 2 * S :=
    fun k => mul_le_mul_of_nonneg_left (hrow k) (sq_nonneg _)
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hB j
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hB' k
  rw [← Finset.sum_mul] at s1 s2
  nlinarith

lemma integral_gauss_real {b : ℝ} (hb : 0 < b) :
    ∫ v : E, Real.exp (-b * ‖v‖ ^ 2) = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

lemma integrable_gauss_real {b : ℝ} (hb : 0 < b) : Integrable fun v : E => Real.exp (-b * ‖v‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gauss_real hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

/-- **Off-diagonal row sums at separated points**: for `ϱ`-separated points and `t = κϱ²`,
`∑_{k≠j} e^{-|x_j-x_k|²/(4t)} ≤ e^{-1/(72κ)}(18πκ)^{d/2}2^d/|B(0,1)|`. -/
lemma sep_rowsum [Nontrivial E] {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) {n : ℕ} (x : Fin n → E)
    (hsep : ∀ j k, j ≠ k → ρ ≤ dist (x j) (x k)) (j : Fin n) :
    ∑ k, (if k = j then 0 else Real.exp (-‖x j - x k‖ ^ 2 / (4 * (κ * ρ ^ 2)))) ≤
      Real.exp (-1 / (72 * κ)) * (18 * Real.pi * κ) ^ ((d : ℝ) / 2) * 2 ^ d /
        (volume (ball (0 : E) 1)).toReal := by
  set t := κ * ρ ^ 2 with ht
  have ht0 : 0 < t := by positivity
  set V := (volume (ball (0 : E) 1)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set g : E → ℝ := fun y => Real.exp (-(1 / (18 * t)) * ‖y - x j‖ ^ 2) with hg
  have hb : 0 < 1 / (18 * t) := by positivity
  have hgi : Integrable g := (integrable_gauss_real (d := d) hb).comp_sub_right (x j)
  have hg0 : ∀ y, 0 ≤ g y := fun y => (Real.exp_pos _).le
  have hgint : ∫ y, g y = (18 * Real.pi * t) ^ ((d : ℝ) / 2) := by
    rw [hg, integral_sub_right_eq_self (fun y : E => Real.exp (-(1 / (18 * t)) * ‖y‖ ^ 2)) (x j),
      integral_gauss_real hb]
    congr 1; field_simp
  set B : Fin n → Set E := fun k => ball (x k) (ρ / 2) with hB
  have hvolB : ∀ k, (volume (B k)).toReal = (ρ / 2) ^ d * V := fun k => by
    rw [hB, Measure.addHaar_ball_of_pos volume _ (by positivity), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  set s : Finset (Fin n) := Finset.univ.filter fun k => k ≠ j with hs
  have hdisj : Set.Pairwise (↑s) (Function.onFun Disjoint B) := by
    intro k _ l _ hkl
    refine Set.disjoint_left.2 fun y hyk hyl => ?_
    have h1 := hsep k l hkl
    have h2 : dist (x k) (x l) ≤ dist y (x k) + dist y (x l) := dist_triangle_left _ _ _
    have h3 : dist y (x k) < ρ / 2 := hyk
    have h4 : dist y (x l) < ρ / 2 := hyl
    linarith
  -- pointwise comparison on each ball
  have hpt : ∀ k ∈ s, Real.exp (-‖x j - x k‖ ^ 2 / (4 * t)) * ((ρ / 2) ^ d * V) ≤
      Real.exp (-1 / (72 * κ)) * ∫ y in B k, g y := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_filter.1 hk).2
    have hr : ρ ≤ ‖x j - x k‖ := by rw [← dist_eq_norm]; exact hsep j k (Ne.symm hkj)
    have hc : Real.exp (-‖x j - x k‖ ^ 2 / (4 * t)) * ((ρ / 2) ^ d * V) =
        ∫ _ in B k, Real.exp (-‖x j - x k‖ ^ 2 / (4 * t)) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvolB k]; ring
    rw [hc, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      ((hgi.integrableOn).const_mul _) measurableSet_ball fun y hy => ?_
    have hy' : ‖y - x k‖ < ρ / 2 := by rw [← dist_eq_norm]; exact hy
    have hup : ‖y - x j‖ ≤ ‖x j - x k‖ + ρ / 2 := by
      calc ‖y - x j‖ = ‖(y - x k) - (x j - x k)‖ := by congr 1; abel
        _ ≤ ‖y - x k‖ + ‖x j - x k‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have hlow : ρ / 2 ≤ ‖y - x j‖ := by
      have : ‖x j - x k‖ ≤ ‖y - x j‖ + ‖y - x k‖ := by
        calc ‖x j - x k‖ = ‖(y - x k) - (y - x j)‖ := by congr 1; abel
          _ ≤ ‖y - x k‖ + ‖y - x j‖ := norm_sub_le _ _
          _ = _ := by ring
      linarith
    set r := ‖x j - x k‖
    set u := ‖y - x j‖
    have hu94 : u ^ 2 ≤ 9 / 4 * r ^ 2 := by nlinarith
    have hρu : ρ ^ 2 ≤ 4 * u ^ 2 := by nlinarith
    show Real.exp (-r ^ 2 / (4 * t)) ≤ Real.exp (-1 / (72 * κ)) * Real.exp (-(1 / (18 * t)) * u ^ 2)
    rw [← Real.exp_add, Real.exp_le_exp]
    have e1 : -1 / (72 * κ) = -(ρ ^ 2) / (72 * t) := by rw [ht]; field_simp
    rw [e1]
    have h18 : 0 < 72 * t := by positivity
    rw [div_add' _ _ _ h18.ne', div_le_div_iff₀ (by positivity) h18]
    have e4 : (1 / (18 * t)) * u ^ 2 * (72 * t) = 4 * u ^ 2 := by field_simp; ring
    have h5 : ρ ^ 2 + 4 * u ^ 2 ≤ 18 * r ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 ht0.le
    nlinarith [e4]
  -- sum over the disjoint balls
  have hsum : ∑ k ∈ s, ∫ y in B k, g y ≤ ∫ y, g y := by
    rw [← integral_biUnion_finset s (fun k _ => measurableSet_ball) hdisj (fun k _ => hgi.integrableOn)]
    exact setIntegral_le_integral hgi (Eventually.of_forall hg0)
  have htot : (∑ k ∈ s, Real.exp (-‖x j - x k‖ ^ 2 / (4 * t))) * ((ρ / 2) ^ d * V) ≤
      Real.exp (-1 / (72 * κ)) * (18 * Real.pi * t) ^ ((d : ℝ) / 2) := by
    rw [Finset.sum_mul, ← hgint]
    calc ∑ k ∈ s, Real.exp (-‖x j - x k‖ ^ 2 / (4 * t)) * ((ρ / 2) ^ d * V)
        ≤ ∑ k ∈ s, Real.exp (-1 / (72 * κ)) * ∫ y in B k, g y := Finset.sum_le_sum hpt
      _ = Real.exp (-1 / (72 * κ)) * ∑ k ∈ s, ∫ y in B k, g y := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
  have hlhs : ∑ k, (if k = j then 0 else Real.exp (-‖x j - x k‖ ^ 2 / (4 * t))) =
      ∑ k ∈ s, Real.exp (-‖x j - x k‖ ^ 2 / (4 * t)) := by
    rw [hs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by by_cases h : k = j <;> simp [h]
  rw [hlhs]
  have hpos : 0 < (ρ / 2) ^ d * V := by positivity
  rw [le_div_iff₀ hV0]
  have e2 : (18 * Real.pi * t) ^ ((d : ℝ) / 2) = (18 * Real.pi * κ) ^ ((d : ℝ) / 2) * (ρ ^ d) := by
    rw [ht, show 18 * Real.pi * (κ * ρ ^ 2) = (18 * Real.pi * κ) * ρ ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
    congr 1
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [e2] at htot
  have e3 : (ρ / 2) ^ d * V = ρ ^ d * V / 2 ^ d := by rw [div_pow]; ring
  rw [e3] at htot
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hρd : (0 : ℝ) < ρ ^ d := by positivity
  set S := ∑ k ∈ s, Real.exp (-‖x j - x k‖ ^ 2 / (4 * t))
  have key : S * V * ρ ^ d ≤ Real.exp (-1 / (72 * κ)) * (18 * Real.pi * κ) ^ ((d : ℝ) / 2) * 2 ^ d * ρ ^ d := by
    have h1 := mul_le_mul_of_nonneg_right htot h2d.le
    calc S * V * ρ ^ d = S * (ρ ^ d * V / 2 ^ d) * 2 ^ d := by field_simp
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_right key hρd

lemma continuous_trig {n : ℕ} (x : Fin n → E) (c : Fin n → ℂ) : Continuous (trig x c) := by
  unfold trig; fun_prop

lemma norm_trig_le {n : ℕ} (x : Fin n → E) (c : Fin n → ℂ) (ω : E) : ‖trig x c ω‖ ≤ ∑ j, ‖c j‖ := by
  unfold trig
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, show I * (⟪x j, ω⟫_ℝ : ℂ) = ((⟪x j, ω⟫_ℝ : ℝ) : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I,
    mul_one]

lemma integrable_mul_norm_trig_sq {n : ℕ} (x : Fin n → E) (c : Fin n → ℂ) {g : E → ℝ} (hg : Integrable g) :
    Integrable fun ω => g ω * ‖trig x c ω‖ ^ 2 := by
  refine hg.mul_bdd (c := (∑ j, ‖c j‖) ^ 2) ((continuous_trig x c).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_trig_le x c ω) 2

/-- **The power weight dominates a Gaussian**: for `β ≥ 0`, `0 < t ≤ 1`,
`t^βe^{-β²}e^{-t|ω|²} ≤ (1+|ω|)^{-2β}`. -/
lemma gauss_le_power {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) (ht1 : t ≤ 1) (r : ℝ) (hr : 0 ≤ r) :
    t ^ β * Real.exp (-β ^ 2) * Real.exp (-t * r ^ 2) ≤ (1 + r) ^ (-(2 * β)) := by
  have h1r : 0 < 1 + r := by linarith
  rw [Real.rpow_def_of_pos ht, Real.rpow_def_of_pos h1r, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set u := √t * r
  have hst : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hst0 : 0 < √t := Real.sqrt_pos.2 ht
  have hu0 : 0 ≤ u := mul_nonneg hst0.le hr
  -- `log(1+r) ≤ u - ½log t`
  have hle : √t * (1 + r) ≤ 1 + u := by nlinarith
  have hlog : Real.log (1 + r) ≤ u - Real.log t / 2 := by
    have h2 : Real.log (√t * (1 + r)) ≤ Real.log (1 + u) := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hst0.ne' h1r.ne', Real.log_sqrt ht.le] at h2
    have h3 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith); linarith
    linarith
  have hu2 : u ^ 2 = t * r ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
  have : 2 * β * u ≤ β ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (β - u)]
  nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2 * β)]

/-- A scale `κ ∈ (0,1]` at which the off-diagonal row sums of `sep_rowsum` are `≤ 1/2`. -/
lemma exists_kappa (A : ℝ) (hA : 0 < A) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ Real.exp (-1 / (72 * κ)) * A ≤ 1 / 2 := by
  set L := |Real.log (2 * A)| + 1
  have hL : 1 ≤ L := by simp only [L]; linarith [abs_nonneg (Real.log (2 * A))]
  refine ⟨1 / (72 * L), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · have e : -1 / (72 * (1 / (72 * L))) = -L := by field_simp
    rw [e]
    have h1 : Real.exp (-L) ≤ Real.exp (-Real.log (2 * A)) := by
      rw [Real.exp_le_exp]; simp only [L]; linarith [le_abs_self (Real.log (2 * A))]
    rw [Real.exp_neg (Real.log (2 * A)), Real.exp_log (by positivity)] at h1
    calc Real.exp (-L) * A ≤ (2 * A)⁻¹ * A := mul_le_mul_of_nonneg_right h1 hA.le
      _ = 1 / 2 := by field_simp

/-- **`lem:tr-sigma`(d), the Wendland-type bound, Gaussian proof**: for `β ≥ 0` there is `c_W > 0` (depending only on
`d`, `β`) such that for every integrable `f` with `f ≥ c₀(1+|ω|)^{-2β}`, every `ϱ ∈ (0,1]`, all `ϱ`-separated points
`x_1,…,x_n` and all `c ∈ ℂⁿ`, `∫ f|∑_jc_je^{i⟨x_j,ω⟩}|² ≥ c_Wc₀ϱ^{2β-d}∑_j|c_j|²`. -/
theorem wendland_gauss [Nontrivial E] {β : ℝ} (hβ : 0 ≤ β) :
    ∃ cW > (0 : ℝ), ∀ (f : E → ℝ), Integrable f → ∀ c0 : ℝ, 0 ≤ c0 →
      (∀ ω, c0 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (n : ℕ) (x : Fin n → E), (∀ j k, j ≠ k → ρ ≤ dist (x j) (x k)) → ∀ c : Fin n → ℂ,
        cW * c0 * ρ ^ (2 * β - d) * ∑ j, ‖c j‖ ^ 2 ≤ ∫ ω, f ω * ‖trig x c ω‖ ^ 2 := by
  set V := (volume (ball (0 : E) 1)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set A := (18 * Real.pi) ^ ((d : ℝ) / 2) * 2 ^ d / V with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨κ, hκ, hκ1, hκA⟩ := exists_kappa A hA0
  refine ⟨Real.exp (-β ^ 2) * Real.pi ^ ((d : ℝ) / 2) * κ ^ (β - (d : ℝ) / 2) / 2, by positivity,
    fun f hf c0 hc0 hflo ρ hρ hρ1 n x hsep c => ?_⟩
  set t := κ * ρ ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    have : ρ ^ 2 ≤ 1 := by nlinarith
    calc t = κ * ρ ^ 2 := rfl
      _ ≤ 1 * 1 := mul_le_mul hκ1 this (by positivity) zero_le_one
      _ = 1 := one_mul 1
  -- the Gram matrix of the Gaussian kernel
  set G : Fin n → Fin n → ℝ := fun j k => Real.exp (-‖x j - x k‖ ^ 2 / (4 * t)) with hG
  have hrow : ∀ j, ∑ k, (if k = j then 0 else G j k) ≤ 1 / 2 := by
    intro j
    refine (sep_rowsum hκ hρ x hsep j).trans (le_trans ?_ hκA)
    rw [hA, mul_div_assoc', ← mul_assoc]
    refine div_le_div_of_nonneg_right ?_ hV0.le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity)
  have hgram := gram_lower G (fun j k => (Real.exp_pos _).le)
    (fun j k => by simp only [hG]; rw [norm_sub_rev]) (fun j => by simp [hG]) hrow c
  -- comparison with the Gaussian
  set a := t ^ β * Real.exp (-β ^ 2) with ha
  have hcmp : ∀ ω, c0 * a * Real.exp (-t * ‖ω‖ ^ 2) * ‖trig x c ω‖ ^ 2 ≤ f ω * ‖trig x c ω‖ ^ 2 := by
    intro ω
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans ?_ (hflo ω)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (gauss_le_power hβ ht0 ht1 _ (norm_nonneg _)) hc0
  have hgi : Integrable fun ω : E => c0 * a * Real.exp (-t * ‖ω‖ ^ 2) :=
    (integrable_gauss_real ht0).const_mul _
  have hmono := integral_mono (integrable_mul_norm_trig_sq x c hgi) (integrable_mul_norm_trig_sq x c hf) hcmp
  have hq : ∫ ω, c0 * a * Real.exp (-t * ‖ω‖ ^ 2) * ‖trig x c ω‖ ^ 2 =
      c0 * a * ((Real.pi / t) ^ ((d : ℝ) / 2) * ∑ j, ∑ k, (c j * conj (c k)).re * G j k) := by
    rw [← gauss_quad_eq ht0 x c, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  rw [hq] at hmono
  refine le_trans ?_ hmono
  -- arithmetic: `t^β(π/t)^{d/2} = π^{d/2}κ^{β-d/2}ρ^{2β-d}`
  have hpow : t ^ β * (Real.pi / t) ^ ((d : ℝ) / 2) =
      Real.pi ^ ((d : ℝ) / 2) * κ ^ (β - (d : ℝ) / 2) * ρ ^ (2 * β - d) := by
    rw [Real.div_rpow Real.pi_pos.le ht0.le, ht, Real.mul_rpow hκ.le (by positivity),
      Real.mul_rpow hκ.le (by positivity), ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le,
      ← Real.rpow_mul hρ.le, Real.rpow_sub hκ, Real.rpow_sub hρ]
    push_cast
    field_simp
  have hS0 : 0 ≤ ∑ j, ‖c j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hK0 : 0 ≤ c0 * a * (Real.pi / t) ^ ((d : ℝ) / 2) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hgram hK0
  have e : c0 * a * ((Real.pi / t) ^ ((d : ℝ) / 2) * ∑ j, ∑ k, (c j * conj (c k)).re * G j k) =
      c0 * a * (Real.pi / t) ^ ((d : ℝ) / 2) * ∑ j, ∑ k, (c j * conj (c k)).re * G j k := by ring
  rw [e]
  refine le_trans ?_ h2
  have e2 : c0 * a * (Real.pi / t) ^ ((d : ℝ) / 2) =
      c0 * Real.exp (-β ^ 2) * (Real.pi ^ ((d : ℝ) / 2) * κ ^ (β - (d : ℝ) / 2) * ρ ^ (2 * β - d)) := by
    rw [← hpow, ha]; ring
  rw [e2]
  have hX : 0 ≤ c0 * Real.exp (-β ^ 2) * (Real.pi ^ ((d : ℝ) / 2) * κ ^ (β - (d : ℝ) / 2) * ρ ^ (2 * β - d)) *
    ∑ j, ‖c j‖ ^ 2 := by positivity
  nlinarith

end MLEJets.Wendland
