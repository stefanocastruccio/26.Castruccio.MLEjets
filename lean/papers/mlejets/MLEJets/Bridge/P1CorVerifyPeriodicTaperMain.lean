import MLEJets.Bridge.P1CorVerifyPeriodicTaperQuad

/-!
# `cor:verify`(b), periodic designs, part 21: the `q = 0` block form is `≈ G'_h(k)∫|𝓕χ|²`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.466-472): "the termwise bounds on
`f(ω_q)/f(k_q)` give `(1-ε)G'_h(k) ≤ G'_h(ω) ≤ (1+ε)G'_h(k)` for `|ω-k| ≤ R`, `|k| ≥ ρ(ε,R)`, and
`G'_h(ω) ≤ C(1+|ω-k|)^{2β}G'_h(k)`; these replace conditions (i)-(ii) on `F` in the proof of `lem:taper`". The `q = 0`
block form is `∫_C|𝓕χ(k-ω)|²Q(ω)dω` with `Q(ω) = y'^*G'_h(ω)y'` (`taperQuad_approx`); this file bounds it above and
below by `Q(k)∫|𝓕χ|²` up to `(1±ε)` and the tail `∫_{|ξ|>R}|𝓕χ|²(1+|ξ|)^s`.

General (coordinates `ℝ^d = Fin d → ℝ` with the Euclidean norm `‖toLp ·‖`):
* **`integral_weighted_upper`**: if `Q(ω) ≤ c₁Q₀` for `|ω-k| ≤ R` and `Q(ω) ≤ C₂(1+|ω-k|)^sQ₀` everywhere, then
  `∫_Sg(k-ω)Q(ω) ≤ Q₀(c₁∫g + C₂∫_{|ξ|>R}g(ξ)(1+|ξ|)^s)` for `g ≥ 0`;
* **`integral_weighted_lower`**: if `B(k,R) ⊆ S` and `Q₀ ≤ c₁Q(ω)` on `B(k,R)`, then
  `Q₀∫_{|ξ|≤R}g ≤ c₁∫_Sg(k-ω)Q(ω)`;
* `integrable_one_add_toLp_rpow`: `(1+|ξ|)^{-t}` is integrable for `t > d`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open MeasureTheory Set

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_toLp_sub_comm (a b : Fin d → ℝ) :
    ‖(WithLp.toLp 2 (a - b) : E)‖ = ‖(WithLp.toLp 2 (b - a) : E)‖ := by
  rw [← neg_sub, WithLp.toLp_neg, norm_neg]

lemma measurable_norm_toLp : Measurable fun ξ : Fin d → ℝ => ‖(WithLp.toLp 2 ξ : E)‖ :=
  (continuous_norm.comp (PiLp.continuous_toLp 2 _)).measurable

/-- `‖ξ‖_∞ ≤ ‖ξ‖₂`. -/
lemma norm_le_norm_toLp (ξ : Fin d → ℝ) : ‖ξ‖ ≤ ‖(WithLp.toLp 2 ξ : E)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have := PiLp.norm_apply_le (WithLp.toLp 2 ξ : E) i
  simpa using this

/-- `(1+|ξ|₂)^{-t}` is integrable on `ℝ^d` for `t > d`. -/
lemma integrable_one_add_toLp_rpow {t : ℝ} (ht : (d : ℝ) < t) :
    Integrable fun ξ : Fin d → ℝ => (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-t) := by
  have hi : Integrable fun ξ : Fin d → ℝ => (1 + ‖ξ‖) ^ (-t) := by
    refine integrable_one_add_norm ?_
    simpa using ht
  refine hi.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact ((measurable_norm_toLp.const_add 1).pow_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_toLp ξ])
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])

/-- **Upper bound for the `q = 0` block form**: for `g ≥ 0` integrable with `g(ξ)(1+|ξ|)^s` integrable, `Q ≥ 0`
measurable with `Q(ω) ≤ c₁Q₀` on `|ω-k| ≤ R` and `Q(ω) ≤ C₂(1+|ω-k|)^sQ₀` everywhere,
`∫_Sg(k-ω)Q(ω) ≤ Q₀(c₁∫g + C₂∫_{|ξ|>R}g(ξ)(1+|ξ|)^s)`. -/
theorem integral_weighted_upper {S : Set (Fin d → ℝ)} {g Q : (Fin d → ℝ) → ℝ} (k : Fin d → ℝ)
    (hg0 : ∀ ξ, 0 ≤ g ξ) (hgm : Measurable g) (hgi : Integrable g) {s : ℝ}
    (hgs : Integrable fun ξ => g ξ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ s)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (hQm : Measurable Q) {Q₀ c₁ C₂ R : ℝ} (hQ₀ : 0 ≤ Q₀) (hc₁ : 0 ≤ c₁) (hC₂ : 0 ≤ C₂)
    (hslow : ∀ ω, ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → Q ω ≤ c₁ * Q₀)
    (hpoly : ∀ ω, Q ω ≤ C₂ * (1 + ‖(WithLp.toLp 2 (ω - k) : E)‖) ^ s * Q₀) :
    ∫ ω in S, g (k - ω) * Q ω ≤
      Q₀ * (c₁ * (∫ ξ, g ξ) + C₂ * ∫ ξ, {ξ : Fin d → ℝ | R < ‖(WithLp.toLp 2 ξ : E)‖}.indicator
        (fun ξ => g ξ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ s) ξ) := by
  set T : Set (Fin d → ℝ) := {ξ | R < ‖(WithLp.toLp 2 ξ : E)‖}
  have hT : MeasurableSet T := measurableSet_lt measurable_const measurable_norm_toLp
  set H : (Fin d → ℝ) → ℝ := T.indicator fun ξ => g ξ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ s
  have hHi : Integrable H := hgs.indicator hT
  have hH0 : ∀ ξ, 0 ≤ H ξ := fun ξ => indicator_nonneg (fun ξ _ => by
    have := hg0 ξ; positivity) ξ
  set U : (Fin d → ℝ) → ℝ := fun ω => Q₀ * (c₁ * g (k - ω) + C₂ * H (k - ω))
  have hUi : Integrable U :=
    (((hgi.comp_sub_left k).const_mul c₁).add ((hHi.comp_sub_left k).const_mul C₂)).const_mul Q₀
  have hU0 : ∀ ω, 0 ≤ U ω := fun ω => by
    have := hg0 (k - ω); have := hH0 (k - ω); simp only [U]; positivity
  have hpt : ∀ ω, g (k - ω) * Q ω ≤ U ω := by
    intro ω
    have hgk := hg0 (k - ω)
    by_cases hR : ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R
    · have h1 := mul_le_mul_of_nonneg_left (hslow ω hR) hgk
      have h2 : 0 ≤ Q₀ * (C₂ * H (k - ω)) := by have := hH0 (k - ω); positivity
      simp only [U]; nlinarith
    · have hmem : k - ω ∈ T := by
        simp only [T, mem_ofPred_eq]; rw [norm_toLp_sub_comm]; exact lt_of_not_ge hR
      have hHk : H (k - ω) = g (k - ω) * (1 + ‖(WithLp.toLp 2 (k - ω) : E)‖) ^ s := by
        simp only [H, indicator_of_mem hmem]
      have h1 := mul_le_mul_of_nonneg_left (hpoly ω) hgk
      rw [norm_toLp_sub_comm] at h1
      have h2 : 0 ≤ Q₀ * (c₁ * g (k - ω)) := by positivity
      simp only [U, hHk]; nlinarith
  have eg : ∫ ω, g (k - ω) = ∫ ξ, g ξ := integral_sub_left_eq_self g _ k
  have eH : ∫ ω, H (k - ω) = ∫ ξ, H ξ := integral_sub_left_eq_self H _ k
  calc ∫ ω in S, g (k - ω) * Q ω ≤ ∫ ω in S, U ω :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => mul_nonneg (hg0 _) (hQ0 ω))
          hUi.integrableOn (Filter.Eventually.of_forall hpt)
    _ ≤ ∫ ω, U ω := setIntegral_le_integral hUi (Filter.Eventually.of_forall hU0)
    _ = _ := by
        simp only [U]
        rw [integral_const_mul, integral_add ((hgi.comp_sub_left k).const_mul c₁)
          ((hHi.comp_sub_left k).const_mul C₂), integral_const_mul, integral_const_mul,
          eg, eH]

/-- **Lower bound for the `q = 0` block form**: if `B(k,R) ⊆ S` and `Q₀ ≤ c₁Q(ω)` on `B(k,R)`, then
`Q₀∫_{|ξ|≤R}g ≤ c₁∫_Sg(k-ω)Q(ω)` (for `g ≥ 0` integrable and `ω ↦ g(k-ω)Q(ω)` integrable on `S`). -/
theorem integral_weighted_lower {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) {g Q : (Fin d → ℝ) → ℝ}
    (k : Fin d → ℝ) (hg0 : ∀ ξ, 0 ≤ g ξ) (hgi : Integrable g)
    (hQ0 : ∀ ω, 0 ≤ Q ω) (hQi : IntegrableOn (fun ω => g (k - ω) * Q ω) S) {Q₀ c₁ R : ℝ} (hc₁ : 0 ≤ c₁)
    (hball : ∀ ω, ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → ω ∈ S)
    (hslow : ∀ ω, ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → Q₀ ≤ c₁ * Q ω) :
    Q₀ * (∫ ξ, {ξ : Fin d → ℝ | ‖(WithLp.toLp 2 ξ : E)‖ ≤ R}.indicator g ξ) ≤
      c₁ * ∫ ω in S, g (k - ω) * Q ω := by
  set T : Set (Fin d → ℝ) := {ξ | ‖(WithLp.toLp 2 ξ : E)‖ ≤ R}
  have hT : MeasurableSet T := measurableSet_le measurable_norm_toLp measurable_const
  set H : (Fin d → ℝ) → ℝ := T.indicator g
  have hHi : Integrable H := hgi.indicator hT
  have e1 : ∫ ξ, H ξ = ∫ ω, H (k - ω) := (integral_sub_left_eq_self H volume k).symm
  have hsupp : ∀ ω ∉ S, Q₀ * H (k - ω) = 0 := by
    intro ω hω
    have : k - ω ∉ T := by
      intro hm
      simp only [T, mem_ofPred_eq] at hm
      rw [norm_toLp_sub_comm] at hm
      exact hω (hball ω hm)
    simp only [H, indicator_of_notMem this, mul_zero]
  rw [e1, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← integral_const_mul]
  refine setIntegral_mono_on ((hHi.comp_sub_left k).const_mul Q₀).integrableOn (hQi.const_mul c₁) hS
    fun ω hω => ?_
  by_cases hm : k - ω ∈ T
  · simp only [H, indicator_of_mem hm]
    simp only [T, mem_ofPred_eq] at hm
    rw [norm_toLp_sub_comm] at hm
    have := mul_le_mul_of_nonneg_left (hslow ω hm) (hg0 (k - ω))
    nlinarith
  · simp only [H, indicator_of_notMem hm, mul_zero]
    have := hg0 (k - ω); have := hQ0 ω
    positivity

namespace PerPattern

open Matrix GaussianLean.Taper GaussianLean.Poisson
open scoped Real

variable {p : ℕ} (P : PerPattern d p)

lemma measurable_Dph (h : ℝ) : Measurable fun ω => P.Dph h ω := by
  classical
  rw [Matrix.measurable_iff]
  intro r s
  simp only [Dph, diagonal_apply]
  split_ifs
  · exact Continuous.measurable (by fun_prop)
  · exact measurable_const

lemma measurable_Gp (h : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) : Measurable fun ω => P.Gp h f ω := by
  have hD := P.measurable_Dph h
  have hDc : Measurable fun ω => (P.Dph h ω)ᴴ := by
    rw [Matrix.measurable_iff]
    intro r s
    simp only [conjTranspose_apply, RCLike.star_def]
    exact Complex.continuous_conj.measurable.comp (measurable_pi_iff.1 (measurable_pi_iff.1 hD s) r)
  exact Measurable.matrix_mul' (Measurable.matrix_mul' hDc (P.measurable_G h hf)) hD

/-- `ω ↦ Re(y^*G'_h(ω)y)` is measurable. -/
lemma measurable_quad_Gp (h : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f) (y : Fin p → ℂ) :
    Measurable fun ω => (star y ⬝ᵥ (P.Gp h f ω *ᵥ y)).re := by
  have hG := P.measurable_Gp h hf
  refine Complex.measurable_re.comp ?_
  simp only [dotProduct, mulVec]
  refine Finset.measurable_sum _ fun r _ => measurable_const.mul (Finset.measurable_sum _ fun s _ => ?_)
  exact (measurable_pi_iff.1 (measurable_pi_iff.1 hG r) s).mul measurable_const

/-- **The block-`k` Gram form is `≲ G'_h(k)∫|𝓕χ|²`** (upper half of "the Gram matrix of `{u_{k,r}}_r` is
asymptotically proportional to `G'_h(k)`"): with `Q(ω) = Re(y'^*G'_h(ω)y')`, `y' = D(k)^*y`, `g = |𝓕χ|²`, if
`Q(ω) ≤ c₁Q(k)` for `|ω-k| ≤ R` and `Q(ω) ≤ C₂(1+|ω-k|)^sQ(k)` everywhere, then
`Re(v_y^*Σ[f]v_y) ≤ A^{-2}Q(k)(c₁∫g + C₂∫_{|ξ|>R}g(1+|ξ|)^s) + err`, `err` the bound of `taperQuad_approx`. -/
theorem taperQuad_upper {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) (y : Fin p → ℂ)
    (hQ0 : ∀ ω, 0 ≤ (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re)
    {s c₁ C₂ R : ℝ} (hs2 : (d : ℝ) < 2 * N - s) (hc₁ : 0 ≤ c₁) (hC₂ : 0 ≤ C₂)
    (hslow : ∀ ω, ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R →
      (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re ≤
        c₁ * (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re)
    (hpoly : ∀ ω, (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re ≤
        C₂ * (1 + ‖(WithLp.toLp 2 (ω - k) : E)‖) ^ s *
          (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re) :
    (∑ j, ∑ j', (starRingEnd ℂ) (P.taperVecY h χ k rr lam y j) * P.taperVecY h χ k rr lam y j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re ≤
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * ((star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re *
        (c₁ * (∫ ξ, ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2) + C₂ * ∫ ξ, {ξ : Fin d → ℝ | R < ‖(WithLp.toLp 2 ξ : E)‖}.indicator
          (fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ s) ξ)) +
      (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω| := by
  have h0 := P.taperQuad_approx hh hh1 hr hrN rr lam hfm hfi hfe hs hc hN hg hFc hCχ hF hcov hinj hk y
  set Q : (Fin d → ℝ) → ℝ := fun ω => (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re
  set g : (Fin d → ℝ) → ℝ := fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2
  have hN0 : 0 ≤ N := (Nat.cast_nonneg d).trans hN.le
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ => by positivity
  have hgm : Measurable g := ((continuous_norm.comp (hFc.comp (PiLp.continuous_toLp 2 _))).pow 2).measurable
  have hgle : ∀ (t : ℝ) ξ, g ξ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ t ≤
      Cχ ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(2 * N - t)) := by
    intro t ξ
    have hp : 0 < 1 + ‖(WithLp.toLp 2 ξ : E)‖ := by positivity
    have h1 : ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2 ≤ (Cχ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-N)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hF _) 2
    have e : (Cχ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-N)) ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ t =
        Cχ ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(2 * N - t)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
      congr 2; push_cast; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hgi : Integrable g := by
    refine ((integrable_one_add_toLp_rpow (d := d) (t := 2 * N) (by linarith)).const_mul (Cχ ^ 2)).mono'
      hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ξ)]
    have := hgle 0 ξ
    simpa using this
  have hgs : Integrable fun ξ => g ξ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ s := by
    refine ((integrable_one_add_toLp_rpow (d := d) hs2).const_mul (Cχ ^ 2)).mono'
      (hgm.mul ((measurable_norm_toLp.const_add 1).pow_const s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 ξ) (by positivity))]
    exact hgle s ξ
  have hQm : Measurable Q := P.measurable_quad_Gp h hfm _
  have hU := integral_weighted_upper (S := P.cell h) k hg0 hgm hgi hgs hQ0 hQm (hQ0 k) hc₁ hC₂ hslow hpoly
  have eI : ∫ ω in P.cell h, (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 * Q ω =
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * ∫ ω in P.cell h, g (k - ω) * Q ω := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [g, ← WithLp.toLp_neg, neg_sub]
    ring
  rw [eI] at h0
  have h1 := (abs_sub_le_iff.1 h0).1
  have hA0 : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hU hA0
  linarith

/-- **The block-`k` Gram form is `≳ G'_h(k)∫|𝓕χ|²`** (lower half): with `Q(ω) = Re(y'^*G'_h(ω)y')`, `y' = D(k)^*y`,
`g = |𝓕χ|²`, if the ball `B(k,R)` lies in the cell, `Q(k) ≤ c₁Q(ω)` on it and `Q(ω) ≤ C₂(1+|ω-k|)^sQ(k)` everywhere, then
`A^{-2}Q(k)∫_{|ξ|≤R}g - c₁·err ≤ c₁Re(v_y^*Σ[f]v_y)`. -/
theorem taperQuad_lower {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) (y : Fin p → ℂ)
    (hQ0 : ∀ ω, 0 ≤ (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re)
    {s c₁ C₂ R : ℝ} (hs2 : (d : ℝ) < 2 * N - s) (hc₁ : 0 ≤ c₁) (hC₂ : 0 ≤ C₂)
    (hball : ∀ ω, ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R → ω ∈ P.cell h)
    (hslow : ∀ ω, ‖(WithLp.toLp 2 (ω - k) : E)‖ ≤ R →
      (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re ≤
        c₁ * (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re)
    (hpoly : ∀ ω, (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re ≤
        C₂ * (1 + ‖(WithLp.toLp 2 (ω - k) : E)‖) ^ s *
          (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re) :
    (h ^ d * |P.B.det|)⁻¹ ^ 2 * ((star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f k *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re *
        ∫ ξ, {ξ : Fin d → ℝ | ‖(WithLp.toLp 2 ξ : E)‖ ≤ R}.indicator (fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2) ξ) -
      c₁ * ((nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
          (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
        (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
        nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
          (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))) *
        ∫ ω, |f ω|) ≤ c₁ *
      (∑ j, ∑ j', (starRingEnd ℂ) (P.taperVecY h χ k rr lam y j) * P.taperVecY h χ k rr lam y j' *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => f (WithLp.ofLp ω)) j j' : ℂ)).re := by
  have h0 := P.taperQuad_approx hh hh1 hr hrN rr lam hfm hfi hfe hs hc hN hg hFc hCχ hF hcov hinj hk y
  set Q : (Fin d → ℝ) → ℝ := fun ω => (star ((P.Dph h k)ᴴ *ᵥ y) ⬝ᵥ (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ y))).re
  set g : (Fin d → ℝ) → ℝ := fun ξ => ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2
  have hN0 : 0 ≤ N := (Nat.cast_nonneg d).trans hN.le
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun ξ => by positivity
  have hgm : Measurable g := ((continuous_norm.comp (hFc.comp (PiLp.continuous_toLp 2 _))).pow 2).measurable
  have hgle : ∀ (t : ℝ) ξ, g ξ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ t ≤
      Cχ ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(2 * N - t)) := by
    intro t ξ
    have hp : 0 < 1 + ‖(WithLp.toLp 2 ξ : E)‖ := by positivity
    have h1 : ‖angFT χ (WithLp.toLp 2 ξ)‖ ^ 2 ≤ (Cχ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-N)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hF _) 2
    have e : (Cχ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-N)) ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ t =
        Cχ ^ 2 * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ (-(2 * N - t)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
      congr 2; push_cast; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hgi : Integrable g := by
    refine ((integrable_one_add_toLp_rpow (d := d) (t := 2 * N) (by linarith)).const_mul (Cχ ^ 2)).mono'
      hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 ξ)]
    have := hgle 0 ξ
    simpa using this
  have hgs : Integrable fun ξ => g ξ * (1 + ‖(WithLp.toLp 2 ξ : E)‖) ^ s := by
    refine ((integrable_one_add_toLp_rpow (d := d) hs2).const_mul (Cχ ^ 2)).mono'
      (hgm.mul ((measurable_norm_toLp.const_add 1).pow_const s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 ξ) (by positivity))]
    exact hgle s ξ
  have hQm : Measurable Q := P.measurable_quad_Gp h hfm _
  have hQi : IntegrableOn (fun ω => g (k - ω) * Q ω) (P.cell h) := by
    refine Integrable.mono' (((hgs.comp_sub_left k).const_mul (C₂ * Q k)).integrableOn)
      ((hgm.comp (measurable_const.sub measurable_id)).mul hQm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 _) (hQ0 ω))]
    have := mul_le_mul_of_nonneg_left (hpoly ω) (hg0 (k - ω))
    rw [norm_toLp_sub_comm] at this
    calc g (k - ω) * Q ω ≤ g (k - ω) * (C₂ * (1 + ‖(WithLp.toLp 2 (k - ω) : E)‖) ^ s * Q k) := this
      _ = _ := by ring
  have hL := integral_weighted_lower (P.cell_measurable h) k hg0 hgi hQ0 hQi hc₁ hball hslow
  have eI : ∫ ω in P.cell h, (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 * Q ω =
      (h ^ d * |P.B.det|)⁻¹ ^ 2 * ∫ ω in P.cell h, g (k - ω) * Q ω := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [g, ← WithLp.toLp_neg, neg_sub]
    ring
  rw [eI] at h0
  have h1 := (abs_sub_le_iff.1 h0).2
  have hA0 : 0 ≤ (h ^ d * |P.B.det|)⁻¹ ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hL hA0
  have h3 := mul_le_mul_of_nonneg_left h1 hc₁
  nlinarith

end PerPattern

end MLEJets.Periodic
