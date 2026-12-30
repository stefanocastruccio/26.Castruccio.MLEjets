import Mathlib
import GaussianLean.Fourier.ContPathCLTAssA_52s

/-!
# Regressors and remainder of the continuous-path estimator: (C1)-boundedness, (C2), (C3)

Companion paper (Castruccio 2026), proof of `thm:clt`, "Consequences" of Lemma `lem:smooth`: with
`B_j(k) = ∫ b_j(ω)|χ̂(ω-k)|²dω` (`= locVar (b j) χ̂ k`), `a_j = B_j/B₀`, the three facts used in Steps 1–2 are
(C1) bounded regressors, (C2) `v_k/B₀(k) = μ₀(1+ε_k)`, `ε_k → 0`, (C3) `|v_k/B₀(k) - a(k)ᵀμ| ≤ C|k|^{-γ_{J+1}}`.
None of them needs the second-order smoothing lemma: each follows from Peetre's inequality and the *decay form*
of Assumptions A–C (`ContBasisDecay_52s`): `b₀ ≍ (1+|ω|)^{-2β}`, `|b_j| ≤ C(1+|ω|)^{-2β-γ_j}`,
`|f - ∑_j μ_j b_j| ≤ C(1+|ω|)^{-2β-γ_{J+1}}` (for bounded `b_j`, `R̃` these follow from the expansions of
Assumptions B–C; Lean: `abs_le_bracket_of_expansion` in `Microergodic/GIAssume.lean`).

* `abs_locVar_le_of_decay_52s`: `|∫ g|A(·-k)|²| ≤ C W_p (1+|k|)^{-p}` for `|g| ≤ C(1+|ω|)^{-p}` (Peetre);
* `locVar_sub_sum_52s`: linearity, `v_k - ∑_j μ_j B_j(k) = B_{R̃}(k)`;
* `ContBasisDecay_52s.B0_pos`, `.regressor_bdd`, `.remainder`, `.eps_decay` on the lattice `a ℤ^d`;
* `ContPathGramStep2_52s`: what remains of `thm:clt` (Lemma `lem:G` and Step 2, items 2–4);
* **`thm_clt_contPath_model_52s`**: the continuous-path CLT from Assumptions A–C (decay form), the taper and
  `ContPathGramStep2_52s`.

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Matrix WithLp Complex Real
open scoped Topology ComplexConjugate

namespace GaussianLean.ContPathR52s

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Peetre bound for smoothed symbols**: if `|g(ω)| ≤ C(1+|ω|)^{-p}`, then
`|∫ g(ω)|A(ω-k)|²dω| ≤ C (∫(1+|η|)^{|p|}|A(η)|²) (1+|k|)^{-p}`. -/
theorem abs_locVar_le_of_decay_52s {g : V → ℝ} {C p : ℝ}
    (hgC : ∀ ω, |g ω| ≤ C * (1 + ‖ω‖) ^ (-p)) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    |locVar g A k| ≤ C * (∫ η : V, (1 + ‖η‖) ^ |p| * ‖A η‖ ^ 2) * (1 + ‖k‖) ^ (-p) := by
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hgC 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-p) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hint := ((integrable_weight_normSq hA hAc |p|).comp_sub_right k).const_mul (C * (1 + ‖k‖) ^ (-p))
  unfold locVar
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ ω, |g ω * ‖A (ω - k)‖ ^ 2|
      ≤ ∫ ω, C * (1 + ‖k‖) ^ (-p) * ((1 + ‖ω - k‖) ^ |p| * ‖A (ω - k)‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) hint
          (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A (ω - k)‖)]
        have hpe := peetre_rpow_abs ω k p
        have h1 : |g ω| ≤ C * ((1 + ‖ω - k‖) ^ |p| * (1 + ‖k‖) ^ (-p)) :=
          (hgC ω).trans (mul_le_mul_of_nonneg_left hpe hC)
        calc |g ω| * ‖A (ω - k)‖ ^ 2 ≤ C * ((1 + ‖ω - k‖) ^ |p| * (1 + ‖k‖) ^ (-p)) * ‖A (ω - k)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = _ := by ring
    _ = C * (∫ η : V, (1 + ‖η‖) ^ |p| * ‖A η‖ ^ 2) * (1 + ‖k‖) ^ (-p) := by
        rw [integral_const_mul, integral_sub_right_eq_self
          (fun η : V => (1 + ‖η‖) ^ |p| * ‖A η‖ ^ 2) k]
        ring

/-- Integrability of `g |A(·-k)|²` for bounded measurable `g`. -/
lemma integrable_locVar_integrand_52s {g : V → ℝ} (hg : AEStronglyMeasurable g) {M : ℝ}
    (hgM : ∀ ω, |g ω| ≤ M) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    Integrable fun ω => g ω * ‖A (ω - k)‖ ^ 2 := by
  have hint := ((integrable_weight_normSq hA hAc 0).comp_sub_right k).const_mul M
  refine hint.mono' (hg.mul ((hAc.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  simp only [rpow_zero, one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖A (ω - k)‖))]
  exact mul_le_mul_of_nonneg_right (hgM ω) (sq_nonneg _)

/-- **Linearity** (`v_k = ∑_j μ_j B_j(k) + B_{R̃}(k)`): `locVar f - ∑_j μ_j locVar b_j = locVar (f - ∑_j μ_j b_j)`. -/
theorem locVar_sub_sum_52s {J : ℕ} {f : V → ℝ} (b : Fin (J + 1) → V → ℝ) (μ : Fin (J + 1) → ℝ)
    (hf : AEStronglyMeasurable f) (hb : ∀ j, AEStronglyMeasurable (b j)) {M : ℝ} (hfM : ∀ ω, |f ω| ≤ M)
    (hbM : ∀ j ω, |b j ω| ≤ M) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    locVar f A k - ∑ j, μ j * locVar (b j) A k = locVar (fun ω => f ω - ∑ j, μ j * b j ω) A k := by
  have hbi : ∀ j, Integrable fun ω => b j ω * ‖A (ω - k)‖ ^ 2 := fun j =>
    integrable_locVar_integrand_52s (hb j) (hbM j) hA hAc k
  have hfi := integrable_locVar_integrand_52s hf hfM hA hAc k
  unfold locVar
  have e : ∀ j, μ j * ∫ ω, b j ω * ‖A (ω - k)‖ ^ 2 = ∫ ω, μ j * (b j ω * ‖A (ω - k)‖ ^ 2) := fun j =>
    (integral_const_mul _ _).symm
  simp_rw [e]
  rw [← integral_finsetSum _ fun j _ => (hbi j).const_mul (μ j), ← integral_sub hfi
    (integrable_finsetSum _ fun j _ => (hbi j).const_mul (μ j))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Finset.sum_mul, sub_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Assumptions A–C of the companion paper in decay form**, for the true density `f`, the basis `b_0, …, b_J`,
the estimand `μ` and the exponents `0 = γ₀ < γ₁ < … ≤ d/2 < γ_{J+1} = γR`. -/
structure ContBasisDecay_52s {J : ℕ} (f : V → ℝ) (b : Fin (J + 1) → V → ℝ) (μ : Fin (J + 1) → ℝ)
    (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  f_meas : Measurable f
  b_meas : ∀ j, Measurable (b j)
  /-- Assumption A -/
  f_bounds : ∃ c C : ℝ, 0 < c ∧ ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β))
  /-- Assumption C: `b₀ ≍ (1+|ω|)^{-2β}` -/
  b0_bounds : ∃ c C : ℝ, 0 < c ∧ ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ b 0 ω ∧ b 0 ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β))
  /-- Assumption C, decay form: `|b_j| ≤ C(1+|ω|)^{-2β-γ_j}` -/
  b_decay : ∃ C : ℝ, ∀ j ω, |b j ω| ≤ C * (1 + ‖ω‖) ^ (-(2 * β + γ j))
  /-- Assumptions B–C, decay form of the remainder `R̃ = f - ∑_j μ_j b_j` -/
  rem_decay : ∃ C : ℝ, ∀ ω, |f ω - ∑ j, μ j * b j ω| ≤ C * (1 + ‖ω‖) ^ (-(2 * β + γR))
  beta_nonneg : 0 ≤ β
  gamma_zero : γ 0 = 0
  gamma_pos : ∀ j, j ≠ 0 → 0 < γ j
  gammaR_pos : 0 < γR
  mu0_pos : 0 < μ 0

namespace ContBasisDecay_52s

variable {J : ℕ} {f : V → ℝ} {b : Fin (J + 1) → V → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
  {γR : ℝ} (H : ContBasisDecay_52s f b μ β γ γR)
include H

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
lemma gamma_nonneg (j : Fin (J + 1)) : 0 ≤ γ j := by
  by_cases hj : j = 0
  · rw [hj, H.gamma_zero]
  · exact (H.gamma_pos j hj).le

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The basis functions are bounded. -/
lemma b_bdd : ∃ M, ∀ j ω, |b j ω| ≤ M := by
  obtain ⟨C, hC⟩ := H.b_decay
  refine ⟨max C 0, fun j ω => (hC j ω).trans ?_⟩
  have h1 : (1 + ‖ω‖) ^ (-(2 * β + γ j)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
      (by linarith [H.beta_nonneg, H.gamma_nonneg j])
  have h0 : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β + γ j)) := rpow_nonneg (by positivity) _
  calc C * (1 + ‖ω‖) ^ (-(2 * β + γ j)) ≤ max C 0 * (1 + ‖ω‖) ^ (-(2 * β + γ j)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C 0 := mul_one _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- The density is bounded. -/
lemma f_bdd : ∃ M, ∀ ω, |f ω| ≤ M := by
  obtain ⟨c, C, hc, hf⟩ := H.f_bounds
  refine ⟨max C 0, fun ω => ?_⟩
  have h0 : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β)) := rpow_nonneg (by positivity) _
  have h1 : (1 + ‖ω‖) ^ (-(2 * β)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [H.beta_nonneg])
  have hf0 : 0 ≤ f ω := le_trans (mul_nonneg hc.le h0) (hf ω).1
  rw [abs_of_nonneg hf0]
  calc f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)) := (hf ω).2
    _ ≤ max C 0 * (1 + ‖ω‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C 0 := mul_one _

variable {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0)
include hA hAc

/-- `B₀(k) ≥ c (1+|k|)^{-2β} > 0`. -/
theorem B0_lower (hA0 : ∃ η, A η ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ k, c * (1 + ‖k‖) ^ (-(2 * β)) ≤ locVar (b 0) A k := by
  obtain ⟨c, C, hc, hb⟩ := H.b0_bounds
  obtain ⟨a, a', ha, ha', hab⟩ := locVar_asymp hc (fun ω => (hb ω).1) (fun ω => (hb ω).2)
    (H.b_meas 0).aestronglyMeasurable hA hAc hA0
  exact ⟨a * c, mul_pos ha hc, fun k => by
    calc a * c * (1 + ‖k‖) ^ (-(2 * β)) = a * (c * (1 + ‖k‖) ^ (-(2 * β))) := by ring
      _ ≤ a * b 0 k := mul_le_mul_of_nonneg_left (hb k).1 ha.le
      _ ≤ _ := (hab k).1⟩

/-- `|B_j(k)| ≤ C (1+|k|)^{-2β-γ_j}`. -/
theorem B_upper : ∃ C : ℝ, ∀ j k, |locVar (b j) A k| ≤ C * (1 + ‖k‖) ^ (-(2 * β + γ j)) := by
  obtain ⟨C, hC⟩ := H.b_decay
  set W : ℝ := ⨆ j : Fin (J + 1), ∫ η : V, (1 + ‖η‖) ^ |2 * β + γ j| * ‖A η‖ ^ 2
  refine ⟨C * W, fun j k => ?_⟩
  have h := abs_locVar_le_of_decay_52s (hC j) hA hAc k
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC j 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β + γ j)) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hW : ∫ η : V, (1 + ‖η‖) ^ |2 * β + γ j| * ‖A η‖ ^ 2 ≤ W :=
    le_ciSup (f := fun j : Fin (J + 1) => ∫ η : V, (1 + ‖η‖) ^ |2 * β + γ j| * ‖A η‖ ^ 2)
      (Set.finite_range _).bddAbove j
  refine h.trans ?_
  have hp : 0 ≤ (1 + ‖k‖) ^ (-(2 * β + γ j)) := rpow_nonneg (by positivity) _
  calc C * (∫ η : V, (1 + ‖η‖) ^ |2 * β + γ j| * ‖A η‖ ^ 2) * (1 + ‖k‖) ^ (-(2 * β + γ j))
      ≤ C * W * (1 + ‖k‖) ^ (-(2 * β + γ j)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hC0) hp

/-- `|B_{R̃}(k)| ≤ C (1+|k|)^{-2β-γR}`. -/
theorem BR_upper : ∃ C : ℝ, ∀ k, |locVar (fun ω => f ω - ∑ j, μ j * b j ω) A k| ≤
    C * (1 + ‖k‖) ^ (-(2 * β + γR)) := by
  obtain ⟨C, hC⟩ := H.rem_decay
  exact ⟨_, fun k => abs_locVar_le_of_decay_52s hC hA hAc k⟩

/-- **(C1), boundedness**: `|B_j(k)/B₀(k)| ≤ A₀`. -/
theorem regressor_bdd (hA0 : ∃ η, A η ≠ 0) : ∃ A₀ : ℝ, ∀ j k, |locVar (b j) A k / locVar (b 0) A k| ≤ A₀ := by
  obtain ⟨c, hc, hB0⟩ := H.B0_lower hA hAc hA0
  obtain ⟨C, hC⟩ := H.B_upper hA hAc
  refine ⟨C / c, fun j k => ?_⟩
  have hp : 0 < (1 + ‖k‖) ^ (-(2 * β)) := rpow_pos_of_pos (by positivity) _
  have hB0p : 0 < locVar (b 0) A k := lt_of_lt_of_le (mul_pos hc hp) (hB0 k)
  rw [abs_div, abs_of_pos hB0p, div_le_iff₀ hB0p]
  have h1 : (1 + ‖k‖) ^ (-(2 * β + γ j)) ≤ (1 + ‖k‖) ^ (-(2 * β)) :=
    rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg k]) (by linarith [H.gamma_nonneg j])
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC j k)
    have hp' : 0 < (1 + ‖k‖) ^ (-(2 * β + γ j)) := rpow_pos_of_pos (by positivity) _
    nlinarith
  calc |locVar (b j) A k| ≤ C * (1 + ‖k‖) ^ (-(2 * β + γ j)) := hC j k
    _ ≤ C * (1 + ‖k‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h1 hC0
    _ = C / c * (c * (1 + ‖k‖) ^ (-(2 * β))) := by field_simp
    _ ≤ C / c * locVar (b 0) A k := mul_le_mul_of_nonneg_left (hB0 k) (div_nonneg hC0 hc.le)

/-- **(C3)**: `|v_k/B₀(k) - ∑_j μ_j B_j(k)/B₀(k)| ≤ C (1+|k|)^{-γR}`. -/
theorem remainder_bound (hA0 : ∃ η, A η ≠ 0) : ∃ C : ℝ, ∀ k,
    |locVar f A k / locVar (b 0) A k - ∑ j, (locVar (b j) A k / locVar (b 0) A k) * μ j| ≤
      C * (1 + ‖k‖) ^ (-γR) := by
  obtain ⟨c, hc, hB0⟩ := H.B0_lower hA hAc hA0
  obtain ⟨C, hC⟩ := H.BR_upper hA hAc
  obtain ⟨M1, hM1⟩ := H.f_bdd
  obtain ⟨M2, hM2⟩ := H.b_bdd
  refine ⟨C / c, fun k => ?_⟩
  have hp : 0 < (1 + ‖k‖) ^ (-(2 * β)) := rpow_pos_of_pos (by positivity) _
  have hB0p : 0 < locVar (b 0) A k := lt_of_lt_of_le (mul_pos hc hp) (hB0 k)
  have hlin := locVar_sub_sum_52s b μ H.f_meas.aestronglyMeasurable (fun j => (H.b_meas j).aestronglyMeasurable)
    (M := max M1 M2) (fun ω => (hM1 ω).trans (le_max_left _ _)) (fun j ω => (hM2 j ω).trans (le_max_right _ _))
    hA hAc k
  have e : locVar f A k / locVar (b 0) A k - ∑ j, (locVar (b j) A k / locVar (b 0) A k) * μ j =
      locVar (fun ω => f ω - ∑ j, μ j * b j ω) A k / locVar (b 0) A k := by
    rw [← hlin, sub_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, abs_div, abs_of_pos hB0p, div_le_iff₀ hB0p]
  have hC0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC k)
    have hp' : 0 < (1 + ‖k‖) ^ (-(2 * β + γR)) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hsplit : (1 + ‖k‖) ^ (-(2 * β + γR)) = (1 + ‖k‖) ^ (-γR) * (1 + ‖k‖) ^ (-(2 * β)) := by
    rw [← rpow_add (by positivity)]; ring_nf
  calc _ ≤ C * (1 + ‖k‖) ^ (-(2 * β + γR)) := hC k
    _ = C / c * (1 + ‖k‖) ^ (-γR) * (c * (1 + ‖k‖) ^ (-(2 * β))) := by rw [hsplit]; field_simp
    _ ≤ C / c * (1 + ‖k‖) ^ (-γR) * locVar (b 0) A k :=
        mul_le_mul_of_nonneg_left (hB0 k) (mul_nonneg (div_nonneg hC0 hc.le) (rpow_nonneg (by positivity) _))

/-- **(C2)**: `|v_k/(μ₀B₀(k)) - 1| ≤ C ∑_{j ≥ 1}(1+|k|)^{-γ_j} + C(1+|k|)^{-γR}`. -/
theorem eps_bound (hA0 : ∃ η, A η ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
    |locVar f A k / (μ 0 * locVar (b 0) A k) - 1| ≤
      C * (∑ j ∈ Finset.univ.erase 0, (1 + ‖k‖) ^ (-γ j) + (1 + ‖k‖) ^ (-γR)) := by
  obtain ⟨c, hc, hB0⟩ := H.B0_lower hA hAc hA0
  obtain ⟨C1, hC1⟩ := H.B_upper hA hAc
  obtain ⟨C2, hC2⟩ := H.BR_upper hA hAc
  obtain ⟨M1, hM1⟩ := H.f_bdd
  obtain ⟨M2, hM2⟩ := H.b_bdd
  set Mμ : ℝ := ∑ j, |μ j|
  have hMμ : ∀ j, |μ j| ≤ Mμ := fun j =>
    Finset.single_le_sum (f := fun j => |μ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have hC10 : 0 ≤ C1 := by
    have h := (abs_nonneg _).trans (hC1 0 0)
    have hp' : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β + γ 0)) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hC20 : 0 ≤ C2 := by
    have h := (abs_nonneg _).trans (hC2 0)
    have hp' : 0 < (1 + ‖(0 : V)‖) ^ (-(2 * β + γR)) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hMμ0 : 0 ≤ Mμ := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨(Mμ * C1 + C2) / (μ 0 * c), by have := H.mu0_pos; positivity, fun k => ?_⟩
  have hp : 0 < (1 + ‖k‖) ^ (-(2 * β)) := rpow_pos_of_pos (by positivity) _
  have hB0p : 0 < locVar (b 0) A k := lt_of_lt_of_le (mul_pos hc hp) (hB0 k)
  have hμ0 := H.mu0_pos
  have hlin := locVar_sub_sum_52s b μ H.f_meas.aestronglyMeasurable (fun j => (H.b_meas j).aestronglyMeasurable)
    (M := max M1 M2) (fun ω => (hM1 ω).trans (le_max_left _ _)) (fun j ω => (hM2 j ω).trans (le_max_right _ _))
    hA hAc k
  -- `v - μ₀B₀ = ∑_{j ≠ 0} μ_j B_j + B_R`
  have hsum : ∑ j, μ j * locVar (b j) A k =
      μ 0 * locVar (b 0) A k + ∑ j ∈ Finset.univ.erase 0, μ j * locVar (b j) A k :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  have e : locVar f A k / (μ 0 * locVar (b 0) A k) - 1 =
      (∑ j ∈ Finset.univ.erase 0, μ j * locVar (b j) A k +
        locVar (fun ω => f ω - ∑ j, μ j * b j ω) A k) / (μ 0 * locVar (b 0) A k) := by
    have hne : μ 0 * locVar (b 0) A k ≠ 0 := (mul_pos hμ0 hB0p).ne'
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne, one_mul, ← hlin, hsum]
    ring
  have hden : 0 < μ 0 * locVar (b 0) A k := mul_pos hμ0 hB0p
  rw [e, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hsplit : ∀ q : ℝ, (1 + ‖k‖) ^ (-(2 * β + q)) = (1 + ‖k‖) ^ (-q) * (1 + ‖k‖) ^ (-(2 * β)) := fun q => by
    rw [← rpow_add (by positivity)]; ring_nf
  have hnum : |∑ j ∈ Finset.univ.erase 0, μ j * locVar (b j) A k +
      locVar (fun ω => f ω - ∑ j, μ j * b j ω) A k| ≤
      (Mμ * C1 * ∑ j ∈ Finset.univ.erase 0, (1 + ‖k‖) ^ (-γ j) + C2 * (1 + ‖k‖) ^ (-γR)) *
        (1 + ‖k‖) ^ (-(2 * β)) := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |∑ j ∈ Finset.univ.erase 0, μ j * locVar (b j) A k| ≤
        ∑ j ∈ Finset.univ.erase 0, Mμ * C1 * ((1 + ‖k‖) ^ (-γ j) * (1 + ‖k‖) ^ (-(2 * β))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, ← hsplit]
      calc |μ j| * |locVar (b j) A k| ≤ Mμ * (C1 * (1 + ‖k‖) ^ (-(2 * β + γ j))) :=
            mul_le_mul (hMμ j) (hC1 j k) (abs_nonneg _) hMμ0
        _ = _ := by ring
    have h2 := hC2 k
    rw [hsplit] at h2
    calc _ ≤ (∑ j ∈ Finset.univ.erase 0, Mμ * C1 * (1 + ‖k‖) ^ (-γ j)) * (1 + ‖k‖) ^ (-(2 * β)) +
          C2 * ((1 + ‖k‖) ^ (-γR) * (1 + ‖k‖) ^ (-(2 * β))) := by
          refine add_le_add ?_ h2
          refine h1.trans (le_of_eq ?_)
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  refine hnum.trans ?_
  have hS0 : 0 ≤ ∑ j ∈ Finset.univ.erase 0, (1 + ‖k‖) ^ (-γ j) :=
    Finset.sum_nonneg fun j _ => rpow_nonneg (by positivity) _
  have hR0 : 0 ≤ (1 + ‖k‖) ^ (-γR) := rpow_nonneg (by positivity) _
  have key : (Mμ * C1 * ∑ j ∈ Finset.univ.erase 0, (1 + ‖k‖) ^ (-γ j) + C2 * (1 + ‖k‖) ^ (-γR)) ≤
      (Mμ * C1 + C2) * (∑ j ∈ Finset.univ.erase 0, (1 + ‖k‖) ^ (-γ j) + (1 + ‖k‖) ^ (-γR)) := by
    nlinarith [mul_nonneg hMμ0 hC10]
  calc _ ≤ (Mμ * C1 + C2) * (∑ j ∈ Finset.univ.erase 0, (1 + ‖k‖) ^ (-γ j) + (1 + ‖k‖) ^ (-γR)) *
        (1 + ‖k‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_right key hp.le
    _ = (Mμ * C1 + C2) / (μ 0 * c) * (∑ j ∈ Finset.univ.erase 0, (1 + ‖k‖) ^ (-γ j) + (1 + ‖k‖) ^ (-γR)) *
        (μ 0 * (c * (1 + ‖k‖) ^ (-(2 * β)))) := by field_simp
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB0 k) hμ0.le) ?_
        have : 0 ≤ (Mμ * C1 + C2) / (μ 0 * c) := by positivity
        positivity

end ContBasisDecay_52s

/-! ### On the lattice: the fields of `ContPathRest_52s`, and the CLT -/

section Lattice

variable {d J : ℕ}

/-- `(1+|a k|)^{-q} → 0` along the cofinite filter on `ℤ^d` (`q > 0`). -/
theorem tendsto_cofinite_lattice_rpow_52s {a : ℝ} (ha : 0 < a) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun k : Fin d → ℤ => (1 + ‖latticePt d a k‖) ^ (-q)) cofinite (𝓝 0) := by
  have hM : (d : ℝ) < d + 1 := by linarith
  have hs := (summable_one_add_norm_lattice (d := d) ha hM).tendsto_cofinite_zero
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hc := ((Real.continuousAt_rpow_const 0 (q / (d + 1)) (Or.inr (by positivity))).tendsto).comp hs
  rw [Real.zero_rpow (by positivity)] at hc
  refine hc.congr fun k => ?_
  simp only [Function.comp]
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  field_simp

/-- `B₀(k) = ∫ b₀(ω)|χ̂(ω-k)|²dω` at the lattice frequency `k = a m`. -/
noncomputable def contB0_52s (b0 χ : Freq d → ℝ) (a : ℝ) (m : Fin d → ℤ) : ℝ :=
  locVar b0 (paperFT fun t => (χ t : ℂ)) (latticePt d a m)

/-- The regressors `a_j(k) = B_j(k)/B₀(k)` at the lattice frequency `k = a m`. -/
noncomputable def contReg_52s (b : Fin (J + 1) → Freq d → ℝ) (χ : Freq d → ℝ) (a : ℝ) (m : Fin d → ℤ) :
    Fin (J + 1) → ℝ :=
  fun j => locVar (b j) (paperFT fun t => (χ t : ℂ)) (latticePt d a m) / contB0_52s (b 0) χ a m

/-- **What remains of companion `thm:clt`** after Lemma `lem:loc` and (C1)–(C3): Lemma `lem:G` for the regressors
`a_j = B_j/B₀` and Step 2, items 2–4. -/
structure ContPathGramStep2_52s (f χ : Freq d → ℝ) (a : ℝ) (b : Fin (J + 1) → Freq d → ℝ)
    (K : ℕ → Finset (Fin d → ℤ)) (κ : ℝ) (G : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) : Prop where
  kappa_nonneg : 0 ≤ κ
  gram_posDef : G.PosDef
  diag_tendsto : ∀ j, Tendsto (fun N => gramDiag (K N) (contReg_52s b χ a) j) atTop atTop
  normGram_tendsto : Tendsto (fun N => normGram (K N) (contReg_52s b χ a)) atTop (𝓝 G)
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, specRSq_52s (sgL_52s f χ a) k l *
      (uW (K N) (contReg_52s b χ a) t k - uW (K N) (contReg_52s b χ a) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (contReg_52s b χ a) t k ^ 2 *
      |∑ l ∈ K N, specRSq_52s (sgL_52s f χ a) k l - κ|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, |uW (K N) (contReg_52s b χ a) t k| *
      |uW (K N) (contReg_52s b χ a) t l| * specPSq_52s (sgL_52s f χ a) (pgL_52s f χ a) k l) atTop (𝓝 0)

variable {f χ : Freq d → ℝ} {a : ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β : ℝ}
  {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **Assembly**: Assumptions A–C (decay form), the taper and `ContPathGramStep2_52s` give `ContPathRest_52s`. -/
theorem ContPathGramStep2_52s.toRest {K : ℕ → Finset (Fin d → ℤ)} {κ : ℝ}
    {G : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} (R : ContPathGramStep2_52s f χ a b K κ G)
    (H : ContBasisDecay_52s f b μ β γ γR) (hγR : (d : ℝ) < 2 * γR)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (ha : 0 < a) :
    ContPathRest_52s f χ a K (fun _ => contReg_52s b χ a) (fun _ => contB0_52s (b 0) χ a) μ (μ 0) κ G := by
  set A := paperFT fun t => (χ t : ℂ) with hAdef
  have hA : RapidDecay A := paperFT_rapidDecay hχ hcs
  have hAc : Continuous A := (contDiff_paperFT hχ hcs).continuous
  obtain ⟨cf, Cf, hcf, hfb⟩ := H.f_bounds
  have hv : ∀ m, specVar_52s (sgL_52s f χ a) m = locVar f A (latticePt d a m) := fun m =>
    specVar_eq_locVar'_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) (by linarith [H.beta_nonneg])
      H.f_meas hχ hcs (latticePt d a) m
  obtain ⟨c0, hc0, hB0⟩ := H.B0_lower hA hAc hχ0
  have hB0p : ∀ m, 0 < contB0_52s (b 0) χ a m := fun m =>
    lt_of_lt_of_le (mul_pos hc0 (rpow_pos_of_pos (by positivity) _)) (hB0 _)
  obtain ⟨A₀, hA₀⟩ := H.regressor_bdd hA hAc hχ0
  obtain ⟨CR, hCR⟩ := H.remainder_bound hA hAc hχ0
  obtain ⟨Ce, hCe0, hCe⟩ := H.eps_bound hA hAc hχ0
  refine
    { mu0_ne := H.mu0_pos.ne'
      kappa_nonneg := R.kappa_nonneg
      gram_posDef := R.gram_posDef
      diag_tendsto := R.diag_tendsto
      normGram_tendsto := R.normGram_tendsto
      regressor_bdd := ⟨A₀, fun _ k _ j => hA₀ j _⟩
      B0_ne := fun _ k _ => (hB0p k).ne'
      remainder := ?_
      eps_decay := ?_
      step2_symm := R.step2_symm
      step2_complete := R.step2_complete
      step2_conj := R.step2_conj }
  · refine ⟨fun m => |CR| * (1 + ‖latticePt d a m‖) ^ (-γR), ?_, fun _ m _ => ?_⟩
    · have hs := (summable_one_add_norm_lattice (d := d) ha hγR).mul_left (|CR| ^ 2)
      refine hs.congr fun m => ?_
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖latticePt d a m‖) ^ (-γR)), ← Real.rpow_mul (by positivity)]
      congr 2
      push_cast; ring
    · rw [hv]
      have h := hCR (latticePt d a m)
      have e : contReg_52s b χ a m ⬝ᵥ μ =
          ∑ j, (locVar (b j) A (latticePt d a m) / locVar (b 0) A (latticePt d a m)) * μ j := rfl
      rw [e]
      refine h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (rpow_nonneg (by positivity) _))
  · refine ⟨fun m => Ce * (∑ j ∈ Finset.univ.erase 0, (1 + ‖latticePt d a m‖) ^ (-γ j) +
      (1 + ‖latticePt d a m‖) ^ (-γR)), fun m => ?_, ?_, fun _ m _ => ?_⟩
    · have : 0 ≤ ∑ j ∈ Finset.univ.erase 0, (1 + ‖latticePt d a m‖) ^ (-γ j) :=
        Finset.sum_nonneg fun j _ => rpow_nonneg (by positivity) _
      have : 0 ≤ (1 + ‖latticePt d a m‖) ^ (-γR) := rpow_nonneg (by positivity) _
      positivity
    · have h1 : Tendsto (fun m : Fin d → ℤ => ∑ j ∈ Finset.univ.erase 0, (1 + ‖latticePt d a m‖) ^ (-γ j))
          cofinite (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ.erase (0 : Fin (J + 1)))
          (fun j hj => tendsto_cofinite_lattice_rpow_52s (d := d) ha (H.gamma_pos j (Finset.ne_of_mem_erase hj)))
        simpa using this
      have h2 := tendsto_cofinite_lattice_rpow_52s (d := d) ha H.gammaR_pos
      simpa using (h1.add h2).const_mul Ce
    · unfold specEps_52s
      rw [hv]
      exact hCe (latticePt d a m)

/-- **Companion Theorem `thm:clt` (continuous path) from Assumptions A–C, the taper, Lemma `lem:G` and Step 2,
items 2–4.** Assumptions: `f` even with the decay form of Assumptions A–C for the basis `b` and the estimand `μ`
(`ContBasisDecay_52s`, `2γ_{J+1} > d`); `Y'` a continuous modification of the field; `χ ∈ C_c^∞` real with
`χ̂ ≢ 0`; `Λ = a ℤ^d`; the regressors `a_j = B_j/B₀` (`contReg_52s`). For the estimator computed from the pathwise
coefficients, `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀²κG⁻¹)`. -/
theorem thm_clt_contPath_model_52s [IsFiniteMeasure (specMeasure_52s f)] {K : ℕ → Finset (Fin d → ℤ)} {κ : ℝ}
    {G : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (H : ContBasisDecay_52s f b μ β γ γR) (hγR : (d : ℝ) < 2 * γR) (heven : ∀ ω, f (-ω) = f ω)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ))) (hcs : HasCompactSupport (fun t => (χ t : ℂ)))
    (hχ0 : ∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) (ha : 0 < a)
    {Y' : Freq d → (Freq d → ℝ) → ℝ} (hcont : ∀ ω, Continuous fun t => Y' t ω) (hm : ∀ t, Measurable (Y' t))
    (hmod : ∀ t, Y' t =ᵐ[gaussianField (specMeasure_52s f)] fun ω => ω t)
    (R : ContPathGramStep2_52s f χ a b K κ G)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * κ) • G⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (contReg_52s b χ a))
        (toLp 2 (contEst_52s (K N) (contReg_52s b χ a) (contB0_52s (b 0) χ a)
          (fun k => pathCoeff_52s volume χ Y' (latticePt d a k) ω)) - toLp 2 μ))
      atTop Y (fun _ => gaussianField (specMeasure_52s f)) P' := by
  obtain ⟨cf, Cf, hcf, hfb⟩ := H.f_bounds
  exact thm_clt_contPath_52s hcf (fun ω => (hfb ω).1) (fun ω => (hfb ω).2) (by linarith [H.beta_nonneg])
    H.f_meas heven hχ hcs hχ0 ha hcont hm hmod (R.toRest H hγR hχ hcs hχ0 ha) hY

end Lattice

end GaussianLean.ContPathR52s
