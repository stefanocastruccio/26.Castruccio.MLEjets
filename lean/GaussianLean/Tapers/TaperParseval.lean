import GaussianLean.Tapers.LaurentSymbol

/-!
# Parseval for the taper coefficients on the dual lattice

For a real taper `χ` whose topological support lies in a closed cube of side `L`,
`∑_{n ∈ ℤ^d} |ĉ((2π/L) n)|² = L^d ∫ χ⁴` (`hasSum_norm_chat_sq`). This is the equality case of `taper_bessel`.

Proof: the Laurent symbol `∑_n ĉ(λ_n) e^{i⟨λ_n,y⟩} = L^d χ(y)²` (`laurent_symbol_eq`) holds wherever `χ(y) ≠ 0`,
since the translates `χ(·+Lp)`, `p ≠ 0`, vanish there. The coefficients are absolutely summable, so we may multiply
by `χ²` and integrate termwise. Then `∫ χ² e^{i⟨λ_n,·⟩} = ĉ(-λ_n) = conj ĉ(λ_n)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `ĉ(-m) = conj ĉ(m)` for real `χ`. -/
lemma chat_neg (χ : E → ℝ) (m : E) : chat χ (-m) = (starRingEnd ℂ) (chat χ m) := by
  unfold chat
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal, conj_exp_inner_I, inner_neg_right, Complex.ofReal_neg, neg_mul,
    neg_neg]

/-- Points of the (open) support of a continuous function with `tsupport` in a closed box lie in the open box. -/
lemma support_strict_box {χ : E → ℝ} (hc : Continuous χ) {a : Fin d → ℝ} {L : ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) {y : E} (hy : χ y ≠ 0) (i : Fin d) :
    a i < y i ∧ y i < a i + L := by
  have hopen : IsOpen (Function.support χ) := hc.isOpen_support
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hy
  have key : ∀ t : ℝ, |t| < ε → a i ≤ y i + t ∧ y i + t ≤ a i + L := by
    intro t ht
    have hmem : y + EuclideanSpace.single i t ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.single, PiLp.norm_single,
        Real.norm_eq_abs]
      exact ht
    have := hbox (subset_tsupport _ (hball hmem)) i
    simpa using this
  have h1 := (key (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1
  have h2 := (key (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2
  constructor <;> linarith

/-- Only the `p = 0` translate of `χ` meets the support of `χ`. -/
lemma translate_vanish {χ : E → ℝ} (hc : Continuous χ) {a : Fin d → ℝ} {L : ℝ} (hL : 0 < L)
    (hbox : tsupport χ ⊆ {x : E | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) {y : E} (hy : χ y ≠ 0)
    (p : Fin d → ℤ) (hp : p ≠ 0) : χ (y + L • zE p) = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
  have h1 := support_strict_box hc hbox hy i
  have h2 := support_strict_box hc hbox h i
  have hzi : (y + L • zE p) i = y i + L * (p i : ℝ) := by simp [zE, zvec]
  rw [hzi] at h2
  have hpi : (1 : ℝ) ≤ |(p i : ℝ)| := by
    have : (1 : ℤ) ≤ |p i| := Int.one_le_abs hi
    exact_mod_cast this
  have hab : |L * (p i : ℝ)| < L := by
    rw [abs_lt]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hL] at hab
  nlinarith

/-- **Parseval for the taper coefficients**: `∑_{n∈ℤ^d} |ĉ((2π/L)n)|² = L^d ∫χ⁴` for a real taper `χ` with
`tsupport χ` in a closed cube of side `L`. -/
theorem hasSum_norm_chat_sq {χ : E → ℝ} (hχ : IsTaper χ) {L : ℝ} (hL : 0 < L) {a : Fin d → ℝ}
    (hbox : tsupport χ ⊆ {x : E | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}) :
    HasSum (fun n : Fin d → ℤ => ‖chat χ (lat L n)‖ ^ 2) (L ^ d * ∫ x, χ x ^ 4) := by
  have hc : Continuous χ := hχ.smooth.continuous
  set c : (Fin d → ℤ) → ℂ := fun n => chat χ (lat L n) with hcdef
  set e : (Fin d → ℤ) → E → ℂ := fun n y => Complex.exp ((((⟪lat L n, y⟫ : ℝ)) : ℂ) * I) with hedef
  have hen : ∀ n y, ‖e n y‖ = 1 := by
    intro n y; simp only [hedef]; rw [Complex.norm_exp_ofReal_mul_I]
  -- absolute summability of the coefficients (Laurent symbol at `y = 0`)
  have hsc : Summable c := by
    have := (hasSum_laurent_symbol hχ hL (0 : E)).summable
    simpa [hcdef] using this
  have hsn : Summable fun n => ‖c n‖ := summable_norm_iff.2 hsc
  -- the Laurent symbol, multiplied by `χ²`
  have hpt : ∀ y, ((χ y ^ 2 : ℝ) : ℂ) * ((L ^ d * χ y ^ 2 : ℝ) : ℂ) =
      ∑' n, ((χ y ^ 2 : ℝ) : ℂ) * (c n * e n y) := by
    intro y
    rw [tsum_mul_left]
    by_cases hy : χ y = 0
    · simp [hy]
    · rw [laurent_symbol_eq hχ hL y (translate_vanish hc hL hbox hy)]
  have hχ2 : Integrable (fun x => χ x ^ 2) :=
    hχ.sq.smooth.continuous.integrable_of_hasCompactSupport hχ.sq.compact
  have hint : ∀ n, Integrable (fun y => ((χ y ^ 2 : ℝ) : ℂ) * (c n * e n y)) := by
    intro n
    refine (hχ2.ofReal (𝕜 := ℂ)).mul_bdd (c := ‖c n‖) ?_ ?_
    · exact (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by rw [norm_mul, hen, mul_one]
  have hnorm : ∀ n, ∫ y, ‖((χ y ^ 2 : ℝ) : ℂ) * (c n * e n y)‖ = ‖c n‖ * ∫ y, χ y ^ 2 := by
    intro n
    rw [← integral_const_mul]; congr 1; ext y
    rw [norm_mul, norm_mul, hen, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]; ring
  have hsI : Summable fun n => ∫ y, ‖((χ y ^ 2 : ℝ) : ℂ) * (c n * e n y)‖ := by
    simp only [hnorm]; exact hsn.mul_right _
  have hswap := integral_tsum_of_summable_integral_norm hint hsI
  -- each term integrates to `|c n|²`
  have hterm : ∀ n, ∫ y, ((χ y ^ 2 : ℝ) : ℂ) * (c n * e n y) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    have h1 : ∫ y, ((χ y ^ 2 : ℝ) : ℂ) * e n y = chat χ (-(lat L n)) := by
      unfold chat; congr 1; ext y
      simp only [hedef, inner_neg_right, real_inner_comm]; push_cast; ring_nf
    calc ∫ y, ((χ y ^ 2 : ℝ) : ℂ) * (c n * e n y) = c n * ∫ y, ((χ y ^ 2 : ℝ) : ℂ) * e n y := by
          rw [← integral_const_mul]; congr 1; ext y; ring
      _ = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
          rw [h1, chat_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hterm] at hswap
  -- the left side
  have hL4 : ∫ y, ∑' n, ((χ y ^ 2 : ℝ) : ℂ) * (c n * e n y) = (((L ^ d * ∫ x, χ x ^ 4 : ℝ)) : ℂ) := by
    simp only [← hpt]
    rw [← integral_const_mul, ← integral_complex_ofReal]
    congr 1; ext y; push_cast; ring
  rw [hL4] at hswap
  have hs2 : Summable fun n => ‖c n‖ ^ 2 := by
    obtain ⟨B, hB⟩ : ∃ B, ∀ n, ‖c n‖ ≤ B :=
      ⟨∑' n, ‖c n‖, fun n => hsn.le_tsum n (fun j _ => norm_nonneg _)⟩
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hsn.mul_left B)
    rw [sq]; exact mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _)
  convert hs2.hasSum using 1
  rw [← Complex.ofReal_tsum] at hswap
  exact_mod_cast hswap.symm

end GaussianLean.TaperGrid
