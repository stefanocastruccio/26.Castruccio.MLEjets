import GaussianLean.Traces.GramChristoffel

/-!
# The Christoffel upper bound for the information of a design (`lem:pc-facts`(i)–(ii), upper half of `lem:pc-info`)

For a design `x` (distinct points), a weight `f ≥ 0`, even, integrable, vanishing off a set `S` of finite measure (on
grids `f = F_h 1_{C_h}`, the folded density on the cell), with `Σ = specCov x f` positive definite, and a bounded
measurable symbol `s`:

* `gramDens_le_of_christ`: a pointwise Christoffel bound `f(ω)|p(ω)|² ≤ c‖p‖²_f` (all trigonometric polynomials `p`
  with frequencies in the design) bounds the design density: `k_T f(ω) ≤ c` (`eq:christoffel`, lower half);
* `trace_specCov_le_split`: `tr(Σ⁻¹Σ[sf]Σ⁻¹Σ[sf]) ≤ ∫ s² dμ_T ≤ c∫_S s² + C₀∫_{S∩B(0,ρ)} s²` when the Christoffel
  bound holds with `c` on `S \ B(0,ρ)` and with `C₀` everywhere (`gd-thm:bound`(a), `info_le_half_integral_gramDens`,
  then the split of the paper's proof of `lem:pc-info`, upper bound).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Matrix Set
open scoped ENNReal

variable {d n : ℕ}

/-- A pointwise Christoffel bound `f(ω)|p(ω)|² ≤ c‖p‖²_f` bounds the design density `k_T f(ω)`. -/
lemma gramDens_le_of_christ [DecidableEq (Freq d)] {x : Fin n → Freq d}
    {f : Freq d → ℝ} (hf : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω) (hS : (specCov volume x f).PosDef)
    (hfe : ∀ ω, f (-ω) = f ω) {ω : Freq d} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a : Freq d → ℂ, Christoffel.wnorm f (Christoffel.trigPoly (Finset.univ.image x) a) ≤ ENNReal.ofReal 1 →
      f ω * ‖Christoffel.trigPoly (Finset.univ.image x) a ω‖ ^ 2 ≤ c * 1) :
    gramDens volume x f ω ≤ c :=
  (ENNReal.ofReal_le_ofReal_iff hc).1
    ((gramDens_le_christDens_of_posDef hf hf0 hS hfe ω).trans (Christoffel.christDens_le_of h))

/-- **Christoffel upper bound for the information** (`lem:pc-facts`(i)–(ii) and the upper bound in the proof of
`lem:pc-info`): with the Christoffel bound `c` on `S \ B(0,ρ)` and `C₀` everywhere,
`tr(Σ⁻¹Σ[sf]Σ⁻¹Σ[sf]) ≤ c∫_S s² + C₀∫_{S∩B(0,ρ)} s²`. -/
theorem trace_specCov_le_split [DecidableEq (Freq d)] {x : Fin n → Freq d}
    {S : Set (Freq d)} (hSm : MeasurableSet S) (hSf : volume S ≠ ⊤)
    {f : Freq d → ℝ} (hf : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω) (hfS : ∀ ω ∉ S, f ω = 0)
    (hSig : (specCov volume x f).PosDef) (hfe : ∀ ω, f (-ω) = f ω)
    {s : Freq d → ℝ} (hsm : Measurable s) {B : ℝ} (hsB : ∀ᵐ ω, |s ω| ≤ B)
    {c C₀ ρ : ℝ} (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (hfar : ∀ ω ∈ S, ρ ≤ ‖ω‖ → ∀ a : Freq d → ℂ,
      Christoffel.wnorm f (Christoffel.trigPoly (Finset.univ.image x) a) ≤ ENNReal.ofReal 1 →
      f ω * ‖Christoffel.trigPoly (Finset.univ.image x) a ω‖ ^ 2 ≤ c * 1)
    (hnear : ∀ ω, ∀ a : Freq d → ℂ,
      Christoffel.wnorm f (Christoffel.trigPoly (Finset.univ.image x) a) ≤ ENNReal.ofReal 1 →
      f ω * ‖Christoffel.trigPoly (Finset.univ.image x) a ω‖ ^ 2 ≤ C₀ * 1) :
    ((specCov volume x f)⁻¹ * specCov volume x (fun ω => s ω * f ω) * (specCov volume x f)⁻¹ *
        specCov volume x (fun ω => s ω * f ω)).trace ≤
      c * (∫ ω in S, s ω ^ 2) + C₀ * ∫ ω in S ∩ {ω | ‖ω‖ < ρ}, s ω ^ 2 := by
  have hB2 : ∀ᵐ ω, ‖s ω ^ 2‖ ≤ B ^ 2 := hsB.mono fun ω hω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hsf : Integrable (fun ω => s ω * f ω) :=
    hf.bdd_mul hsm.aestronglyMeasurable (hsB.mono fun ω hω => by rwa [Real.norm_eq_abs])
  have hssf : Integrable (fun ω => s ω ^ 2 * f ω) :=
    hf.bdd_mul (hsm.pow_const 2).aestronglyMeasurable hB2
  have hI := info_le_half_integral_gramDens (μ := volume) x hf0 hf hsf hssf
  -- integrability of `s² k_T f`
  set A := (specCov volume x f)⁻¹
  have hQb : ∀ ω, ‖∑ j, ∑ k, A j k * Real.cos (inner ℝ ω (x j - x k))‖ ≤ ∑ j, ∑ k, |A j k| := fun ω => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hQm : Measurable fun ω : Freq d => ∑ j, ∑ k, A j k * Real.cos (inner ℝ ω (x j - x k)) := by
    fun_prop
  have hint : Integrable fun ω => s ω ^ 2 * gramDens volume x f ω := by
    have := hssf.mul_bdd hQm.aestronglyMeasurable (Filter.Eventually.of_forall hQb)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [gramDens, A]; ring
  -- the pointwise bound
  set Bn : Set (Freq d) := S ∩ {ω | ‖ω‖ < ρ}
  have hBnm : MeasurableSet Bn := hSm.inter (measurableSet_lt continuous_norm.measurable measurable_const)
  have hS2 : Integrable (S.indicator fun ω => s ω ^ 2) :=
    (integrable_indicator_iff hSm).2 (Measure.integrableOn_of_bounded hSf
      (hsm.pow_const 2).aestronglyMeasurable (ae_restrict_of_ae hB2))
  have hBn2 : Integrable (Bn.indicator fun ω => s ω ^ 2) :=
    (integrable_indicator_iff hBnm).2 (Measure.integrableOn_of_bounded
      (ne_top_of_le_ne_top hSf (measure_mono inter_subset_left))
      (hsm.pow_const 2).aestronglyMeasurable (ae_restrict_of_ae hB2))
  have hpt : ∀ ω, s ω ^ 2 * gramDens volume x f ω ≤
      c * S.indicator (fun ω => s ω ^ 2) ω + C₀ * Bn.indicator (fun ω => s ω ^ 2) ω := by
    intro ω
    have hs2 := sq_nonneg (s ω)
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      by_cases hρ : ρ ≤ ‖ω‖
      · have hk := gramDens_le_of_christ hf hf0 hSig hfe hc (hfar ω hω hρ)
        have hnb : ω ∉ Bn := fun h => absurd h.2 (not_lt.2 hρ)
        rw [indicator_of_notMem hnb, mul_zero, add_zero, mul_comm c]
        exact mul_le_mul_of_nonneg_left hk hs2
      · have hk := gramDens_le_of_christ hf hf0 hSig hfe hC₀ (hnear ω)
        rw [indicator_of_mem (show ω ∈ Bn from ⟨hω, not_le.1 hρ⟩)]
        nlinarith [mul_le_mul_of_nonneg_left hk hs2]
    · have h0 : gramDens volume x f ω = 0 := by simp only [gramDens, hfS ω hω, zero_mul]
      rw [h0, mul_zero, indicator_of_notMem hω, indicator_of_notMem (fun h : ω ∈ Bn => hω h.1)]; simp
  have hmono := integral_mono hint ((hS2.const_mul c).add (hBn2.const_mul C₀)) hpt
  have h2 : ∫ ω, S.indicator (fun ω => s ω ^ 2) ω = ∫ ω in S, s ω ^ 2 := integral_indicator hSm
  have h3 : ∫ ω, Bn.indicator (fun ω => s ω ^ 2) ω = ∫ ω in Bn, s ω ^ 2 := integral_indicator hBnm
  have h1 : ∫ ω, (c * S.indicator (fun ω => s ω ^ 2) ω + C₀ * Bn.indicator (fun ω => s ω ^ 2) ω) =
      c * (∫ ω, S.indicator (fun ω => s ω ^ 2) ω) + C₀ * ∫ ω, Bn.indicator (fun ω => s ω ^ 2) ω := by
    rw [integral_add (hS2.const_mul c) (hBn2.const_mul C₀), integral_const_mul, integral_const_mul]
  have e : ∫ ω, (c * S.indicator (fun ω => s ω ^ 2) ω + C₀ * Bn.indicator (fun ω => s ω ^ 2) ω) =
      c * (∫ ω in S, s ω ^ 2) + C₀ * ∫ ω in Bn, s ω ^ 2 := by
    rw [h1, h2, h3]
  have e2 : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.trace = 2 * ((1 / 2 : ℝ) * M.trace) := fun M => by ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left hI (show (0 : ℝ) ≤ 2 by norm_num)
  refine this.trans ?_
  have hmono' : ∫ ω, s ω ^ 2 * gramDens volume x f ω ≤ c * (∫ ω in S, s ω ^ 2) + C₀ * ∫ ω in Bn, s ω ^ 2 := by
    rw [← e]; exact hmono
  linarith
