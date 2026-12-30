import Mathlib
import GaussianLean.Lattice.Bathtub
import GaussianLean.Traces.RestrictedNormTruncation

/-!
# Bounds for compressions through the density of the spectral measure (`lem:gdhs`(b)–(d))

The spectral measure of the design is `μ_T = D λ` (`λ` Lebesgue measure, `D = k f₀`, the Christoffel function times the
true density). `gd-lem:christ` (Landau's theorem, not formalized: class N) supplies the density bounds `D ≤ C₀` and
`D ≤ c₀ = 2|D|(2π)^{-d}` on `{|ω| ≥ ρ}`; `gd-lem:bessel`(a) gives `μ_T(ℝ^d) = n`. From these hypotheses:

* `gdhs_b`: `∫_{|ω|≤A} |g| dμ_T ≤ C₀ λ(B(0,A)) sup_{|ω|≤A}|g|` and `∫_{|ω|>A} g² dμ_T ≤ C₀ ∫_{|ω|>A} g²`;
* `gdhs_c`: `∫ |g| dμ_T ≤ C₀ ∫_{|ω|<ρ} |g| + c₀ sup{∫_E |g| : E ⊆ {|ω| ≥ ρ}, |E| ≤ n/c₀}` (bathtub; the paper's `V_n` is
  `2n/c₀ ≥ n/c₀`, and the supremum is monotone in the volume bound, `bathtubSup_mono`);
* `gdhs_d_ball`: for radial nonincreasing `a`, `∫ a dμ_T ≤ C ∫_{|ω| ≤ n^{1/d}} a` with `C = max(C₀, 1/λ(B(0,1)))`.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **`lem:gdhs`(b)**: if `μ_T = D μ` with `D ≤ C₀`, then for every `A ≥ 0`:
`∫_{|ω|≤A} |g| dμ_T ≤ C₀ μ(B(0,1)) A^d M` when `|g| ≤ M` on `{|ω| ≤ A}`, and
`∫_{|ω|>A} g² dμ_T ≤ C₀ ∫_{|ω|>A} g² dμ` (any `ℝ≥0∞`-valued `G = |g|`, `g²`). -/
theorem gdhs_b (D G : E → ℝ≥0∞) (hD : Measurable D) (hG : Measurable G) (C₀ M : ℝ≥0∞) (hDC : ∀ x, D x ≤ C₀)
    {A : ℝ} (hA : 0 ≤ A) (hGM : ∀ x ∈ closedBall (0 : E) A, G x ≤ M) :
    ∫⁻ x in closedBall (0 : E) A, G x ∂(μ.withDensity D) ≤
        C₀ * (ENNReal.ofReal (A ^ Module.finrank ℝ E) * μ (closedBall (0 : E) 1)) * M ∧
      ∫⁻ x in {x : E | A < ‖x‖}, G x ∂(μ.withDensity D) ≤ C₀ * ∫⁻ x in {x : E | A < ‖x‖}, G x ∂μ := by
  constructor
  · calc ∫⁻ x in closedBall (0 : E) A, G x ∂(μ.withDensity D) ≤ C₀ * ∫⁻ x in closedBall (0 : E) A, G x ∂μ :=
          tr_sigma_a_measure μ D G hD hG C₀ hDC _ measurableSet_closedBall
      _ ≤ C₀ * ∫⁻ _ in closedBall (0 : E) A, M ∂μ := by
          gcongr C₀ * ?_; exact setLIntegral_mono measurable_const hGM
      _ = C₀ * (ENNReal.ofReal (A ^ Module.finrank ℝ E) * μ (closedBall (0 : E) 1)) * M := by
          rw [setLIntegral_const, Measure.addHaar_closedBall' μ _ hA]; ring
  · exact tr_sigma_a_measure μ D G hD hG C₀ hDC _ (measurableSet_lt measurable_const measurable_norm)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The bathtub supremum is monotone in the volume bound. -/
lemma bathtubSup_mono {B : Set E} {a : E → ℝ≥0∞} {V V' : ℝ≥0∞} (hV : V ≤ V') :
    bathtubSup μ B a V ≤ bathtubSup μ B a V' :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun h => ⟨h.trans hV, le_rfl⟩

/-- **`lem:gdhs`(c)**: if `μ_T = D μ` with `D ≤ C₀`, `D ≤ c₀` on `{|ω| ≥ ρ}` (`0 < c₀ < ∞`) and `μ_T(E) ≤ n`, then
`∫ G dμ_T ≤ C₀ ∫_{|ω|<ρ} G + c₀ sup{∫_{E'} G : E' ⊆ {|ω| ≥ ρ}, |E'| ≤ V}` for every `V ≥ n/c₀` (the same with `g²`). -/
theorem gdhs_c [Nontrivial E] (D G : E → ℝ≥0∞) (hD : Measurable D) (hG : Measurable G) (C₀ c₀ n V : ℝ≥0∞)
    (hc0 : c₀ ≠ 0) (hc0' : c₀ ≠ ∞) (hn : n ≠ ∞) (hDC : ∀ x, D x ≤ C₀) {ρ : ℝ}
    (hDc : ∀ x, ρ ≤ ‖x‖ → D x ≤ c₀) (hmass : ∫⁻ x, D x ∂μ ≤ n) (hV : n / c₀ ≤ V) :
    ∫⁻ x, G x ∂(μ.withDensity D) ≤
      C₀ * ∫⁻ x in {x : E | ‖x‖ < ρ}, G x ∂μ + c₀ * bathtubSup μ {x : E | ρ ≤ ‖x‖} G V := by
  have hS : MeasurableSet {x : E | ‖x‖ < ρ} := measurableSet_lt measurable_norm measurable_const
  have hT : MeasurableSet {x : E | ρ ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have hcompl : {x : E | ‖x‖ < ρ}ᶜ = {x : E | ρ ≤ ‖x‖} := by ext x; simp
  rw [← lintegral_add_compl _ hS, hcompl]
  refine add_le_add (tr_sigma_a_measure μ D G hD hG C₀ hDC _ hS) ?_
  rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hD hG hT]
  have hb := bathtub μ hT (a := G) (g := D) hG hD hc0 hc0' hn (fun x hx => hDc x hx)
    ((setLIntegral_le_lintegral _ _).trans hmass)
  calc ∫⁻ x in {x : E | ρ ≤ ‖x‖}, (D * G) x ∂μ = ∫⁻ x in {x : E | ρ ≤ ‖x‖}, G x * D x ∂μ := by
        congr 1; funext x; simp [mul_comm]
    _ ≤ c₀ * bathtubSup μ {x : E | ρ ≤ ‖x‖} G (n / c₀) := hb
    _ ≤ c₀ * bathtubSup μ {x : E | ρ ≤ ‖x‖} G V := by gcongr; exact bathtubSup_mono μ hV

/-- **`lem:gdhs`(d), first claim**: if `μ_T = D μ` with `D ≤ C₀` and `μ_T(E) ≤ n` (`n > 0`), then for every radial
nonincreasing `a = φ(|ω|)`, `∫ a dμ_T ≤ C ∫_{|ω| < n^{1/d}} a` with `C = max(C₀, 1/μ(B(0,1)))`. -/
theorem gdhs_d_ball [Nontrivial E] (D : E → ℝ≥0∞) (hD : Measurable D) {φ : ℝ → ℝ≥0∞} (hφ : Antitone φ)
    (C₀ : ℝ≥0∞) (hC₀ : C₀ ≠ ∞) {n : ℝ} (hn : 0 < n) (hDC : ∀ x, D x ≤ C₀)
    (hmass : ∫⁻ x, D x ∂μ ≤ ENNReal.ofReal n) :
    ∫⁻ x, φ ‖x‖ ∂(μ.withDensity D) ≤
      max C₀ (μ (ball (0 : E) 1))⁻¹ * ∫⁻ x in ball (0 : E) (n ^ ((Module.finrank ℝ E : ℝ)⁻¹)), φ ‖x‖ ∂μ := by
  set c := max C₀ (μ (ball (0 : E) 1))⁻¹
  set d := Module.finrank ℝ E
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  have hB0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBfin : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hc0 : c ≠ 0 := by
    have : (μ (ball (0 : E) 1))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hBfin
    exact (lt_of_lt_of_le (pos_iff_ne_zero.2 this) (le_max_right _ _)).ne'
  have hc0' : c ≠ ∞ := max_ne_top hC₀ (ENNReal.inv_ne_top.2 hB0)
  obtain ⟨r, hr0, hr⟩ := exists_ball_measure_eq μ (V := ENNReal.ofReal n / c) (ENNReal.div_ne_top ENNReal.ofReal_ne_top hc0)
  have hrad := (bathtub_radial μ hφ (g := D) hD hc0 hc0' ENNReal.ofReal_ne_top
    (fun x => (hDC x).trans (le_max_left _ _)) hmass hr).2
  have hm : Measurable fun x : E => φ ‖x‖ := hφ.measurable.comp measurable_norm
  calc ∫⁻ x, φ ‖x‖ ∂(μ.withDensity D) = ∫⁻ x, (D * (fun x : E => φ ‖x‖)) x ∂μ :=
        lintegral_withDensity_eq_lintegral_mul _ hD hm
    _ = ∫⁻ x, φ ‖x‖ * D x ∂μ := by congr 1; funext x; simp only [Pi.mul_apply]; rw [mul_comm]
    _ ≤ c * ∫⁻ x in ball (0 : E) r, φ ‖x‖ ∂μ := hrad
    _ ≤ c * ∫⁻ x in ball (0 : E) (n ^ ((d : ℝ)⁻¹)), φ ‖x‖ ∂μ := by
        gcongr c * ?_
        refine lintegral_mono_set (ball_subset_ball ?_)
        -- `μ(B(0,r)) = n/c ≤ n μ(B(0,1)) = μ(B(0, n^{1/d}))`
        by_contra hlt
        push Not at hlt
        have h1 : μ (ball (0 : E) (n ^ ((d : ℝ)⁻¹))) < μ (ball (0 : E) r) := by
          rw [Measure.addHaar_ball μ _ (by positivity), Measure.addHaar_ball μ _ hr0]
          refine ENNReal.mul_lt_mul_left hB0 hBfin ?_
          refine (ENNReal.ofReal_lt_ofReal_iff (pow_pos (lt_trans (Real.rpow_pos_of_pos hn _) hlt) _)).2 ?_
          exact pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn.le _) hd
        have h2 : μ (ball (0 : E) (n ^ ((d : ℝ)⁻¹))) = ENNReal.ofReal n * μ (ball (0 : E) 1) := by
          rw [Measure.addHaar_ball μ _ (by positivity), Real.rpow_inv_natCast_pow hn.le hd]
        have h3 : ENNReal.ofReal n / c ≤ ENNReal.ofReal n * μ (ball (0 : E) 1) := by
          rw [ENNReal.div_le_iff hc0 hc0']
          calc ENNReal.ofReal n = ENNReal.ofReal n * μ (ball (0 : E) 1) * (μ (ball (0 : E) 1))⁻¹ := by
                rw [mul_assoc, ENNReal.mul_inv_cancel hB0 hBfin, mul_one]
            _ ≤ ENNReal.ofReal n * μ (ball (0 : E) 1) * c := by gcongr; exact le_max_right _ _
        rw [h2, hr] at h1
        exact absurd h3 (not_le.2 h1)

end GaussianLean
