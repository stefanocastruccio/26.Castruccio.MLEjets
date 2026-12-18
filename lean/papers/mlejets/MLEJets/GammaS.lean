import Mathlib
import GaussianLean.Lattice.FoldingCells
import GaussianLean.Elementary.ExpLogBounds
import GaussianLean.Matrices.CorrelationLimit

/-!
# Dominated-convergence limits of `thm:gammaS`(b) (Matérn, `ν` unknown)

With `ω = w/h`, `ω_q = (w+2πq)/h` and `ρ_q = |w + 2πq|²` (Euclidean), the Matérn density
`f(ω) ∝ (a₀ + |ω|²)^{-β₀}` gives folding weights proportional to `u_q(h) = (a₀h² + ρ_q)^{-β₀}`, and
* `s_β(w/h) = ∑_q p_q {-log(a₀h² + ρ_q)}`, `p_q = u_q/∑u`,
* `h^{-2}s_a(w/h) = -β₀ ∑_q p_q (a₀h² + ρ_q)^{-1}`.

`gammaS_series_limits` (abstract, any countable index set and any `ρ_q > 0`): if `∑ρ_q^{-β₀}`,
`∑(|log ρ_q| + log(1+ρ_q) + 1)ρ_q^{-β₀}` and `∑ρ_q^{-β₀-1}` converge, then as `h → 0⁺` the three series converge
(dominated convergence for series, Mathlib's `tendsto_tsum_of_dominated_convergence`) and
`s_β(w/h) → Λ₀(w) = ∑(-log ρ_q)ρ_q^{-β₀}/∑ρ_q^{-β₀}` (`= ∑(-2log|w+2πq|)|w+2πq|^{-2β₀}/∑|w+2πq|^{-2β₀}`),
`h^{-2}s_a(w/h) → -β₀σ(w)`, `σ(w) = ∑ρ_q^{-β₀-1}/∑ρ_q^{-β₀}`.

`matern_summable`: the three summability hypotheses hold for `ρ_q = |w+2πq|²`, `q ∈ ℤ^d`, whenever `2β₀ > d`,
`|w|_∞ ≤ π` and `w ≠ 0`. `gammaS_b_limits` combines them: the pointwise limits of the proof of `thm:gammaS`(b) for
every `w ∈ [-π,π]^d \ {0}`.

`gammaS_b_integral`: the integral step (dominated convergence for integrals; the filter `h → 0⁺` case of the
library `GaussianLean.tendsto_integral_mul_of_dominated`): with the pointwise limits a.e. and a square-integrable
dominating function (`|s_β(w/h)| ≤ C(1+|log|w||)` in the paper), `∫ s_β(w/h)² → ∫ Λ₀²` and likewise the cross terms.
The domination bound itself is not formalized here.

`abs_log_le_of_between` is in `GaussianLean.Elementary.ExpLogBounds`, `sup_sq_le_sum_sq` in `GaussianLean.Lattice.FoldingCells`.
-/

namespace GaussianLean

open Real Filter Topology MeasureTheory

section Abstract

variable {Q : Type*} (ρ : Q → ℝ)

/-- **The series limits of `thm:gammaS`(b)** (abstract form). -/
theorem gammaS_series_limits {a₀ β₀ : ℝ} (ha : 0 ≤ a₀) (hβ : 0 < β₀) (hρ : ∀ q, 0 < ρ q)
    (hs1 : Summable fun q => ρ q ^ (-β₀))
    (hs2 : Summable fun q => (|Real.log (ρ q)| + Real.log (1 + ρ q) + 1) * ρ q ^ (-β₀))
    (hs3 : Summable fun q => ρ q ^ (-β₀ - 1)) :
    Tendsto (fun h : ℝ => ∑' q, (a₀ * h ^ 2 + ρ q) ^ (-β₀)) (𝓝[>] 0) (𝓝 (∑' q, ρ q ^ (-β₀))) ∧
    Tendsto (fun h : ℝ => ∑' q, (a₀ * h ^ 2 + ρ q) ^ (-β₀) * (-Real.log (a₀ * h ^ 2 + ρ q))) (𝓝[>] 0)
      (𝓝 (∑' q, ρ q ^ (-β₀) * (-Real.log (ρ q)))) ∧
    Tendsto (fun h : ℝ => ∑' q, (a₀ * h ^ 2 + ρ q) ^ (-β₀) * (a₀ * h ^ 2 + ρ q)⁻¹) (𝓝[>] 0)
      (𝓝 (∑' q, ρ q ^ (-β₀ - 1))) := by
  have hcont : ∀ q, Tendsto (fun h : ℝ => a₀ * h ^ 2 + ρ q) (𝓝[>] 0) (𝓝 (ρ q)) := by
    intro q
    have : Continuous fun h : ℝ => a₀ * h ^ 2 + ρ q := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with h h1 h2
    exact ⟨h1, h2.2.le⟩
  have hbetw : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ q, ρ q ≤ a₀ * h ^ 2 + ρ q ∧ a₀ * h ^ 2 + ρ q ≤ a₀ + ρ q := by
    intro h h0 h1 q
    constructor
    · nlinarith [sq_nonneg h]
    · have : h ^ 2 ≤ 1 := by nlinarith
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_tsum_of_dominated_convergence hs1 (fun q => ?_) ?_
    · exact (hcont q).rpow_const (Or.inl (hρ q).ne')
    · filter_upwards [hev] with h ⟨h0, h1⟩ q
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by linarith [hρ q, (hbetw h h0 h1 q).1]) _)]
      exact rpow_le_rpow_of_nonpos (hρ q) (hbetw h h0 h1 q).1 (by linarith)
  · refine tendsto_tsum_of_dominated_convergence (hs2.mul_left (2 + Real.log (1 + a₀))) (fun q => ?_) ?_
    · exact ((hcont q).rpow_const (Or.inl (hρ q).ne')).mul ((Real.continuousAt_log (hρ q).ne').tendsto.comp
        (hcont q)).neg
    · filter_upwards [hev] with h ⟨h0, h1⟩ q
      obtain ⟨b1, b2⟩ := hbetw h h0 h1 q
      have hx : 0 < a₀ * h ^ 2 + ρ q := lt_of_lt_of_le (hρ q) b1
      have hla := Real.log_nonneg (by linarith : (1:ℝ) ≤ 1 + a₀)
      have hlr := Real.log_nonneg (by linarith [hρ q] : (1:ℝ) ≤ 1 + ρ q)
      have hpow : (a₀ * h ^ 2 + ρ q) ^ (-β₀) ≤ ρ q ^ (-β₀) := rpow_le_rpow_of_nonpos (hρ q) b1 (by linarith)
      have hlog := abs_log_le_of_between (hρ q) ha b1 b2
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg hx.le _)]
      have h0' : 0 ≤ ρ q ^ (-β₀) := rpow_nonneg (hρ q).le _
      calc (a₀ * h ^ 2 + ρ q) ^ (-β₀) * |Real.log (a₀ * h ^ 2 + ρ q)|
          ≤ ρ q ^ (-β₀) * (|Real.log (ρ q)| + Real.log (1 + a₀) + Real.log (1 + ρ q)) := by
            gcongr
        _ ≤ (2 + Real.log (1 + a₀)) * ((|Real.log (ρ q)| + Real.log (1 + ρ q) + 1) * ρ q ^ (-β₀)) := by
            have := abs_nonneg (Real.log (ρ q))
            nlinarith [mul_nonneg h0' this, mul_nonneg h0' hlr, mul_nonneg h0' hla]
  · refine tendsto_tsum_of_dominated_convergence hs3 (fun q => ?_) ?_
    · have e : ρ q ^ (-β₀ - 1) = ρ q ^ (-β₀) * (ρ q)⁻¹ := by
        rw [rpow_sub (hρ q), rpow_one, div_eq_mul_inv]
      rw [e]
      exact ((hcont q).rpow_const (Or.inl (hρ q).ne')).mul ((hcont q).inv₀ (hρ q).ne')
    · filter_upwards [hev] with h ⟨h0, h1⟩ q
      obtain ⟨b1, -⟩ := hbetw h h0 h1 q
      have hx : 0 < a₀ * h ^ 2 + ρ q := lt_of_lt_of_le (hρ q) b1
      have e : (a₀ * h ^ 2 + ρ q) ^ (-β₀) * (a₀ * h ^ 2 + ρ q)⁻¹ = (a₀ * h ^ 2 + ρ q) ^ (-β₀ - 1) := by
        rw [rpow_sub hx, rpow_one, div_eq_mul_inv]
      rw [e, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hx.le _)]
      exact rpow_le_rpow_of_nonpos (hρ q) b1 (by linarith)

/-- **Pointwise limits of the score symbols** (abstract): `s_β → Λ₀` and `h^{-2}s_a → -β₀σ`, provided the
index set is nonempty (so `∑ρ^{-β₀} > 0`). -/
theorem gammaS_symbol_limits [Nonempty Q] {a₀ β₀ : ℝ} (ha : 0 ≤ a₀) (hβ : 0 < β₀) (hρ : ∀ q, 0 < ρ q)
    (hs1 : Summable fun q => ρ q ^ (-β₀))
    (hs2 : Summable fun q => (|Real.log (ρ q)| + Real.log (1 + ρ q) + 1) * ρ q ^ (-β₀))
    (hs3 : Summable fun q => ρ q ^ (-β₀ - 1)) :
    Tendsto (fun h : ℝ => (∑' q, (a₀ * h ^ 2 + ρ q) ^ (-β₀) * (-Real.log (a₀ * h ^ 2 + ρ q))) /
        ∑' q, (a₀ * h ^ 2 + ρ q) ^ (-β₀)) (𝓝[>] 0)
      (𝓝 ((∑' q, ρ q ^ (-β₀) * (-Real.log (ρ q))) / ∑' q, ρ q ^ (-β₀))) ∧
    Tendsto (fun h : ℝ => -β₀ * (∑' q, (a₀ * h ^ 2 + ρ q) ^ (-β₀) * (a₀ * h ^ 2 + ρ q)⁻¹) /
        ∑' q, (a₀ * h ^ 2 + ρ q) ^ (-β₀)) (𝓝[>] 0)
      (𝓝 (-β₀ * (∑' q, ρ q ^ (-β₀ - 1)) / ∑' q, ρ q ^ (-β₀))) := by
  obtain ⟨l1, l2, l3⟩ := gammaS_series_limits ρ ha hβ hρ hs1 hs2 hs3
  have hpos : 0 < ∑' q, ρ q ^ (-β₀) := by
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    exact hs1.tsum_pos (fun q => rpow_nonneg (hρ q).le _) q₀ (rpow_pos_of_pos (hρ q₀) _)
  refine ⟨l2.div l1 hpos.ne', ?_⟩
  exact (l3.const_mul (-β₀)).div l1 hpos.ne'

end Abstract

section Matern

variable {d : ℕ}

/-- `ρ_q(w) = |w + 2πq|²` (Euclidean). -/
noncomputable def rhoE (w : Fin d → ℝ) (q : Fin d → ℤ) : ℝ := ∑ i, (w i + 2 * π * q i) ^ 2

lemma rhoE_eq (w : Fin d → ℝ) (q : Fin d → ℤ) :
    rhoE w q = ∑ i, (w + (2 * π / 1) • intVec q) i ^ 2 := by
  unfold rhoE; simp [intVec, mul_comm]

/-- For `|w|_∞ ≤ π` and `q ≠ 0`: `ρ_q ≥ π²|q|_∞² ≥ π²`. -/
lemma rhoE_ge {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) {q : Fin d → ℤ} (hq : q ≠ 0) :
    (π * ‖intVec q‖) ^ 2 ≤ rhoE w q := by
  obtain ⟨h1, h2, -⟩ := alias_norm_ge (h := 1) one_pos (by simpa using hw) hq
  rw [rhoE_eq]
  have hq1 := one_le_norm_intVec hq
  calc (π * ‖intVec q‖) ^ 2 ≤ ‖w + (2 * π / 1) • intVec q‖ ^ 2 := by
        apply pow_le_pow_left₀ (by have := pi_pos; positivity)
        have : ‖intVec q‖ * (π / 1) ≤ ‖w + (2 * π / 1) • intVec q‖ := le_trans h2 h1
        simpa [mul_comm] using this
    _ ≤ _ := sup_sq_le_sum_sq _

lemma rhoE_pos {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) (q : Fin d → ℤ) : 0 < rhoE w q := by
  by_cases hq : q = 0
  · subst hq
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by by_contra h; push Not at h; exact hw0 (funext h)
    unfold rhoE
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => w j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  · have := rhoE_ge hw hq
    have := one_le_norm_intVec hq
    have : 0 < (π * ‖intVec q‖) ^ 2 := by have := pi_pos; positivity
    linarith

/-- **Summability for the Matérn folding** (`thm:gammaS`(b)): for `2β₀ > d`, `|w|_∞ ≤ π`, `w ≠ 0`, the three series
of `gammaS_series_limits` converge for `ρ_q = |w+2πq|²`. -/
theorem matern_summable {β₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) {w : Fin d → ℝ} (hw : ‖w‖ ≤ π) (hw0 : w ≠ 0) :
    (Summable fun q => rhoE w q ^ (-β₀)) ∧
    (Summable fun q => (|Real.log (rhoE w q)| + Real.log (1 + rhoE w q) + 1) * rhoE w q ^ (-β₀)) ∧
    (Summable fun q => rhoE w q ^ (-β₀ - 1)) := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  set ε := (2 * β₀ - d) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set s := 2 * (β₀ - ε)
  have hs : (d : ℝ) < s := by simp only [s, ε]; linarith
  have hS := summable_norm_intVec_rpow (d := d) hs
  have hpi := pi_gt_three
  -- a general comparison: if `0 ≤ F q ≤ K ‖q‖^{-s}` for `q ≠ 0`, `F` is summable
  have key : ∀ F : (Fin d → ℤ) → ℝ, (∀ q, 0 ≤ F q) → ∀ K : ℝ, (∀ q, q ≠ 0 → F q ≤ K * ‖intVec q‖ ^ (-s)) →
      Summable F := by
    intro F hF0 K hK
    have : Summable fun q : Fin d → ℤ => K * ‖intVec q‖ ^ (-s) + if q = 0 then F 0 else 0 :=
      (hS.mul_left K).add (summable_of_ne_finset_zero (s := {0}) fun q hq => by simp at hq; simp [hq])
    refine Summable.of_nonneg_of_le hF0 (fun q => ?_) this
    by_cases hq : q = 0
    · subst hq
      have : (0 : ℝ) ≤ K * ‖intVec (0 : Fin d → ℤ)‖ ^ (-s) := by
        simp [zero_rpow (by linarith : -s ≠ 0)]
      simp only [ite_true]; linarith
    · simp only [hq, ite_false, add_zero]; exact hK q hq
  -- the basic bound `ρ^{-a} ≤ (π|q|)^{-2a}` for `a ≥ 0`, `q ≠ 0`
  have hbase : ∀ q : Fin d → ℤ, q ≠ 0 → ∀ a : ℝ, 0 ≤ a →
      rhoE w q ^ (-a) ≤ π ^ (-2 * a) * ‖intVec q‖ ^ (-2 * a) := by
    intro q hq a ha
    have h1 := rhoE_ge hw hq
    have hq1 := one_le_norm_intVec hq
    have hp : 0 < (π * ‖intVec q‖) ^ 2 := by have := pi_pos; positivity
    calc rhoE w q ^ (-a) ≤ ((π * ‖intVec q‖) ^ 2) ^ (-a) := rpow_le_rpow_of_nonpos hp h1 (by linarith)
      _ = π ^ (-2 * a) * ‖intVec q‖ ^ (-2 * a) := by
          rw [← rpow_natCast, ← rpow_mul (by have := pi_pos; positivity), mul_rpow pi_pos.le (by linarith)]
          push_cast; ring_nf
  have hpos := rhoE_pos hw hw0
  -- `‖q‖^{-2a} ≤ ‖q‖^{-s}` for `2a ≥ s`
  have hmono : ∀ q : Fin d → ℤ, q ≠ 0 → ∀ a : ℝ, s ≤ 2 * a → ‖intVec q‖ ^ (-2 * a) ≤ ‖intVec q‖ ^ (-s) := by
    intro q hq a ha
    exact rpow_le_rpow_of_exponent_le (one_le_norm_intVec hq) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · refine key _ (fun q => rpow_nonneg (hpos q).le _) (π ^ (-2 * β₀)) fun q hq => ?_
    calc rhoE w q ^ (-β₀) ≤ π ^ (-2 * β₀) * ‖intVec q‖ ^ (-2 * β₀) := hbase q hq β₀ hβ0.le
      _ ≤ π ^ (-2 * β₀) * ‖intVec q‖ ^ (-s) :=
          mul_le_mul_of_nonneg_left (hmono q hq β₀ (by simp only [s]; linarith)) (by positivity)
  · refine key _ (fun q => mul_nonneg (by
        have := Real.log_nonneg (by linarith [hpos q] : (1:ℝ) ≤ 1 + rhoE w q)
        positivity) (rpow_nonneg (hpos q).le _)) ((3 / ε + 1 + Real.log 2) * π ^ (-s)) fun q hq => ?_
    have hr1 : 1 ≤ rhoE w q := by
      have h1 := rhoE_ge hw hq; have := one_le_norm_intVec hq
      have : 1 ≤ (π * ‖intVec q‖) ^ 2 := one_le_pow₀ (by nlinarith)
      linarith
    have hr0 : 0 < rhoE w q := by linarith
    set r := rhoE w q
    have hl0 : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hlog1 : Real.log (1 + r) ≤ Real.log 2 + Real.log r := by
      rw [← Real.log_mul (by norm_num) hr0.ne']; exact Real.log_le_log (by linarith) (by linarith)
    have hlogε : Real.log r ≤ r ^ ε / ε := Real.log_le_rpow_div hr0.le hε0
    have hrε : 1 ≤ r ^ ε := one_le_rpow hr1 hε0.le
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    -- `(|log r| + log(1+r) + 1) ≤ (3/ε + 1 + log 2) r^ε`
    have hA : |Real.log r| + Real.log (1 + r) + 1 ≤ (3 / ε + 1 + Real.log 2) * r ^ ε := by
      rw [abs_of_nonneg hl0]
      have : 2 * Real.log r ≤ 2 * (r ^ ε / ε) := by linarith
      have h3 : 2 * (r ^ ε / ε) ≤ 3 / ε * r ^ ε := by
        have : 0 ≤ r ^ ε / ε := by positivity
        have e : 3 / ε * r ^ ε = 3 * (r ^ ε / ε) := by ring
        rw [e]; linarith
      have h4 : Real.log 2 ≤ Real.log 2 * r ^ ε := by nlinarith
      have e2 : (3 / ε + 1 + Real.log 2) * r ^ ε = 3 / ε * r ^ ε + r ^ ε + Real.log 2 * r ^ ε := by ring
      rw [e2]; linarith
    have hB : r ^ ε * r ^ (-β₀) = r ^ (-(β₀ - ε)) := by rw [← rpow_add hr0]; ring_nf
    calc (|Real.log r| + Real.log (1 + r) + 1) * r ^ (-β₀) ≤ (3 / ε + 1 + Real.log 2) * r ^ ε * r ^ (-β₀) :=
          mul_le_mul_of_nonneg_right hA (rpow_nonneg hr0.le _)
      _ = (3 / ε + 1 + Real.log 2) * r ^ (-(β₀ - ε)) := by rw [mul_assoc, hB]
      _ ≤ (3 / ε + 1 + Real.log 2) * (π ^ (-2 * (β₀ - ε)) * ‖intVec q‖ ^ (-2 * (β₀ - ε))) := by
          gcongr; exact hbase q hq _ (by linarith)
      _ = (3 / ε + 1 + Real.log 2) * π ^ (-s) * ‖intVec q‖ ^ (-s) := by
          simp only [s]; ring_nf
  · refine key _ (fun q => rpow_nonneg (hpos q).le _) (π ^ (-2 * (β₀ + 1))) fun q hq => ?_
    calc rhoE w q ^ (-β₀ - 1) = rhoE w q ^ (-(β₀ + 1)) := by ring_nf
      _ ≤ π ^ (-2 * (β₀ + 1)) * ‖intVec q‖ ^ (-2 * (β₀ + 1)) := hbase q hq _ (by linarith)
      _ ≤ π ^ (-2 * (β₀ + 1)) * ‖intVec q‖ ^ (-s) :=
          mul_le_mul_of_nonneg_left (hmono q hq _ (by simp only [s]; linarith)) (by positivity)

/-- **`thm:gammaS`(b), limits** (class 1): for the Matérn family with `2β₀ > d`, `a₀ ≥ 0`, every
`w ∈ [-π,π]^d \ {0}`: `s_β(w/h) → Λ₀(w)` and `h^{-2}s_a(w/h) → -β₀σ(w)` as `h → 0⁺`. -/
theorem gammaS_b_limits {β₀ a₀ : ℝ} (hβ : (d : ℝ) < 2 * β₀) (ha : 0 ≤ a₀) {w : Fin d → ℝ} (hw : ‖w‖ ≤ π)
    (hw0 : w ≠ 0) :
    Tendsto (fun h : ℝ => (∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (-Real.log (a₀ * h ^ 2 + rhoE w q))) /
        ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀)) (𝓝[>] 0)
      (𝓝 ((∑' q, rhoE w q ^ (-β₀) * (-Real.log (rhoE w q))) / ∑' q, rhoE w q ^ (-β₀))) ∧
    Tendsto (fun h : ℝ => -β₀ * (∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀) * (a₀ * h ^ 2 + rhoE w q)⁻¹) /
        ∑' q, (a₀ * h ^ 2 + rhoE w q) ^ (-β₀)) (𝓝[>] 0)
      (𝓝 (-β₀ * (∑' q, rhoE w q ^ (-β₀ - 1)) / ∑' q, rhoE w q ^ (-β₀))) := by
  have hβ0 : 0 < β₀ := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨s1, s2, s3⟩ := matern_summable hβ hw hw0
  exact gammaS_symbol_limits (rhoE w) ha hβ0 (rhoE_pos hw hw0) s1 s2 s3

end Matern

/-- **`thm:gammaS`(b), integral step** (dominated convergence): if `F_h → F` and `G_h → G` a.e. on a set of finite
measure (`[-π,π)^d`) as `h → 0⁺`, with `|F_h|, |G_h| ≤ D` eventually and `D²` integrable, then
`∫ F_h G_h → ∫ F G` (`F, G ∈ {1, Λ₀, -β₀σ}`: the entries of the normalized Gram matrix). -/
theorem gammaS_b_integral {α : Type*} [MeasurableSpace α] (μ : Measure α) {F G : ℝ → α → ℝ} {F₀ G₀ D : α → ℝ}
    (hFm : ∀ᶠ h in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F h) μ)
    (hGm : ∀ᶠ h in 𝓝[>] (0:ℝ), AEStronglyMeasurable (G h) μ)
    (hF : ∀ᵐ w ∂μ, Tendsto (fun h => F h w) (𝓝[>] 0) (𝓝 (F₀ w)))
    (hG : ∀ᵐ w ∂μ, Tendsto (fun h => G h w) (𝓝[>] 0) (𝓝 (G₀ w)))
    (hFD : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ w, |F h w| ≤ D w) (hGD : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ w, |G h w| ≤ D w)
    (hD : Integrable (fun w => D w ^ 2) μ) :
    Tendsto (fun h => ∫ w, F h w * G h w ∂μ) (𝓝[>] 0) (𝓝 (∫ w, F₀ w * G₀ w ∂μ)) :=
  tendsto_integral_mul_of_dominated hFm hGm hF hG (hFD.mono fun _ h => Eventually.of_forall h)
    (hGD.mono fun _ h => Eventually.of_forall h) hD

end GaussianLean
