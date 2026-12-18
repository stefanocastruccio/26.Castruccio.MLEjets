import Mathlib
import MLEJets.BracketsPointwise
import GaussianLean.Lattice.FoldingCells
import GaussianLean.Lattice.Folding
import GaussianLean.Lattice.FoldedSeries
import GaussianLean.Traces.GramLoewner

/-!
# Brackets for the far region (`lem:far-brackets`): the three parts

Brackets `f^±_Q = f_{p_Q} exp{±a(1+log(1+|ω|))}`, `a = C₄ρ`.

* (i) `hasFDerivAt_log_one_add_norm`, `far_brackets_i_grad`: `|∇ log f^±_Q| ≤ (C + a) w₁` off the origin when
  `|∇ log f_{p_Q}| ≤ C w₁` (Euclidean norm, any real inner product space); `far_brackets_i_pointwise`: `f⁻ ≤ f_p ≤ f⁺`
  from the log-score bounds; `far_brackets_i_matrix`: `Σ⁻_Q ≤ Σ_p ≤ Σ⁺_Q` for every design.
* (ii) `fold_weight_le`: for any `g` with `c(1+|η|_∞)^{-s} ≤ g ≤ C(1+|η|_∞)^{-s}`, `s > d`, the folded density of
  `g e^{b(1+log(1+|η|_∞))}` is at most `e^{b(1 + log(1+2π) + D + log(1/h))}` times `g_h`, on all of `ℝ^d`, with `D`
  explicit; `far_brackets_ii`: `f⁺_{Q,h} ≤ e^{C'ρL} f⁻_{Q,h}` and `|log f⁺_{Q,h} - log f_{p_Q,h}| ≤ C'ρL`
  (`L = log(1/h) ≥ 1`). On grids the brackets are taken with `|ω|_∞` (the paper uses `|ω|`; since
  `1 + log(1+|ω|) ≤ (1 + ½log d)(1 + log(1+|ω|_∞))`, the Euclidean log-score bound gives the sup-norm one with
  `C₄` multiplied by `1 + ½ log d`, so this is the same construction up to the constant).
* (iii) `far_brackets_iii_tail`: `n ∫_{|ω|>A} f⁺ ≤ K n^{1-C₂(s-d)}` by polar coordinates, `A = n^{C₂}`;
  `far_brackets_iii_form`: the quadratic-form chain `Σ[f⁺] ≤ e^{δ/2}Σ[f⁻] + Σ[f⁺1_{|ω|>A}] ≤ e^δ Σ[f⁻]`;
  `far_brackets_iii`: the assembled statement `Σ[f⁺_Q] ≤ e^{C'ρ log n} Σ[f⁻_Q]` for large `n`, from the named hypothesis
  `λ_min(Σ[f⁻_Q]) ≥ n^{-C_λ}` (`lem:gdsigma`, Wendland Thm 12.3); `far_brackets_iii_deltaPrime`: `δ'_n ≤ 3C₄ρ log n`.

General steps moved to the library: `hasFDerivAt_log_one_add_norm` (`GaussianLean.Elementary.ExpLogBounds`) and
`exists_rep_cell`, `foldSum_le_of_cell`, `le_foldMajorant_all` (`GaussianLean.Lattice.FoldingCells`).
-/

namespace GaussianLean

open Real Finset Filter Topology MeasureTheory Matrix

/-! ## (i) -/

/-- **`lem:far-brackets`(i), gradient**: if `f > 0` and `log f` has derivative of norm `≤ C w₁(ω)` at `ω ≠ 0`, then
`log f^± = log f ± a(1+log(1+|ω|))` has derivative of norm `≤ (C + |a|) w₁(ω)`. With `a = C₄ρ ≤ C₄` the constant is
independent of `Q`. -/
theorem far_brackets_i_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}
    (hf : ∀ x, 0 < f x) {ω : E} (hω : ω ≠ 0) {L : E →L[ℝ] ℝ} (hL : HasFDerivAt (fun x => Real.log (f x)) L ω)
    {C : ℝ} (hLC : ‖L‖ ≤ C * (1 + ‖ω‖)⁻¹) (a : ℝ) :
    ∃ D : E →L[ℝ] ℝ, HasFDerivAt (fun x => Real.log (f x * exp (a * (1 + Real.log (1 + ‖x‖))))) D ω ∧
      ‖D‖ ≤ (C + |a|) * (1 + ‖ω‖)⁻¹ := by
  obtain ⟨D₀, hD₀, hD₀n⟩ := hasFDerivAt_log_one_add_norm hω
  have heq : (fun x => Real.log (f x * exp (a * (1 + Real.log (1 + ‖x‖))))) =
      fun x => Real.log (f x) + a * (1 + Real.log (1 + ‖x‖)) := by
    funext x; rw [Real.log_mul (hf x).ne' (exp_pos _).ne', Real.log_exp]
  refine ⟨L + a • D₀, ?_, ?_⟩
  · rw [heq]
    exact hL.add ((hD₀.const_add 1).const_mul a)
  · calc ‖L + a • D₀‖ ≤ ‖L‖ + ‖a • D₀‖ := norm_add_le _ _
      _ = ‖L‖ + |a| * ‖D₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C * (1 + ‖ω‖)⁻¹ + |a| * (1 + ‖ω‖)⁻¹ := by gcongr
      _ = (C + |a|) * (1 + ‖ω‖)⁻¹ := by ring

/-- **`lem:far-brackets`(i), pointwise order**: if, for fixed `ω`, `p ↦ log f_p(ω)` is differentiable on the convex
`U ∋ p, p_Q` with every partial derivative bounded by the log-score bound `M(1+log(1+|ω|))`, and `|p - p_Q|_∞ ≤ ρ/2`,
then `f⁻_Q(ω) ≤ f_p(ω) ≤ f⁺_Q(ω)` with `C₄ = qM/2`. -/
theorem far_brackets_i_pointwise {q : ℕ} {E : Type*} [NormedAddCommGroup E] (f : (Fin q → ℝ) → E → ℝ)
    (hf : ∀ p x, 0 < f p x) {U : Set (Fin q → ℝ)} (hU : Convex ℝ U)
    {F' : E → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ}
    (hF : ∀ ω, ∀ x ∈ U, HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω x) U x) {M : ℝ} (hM : 0 ≤ M)
    (hscore : ∀ ω, ∀ x ∈ U, ∀ a, |F' ω x (Pi.single a 1)| ≤ M * (1 + Real.log (1 + ‖ω‖)))
    {p pQ : Fin q → ℝ} (hp : p ∈ U) (hpQ : pQ ∈ U) {ρ : ℝ} (hρ : ‖p - pQ‖ ≤ ρ / 2) (ω : E) :
    f pQ ω * exp (-(q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)))) ≤ f p ω ∧
    f p ω ≤ f pQ ω * exp (q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖))) := by
  have hX : 0 ≤ 1 + Real.log (1 + ‖ω‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg ω] : (1:ℝ) ≤ 1 + ‖ω‖); linarith
  have h := abs_sub_le_of_partial_bound hU (hF ω) (mul_nonneg hM hX) (hscore ω) hp hpQ hρ
  have e : q * (M * (1 + Real.log (1 + ‖ω‖))) / 2 * ρ = q * M / 2 * ρ * (1 + Real.log (1 + ‖ω‖)) := by ring
  rw [e] at h
  exact bracket_of_abs_log_sub_le (hf p ω) (hf pQ ω) h

/-- **`lem:far-brackets`(i), matrix order**: `f⁻ ≤ f_p ≤ f⁺` pointwise (integrable) gives `Σ⁻_Q ≤ Σ_p ≤ Σ⁺_Q` for
every design (covariance matrices `covMat` of `R1AnalysisGram`). -/
theorem far_brackets_i_matrix {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E) (B : E →L[ℝ] F →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] (t : ι → F) {fm fp fpl : E → ℝ} (hm : Integrable fm μ) (hp : Integrable fp μ)
    (hpl : Integrable fpl μ) (h1 : ∀ ω, fm ω ≤ fp ω) (h2 : ∀ ω, fp ω ≤ fpl ω) :
    (covMat μ B t fp - covMat μ B t fm).PosSemidef ∧ (covMat μ B t fpl - covMat μ B t fp).PosSemidef :=
  ⟨covMat_loewner_of_le μ B t hm hp h1, covMat_loewner_of_le μ B t hp hpl h2⟩

/-! ## (ii) Grids -/

variable {d : ℕ}

/-- The bracket weight `X(η) = 1 + log(1+|η|_∞)`. -/
noncomputable def brX (η : Fin d → ℝ) : ℝ := 1 + Real.log (1 + ‖η‖)

lemma brX_nonneg (η : Fin d → ℝ) : 0 ≤ brX η := by
  unfold brX; have := Real.log_nonneg (by linarith [norm_nonneg η] : (1:ℝ) ≤ 1 + ‖η‖); linarith

/-- The constant `D = C π^{-s} (1+π)^s K_S / c` of the folding step, `K_S` the bound of `foldS_series`. -/
noncomputable def foldBrD (c C s η₀ ε₀ : ℝ) (d : ℕ) : ℝ :=
  C * π ^ (-s) * (1 + π) ^ s * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
    ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η₀ - 2 * ε₀))) / c

lemma tsum_intVec_rpow_nonneg (r : ℝ) : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ r :=
  tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _

lemma foldBrD_nonneg {c C s η₀ ε₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) : 0 ≤ foldBrD c C s η₀ ε₀ d := by
  unfold foldBrD
  have := tsum_intVec_rpow_nonneg (d := d) (-(s - η₀ - 2 * ε₀))
  have : 0 ≤ C * π ^ (-s) * (1 + π) ^ s := by have := pi_pos; positivity
  positivity

/-- **Folding a bracket weight** (`lem:far-brackets`(ii), proof): let `c(1+|η|_∞)^{-s} ≤ g(η) ≤ C(1+|η|_∞)^{-s}`
(`0 < c`), `0 ≤ b ≤ η₀`, `ε₀ > 0`, `d < s - η₀ - 2ε₀`, `0 < h ≤ 1`. Then everywhere on `ℝ^d`,
`(g e^{bX})_h ≤ exp{b(1 + log(1+2π) + D + log(1/h))} g_h`, with `D = foldBrD c C s η₀ ε₀ d` independent of `b`, `h`. -/
theorem fold_weight_le {g : (Fin d → ℝ) → ℝ} {c C s η₀ ε₀ b h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ g η) (hhi : ∀ η, g η ≤ C * (1 + ‖η‖) ^ (-s))
    (hb : 0 ≤ b) (hbη : b ≤ η₀) (hε₀ : 0 < ε₀) (hs : (d : ℝ) < s - η₀ - 2 * ε₀) (hh : 0 < h) (hh1 : h ≤ 1)
    (ω : Fin d → ℝ) :
    foldSum h (fun η => g η * exp (b * brX η)) ω ≤
      exp (b * (1 + Real.log (1 + 2 * π) + foldBrD c C s η₀ ε₀ d + Real.log (1 / h))) * foldSum h g ω := by
  refine foldSum_le_of_cell hh (fun ω hω => ?_) ω
  have hη₀ : 0 ≤ η₀ := hb.trans hbη
  have hs' : (d : ℝ) < s := by linarith
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs'
  have hg0 : ∀ η, 0 ≤ g η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by
    have := (hg0 0).trans (hhi 0); simp at this; linarith
  set ωq : (Fin d → ℤ) → (Fin d → ℝ) := fun q => ω + (2 * π / h) • intVec q
  set φ : (Fin d → ℤ) → ℝ := fun q => Real.log (2 + ‖intVec q‖) ^ 2 * (2 + ‖intVec q‖) ^ b * ‖intVec q‖ ^ (-s)
  obtain ⟨hφs, hφle⟩ := foldS_series (d := d) hε₀ hb hbη hs
  set KS := 3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 * ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η₀ - 2 * ε₀))
  have hgs : Summable fun q => g (ωq q) :=
    Summable.of_nonneg_of_le (fun q => hg0 _) (le_foldMajorant_all hs0 hC hh hhi hω) (summable_foldMajorant hs')
  set M := exp b * ((1 + 2 * π) / h) ^ b
  set P := C * π ^ (-s) * h ^ s
  have hM : 0 ≤ M := by positivity
  have hP : 0 ≤ P := by positivity
  -- term bound
  have hterm : ∀ q, g (ωq q) * exp (b * brX (ωq q)) ≤ M * (g (ωq q) + b * P * φ q) := by
    intro q
    have hnq := norm_nonneg (intVec q)
    -- `1 + |ω_q| ≤ (1+2π)(1+|q|)/h`
    have hal : 1 + ‖ωq q‖ ≤ (1 + 2 * π) / h * (1 + ‖intVec q‖) := by
      have h1 : ‖ωq q‖ ≤ ‖ω‖ + 2 * π / h * ‖intVec q‖ := by
        calc ‖ωq q‖ ≤ ‖ω‖ + ‖(2 * π / h) • intVec q‖ := norm_add_le _ _
          _ = ‖ω‖ + 2 * π / h * ‖intVec q‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h2 : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
      have e : (1 + 2 * π) / h * (1 + ‖intVec q‖) = (1 / h) * (1 + ‖intVec q‖) + 2 * π / h * (1 + ‖intVec q‖) := by
        field_simp
      have e2 : π / h = (1 / h) * π := by field_simp
      rw [e2] at hω
      have : 2 * π / h * ‖intVec q‖ + 1 / h * π ≤ 2 * π / h * (1 + ‖intVec q‖) := by
        have : 1 / h * π ≤ 2 * π / h := by rw [div_mul_eq_mul_div, one_mul]; gcongr; linarith [pi_pos]
        nlinarith
      nlinarith [pi_pos]
    have hw : exp (b * brX (ωq q)) ≤ M * (1 + ‖intVec q‖) ^ b := by
      unfold brX
      rw [exp_mul_one_add_log b _ (norm_nonneg _)]
      calc exp b * (1 + ‖ωq q‖) ^ b ≤ exp b * ((1 + 2 * π) / h * (1 + ‖intVec q‖)) ^ b := by
            gcongr
        _ = M * (1 + ‖intVec q‖) ^ b := by
            rw [mul_rpow (by positivity) (by positivity)]; simp only [M]; ring
    -- `(1+|q|)^b g(ω_q) ≤ g(ω_q) + b P φ_q`
    have hwt : (1 + ‖intVec q‖) ^ b * g (ωq q) ≤ g (ωq q) + b * P * φ q := by
      by_cases hq : q = 0
      · subst hq
        have : φ 0 = 0 := by simp [φ, zero_rpow (neg_ne_zero.2 hs0.ne')]
        simp [this]
      · have hq1 := one_le_norm_intVec hq
        obtain ⟨ha1, ha2, -⟩ := alias_norm_ge hh hω hq
        have hgq : g (ωq q) ≤ P * ‖intVec q‖ ^ (-s) := by
          have hpos : 0 < ‖intVec q‖ * (π / h) := by have := div_pos pi_pos hh; positivity
          calc g (ωq q) ≤ C * (1 + ‖ωq q‖) ^ (-s) := hhi _
            _ ≤ C * (‖intVec q‖ * (π / h)) ^ (-s) := by
                refine mul_le_mul_of_nonneg_left ?_ hC
                exact rpow_le_rpow_of_nonpos hpos (by simp only [ωq] at ha1 ⊢; linarith) (by linarith)
            _ = P * ‖intVec q‖ ^ (-s) := by
                simp only [P]
                rw [mul_rpow (by positivity) (by positivity), div_rpow pi_pos.le hh.le, rpow_neg hh.le]
                field_simp
        have hsub := one_add_rpow_sub_one_le hb hnq
        have hl0 : 0 ≤ Real.log (1 + ‖intVec q‖) := Real.log_nonneg (by linarith)
        have hl1 : Real.log (1 + ‖intVec q‖) ≤ Real.log (2 + ‖intVec q‖) ^ 2 := by
          have h3 : 1 ≤ Real.log (2 + ‖intVec q‖) := by
            rw [Real.le_log_iff_exp_le (by linarith)]
            have := exp_one_lt_d9; linarith
          calc Real.log (1 + ‖intVec q‖) ≤ Real.log (2 + ‖intVec q‖) := Real.log_le_log (by linarith) (by linarith)
            _ ≤ Real.log (2 + ‖intVec q‖) ^ 2 := by nlinarith
        have hr1 : (1 + ‖intVec q‖) ^ b ≤ (2 + ‖intVec q‖) ^ b := rpow_le_rpow (by linarith) (by linarith) hb
        have hgq0 := hg0 (ωq q)
        have hA : 0 ≤ (1 + ‖intVec q‖) ^ b - 1 := by
          have := one_le_rpow (by linarith : (1:ℝ) ≤ 1 + ‖intVec q‖) hb; linarith
        calc (1 + ‖intVec q‖) ^ b * g (ωq q) = g (ωq q) + ((1 + ‖intVec q‖) ^ b - 1) * g (ωq q) := by ring
          _ ≤ g (ωq q) + (b * Real.log (1 + ‖intVec q‖) * (1 + ‖intVec q‖) ^ b) * (P * ‖intVec q‖ ^ (-s)) := by
              gcongr
          _ ≤ g (ωq q) + (b * Real.log (2 + ‖intVec q‖) ^ 2 * (2 + ‖intVec q‖) ^ b) * (P * ‖intVec q‖ ^ (-s)) := by
              have := rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + ‖intVec q‖) b
              have := rpow_nonneg hnq (-s)
              gcongr
          _ = g (ωq q) + b * P * φ q := by simp only [φ]; ring
    calc g (ωq q) * exp (b * brX (ωq q)) ≤ g (ωq q) * (M * (1 + ‖intVec q‖) ^ b) :=
          mul_le_mul_of_nonneg_left hw (hg0 _)
      _ = M * ((1 + ‖intVec q‖) ^ b * g (ωq q)) := by ring
      _ ≤ M * (g (ωq q) + b * P * φ q) := mul_le_mul_of_nonneg_left hwt hM
  have hmaj : Summable fun q => M * (g (ωq q) + b * P * φ q) := (hgs.add (hφs.mul_left (b * P))).mul_left M
  have hT0 : ∀ q, 0 ≤ g (ωq q) * exp (b * brX (ωq q)) := fun q => mul_nonneg (hg0 _) (exp_pos _).le
  -- lower bound for `g_h`
  have hgh : c * (1 + π) ^ (-s) * h ^ s ≤ foldSum h g ω := by
    have h0 : g ω ≤ foldSum h g ω := by
      have := hgs.le_tsum 0 (fun q _ => hg0 _)
      simpa [ωq, foldSum] using this
    have h1 : c * (1 + π) ^ (-s) * h ^ s ≤ g ω := by
      refine le_trans ?_ (hlo ω)
      have hb1 : h * (1 + ‖ω‖) ≤ 1 + π := by
        have : h * ‖ω‖ ≤ π := by rw [le_div_iff₀ hh] at hω; linarith
        nlinarith
      have : (1 + π) ^ (-s) * h ^ s ≤ (1 + ‖ω‖) ^ (-s) := by
        rw [rpow_neg (by positivity), rpow_neg (by positivity), ← div_eq_inv_mul, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_rpow hh.le (by positivity)]
        exact rpow_le_rpow (by positivity) hb1 hs0.le
      calc c * (1 + π) ^ (-s) * h ^ s = c * ((1 + π) ^ (-s) * h ^ s) := by ring
        _ ≤ c * (1 + ‖ω‖) ^ (-s) := by gcongr
    linarith
  have hKS : ∑' q, φ q ≤ KS := hφle
  have hD : P * KS ≤ foldBrD c C s η₀ ε₀ d * foldSum h g ω := by
    unfold foldBrD
    have hc1 : 0 < c * (1 + π) ^ (-s) := by positivity
    have hhs : h ^ s ≤ (1 + π) ^ s * foldSum h g ω / c := by
      rw [le_div_iff₀ hc]
      have : (1 + π) ^ s * (c * (1 + π) ^ (-s) * h ^ s) = c * h ^ s := by
        rw [show (1 + π) ^ s * (c * (1 + π) ^ (-s) * h ^ s) = c * h ^ s * ((1 + π) ^ s * (1 + π) ^ (-s)) by ring,
          ← rpow_add (by positivity), add_neg_cancel, rpow_zero, mul_one]
      nlinarith [rpow_nonneg (by positivity : (0:ℝ) ≤ 1 + π) s]
    have hKS0 : 0 ≤ KS := by
      have := tsum_intVec_rpow_nonneg (d := d) (-(s - η₀ - 2 * ε₀))
      positivity
    simp only [P]
    calc C * π ^ (-s) * h ^ s * KS ≤ C * π ^ (-s) * ((1 + π) ^ s * foldSum h g ω / c) * KS := by gcongr
      _ = C * π ^ (-s) * (1 + π) ^ s * KS / c * foldSum h g ω := by ring
  set D := foldBrD c C s η₀ ε₀ d
  have hgh0 : 0 ≤ foldSum h g ω := le_trans (by positivity) hgh
  calc foldSum h (fun η => g η * exp (b * brX η)) ω = ∑' q, g (ωq q) * exp (b * brX (ωq q)) := rfl
    _ ≤ ∑' q, M * (g (ωq q) + b * P * φ q) := (Summable.of_nonneg_of_le hT0 hterm hmaj).tsum_le_tsum hterm hmaj
    _ = M * (foldSum h g ω + b * P * ∑' q, φ q) := by
        rw [tsum_mul_left, hgs.tsum_add (hφs.mul_left _), tsum_mul_left]; rfl
    _ ≤ M * (foldSum h g ω + b * (D * foldSum h g ω)) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have h' := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hKS hP).trans hD) hb
        nlinarith [h']
    _ = M * (1 + b * D) * foldSum h g ω := by ring
    _ ≤ exp (b * (1 + Real.log (1 + 2 * π) + D + Real.log (1 / h))) * foldSum h g ω := by
        refine mul_le_mul_of_nonneg_right ?_ hgh0
        have h1 : 1 + b * D ≤ exp (b * D) := by linarith [add_one_le_exp (b * D)]
        have h2 : M = exp (b * (1 + Real.log ((1 + 2 * π) / h))) := by
          simp only [M]
          rw [rpow_def_of_pos (by positivity), ← exp_add]; ring_nf
        have hD0 : 0 ≤ 1 + b * D := by
          have : 0 ≤ D := foldBrD_nonneg hc hC
          positivity
        rw [h2, Real.log_div (by positivity) hh.ne', Real.log_div one_ne_zero hh.ne', Real.log_one, zero_sub]
        calc exp (b * (1 + (Real.log (1 + 2 * π) - Real.log h))) * (1 + b * D)
            ≤ exp (b * (1 + (Real.log (1 + 2 * π) - Real.log h))) * exp (b * D) := by gcongr
          _ = exp (b * (1 + Real.log (1 + 2 * π) + D + -Real.log h)) := by rw [← exp_add]; ring_nf

/-- **`lem:far-brackets`(ii)**: grids, `L = log(1/h) ≥ 1`. Let `f = f_{p_Q}` satisfy
`c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}` with `d < s - η₀ - 2ε₀` and `0 ≤ 2a ≤ η₀`, and let
`f^± = f e^{±aX}`. Then on all of `ℝ^d`, with `C' = 2(2 + log(1+2π) + max(D, D⁻))` (`D = foldBrD` for `f`, `D⁻` for `f⁻`):
`f⁺_h ≤ e^{C' a L} f⁻_h` and `0 ≤ log f⁺_h - log f_h ≤ C' a L`. Here `a = C₄ρ`, so `δ_n = δ'_n = C'C₄ρL`. The lower
bracket `f⁻ = f e^{-aX}` satisfies the two-sided bound with exponent `s + a` (`bracket_smoothness_shift`), which is the
hypothesis `hlo⁻`, `hhi⁻` here, with constants `c e^{-a}`, `C`. -/
theorem far_brackets_ii {f fm : (Fin d → ℝ) → ℝ} {c C cm s sm η₀ ε₀ a h : ℝ} (hc : 0 < c) (hcm : 0 < cm)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s))
    (hlom : ∀ η, cm * (1 + ‖η‖) ^ (-sm) ≤ fm η) (hhim : ∀ η, fm η ≤ C * (1 + ‖η‖) ^ (-sm))
    (hfm : ∀ η, fm η = f η * exp (-a * brX η))
    (ha : 0 ≤ a) (haη : 2 * a ≤ η₀) (hε₀ : 0 < ε₀) (hs : (d : ℝ) < s - η₀ - 2 * ε₀)
    (hsm : (d : ℝ) < sm - η₀ - 2 * ε₀) (hh : 0 < h) (hL : 1 ≤ Real.log (1 / h)) (ω : Fin d → ℝ) :
    let Cp := 2 * (2 + Real.log (1 + 2 * π) + max (foldBrD c C s η₀ ε₀ d) (foldBrD cm C sm η₀ ε₀ d))
    let fp : (Fin d → ℝ) → ℝ := fun η => f η * exp (a * brX η)
    foldSum h fp ω ≤ exp (Cp * a * Real.log (1 / h)) * foldSum h fm ω ∧
    foldSum h f ω ≤ foldSum h fp ω ∧ foldSum h fp ω ≤ exp (Cp * a * Real.log (1 / h)) * foldSum h f ω := by
  intro Cp fp
  have hh1 : h ≤ 1 := by
    by_contra hcon; push Not at hcon
    have : Real.log (1 / h) < 0 := Real.log_neg (by positivity) (by rw [div_lt_one hh]; exact hcon)
    linarith
  set L := Real.log (1 / h)
  set K := Real.log (1 + 2 * π)
  have hK : 0 ≤ K := Real.log_nonneg (by linarith [pi_pos])
  have hf0 : ∀ η, 0 ≤ f η := fun η => le_trans (by positivity) (hlo η)
  have hfm0 : ∀ η, 0 ≤ fm η := fun η => le_trans (by positivity) (hlom η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  set D1 := foldBrD c C s η₀ ε₀ d
  set D2 := foldBrD cm C sm η₀ ε₀ d
  have hD1 : 0 ≤ D1 := foldBrD_nonneg hc hC
  have hD2 : 0 ≤ D2 := foldBrD_nonneg hcm hC
  set Dm := max D1 D2
  have hexp : ∀ (b D : ℝ), 0 ≤ b → 0 ≤ D → D ≤ Dm → b * (1 + K + D + L) ≤ (Cp / 2) * b * L := by
    intro b D hb hD hDm
    have : 1 + K + D + L ≤ (2 + K + Dm) * L := by nlinarith
    simp only [Cp]
    nlinarith [mul_le_mul_of_nonneg_left this hb]
  -- `f⁺ = f⁻ e^{2aX}`
  have hfp : fp = fun η => fm η * exp (2 * a * brX η) := by
    funext η; simp only [fp, hfm, mul_assoc, ← exp_add]; ring_nf
  have hstep1 := fold_weight_le (g := fm) hcm hlom hhim (by linarith) haη hε₀ hsm hh hh1 ω
  have hstep2 := fold_weight_le (g := f) hc hlo hhi ha (by linarith) hε₀ hs hh hh1 ω
  have hfm_h : 0 ≤ foldSum h fm ω := tsum_nonneg fun q => hfm0 _
  have hf_h : 0 ≤ foldSum h f ω := tsum_nonneg fun q => hf0 _
  refine ⟨?_, ?_, ?_⟩
  · rw [hfp]
    refine hstep1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hfm_h)
    have := hexp (2 * a) D2 (by linarith) hD2 (le_max_right _ _)
    nlinarith
  · -- `f ≤ f⁺` termwise; the folded series of `f⁺` converges (majorant with exponent `s - a > d`)
    have hsa : (d : ℝ) < s - a := by linarith
    have hsa0 : 0 < s - a := lt_of_le_of_lt (Nat.cast_nonneg d) hsa
    have hCa : 0 ≤ C * exp a := mul_nonneg hC (exp_pos a).le
    have hφ : ∀ η, fp η ≤ C * exp a * (1 + ‖η‖) ^ (-(s - a)) := by
      intro η
      have hX := exp_mul_one_add_log a ‖η‖ (norm_nonneg η)
      have h1 : (1 + ‖η‖) ^ (-(s - a)) = (1 + ‖η‖) ^ (-s) * (1 + ‖η‖) ^ a := by
        rw [← rpow_add (by positivity)]; ring_nf
      simp only [fp, brX]
      rw [hX, h1]
      have := hhi η
      have : 0 ≤ exp a * (1 + ‖η‖) ^ a := by positivity
      calc f η * (exp a * (1 + ‖η‖) ^ a) ≤ C * (1 + ‖η‖) ^ (-s) * (exp a * (1 + ‖η‖) ^ a) := by gcongr
        _ = C * exp a * ((1 + ‖η‖) ^ (-s) * (1 + ‖η‖) ^ a) := by ring
    obtain ⟨q₀, hq₀⟩ := exists_rep_cell hh ω
    have hs1 : Summable fun q : Fin d → ℤ => fp (ω - (2 * π / h) • intVec q₀ + (2 * π / h) • intVec q) :=
      Summable.of_nonneg_of_le (fun q => mul_nonneg (hf0 _) (exp_pos _).le)
        (le_foldMajorant_all hsa0 hCa hh hφ hq₀) (summable_foldMajorant hsa)
    have hsp : Summable fun q : Fin d → ℤ => fp (ω + (2 * π / h) • intVec q) := by
      have := (Equiv.addRight q₀).summable_iff.2 hs1
      refine this.congr fun q => ?_
      simp only [Function.comp, Equiv.coe_addRight]
      congr 1
      rw [intVec_add, smul_add]; abel
    refine Summable.tsum_le_tsum (fun q => ?_) ?_ hsp
    · simp only [fp]
      have : 1 ≤ exp (a * brX (ω + (2 * π / h) • intVec q)) := one_le_exp (mul_nonneg ha (brX_nonneg _))
      nlinarith [hf0 (ω + (2 * π / h) • intVec q)]
    · exact Summable.of_nonneg_of_le (fun q => hf0 _) (fun q => by
        simp only [fp]
        have : 1 ≤ exp (a * brX (ω + (2 * π / h) • intVec q)) := one_le_exp (mul_nonneg ha (brX_nonneg _))
        nlinarith [hf0 (ω + (2 * π / h) • intVec q)]) hsp
  · refine hstep2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hf_h)
    have := hexp a D1 ha hD1 (le_max_left _ _)
    nlinarith

/-! ## (iii) Separated designs without noise -/

section III

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) {ι : Type*} [Fintype ι] (t : ι → F)

/-- **Tail term of `lem:far-brackets`(iii)** (polar coordinates): if `0 ≤ f⁺ ≤ C(1+|ω|)^{-s}`, `s > d`,
`A = n^{C₂}`, `n ≥ 1`, then `n ∫_{|ω|>A} f⁺ ≤ K n^{1-C₂(s-d)}` with `K = C d μ(B₁)/(s-d)`. -/
theorem far_brackets_iii_tail {fp : E → ℝ} {C s n C₂ : ℝ} (hfp : Integrable fp μ) (hfp0 : ∀ ω, 0 ≤ fp ω)
    (hfpC : ∀ ω, fp ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : (Module.finrank ℝ E : ℝ) < s) (hn : 1 ≤ n) :
    n * ∫ ω, ((fun ω : E => ‖ω‖) ⁻¹' Set.Ioi (n ^ C₂)).indicator fp ω ∂μ ≤
      C * Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) / (s - Module.finrank ℝ E) *
        n ^ (1 - C₂ * (s - Module.finrank ℝ E)) := by
  set dd : ℝ := (Module.finrank ℝ E : ℝ)
  have hA : 0 < n ^ C₂ := rpow_pos_of_pos (by linarith) _
  obtain ⟨hint, hval⟩ := integral_norm_rpow_tail μ hs hA
  set S := (fun ω : E => ‖ω‖) ⁻¹' Set.Ioi (n ^ C₂)
  have hS : MeasurableSet S := measurable_norm measurableSet_Ioi
  have hC : 0 ≤ C := by
    have := (hfp0 0).trans (hfpC 0); simp at this; linarith
  have hle : ∀ ω, S.indicator fp ω ≤ C * S.indicator (fun ω => ‖ω‖ ^ (-s)) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have hω' : 0 < ‖ω‖ := lt_trans hA hω
      have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg _) hs
      calc fp ω ≤ C * (1 + ‖ω‖) ^ (-s) := hfpC ω
        _ ≤ C * ‖ω‖ ^ (-s) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hω' (by linarith) (by linarith)) hC
    · simp [Set.indicator_of_notMem hω]
  have hI : ∫ ω, S.indicator fp ω ∂μ ≤ C * (dd * μ.real (Metric.ball (0 : E) 1) *
      ((n ^ C₂) ^ (dd - s) / (s - dd))) := by
    calc ∫ ω, S.indicator fp ω ∂μ ≤ ∫ ω, C * S.indicator (fun ω => ‖ω‖ ^ (-s)) ω ∂μ :=
          integral_mono (hfp.indicator hS) (hint.const_mul C) hle
      _ = _ := by rw [integral_const_mul, hval]
  have hpow : (n ^ C₂) ^ (dd - s) = n ^ (-(C₂ * (s - dd))) := by
    rw [← rpow_mul (by linarith)]; ring_nf
  have hn1 : n * n ^ (-(C₂ * (s - dd))) = n ^ (1 - C₂ * (s - dd)) := by
    rw [show (1:ℝ) - C₂ * (s - dd) = 1 + (-(C₂ * (s - dd))) by ring, rpow_add (by linarith : (0:ℝ) < n),
      rpow_one]
  rw [hpow] at hI
  calc n * ∫ ω, S.indicator fp ω ∂μ ≤ n * (C * (dd * μ.real (Metric.ball (0 : E) 1) *
        (n ^ (-(C₂ * (s - dd))) / (s - dd)))) := by gcongr
    _ = C * dd * μ.real (Metric.ball (0 : E) 1) / (s - dd) * (n * n ^ (-(C₂ * (s - dd)))) := by ring
    _ = _ := by rw [hn1]

omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
/-- **The chain of `lem:far-brackets`(iii)** in quadratic forms: if `f⁺ ≤ e^{δ/2} f⁻` on `|ω| ≤ A`,
`n ∫_{|ω|>A} f⁺ ≤ τ`, `λ_min(Σ[f⁻]) ≥ λ` and `τ ≤ (e^δ - e^{δ/2})λ`, then `Σ[f⁺] ≤ e^δ Σ[f⁻]`. -/
theorem far_brackets_iii_form {fm fp : E → ℝ} (hm : Integrable fm μ) (hp : Integrable fp μ)
    (hm0 : ∀ ω, 0 ≤ fm ω) (hp0 : ∀ ω, 0 ≤ fp ω) {A δ τ lam : ℝ}
    (hratio : ∀ ω, ‖ω‖ ≤ A → fp ω ≤ exp (δ / 2) * fm ω)
    (htail : Fintype.card ι * ∫ ω, ((fun ω : E => ‖ω‖) ⁻¹' Set.Ioi A).indicator fp ω ∂μ ≤ τ)
    (hlam : ∀ b : ι → ℝ, lam * ∑ i, b i ^ 2 ≤ gramForm μ B t fm b)
    (hτ : τ ≤ (exp δ - exp (δ / 2)) * lam) (hδ : 0 ≤ δ) :
    (∀ b, gramForm μ B t fp b ≤ exp δ * gramForm μ B t fm b) ∧
    (exp δ • covMat μ B t fm - covMat μ B t fp).PosSemidef := by
  set S := (fun ω : E => ‖ω‖) ⁻¹' Set.Ioi A
  have hS : MeasurableSet S := measurable_norm measurableSet_Ioi
  have hform : ∀ b, gramForm μ B t fp b ≤ exp δ * gramForm μ B t fm b := by
    intro b
    have hsplit : fp = Sᶜ.indicator fp + S.indicator fp := by
      funext ω; simp only [Pi.add_apply]; rw [add_comm, Set.indicator_self_add_compl_apply]
    have h1 : gramForm μ B t (Sᶜ.indicator fp) b ≤ exp (δ / 2) * gramForm μ B t fm b := by
      rw [← gramForm_smul]
      refine gramForm_mono μ B t (hp.indicator hS.compl) (hm.const_mul _) (fun ω => ?_) b
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_notMem (by simpa using hω)]; exact mul_nonneg (exp_pos _).le (hm0 ω)
      · rw [Set.indicator_of_mem (by simpa using hω)]
        exact hratio ω (by simpa [S] using hω)
    have h2 : gramForm μ B t (S.indicator fp) b ≤ τ * ∑ i, b i ^ 2 := by
      refine (gramForm_le_card μ B t (hp.indicator hS) (fun ω => Set.indicator_nonneg (fun ω _ => hp0 ω) ω) b).trans ?_
      exact mul_le_mul_of_nonneg_right htail (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hb2 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h3 : τ * ∑ i, b i ^ 2 ≤ (exp δ - exp (δ / 2)) * gramForm μ B t fm b := by
      have hd : 0 ≤ exp δ - exp (δ / 2) := by
        have := exp_le_exp.2 (by linarith : δ / 2 ≤ δ); linarith
      calc τ * ∑ i, b i ^ 2 ≤ (exp δ - exp (δ / 2)) * lam * ∑ i, b i ^ 2 := by gcongr
        _ = (exp δ - exp (δ / 2)) * (lam * ∑ i, b i ^ 2) := by ring
        _ ≤ _ := by gcongr; exact hlam b
    rw [hsplit, gramForm_add μ B t (hp.indicator hS.compl) (hp.indicator hS)]
    linarith
  exact ⟨hform, covMat_posSemidef_of_form_le μ B t hp hm _ hform⟩

/-- **Named hypothesis** (`lem:far-brackets`(iii), "by separation"): `λ_min(Σ[f⁻_Q]) ≥ n^{-C_λ}`, i.e.
`bᵀΣ[f⁻_Q]b ≥ n^{-C_λ}|b|²`. *Assumed*: `lem:gdsigma` for `f⁻_Q`, whose proof rests on the Matérn lower bound
`λ_min(Σ_M) ≥ cϱ^{2β-d}` for `ϱ`-separated points (Wendland 2005, Thm 12.3); not in Mathlib. -/
def HypMinEig (fm : E → ℝ) (n Cl : ℝ) : Prop :=
  ∀ b : ι → ℝ, n ^ (-Cl) * ∑ i, b i ^ 2 ≤ gramForm μ B t fm b

/-- **`lem:far-brackets`(iii), assembled** (class 2 relative to `HypMinEig`): let `n = #T_n ≥ 3`,
`f⁺ = f⁻ e^{2C₄ρ(1+log(1+|ω|))}` with `0 ≤ f⁺ ≤ C(1+|ω|)^{-s}`, `s > d`, both integrable; `n^{-C_ρ} ≤ ρ`,
`C' ≥ max(8C₄(C₂+1), 2)`, `C₂(s-d) ≥ 2 + C_ρ + C_λ`, `n ≥ 2K/C'` (`K` the tail constant). Then, with
`δ = C'ρ log n`, `Σ[f⁺_Q] ≤ e^δ Σ[f⁻_Q]`. -/
theorem far_brackets_iii {fm fp : E → ℝ} (hm : Integrable fm μ) (hp : Integrable fp μ)
    (hm0 : ∀ ω, 0 ≤ fm ω) {C s n C₂ C₄ C' ρ Cρ Cl : ℝ}
    (hfp : ∀ ω, fp ω = fm ω * exp (2 * (C₄ * ρ) * (1 + Real.log (1 + ‖ω‖))))
    (hfpC : ∀ ω, fp ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hs : (Module.finrank ℝ E : ℝ) < s)
    (hn : 3 ≤ (Fintype.card ι : ℝ)) (hnn : n = Fintype.card ι) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hρ : 0 ≤ ρ)
    (hρn : n ^ (-Cρ) ≤ ρ) (hC' : 8 * C₄ * (C₂ + 1) ≤ C') (hC'2 : 2 ≤ C')
    (hexp : 2 + Cρ + Cl ≤ C₂ * (s - Module.finrank ℝ E))
    (hnK : 2 * (C * Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) / (s - Module.finrank ℝ E)) / C' ≤ n)
    (hmin : HypMinEig μ B t fm n Cl) :
    (exp (C' * ρ * Real.log n) • covMat μ B t fm - covMat μ B t fp).PosSemidef := by
  set dd : ℝ := (Module.finrank ℝ E : ℝ)
  set δ := C' * ρ * Real.log n
  have hn3 : 3 ≤ n := hnn ▸ hn
  have hn0 : 0 < n := by linarith
  have hlogn : 1 ≤ Real.log n := by
    have : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hn3
    have h3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := exp_one_lt_d9; norm_num at this ⊢; linarith
    linarith
  have hδ : 0 ≤ δ := by positivity
  have hp0 : ∀ ω, 0 ≤ fp ω := fun ω => by rw [hfp]; exact mul_nonneg (hm0 ω) (exp_pos _).le
  -- the ratio on `|ω| ≤ A`
  have hratio : ∀ ω, ‖ω‖ ≤ n ^ C₂ → fp ω ≤ exp (δ / 2) * fm ω := by
    intro ω hω
    have hc := far_brackets_iii_constant hn3 hC₂ hC₄ hρ hC'
    rw [hfp, mul_comm (exp (δ / 2))]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hm0 ω)
    have : Real.log (1 + ‖ω‖) ≤ Real.log (1 + n ^ C₂) := Real.log_le_log (by positivity) (by linarith)
    have : 0 ≤ C₄ * ρ := mul_nonneg hC₄ hρ
    calc 2 * (C₄ * ρ) * (1 + Real.log (1 + ‖ω‖)) ≤ 2 * (C₄ * ρ) * (1 + Real.log (1 + n ^ C₂)) := by gcongr
      _ = 2 * C₄ * ρ * (1 + Real.log (1 + n ^ C₂)) := by ring
      _ ≤ C' * ρ * Real.log n / 2 := hc
  -- the tail
  set K := C * dd * μ.real (Metric.ball (0 : E) 1) / (s - dd)
  have htail0 := far_brackets_iii_tail μ hp hp0 hfpC hs (by linarith : (1:ℝ) ≤ n) (C₂ := C₂)
  rw [← hnn] at hn
  have hlam0 : 0 < n ^ (-Cl) := rpow_pos_of_pos hn0 _
  -- `τ ≤ (e^δ - e^{δ/2}) λ`
  have hτ : K * n ^ (1 - C₂ * (s - dd)) ≤ (exp δ - exp (δ / 2)) * n ^ (-Cl) := by
    have h1 : δ / 2 ≤ exp δ - exp (δ / 2) := exp_sub_exp_half_ge hδ
    have h2 : C' / 2 * n ^ (-Cρ) ≤ δ / 2 := by
      have : C' * n ^ (-Cρ) ≤ C' * ρ * Real.log n := by
        calc C' * n ^ (-Cρ) ≤ C' * ρ * 1 := by rw [mul_one]; gcongr
          _ ≤ C' * ρ * Real.log n := by gcongr
      linarith
    have h3 : n ^ (1 - C₂ * (s - dd)) ≤ n ^ (-Cρ - Cl - 1) :=
      rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hK0 : 0 ≤ K := by
      have hC : 0 ≤ C := by
        have := (hp0 0).trans (hfpC 0); simp at this; linarith
      have : 0 < s - dd := by linarith
      positivity
    have h4 : K * n ^ (-Cρ - Cl - 1) ≤ C' / 2 * n ^ (-Cρ) * n ^ (-Cl) := by
      have e : n ^ (-Cρ - Cl - 1) = n ^ (-Cρ) * n ^ (-Cl) * n⁻¹ := by
        rw [show -Cρ - Cl - 1 = -Cρ + -Cl + -1 by ring, rpow_add hn0, rpow_add hn0, rpow_neg_one]
      rw [e]
      have hKn : K * n⁻¹ ≤ C' / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hn0]
        have : 2 * K / C' ≤ n := hnK
        rw [div_le_iff₀ (by linarith)] at this; linarith
      have : 0 < n ^ (-Cρ) * n ^ (-Cl) := by positivity
      nlinarith
    calc K * n ^ (1 - C₂ * (s - dd)) ≤ K * n ^ (-Cρ - Cl - 1) := by gcongr
      _ ≤ C' / 2 * n ^ (-Cρ) * n ^ (-Cl) := h4
      _ ≤ δ / 2 * n ^ (-Cl) := by gcongr
      _ ≤ (exp δ - exp (δ / 2)) * n ^ (-Cl) := by gcongr
  have := far_brackets_iii_form μ B t hm hp hm0 hp0 hratio (τ := K * n ^ (1 - C₂ * (s - dd)))
    (by rw [← hnn]; exact htail0) hmin hτ hδ
  exact this.2

/-- `δ'_n` in `lem:far-brackets`(iii): for `|k| ≤ n`, `n ≥ 3`,
`x_k(f⁺_Q) - x_k(p_Q) = C₄ρ(1+log(1+|k|)) ≤ 3C₄ρ log n`. -/
theorem far_brackets_iii_deltaPrime {n C₄ ρ r : ℝ} (hn : 3 ≤ n) (hC₄ρ : 0 ≤ C₄ * ρ) (hr0 : 0 ≤ r) (hr : r ≤ n) :
    C₄ * ρ * (1 + Real.log (1 + r)) ≤ 3 * C₄ * ρ * Real.log n := by
  have hn0 : 0 < n := by linarith
  have h1 : Real.log (1 + r) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']; exact Real.log_le_log (by linarith) (by linarith)
  have h3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := exp_one_lt_d9; norm_num at this ⊢; linarith
  have hl3 : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hl2 := log_two_lt_d9
  have : 1 + Real.log (1 + r) ≤ 3 * Real.log n := by norm_num at hl2; linarith
  calc C₄ * ρ * (1 + Real.log (1 + r)) ≤ C₄ * ρ * (3 * Real.log n) := by gcongr
    _ = 3 * C₄ * ρ * Real.log n := by ring

end III

end GaussianLean
