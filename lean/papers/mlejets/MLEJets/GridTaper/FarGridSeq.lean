import MLEJets.GridTaper.FarBlockDataGrid
import GaussianLean.Covering.CubeCover

/-!
# `cor:far`(a) on grids: uniform constants for the sequence level

* `foldBrD_le_range`, `fold_bracket_uniform`: the fold-level bracket constant of `fold_bracket_of_pointwise` is
  uniform over centre exponents `s ∈ [s₋, s₊ - 1]` and bracket widths `a ∈ [0, 1]`, so one
  `δ₁ = C_p a log(1/h)` serves every cube.
* `far_eps_le`, `far_eps_eventually`: with `M = d + 2`, `s = 2π⌈Λ²⌉/L_χ`, `#𝒦 ≤ C_m K^d/s^d`, the `ε` of
  `farGrid_split_band` satisfies `ε ≤ C_e Λ^{-4}` (so `ε² ≤ C_e²Λ^{-8}`) and `ε ≤ 1/20` for small `h`
  (`cor:far`(a): "Lemma far-sparse with `M = 2` gives far-H2 with `ε_n² ≤ CΛ^{-8}`").
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.FarGrid
open MeasureTheory GaussianLean Real Filter Topology

variable {d : ℕ}

/-- The uniform fold-bracket constant over exponents in `[s₋, s₊]`. -/
def foldBrDU (c C sm sp η₀ ε₀ : ℝ) (d : ℕ) : ℝ :=
  C * π ^ (-sp) * (1 + π) ^ sp * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
    ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(sm - η₀ - 2 * ε₀))) / c

/-- `foldBrD` is bounded over `c' ≤ c`, `s ∈ [s₋, s₊]`. -/
lemma foldBrD_le_range {c c' C s sm sp η₀ ε₀ : ℝ} (hc' : 0 < c') (hcc : c' ≤ c) (hC : 0 ≤ C) (hε₀ : 0 < ε₀)
    (hsm : (d : ℝ) < sm - η₀ - 2 * ε₀) (h1 : sm ≤ s) (h2 : s ≤ sp) :
    foldBrD c C s η₀ ε₀ d ≤ foldBrDU c' C sm sp η₀ ε₀ d := by
  unfold foldBrD foldBrDU
  have hpi := pi_pos
  have hratio : π ^ (-s) * (1 + π) ^ s ≤ π ^ (-sp) * (1 + π) ^ sp := by
    have e : ∀ t : ℝ, π ^ (-t) * (1 + π) ^ t = ((1 + π) / π) ^ t := fun t => by
      rw [div_rpow (by positivity) hpi.le, rpow_neg hpi.le]; ring
    rw [e, e]
    exact rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hpi]; linarith) h2
  have hsum : ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η₀ - 2 * ε₀)) ≤
      ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(sm - η₀ - 2 * ε₀)) := by
    refine (summable_norm_intVec_rpow (by linarith)).tsum_le_tsum (fun q => ?_) (summable_norm_intVec_rpow hsm)
    rcases eq_or_ne q 0 with rfl | hq
    · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have e : ‖intVec (0 : Fin d → ℤ)‖ = 0 := by simp
      rw [e, Real.zero_rpow (by linarith : -(s - η₀ - 2 * ε₀) ≠ 0),
        Real.zero_rpow (by linarith : -(sm - η₀ - 2 * ε₀) ≠ 0)]
    · exact rpow_le_rpow_of_exponent_le (one_le_norm_intVec hq) (by linarith)
  have hS0 : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η₀ - 2 * ε₀)) :=
    tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
  have hk : 0 ≤ 3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 := by positivity
  have hr0 : 0 ≤ π ^ (-s) * (1 + π) ^ s := by positivity
  have hnum : C * π ^ (-s) * (1 + π) ^ s * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
        ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(s - η₀ - 2 * ε₀))) ≤
      C * π ^ (-sp) * (1 + π) ^ sp * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
        ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(sm - η₀ - 2 * ε₀))) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul hratio (mul_le_mul_of_nonneg_left hsum hk)
      (mul_nonneg hk hS0) (by positivity)) hC
    simpa only [mul_assoc] using this
  have hnum0 : 0 ≤ C * π ^ (-sp) * (1 + π) ^ sp * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
        ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(sm - η₀ - 2 * ε₀))) := by
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(sm - η₀ - 2 * ε₀)) :=
      tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
    positivity
  calc _ ≤ C * π ^ (-sp) * (1 + π) ^ sp * (3 ^ (η₀ + 2 * ε₀) / ε₀ ^ 2 *
        ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-(sm - η₀ - 2 * ε₀))) / c :=
        div_le_div_of_nonneg_right hnum (hc'.trans_le hcc).le
    _ ≤ _ := div_le_div_of_nonneg_left hnum0 hc' hcc

/-- **Uniform fold-level bracket** (`lem:far-brackets`(ii) with constants independent of the cube): for centre
exponents `s ∈ [s₋, s₊ - 1]` and widths `a ∈ [0,1]`, `fold_bracket_of_pointwise` holds with
`δ₁ = C_p a log(1/h)`, `C_p = 2(2 + log(1+2π) + foldBrDU (c e^{-1}) C s₋ s₊ η₀ ε₀)`. -/
theorem fold_bracket_uniform {fQ fθ : (Fin d → ℝ) → ℝ} {c C s sm sp η₀ ε₀ a h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ fQ η) (hhi : ∀ η, fQ η ≤ C * (1 + ‖η‖) ^ (-s))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (haη : 2 * a ≤ η₀) (hε₀ : 0 < ε₀) (hsm : (d : ℝ) < sm - η₀ - 2 * ε₀)
    (h1 : sm ≤ s) (h2 : s + 1 ≤ sp) (hh : 0 < h) (hL : 1 ≤ Real.log (1 / h))
    (hθlo : ∀ η, fQ η * exp (-a * brX η) ≤ fθ η) (hθhi : ∀ η, fθ η ≤ fQ η * exp (a * brX η)) (ω : Fin d → ℝ) :
    exp (-(2 * (2 + Real.log (1 + 2 * π) + foldBrDU (c * exp (-1)) C sm sp η₀ ε₀ d) * a * Real.log (1 / h))) *
        foldSum h fQ ω ≤ foldSum h fθ ω ∧
      foldSum h fθ ω ≤ exp (2 * (2 + Real.log (1 + 2 * π) + foldBrDU (c * exp (-1)) C sm sp η₀ ε₀ d) * a *
        Real.log (1 / h)) * foldSum h fQ ω := by
  have hf0 : ∀ η, 0 ≤ fQ η := fun η => le_trans (by positivity) (hlo η)
  have hC : 0 ≤ C := by have := (hf0 0).trans (hhi 0); simp at this; linarith
  obtain ⟨hA, hB⟩ := fold_bracket_of_pointwise hc hlo hhi ha haη hε₀ (by linarith) hh hL hθlo hθhi ω
  have hc1 : 0 < c * exp (-1) := by positivity
  have hca : c * exp (-1) ≤ c * exp (-a) := mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hc.le
  have hm : max (foldBrD c C s η₀ ε₀ d) (foldBrD (c * exp (-a)) C (s + a) η₀ ε₀ d) ≤
      foldBrDU (c * exp (-1)) C sm sp η₀ ε₀ d :=
    max_le (foldBrD_le_range hc1 (hca.trans (mul_le_of_le_one_right hc.le (exp_le_one_iff.2 (by linarith))))
        hC hε₀ hsm h1 (by linarith))
      (foldBrD_le_range hc1 hca hC hε₀ hsm (by linarith) (by linarith))
  have hΛ : 0 ≤ a * Real.log (1 / h) := by positivity
  have hle : 2 * (2 + Real.log (1 + 2 * π) + max (foldBrD c C s η₀ ε₀ d)
      (foldBrD (c * exp (-a)) C (s + a) η₀ ε₀ d)) * a * Real.log (1 / h) ≤
      2 * (2 + Real.log (1 + 2 * π) + foldBrDU (c * exp (-1)) C sm sp η₀ ε₀ d) * a * Real.log (1 / h) := by
    rw [mul_assoc, mul_assoc (2 * _)]
    exact mul_le_mul_of_nonneg_right (by linarith) hΛ
  have hF : 0 ≤ foldSum h fQ ω := foldSum_nonneg' hf0 ω
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) hF) hA
  · exact hB.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 hle) hF)

/-- **Sup-norm form of the log-score weight**: `1 + log(1+|ω|₂) ≤ (1 + log K)(1 + log(1+|ω|_∞))`,
`K = max 1 √d`. -/
lemma brX_euclid_le (ω : Fin d → ℝ) :
    1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ≤ (1 + Real.log (max 1 √d)) * brX ω := by
  set K := max 1 √d
  have hK : 1 ≤ K := le_max_left _ _
  have hw : 0 ≤ ‖ω‖ := norm_nonneg _
  have h1 : 1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖ ≤ K * (1 + ‖ω‖) := by
    have := norm_toLp_le_sqrt ω
    have : √d * ‖ω‖ ≤ K * ‖ω‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hw
    nlinarith
  have h2 : Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖) ≤ Real.log K + Real.log (1 + ‖ω‖) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) h1
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hlw : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith)
  unfold brX
  nlinarith [mul_nonneg hlK hlw]

/-- **Fold-level bracket on a cube from the log-score bounds** (`lem:far-brackets`(i)–(ii) on grids, composed):
the paper's Euclidean log-score bound `|∂_{p_a} log f_p(ω)| ≤ M(1 + log(1+|ω|₂))` on a convex `U`, `p, p_Q ∈ U`,
`|p - p_Q|_∞ ≤ ρ/2`, `f_{p_Q}` with the two-sided bounds of exponent `s ∈ [s₋, s₊-1]`, and the width
`a = q M(1+log K)ρ/2 ≤ 1`, `2a ≤ η₀`, give `e^{-δ₁}(f_{p_Q})_h ≤ (f_p)_h ≤ e^{δ₁}(f_{p_Q})_h` with
`δ₁ = C_p a log(1/h)` and `C_p` of `fold_bracket_uniform` (independent of the cube). -/
theorem fold_bracket_cube {q : ℕ} (f : (Fin q → ℝ) → (Fin d → ℝ) → ℝ) (hf : ∀ p x, 0 < f p x)
    {U : Set (Fin q → ℝ)} (hU : Convex ℝ U) {F' : (Fin d → ℝ) → (Fin q → ℝ) → (Fin q → ℝ) →L[ℝ] ℝ}
    (hF : ∀ ω, ∀ x ∈ U, HasFDerivWithinAt (fun p => Real.log (f p ω)) (F' ω x) U x) {M : ℝ} (hM : 0 ≤ M)
    (hscore : ∀ ω, ∀ x ∈ U, ∀ a, |F' ω x (Pi.single a 1)| ≤
      M * (1 + Real.log (1 + ‖(WithLp.toLp 2 ω : EuclideanSpace ℝ (Fin d))‖)))
    {p pQ : Fin q → ℝ} (hp : p ∈ U) (hpQ : pQ ∈ U) {ρ : ℝ} (hρ : ‖p - pQ‖ ≤ ρ / 2)
    {c C s sm sp η₀ ε₀ h : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f pQ η) (hhi : ∀ η, f pQ η ≤ C * (1 + ‖η‖) ^ (-s))
    (hρ0 : 0 ≤ ρ) (ha1 : q * (M * (1 + Real.log (max 1 √d))) / 2 * ρ ≤ 1)
    (haη : 2 * (q * (M * (1 + Real.log (max 1 √d))) / 2 * ρ) ≤ η₀) (hε₀ : 0 < ε₀)
    (hsm : (d : ℝ) < sm - η₀ - 2 * ε₀) (h1 : sm ≤ s) (h2 : s + 1 ≤ sp) (hh : 0 < h) (hL : 1 ≤ Real.log (1 / h))
    (ω : Fin d → ℝ) :
    exp (-(2 * (2 + Real.log (1 + 2 * π) + foldBrDU (c * exp (-1)) C sm sp η₀ ε₀ d) *
        (q * (M * (1 + Real.log (max 1 √d))) / 2 * ρ) * Real.log (1 / h))) * foldSum h (f pQ) ω ≤
        foldSum h (f p) ω ∧
      foldSum h (f p) ω ≤ exp (2 * (2 + Real.log (1 + 2 * π) + foldBrDU (c * exp (-1)) C sm sp η₀ ε₀ d) *
        (q * (M * (1 + Real.log (max 1 √d))) / 2 * ρ) * Real.log (1 / h)) * foldSum h (f pQ) ω := by
  set M' := M * (1 + Real.log (max 1 √d))
  have hK : 0 ≤ Real.log (max 1 √d) := Real.log_nonneg (le_max_left _ _)
  have hM' : 0 ≤ M' := by positivity
  have hscore' : ∀ ω, ∀ x ∈ U, ∀ a, |F' ω x (Pi.single a 1)| ≤ M' * (1 + Real.log (1 + ‖ω‖)) := by
    intro ω x hx a
    refine (hscore ω x hx a).trans ?_
    have := brX_euclid_le ω
    simp only [M', mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [brX] using this) hM
  have hPW := fun η => far_brackets_i_pointwise f hf hU hF hM' hscore' hp hpQ hρ η
  set a := q * M' / 2 * ρ with ha
  have ha0 : 0 ≤ a := by positivity
  refine fold_bracket_uniform hc hlo hhi ha0 ha1 haη hε₀ hsm h1 h2 hh hL (fun η => ?_) (fun η => ?_) ω
  · have := (hPW η).1
    rwa [show -(a * (1 + Real.log (1 + ‖η‖))) = -a * brX η by unfold brX; ring] at this
  · have := (hPW η).2
    rwa [show a * (1 + Real.log (1 + ‖η‖)) = a * brX η by unfold brX; ring] at this

/-- **`ε ≤ C_e Λ^{-4}`** (deterministic form): spacing `s = A R` with `R ≥ max(1, Λ²)`, `hΛ⁴ ≤ 1`, `M = d + 2`
and `N = #𝒦 ≤ C_m K^d/s^d` (`K = π/(2h)`). -/
lemma far_eps_le {Cd Cs Cm A h Λ R N : ℝ} (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm) (hA : 0 < A)
    (hh : 0 < h) (hh1 : h ≤ 1) (hΛ : 0 < Λ) (hR1 : 1 ≤ R) (hRΛ : Λ ^ 2 ≤ R) (hhΛ : h * Λ ^ 4 ≤ 1)
    (hN0 : 0 ≤ N) (hN : N ≤ Cm * (π / (2 * h)) ^ d / (A * R) ^ d) :
    Cd * h + 2 * ((1 + Cd * h) * (Cs * (A * R) ^ (-((d : ℝ) + 2)) + Cs * N * h ^ ((d : ℝ) + 2))) ≤
      (Cd + 2 * (1 + Cd) * (Cs * (A ^ (d + 2))⁻¹ + Cs * (Cm * (π / 2) ^ d / A ^ d))) / Λ ^ 4 := by
  set s := A * R with hsdef
  have hs : A ≤ s := by rw [hsdef]; nlinarith
  have hsΛ : A * Λ ^ 2 ≤ s := by rw [hsdef]; exact mul_le_mul_of_nonneg_left hRΛ hA.le
  have hs0 : 0 < s := hA.trans_le hs
  have hΛ4 : 0 < Λ ^ 4 := by positivity
  have hM : (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
  have hhΛ' : h ≤ 1 / Λ ^ 4 := by rw [le_div_iff₀ hΛ4]; exact hhΛ
  -- `s^{-M} ≤ A^{-(d+2)} Λ^{-4}`
  have X1 : s ^ (-((d : ℝ) + 2)) ≤ (A ^ (d + 2))⁻¹ / Λ ^ 4 := by
    rw [rpow_neg hs0.le, hM, rpow_natCast, div_eq_mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [pow_add, pow_add, mul_assoc]
    refine mul_le_mul (pow_le_pow_left₀ hA.le hs d) ?_ (by positivity) (by positivity)
    calc A ^ 2 * Λ ^ 4 = (A * Λ ^ 2) ^ 2 := by ring
      _ ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hsΛ 2
  -- `N h^M ≤ C_m(π/2)^d A^{-d} Λ^{-4}`
  have X2 : N * h ^ ((d : ℝ) + 2) ≤ Cm * (π / 2) ^ d / A ^ d / Λ ^ 4 := by
    rw [hM, rpow_natCast]
    have e : Cm * (π / (2 * h)) ^ d / s ^ d * h ^ (d + 2) = Cm * (π / 2) ^ d * h ^ 2 / s ^ d := by
      rw [div_pow, div_pow, pow_add, mul_pow]; field_simp
    have hT : 0 ≤ Cm * (π / 2) ^ d := by positivity
    calc N * h ^ (d + 2) ≤ Cm * (π / (2 * h)) ^ d / s ^ d * h ^ (d + 2) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ = Cm * (π / 2) ^ d * h ^ 2 / s ^ d := e
      _ ≤ Cm * (π / 2) ^ d * h ^ 2 / A ^ d :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hA.le hs d)
      _ ≤ Cm * (π / 2) ^ d * h / A ^ d := by
          gcongr
          calc h ^ 2 = h * h := by ring
            _ ≤ h * 1 := mul_le_mul_of_nonneg_left hh1 hh.le
            _ = h := mul_one h
      _ ≤ Cm * (π / 2) ^ d * (1 / Λ ^ 4) / A ^ d := by gcongr
      _ = Cm * (π / 2) ^ d / A ^ d / Λ ^ 4 := by ring
  have hX0 : 0 ≤ Cs * s ^ (-((d : ℝ) + 2)) + Cs * N * h ^ ((d : ℝ) + 2) := by positivity
  have hY : Cs * s ^ (-((d : ℝ) + 2)) + Cs * N * h ^ ((d : ℝ) + 2) ≤
      (Cs * (A ^ (d + 2))⁻¹ + Cs * (Cm * (π / 2) ^ d / A ^ d)) / Λ ^ 4 := by
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_assoc Cs N]
    exact add_le_add (mul_le_mul_of_nonneg_left X1 hCs) (mul_le_mul_of_nonneg_left X2 hCs)
  have hCdh : Cd * h ≤ Cd / Λ ^ 4 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hhΛ' hCd
  have h1C : 1 + Cd * h ≤ 1 + Cd := by nlinarith
  have hZ := mul_le_mul h1C hY hX0 (by positivity)
  have e : (Cd + 2 * (1 + Cd) * (Cs * (A ^ (d + 2))⁻¹ + Cs * (Cm * (π / 2) ^ d / A ^ d))) / Λ ^ 4 =
      Cd / Λ ^ 4 + 2 * ((1 + Cd) * ((Cs * (A ^ (d + 2))⁻¹ + Cs * (Cm * (π / 2) ^ d / A ^ d)) / Λ ^ 4)) := by ring
  rw [e]
  linarith

/-- **`ε ≤ 1/20` and `ε ≤ C_e Λ^{-4}` for small `h`** with the paper's spacing `s = 2π⌈Λ²⌉/L_χ`, `Λ = log(1/h)`,
`M = d + 2`, uniformly over `N = #𝒦 ≤ C_m K^d/s^d`. -/
theorem far_eps_eventually {Cd Cs Cm Lχ : ℝ} (hCd : 0 ≤ Cd) (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm) (hLχ : 0 < Lχ) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ N : ℝ, 0 ≤ N →
      N ≤ Cm * (π / (2 * h)) ^ d / (2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ) ^ d →
      Cd * h + 2 * ((1 + Cd * h) * (Cs * (2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ) ^ (-((d : ℝ) + 2)) +
          Cs * N * h ^ ((d : ℝ) + 2))) ≤ Ce / Real.log (1 / h) ^ 4 ∧
      Cd * h + 2 * ((1 + Cd * h) * (Cs * (2 * π * ⌈Real.log (1 / h) ^ 2⌉₊ / Lχ) ^ (-((d : ℝ) + 2)) +
          Cs * N * h ^ ((d : ℝ) + 2))) ≤ 1 / 20 := by
  set A := 2 * π / Lχ with hAdef
  have hA : 0 < A := by positivity
  set Ce := Cd + 2 * (1 + Cd) * (Cs * (A ^ (d + 2))⁻¹ + Cs * (Cm * (π / 2) ^ d / A ^ d))
  have hCe : 0 ≤ Ce := by positivity
  refine ⟨Ce, hCe, ?_⟩
  -- `Λ → ∞`
  have hΛ : Tendsto (fun h : ℝ => Real.log (1 / h)) (𝓝[>] 0) atTop := by
    refine (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr (fun h => ?_)
    simp [one_div]
  have hΛ4 : Tendsto (fun h : ℝ => Real.log (1 / h) ^ 4) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num)).comp hΛ
  filter_upwards [self_mem_nhdsWithin, (tendsto_mul_log_inv_pow 4).eventually (ge_mem_nhds one_pos),
    hΛ.eventually (eventually_ge_atTop 1), hΛ4.eventually (eventually_ge_atTop (20 * Ce)),
    (tendsto_mul_log_inv_pow 0).eventually (ge_mem_nhds one_pos)] with h hh hhΛ hΛ1 hΛ20 hh1 N hN0 hN
  have hh : 0 < h := hh
  simp only [pow_zero, mul_one] at hh1
  set Λ := Real.log (1 / h)
  have hΛ0 : 0 < Λ := by linarith
  have hR1 : (1 : ℝ) ≤ ⌈Λ ^ 2⌉₊ := by
    have : 1 ≤ Λ ^ 2 := by nlinarith
    exact this.trans (Nat.le_ceil _)
  have hsA : 2 * π * (⌈Λ ^ 2⌉₊ : ℝ) / Lχ = A * ⌈Λ ^ 2⌉₊ := by rw [hAdef]; ring
  rw [hsA] at hN ⊢
  have key := far_eps_le hCd hCs hCm hA hh hh1 hΛ0 hR1 (Nat.le_ceil _) hhΛ hN0 hN
  refine ⟨key, key.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

end MLEJets.FarGrid
