import MLEJets.GridTaper.Companion5bPilotC2
import MLEJets.GridTaper.Companion5bDerivB
/-!
# Companion Theorem 5(b), P4 (Lemma `gridlambda`): the smoothing lemma with rate for `∂_β b_j`

(companion paper: `supplement_aos_flat.tex`, proof of Lemma `gridlambda`: `∂_β B^h_j(k) = B^h(∂_β b_j)(k)` and the
smoothing lemma applied to the symbol `∂_β b_j`, which has order `2β + γ_j` up to a factor `1 + log|ω|`.)

* `one_add_log_le_rpow`: `1 + log x ≤ (1 + 1/ε) x^ε` for `x ≥ 1`.
* `GM.dbeta_bound`, `GM.dbeta_lip`: `|∂_β b_j| ≤ A(1+|ω|)^{-s'}` and its Lipschitz bound at order `s'+1`,
  `s' = 2β - ε'`, `ε' = min((2β-d)/2, 1/2)` (from `AssD.deriv_bdd`, `AssD.deriv_symbol` and `RegC2.dbeta_C2`).
* **`GM.dBh_rate`**: `|∂_βB^h_j(k) - (2π)^d‖χ‖²(∂_β b_j)_h(k)| ≤ C|k|^{-s'-1}`, `s' + 1 > 2β`
  (`gridB_smooth_rate` + `AssD.dBh_eq`).
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace Microergodic.C5b

open GridModelPaper CompanionLoc

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `1 + log x ≤ (1 + 1/ε) x^ε` for `x ≥ 1`, `ε > 0`. -/
lemma one_add_log_le_rpow {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) : 1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have : (1 + 1 / ε) * x ^ ε = x ^ ε + x ^ ε / ε := by ring
  linarith

/-- The smoothness loss `ε' = min((2β-d)/2, 1/2)`. -/
def epsL (d : ℕ) (β : ℝ) : ℝ := min ((2 * β - d) / 2) (1 / 2)

lemma epsL_pos (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) : 0 < epsL d β :=
  lt_min (by linarith [Mo.two_beta]) (by norm_num)

lemma d_lt_sub_epsL (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) :
    (d : ℝ) < 2 * β - epsL d β := by
  have : epsL d β ≤ (2 * β - d) / 2 := min_le_left _ _
  linarith [Mo.two_beta]

/-- `∂_β b_j` (at the truth). -/
def dbeta (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ) (j : Fin (J + 1)) (ω : Freq d) : ℝ :=
  deriv (fun β'' => bβ β'' j ω) β

lemma singleton_sub (hβ : β ∈ Ioo lo hi) : ({β} : Set ℝ) ⊆ Ioo lo hi := by
  simpa using hβ

/-- `|∂_β b_j(ω)| ≤ A(1+|ω|)^{-s'}`, `s' = 2β - ε'`. -/
lemma GM.dbeta_bound (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (j : Fin (J + 1)) :
    ∃ K, 0 ≤ K ∧ ∀ ω, |dbeta bβ β j ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β - epsL d β)) := by
  have hβ : β ∈ Ioo lo hi := A.mem
  obtain ⟨C₀, hC₀⟩ := A.deriv_bdd {β} (singleton_sub hβ) isCompact_singleton
  obtain ⟨C₁, hC₁⟩ := A.deriv_symbol {β} (singleton_sub hβ) isCompact_singleton
  have hε := epsL_pos Mo
  set ε := epsL d β
  set s := 2 * β - ε
  have hs0 : 0 ≤ s := by linarith [d_lt_sub_epsL Mo, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hγ := Mo.gamma_nonneg j
  refine ⟨(|C₀| + |C₁| * (1 + 1 / ε)) * 2 ^ s, by positivity, fun ω => ?_⟩
  have hb : 1 ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) ∨ 1 ≤ ‖ω‖ := by
    by_cases h : ‖ω‖ ≤ 1
    · left
      have h1 : (2 : ℝ) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have h2 : (0 : ℝ) < 2 ^ s := by positivity
      calc (1 : ℝ) = 2 ^ s * 2 ^ (-s) := by rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ h2.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2.le
    · right; linarith
  have hX : 0 ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) := by positivity
  have e1 : dbeta bβ β j ω = iteratedDeriv 1 (fun β'' => bβ β'' j ω) β := by
    rw [iteratedDeriv_one]; rfl
  have hK : |C₀| ≤ |C₀| + |C₁| * (1 + 1 / ε) := le_add_of_nonneg_right (by positivity)
  have hK' : |C₁| * (1 + 1 / ε) ≤ |C₀| + |C₁| * (1 + 1 / ε) := le_add_of_nonneg_left (abs_nonneg _)
  rcases hb with hb | hω
  · have := hC₀ β rfl 1 (by norm_num) j ω
    rw [← e1] at this
    calc |dbeta bβ β j ω| ≤ |C₀| * (2 ^ s * (1 + ‖ω‖) ^ (-s)) :=
          (this.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) hb)
      _ ≤ (|C₀| + |C₁| * (1 + 1 / ε)) * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := mul_le_mul_of_nonneg_right hK hX
      _ = _ := by ring
  · have h1 := hC₁ β rfl 1 (by norm_num) 0 (by norm_num) j ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← e1] at h1
    simp only [CharP.cast_eq_zero, sub_zero, pow_one] at h1
    have hω0 : 0 < ‖ω‖ := by linarith
    have hlog := one_add_log_le_rpow hω hε
    have hp : ‖ω‖ ^ (-(2 * β + γ j)) * ‖ω‖ ^ ε ≤ ‖ω‖ ^ (-s) := by
      rw [← Real.rpow_add hω0]
      exact Real.rpow_le_rpow_of_exponent_le hω (by simp only [s]; linarith)
    have hbr := GridModelPaper.rpow_le_two_rpow_bracket hω hs0
    calc |dbeta bβ β j ω| ≤ |C₁| * ‖ω‖ ^ (-(2 * β + γ j)) * ((1 + 1 / ε) * ‖ω‖ ^ ε) := by
          refine h1.trans ?_
          have h0 : 0 ≤ 1 + Real.log ‖ω‖ := by have := Real.log_nonneg hω; linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hlog h0 (by positivity)
      _ = |C₁| * (1 + 1 / ε) * (‖ω‖ ^ (-(2 * β + γ j)) * ‖ω‖ ^ ε) := by ring
      _ ≤ |C₁| * (1 + 1 / ε) * (2 ^ s * (1 + ‖ω‖) ^ (-s)) :=
          mul_le_mul_of_nonneg_left (hp.trans hbr) (by positivity)
      _ ≤ (|C₀| + |C₁| * (1 + 1 / ε)) * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := mul_le_mul_of_nonneg_right hK' hX
      _ = _ := by ring

/-- **Lipschitz bound of `∂_β b_j` at order `s' + 1`** (from `RegC2.dbeta_C2` and `AssD.deriv_symbol`, `a = r = 1`). -/
lemma GM.dbeta_lip (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi) (j : Fin (J + 1)) :
    ∃ K, 0 ≤ K ∧ ∀ ω ζ : Freq d, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |dbeta bβ β j (ω + ζ) - dbeta bβ β j ω| ≤ K * ‖ζ‖ * (1 + ‖ω‖) ^ (-(2 * β - epsL d β + 1)) := by
  have hβ : β ∈ Ioo lo hi := A.mem
  obtain ⟨C₁, hC₁⟩ := A.deriv_symbol {β} (singleton_sub hβ) isCompact_singleton
  have hε := epsL_pos Mo
  set ε := epsL d β
  set s := 2 * β - ε
  have hs0 : 0 ≤ s := by linarith [d_lt_sub_epsL Mo, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hγ := Mo.gamma_nonneg j
  have e1 : dbeta bβ β j = fun ω => iteratedDeriv 1 (fun β'' => bβ β'' j ω) β := by
    funext ω; rw [iteratedDeriv_one]; rfl
  have hC2 : ContDiffOn ℝ 2 (dbeta bβ β j) {ω | 1 < ‖ω‖} := by
    rw [e1]; exact R.dbeta_C2 β hβ 1 (by norm_num) j
  set K := |C₁| * (1 + 1 / ε)
  have hK : ∀ ω : Freq d, 1 < ‖ω‖ → ‖iteratedFDeriv ℝ 1 (dbeta bβ β j) ω‖ ≤ K * ‖ω‖ ^ (-s - 1) := by
    intro ω hω
    have h1 := hC₁ β rfl 1 (by norm_num) 1 (by norm_num) j ω hω.le
    rw [← e1] at h1
    simp only [Nat.cast_one, pow_one] at h1
    have hω0 : 0 < ‖ω‖ := by linarith
    have hlog := one_add_log_le_rpow hω.le hε
    have hp : ‖ω‖ ^ (-(2 * β + γ j) - 1) * ‖ω‖ ^ ε ≤ ‖ω‖ ^ (-s - 1) := by
      rw [← Real.rpow_add hω0]
      exact Real.rpow_le_rpow_of_exponent_le hω.le (by simp only [s]; linarith)
    calc _ ≤ |C₁| * ‖ω‖ ^ (-(2 * β + γ j) - 1) * ((1 + 1 / ε) * ‖ω‖ ^ ε) := by
          refine h1.trans ?_
          have h0 : 0 ≤ 1 + Real.log ‖ω‖ := by have := Real.log_nonneg hω.le; linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hlog h0 (by positivity)
      _ = K * (‖ω‖ ^ (-(2 * β + γ j) - 1) * ‖ω‖ ^ ε) := by simp only [K]; ring
      _ ≤ K * ‖ω‖ ^ (-s - 1) := mul_le_mul_of_nonneg_left hp (by positivity)
  refine ⟨K * 5 ^ (s + 1), by positivity, ?_⟩
  exact lip_order_of_deriv_bound two_ne_zero hC2 (by linarith) (by positivity) hK

/-- `∂_β b_j` is measurable and even. -/
lemma GM.dbeta_meas_even (A : AssD bβ eβ ℓ lo hi β γ γR) (j : Fin (J + 1)) :
    Measurable (dbeta bβ β j) ∧ ∀ ω, dbeta bβ β j (-ω) = dbeta bβ β j ω := by
  have hβ : β ∈ Ioo lo hi := A.mem
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_Ioo β hβ
  have hdiff : ∀ ω, DifferentiableAt ℝ (fun b => bβ b j ω) β := fun ω =>
    ((A.smooth_beta j ω).differentiableOn (by norm_num)).differentiableAt (Ioo_mem_nhds hβ.1 hβ.2)
  refine ⟨measurable_deriv_param hδ (fun β' hβ' => (A.assC β' (hball hβ')).meas j) hdiff, fun ω => ?_⟩
  unfold dbeta
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with b hb
  exact (A.assC b hb).even j ω

/-- **The smoothing lemma with rate for `∂_β b_j`**: `|∂_βB^h_j(k) - (2π)^d‖χ‖²(∂_β b_j)_h(k)| ≤ C|k|^{-s'-1}`,
`s' = 2β - ε'` (so `s' + 1 > 2β`), for `h_N ≤ 1`, `k ∈ 𝒦_N`, `|k| ≥ 4(1+d)`. -/
theorem GM.dBh_rate (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR)
    (A : AssD bβ eβ ℓ lo hi β γ γR) (R : RegC2 bβ eβ f lo hi) (j : Fin (J + 1)) :
    ∃ C, ∀ N, D.h N ≤ 1 → ∀ k ∈ D.K N, (1 + d) * 4 ≤ ‖freqPt D.L k‖ →
      |dBh D bβ N β j k - (2 * π) ^ d * (∫ x, D.χ x ^ 2) *
        foldE (D.h N) (gE (dbeta bβ β j)) (freqPt D.L k)| ≤
          C * ‖freqPt D.L k‖ ^ (-(2 * β - epsL d β + 1)) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := GM.dbeta_bound Mo A j
  obtain ⟨K₂, hK₂0, hK₂⟩ := GM.dbeta_lip Mo A R j
  obtain ⟨hm, he⟩ := GM.dbeta_meas_even A j (bβ := bβ) (β := β)
  have hb : ∀ ω, |dbeta bβ β j ω| ≤ max K₁ K₂ * (1 + ‖ω‖) ^ (-(2 * β - epsL d β)) := fun ω =>
    (hK₁ ω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hl : ∀ ω ζ : Freq d, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |dbeta bβ β j (ω + ζ) - dbeta bβ β j ω| ≤ max K₁ K₂ * ‖ζ‖ * (1 + ‖ω‖) ^ (-(2 * β - epsL d β + 1)) :=
    fun ω ζ hω hζ => (hK₂ ω ζ hω hζ).trans (by gcongr; exact le_max_right _ _)
  obtain ⟨C, hC⟩ := GridModelPaper.gridB_smooth_rate Mo (g := dbeta bβ β j) (X₀ := 4) (d_lt_sub_epsL Mo) hm he hb hl
  refine ⟨C, fun N hN k hk hkX => ?_⟩
  have hint : Integrable (bβ β j) := Mo.b_int j
  rw [A.dBh_eq Mo.gamma_nonneg A.mem Mo.two_beta j hint D N k]
  exact hC N hN k hk hkX

end Microergodic.C5b
