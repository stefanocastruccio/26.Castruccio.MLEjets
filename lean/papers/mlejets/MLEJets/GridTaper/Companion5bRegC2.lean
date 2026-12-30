import GaussianLean.Calculus.HomogeneousBounds
import MLEJets.GridTaper.Companion5bStatementC2
import MLEJets.GridTaper.Companion5bSmoothRate
/-!
# Companion Theorem 5(b): consequences of the paper's regularity `RegC2`

Under `RegC2` (`e_i ∈ C²(S^{d-1})`, `b_j`, `f` `C²` on `{|ω| > 1}`) the `iteratedFDeriv` bounds of `AssC`/`AssAB` are
bounds on genuine derivatives, and give:

* `jetTerm_smul`, `contDiffOn_jetTerm`, `jetTerm_deriv_bound`: the jet terms `e(ω̂)|ω|^{-s}` are `C²` off `0` with
  `‖D^k‖ ≤ C|ω|^{-s-k}` (homogeneity, `GaussianLean.norm_iteratedFDeriv_homog_le`).
* `basis_deriv_bound`: `‖D^k b_j(·;β')‖ ≤ K|ω|^{-2β'-k}` on `|ω| > 1`, `k ≤ 2`.
* `GridModelPaper.f_deriv_bound` (model at the true `β` with `RegC2`): `‖D^k f‖ ≤ K|ω|^{-2β-k}` on `|ω| > 1`.
* `GridModelPaper.f_lip`, `f_taylor2`, `b_lip`, `b_taylor2`: first-order (Lipschitz) and second-order (Taylor) bounds
  at the order of the symbol on `|ω| ≥ 4`, `|ζ| ≤ (1+|ω|)/2`.
* `GridModelPaper.gridB_b_rate`: the smoothing lemma with rate for the basis functions,
  `|B^h_j(k) - (2π)^d‖χ‖²(b_j)_h(k)| ≤ C|k|^{-2β-1}` (input of P4 and, at second order, of P2).
-/

open MeasureTheory Filter Set Metric GaussianLean
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-! ### Jet terms -/

/-- Homogeneity of a jet term: `p(t ω) = t^{-s} p(ω)` for `t > 0`. -/
lemma jetTerm_smul (e : Freq d → ℝ) (s : ℝ) {t : ℝ} (ht : 0 < t) (ω : Freq d) :
    jetTerm e s (t • ω) = t ^ (-s) * jetTerm e s ω := by
  unfold jetTerm
  have hn : ‖t • ω‖ = t * ‖ω‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  by_cases hω : ω = 0
  · subst hω; simp
    rcases eq_or_ne s 0 with hs | hs
    · subst hs; simp
    · rw [Real.zero_rpow (neg_ne_zero.2 hs)]; simp
  have hdir : ‖t • ω‖⁻¹ • (t • ω) = ‖ω‖⁻¹ • ω := by
    have hω0 : ‖ω‖ ≠ 0 := norm_ne_zero_iff.2 hω
    rw [hn, smul_smul]; congr 1; field_simp
  rw [hdir, hn, Real.mul_rpow ht.le (norm_nonneg _)]
  ring

/-- A jet term is `Cⁿ` off the origin when its direction function is. -/
lemma contDiffOn_jetTerm {e : Freq d → ℝ} {n : WithTop ℕ∞} (he : ContDiffOn ℝ n (dirExt e) {ω | ω ≠ 0}) (s : ℝ) :
    ContDiffOn ℝ n (jetTerm e s) {ω | ω ≠ 0} := by
  have hp : ContDiffOn ℝ n (fun ω : Freq d => ‖ω‖ ^ (-s)) {ω | ω ≠ 0} := fun x hx =>
    ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)).contDiffWithinAt
  exact he.mul hp

/-- **Derivative bounds for a jet term**: `‖D^k p(ω)‖ ≤ C|ω|^{-s-k}`, `ω ≠ 0`. -/
lemma jetTerm_deriv_bound {e : Freq d → ℝ} {n : WithTop ℕ∞} (he : ContDiffOn ℝ n (dirExt e) {ω | ω ≠ 0}) (s : ℝ)
    {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ ω : Freq d, ω ≠ 0 → ‖iteratedFDeriv ℝ k (jetTerm e s) ω‖ ≤ C * ‖ω‖ ^ (-s - k) :=
  norm_iteratedFDeriv_homog_le (contDiffOn_jetTerm he s) (fun t ht x _ => jetTerm_smul e s ht x) hk

/-! ### Basis functions and the density -/

lemma isOpen_one_lt_norm : IsOpen {ω : Freq d | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm

lemma one_lt_subset_ne : {ω : Freq d | 1 < ‖ω‖} ⊆ {ω | ω ≠ 0} := fun ω hω h => by
  simp only [mem_ofPred_eq, h, norm_zero] at hω; linarith

/-- **Derivative bounds for a basis satisfying Assumption 3 with `C²` regularity**:
`‖D^k b_j(ω)‖ ≤ K|ω|^{-2β-k}` on `|ω| > 1`, `k ≤ 2`. -/
theorem basis_deriv_bound {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (hC : AssC b e β γ γR) (hγ : ∀ i, 0 ≤ γ i) (hγR : 0 ≤ γR)
    (he : ∀ i, ContDiffOn ℝ 2 (dirExt (e i)) {ω | ω ≠ 0}) (hb : ∀ j, ContDiffOn ℝ 2 (b j) {ω | 1 < ‖ω‖})
    (j : Fin (J + 1)) {k : ℕ} (hk : k ≤ 2) :
    ∃ K, 0 ≤ K ∧ ∀ ω : Freq d, 1 < ‖ω‖ → ‖iteratedFDeriv ℝ k (b j) ω‖ ≤ K * ‖ω‖ ^ (-(2 * β) - k) := by
  obtain ⟨T, C, -, -, hexp⟩ := hC.expansion
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  refine deriv_bound_of_sub_sum (φ := fun i => jetTerm (e i) (2 * β + γ i)) (c := T j) hk'
    (sR := 2 * β + γR) (by linarith) (hb j)
    (fun i => (contDiffOn_jetTerm (he i) _).mono one_lt_subset_ne) (fun i => ?_) ⟨C, fun ω hω => ?_⟩
  · obtain ⟨K, hK0, hK⟩ := jetTerm_deriv_bound (he i) (2 * β + γ i) hk'
    refine ⟨K, fun ω hω => (hK ω (one_lt_subset_ne hω)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hω.le (by linarith [hγ i])) hK0
  · have := hexp j k hk ω hω
    simpa [neg_add] using this

/-- **Lipschitz bound at the order of a basis function**: `|b_j(ω+ζ) - b_j(ω)| ≤ A|ζ|(1+|ω|)^{-2β-1}` for `|ω| ≥ 4`,
`|ζ| ≤ (1+|ω|)/2`. -/
theorem basis_lip {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (hC : AssC b e β γ γR) (hβ : 0 ≤ β) (hγ : ∀ i, 0 ≤ γ i) (hγR : 0 ≤ γR)
    (he : ∀ i, ContDiffOn ℝ 2 (dirExt (e i)) {ω | ω ≠ 0}) (hb : ∀ j, ContDiffOn ℝ 2 (b j) {ω | 1 < ‖ω‖})
    (j : Fin (J + 1)) : ∃ A, 0 ≤ A ∧ ∀ ω ζ : Freq d, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |b j (ω + ζ) - b j ω| ≤ A * ‖ζ‖ * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
  obtain ⟨K, hK0, hK⟩ := basis_deriv_bound hC hγ hγR he hb j (k := 1) (by norm_num)
  refine ⟨K * 5 ^ (2 * β + 1), by positivity, ?_⟩
  exact lip_order_of_deriv_bound (by norm_num) (hb j) (by linarith) hK0 (fun ω hω => by
    have := hK ω hω; simpa using this)

/-- **Second-order Taylor bound at the order of a basis function**. -/
theorem basis_taylor2 {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (hC : AssC b e β γ γR) (hβ : 0 ≤ β) (hγ : ∀ i, 0 ≤ γ i) (hγR : 0 ≤ γR)
    (he : ∀ i, ContDiffOn ℝ 2 (dirExt (e i)) {ω | ω ≠ 0}) (hb : ∀ j, ContDiffOn ℝ 2 (b j) {ω | 1 < ‖ω‖})
    (j : Fin (J + 1)) : ∃ A, 0 ≤ A ∧ ∀ ω ζ : Freq d, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |b j (ω + ζ) - b j ω - fderiv ℝ (b j) ω ζ| ≤ A * ‖ζ‖ ^ 2 * (1 + ‖ω‖) ^ (-(2 * β + 2)) := by
  obtain ⟨K, hK0, hK⟩ := basis_deriv_bound hC hγ hγR he hb j (k := 2) (le_refl _)
  refine ⟨K * 5 ^ (2 * β + 2), by positivity, ?_⟩
  exact taylor2_order_of_deriv_bound (hb j) (by linarith) hK0 (fun ω hω => by
    have := hK ω hω; simpa using this)

/-! ### The model at the true `β` with the paper's regularity -/

section Model

variable {D : GridDesign d J} {bβ eβ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Derivative bounds for the density**: `‖D^k f(ω)‖ ≤ K|ω|^{-2β-k}` on `|ω| > 1`, `k ≤ 2`. -/
theorem f_deriv_bound (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (R : RegC2 bβ eβ f lo hi)
    (hβ : β ∈ Ioo lo hi) {k : ℕ} (hk : k ≤ 2) :
    ∃ K, 0 ≤ K ∧ ∀ ω : Freq d, 1 < ‖ω‖ → ‖iteratedFDeriv ℝ k f ω‖ ≤ K * ‖ω‖ ^ (-(2 * β) - k) := by
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  obtain ⟨C, hC⟩ := Mo.density.rem_symbol
  refine deriv_bound_of_sub_sum (φ := bβ β) (c := μ) hk' (sR := 2 * β + γR)
    (by linarith [Mo.gammaR_nonneg]) R.f_C2 (R.b_C2 β hβ) (fun j => ?_) ⟨C, fun ω hω => ?_⟩
  · obtain ⟨K, -, hK⟩ := basis_deriv_bound Mo.basis Mo.gamma_nonneg Mo.gammaR_nonneg (R.e_C2 β hβ)
      (R.b_C2 β hβ) j hk
    exact ⟨K, hK⟩
  · have := hC k hk ω hω
    simpa [neg_add, withBasis] using this

/-- **Lipschitz bound at the order of the density**. -/
theorem f_lip (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (R : RegC2 bβ eβ f lo hi)
    (hβ : β ∈ Ioo lo hi) : ∃ A, 0 ≤ A ∧ ∀ ω ζ : Freq d, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |f (ω + ζ) - f ω| ≤ A * ‖ζ‖ * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
  obtain ⟨K, hK0, hK⟩ := f_deriv_bound Mo R hβ (k := 1) (by norm_num)
  refine ⟨K * 5 ^ (2 * β + 1), by have := Mo.beta_nonneg; positivity, ?_⟩
  exact lip_order_of_deriv_bound (by norm_num) R.f_C2 (by linarith [Mo.beta_nonneg]) hK0 (fun ω hω => by
    have := hK ω hω; simpa using this)

/-- **Second-order Taylor bound at the order of the density**. -/
theorem f_taylor2 (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (R : RegC2 bβ eβ f lo hi)
    (hβ : β ∈ Ioo lo hi) : ∃ A, 0 ≤ A ∧ ∀ ω ζ : Freq d, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |f (ω + ζ) - f ω - fderiv ℝ f ω ζ| ≤ A * ‖ζ‖ ^ 2 * (1 + ‖ω‖) ^ (-(2 * β + 2)) := by
  obtain ⟨K, hK0, hK⟩ := f_deriv_bound Mo R hβ (k := 2) (le_refl _)
  refine ⟨K * 5 ^ (2 * β + 2), by have := Mo.beta_nonneg; positivity, ?_⟩
  exact taylor2_order_of_deriv_bound R.f_C2 (by linarith [Mo.beta_nonneg]) hK0 (fun ω hω => by
    have := hK ω hω; simpa using this)

/-- **The smoothing lemma with rate for the basis functions** (true `β`):
`|B^h_j(k) - (2π)^d‖χ‖²(b_j)_h(k)| ≤ C|k|^{-2β-1}` for `h_N ≤ 1`, `k ∈ 𝒦_N`, `|k| ≥ 4(1+d)`. -/
theorem gridB_b_rate (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (R : RegC2 bβ eβ f lo hi)
    (hβ : β ∈ Ioo lo hi) (j : Fin (J + 1)) :
    ∃ C, ∀ N, D.h N ≤ 1 → ∀ k ∈ D.K N, (1 + d) * 4 ≤ ‖freqPt D.L k‖ →
      |gridB (bβ β j) D.χ (D.h N) (D.t N) (freqPt D.L k) -
        (2 * π) ^ d * (∫ x, D.χ x ^ 2) * foldE (D.h N) (CompanionLoc.gE (bβ β j)) (freqPt D.L k)| ≤
          C * ‖freqPt D.L k‖ ^ (-(2 * β + 1)) := by
  obtain ⟨A₁, hA₁⟩ := Mo.abs_b_le_gamma j
  obtain ⟨A₂, hA₂0, hA₂⟩ := basis_lip Mo.basis Mo.beta_nonneg Mo.gamma_nonneg Mo.gammaR_nonneg
    (R.e_C2 β hβ) (R.b_C2 β hβ) j
  have hγj := Mo.gamma_nonneg j
  have hs : (d : ℝ) < 2 * β := Mo.two_beta
  have hb : ∀ ω, |bβ β j ω| ≤ max A₁ A₂ * (1 + ‖ω‖) ^ (-(2 * β)) := by
    intro ω
    refine (hA₁ ω).trans ?_
    have h1 : (1 + ‖ω‖) ^ (-(2 * β + γ j)) ≤ (1 + ‖ω‖) ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)
    have hA1 : 0 ≤ A₁ := le_trans (abs_nonneg _) ((hA₁ 0).trans (by simp))
    exact mul_le_mul (le_max_left _ _) h1 (by positivity) (hA1.trans (le_max_left _ _))
  have hl : ∀ ω ζ : Freq d, 4 ≤ ‖ω‖ → ‖ζ‖ ≤ (1 + ‖ω‖) / 2 →
      |bβ β j (ω + ζ) - bβ β j ω| ≤ max A₁ A₂ * ‖ζ‖ * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
    intro ω ζ hω hζ
    refine (hA₂ ω ζ hω hζ).trans ?_
    gcongr
    exact le_max_right _ _
  have := GridModelPaper.gridB_smooth_rate Mo (g := bβ β j) (X₀ := 4) hs (Mo.basis.meas j) (Mo.basis.even j) hb hl
  exact this

end Model

end Microergodic.C5b
