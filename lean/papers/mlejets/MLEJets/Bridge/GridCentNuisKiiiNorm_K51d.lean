import MLEJets.Bridge.GridCentNuisPaper_K51d

/-!
# K(iii) normed by `Δ_h(η₀)` implies K(iii) normed by `Δ_h(η*)`

* `centKiii_of_delta_le`: K(iii) transfers between normings `Δ¹ ≤ KΔ²` (eventually).
* `centDelta_le_of_G`: the first part of Assumption G at `η₀` and the envelope bound `|s_a(η*)| ≤ KM_a`
  (`centSym_bounds`, Assumptions E/F at `η*`) give `Δ_h(η₀) ≤ KΔ_h(η*)`.
* `centKiii_eta_s_of_eta0`: hence the paper's K(iii) (normed by `Δ_h = Δ_h(η₀)`, supp/part3.tex l.698) together
  with the first part of Assumption G at `η₀` (Assumption K requires E–G at `ϑ₀`, l.690) gives the
  hypothesis `hKiii0` of the `_paper_51d` theorems (K(iii) at `η₀` normed by `Δ_h(η*)`).

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open P3Model P3Grid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {p r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- K(iii) is monotone in the norming: if eventually `Δ¹_a ≤ KΔ²_a` with `Δ² > 0`, K(iii) for `Δ¹` gives K(iii)
for `Δ²`. -/
lemma centKiii_of_delta_le {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {Θ : Set (Jet p)} {h : ℕ → ℝ}
    {Δ1 Δ2 : ℕ → Fin (p + 2) → ℝ} {K : ℝ} (hK : 0 < K) (hΔ1 : ∀ n a, 0 < Δ1 n a) (hΔ2 : ∀ n a, 0 < Δ2 n a)
    (hle : ∀ᶠ n in atTop, ∀ a, Δ1 n a ≤ K * Δ2 n a) (hK3 : centKiii L x₀ Θ h Δ1) :
    centKiii L x₀ Θ h Δ2 := by
  intro C0 hC0
  obtain ⟨c, C1, hc, hev⟩ := hK3 C0 hC0
  refine ⟨c / K ^ 2, C1, div_pos hc (pow_pos hK 2), (hev.and hle).mono fun n ⟨hn, hl⟩ v hv hβ => ?_⟩
  refine le_trans ?_ (hn v hv hβ)
  have hnorm : ‖(WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / Δ2 n a : P3Vec (p + 2))‖ ^ 2 ≤
      K ^ 2 * ‖(WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / Δ1 n a : P3Vec (p + 2))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := hΔ1 n a
    have h2 := hΔ2 n a
    have hr : Δ1 n a / Δ2 n a ≤ K := (div_le_iff₀ h2).2 (hl a)
    have hr0 : 0 ≤ Δ1 n a / Δ2 n a := (div_pos h1 h2).le
    have heq : (v a - ofJet x₀ a) / Δ2 n a = (v a - ofJet x₀ a) / Δ1 n a * (Δ1 n a / Δ2 n a) := by
      field_simp
    change ((v a - ofJet x₀ a) / Δ2 n a) ^ 2 ≤ K ^ 2 * ((v a - ofJet x₀ a) / Δ1 n a) ^ 2
    rw [heq, mul_pow]
    have : (Δ1 n a / Δ2 n a) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hr0 hr 2
    nlinarith [sq_nonneg ((v a - ofJet x₀ a) / Δ1 n a)]
  have hK2 : 0 < K ^ 2 := pow_pos hK 2
  have : c / K ^ 2 * ‖(WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / Δ2 n a : P3Vec (p + 2))‖ ^ 2 ≤
      c * ‖(WithLp.toLp 2 fun a => (v a - ofJet x₀ a) / Δ1 n a : P3Vec (p + 2))‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK2]
    nlinarith
  linarith

/-- `Δ_h(L₀) ≤ KΔ_h(L*)`: from the first part of Assumption G for `L₀` and `|s_a(L*)| ≤ K₀M_a`. -/
lemma centDelta_le_of_G {L0 Ls : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j)
    (hd : 1 ≤ d) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {Dd : Set E}
    (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym L0 x₀ (h n) a ω * centSym L0 x₀ (h n) a ω))
    {K0 : ℝ} (hbd : ∀ n a ω, |centSym Ls x₀ (h n) a ω| ≤ K0 * centEnv γ (h n) a ω)
    (hJs : ∀ n a, 0 < (volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym Ls x₀ (h n) a ω * centSym Ls x₀ (h n) a ω) :
    ∃ K, 0 < K ∧ ∀ n a, centDelta Dd L0 x₀ h n a ≤ K * centDelta Dd Ls x₀ h n a := by
  obtain ⟨C0, hC0⟩ := hG0
  set c := (volume (closure Dd)).toReal / (2 * π) ^ d / 2 with hc_def
  have hc : 0 < c := div_pos (div_pos hDd0 (pow_pos (by positivity) _)) two_pos
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  set M := max (c * K0 ^ 2 * C0) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨M ^ ((1 : ℝ) / 2), rpow_pos_of_pos hM0 _, fun n a => ?_⟩
  have hJ0 := centJ_pos (L := L0) (x₀ := x₀) hγ hd (hh n) (hh1 n) hcD a (hC0 n a)
  set J0 := c * ∫ ω in gridCube (d := d) (h n) 0, centSym L0 x₀ (h n) a ω * centSym L0 x₀ (h n) a ω
  set Js := c * ∫ ω in gridCube (d := d) (h n) 0, centSym Ls x₀ (h n) a ω * centSym Ls x₀ (h n) a ω
  have hJs0 : 0 < Js := hJs n a
  -- `J*_aa ≤ cK₀²∫M_a² ≤ cK₀²C₀J⁰_aa ≤ MJ⁰_aa`
  have hint : ∫ ω in gridCube (d := d) (h n) 0, centSym Ls x₀ (h n) a ω * centSym Ls x₀ (h n) a ω ≤
      ∫ ω in gridCube (d := d) (h n) 0, K0 ^ 2 * centEnv γ (h n) a ω ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => mul_self_nonneg _)
      ((integrableOn_gridCube ((continuous_centEnv (hh n) a).pow 2) _ _).const_mul _)
      (Eventually.of_forall fun ω => ?_)
    have h1 := hbd n a ω
    have h2 : 0 ≤ |centSym Ls x₀ (h n) a ω| := abs_nonneg _
    have : centSym Ls x₀ (h n) a ω * centSym Ls x₀ (h n) a ω = |centSym Ls x₀ (h n) a ω| ^ 2 := by
      rw [sq_abs, sq]
    show centSym Ls x₀ (h n) a ω * centSym Ls x₀ (h n) a ω ≤ K0 ^ 2 * centEnv γ (h n) a ω ^ 2
    rw [this, ← mul_pow]
    exact pow_le_pow_left₀ h2 h1 2
  rw [integral_const_mul] at hint
  have hE := hC0 n a
  have hJsM : Js ≤ M * J0 := by
    have h1 : Js ≤ c * (K0 ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) :=
      mul_le_mul_of_nonneg_left hint hc.le
    have h2 : c * (K0 ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2) ≤
        c * K0 ^ 2 * C0 * J0 := by
      have := mul_le_mul_of_nonneg_left hE (mul_nonneg hc.le (sq_nonneg K0))
      calc _ = c * K0 ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have h3 : c * K0 ^ 2 * C0 * J0 ≤ M * J0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hJ0.le
    linarith
  -- `Δ⁰ = (J⁰)^{-1/2} ≤ (J*/M)^{-1/2} = M^{1/2}(J*)^{-1/2}`
  have hstep : Js / M ≤ J0 := (div_le_iff₀ hM0).2 (by linarith)
  have hpow := rpow_le_rpow_of_nonpos (div_pos hJs0 hM0) hstep (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  show J0 ^ (-(1 : ℝ) / 2) ≤ M ^ ((1 : ℝ) / 2) * Js ^ (-(1 : ℝ) / 2)
  refine hpow.trans (le_of_eq ?_)
  rw [div_rpow hJs0.le hM0.le, div_eq_mul_inv, ← rpow_neg hM0.le]
  ring_nf

/-- **K(iii) at `η₀` in the paper's norming gives `hKiii0`.** With the first part of Assumption G at `η₀` (`hG0`,
part of "Assumptions E–G hold at `ϑ₀`", supp/part3.tex l.690) and at `η*` (`hG`, as in the `_paper_51d` theorems),
K(iii) normed by `Δ_h(η₀)` (l.698) implies K(iii) normed by `Δ_h(η*)`, which is the hypothesis `hKiii0`. -/
theorem centKiii_eta_s_of_eta0 {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)}
    {γ : Fin p → ℝ} {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) {Dd : Set E}
    (hDd0 : 0 < (volume (closure Dd)).toReal) {ηs : P3Vec r} (hηs : ηs ∈ H)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L ηs) x₀ (h n) a ω * centSym (L ηs) x₀ (h n) a ω))
    (hG0 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Θ : Set (Jet p)} (hKiii : centKiii (L η0) x₀ Θ h (centDelta Dd (L η0) x₀ h)) :
    centKiii (L η0) x₀ Θ h (centDelta Dd (L ηs) x₀ h) := by
  have hF := hH.F ηs hηs
  have hγ : ∀ j, 0 ≤ γ j := fun j => (hF.order j).1
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  obtain ⟨K0, -, hK0⟩ := centSym_bounds (d := d) (γ := γ) (hH.E ηs hηs) hF hU hx₀ (hH.logScale ηs hηs)
  obtain ⟨Cs, hCs⟩ := hG
  obtain ⟨K, hK, hle⟩ := centDelta_le_of_G (L0 := L η0) (Ls := L ηs) hγ hd hh hh1 hDd0 hG0
    (K0 := K0) (fun n a ω => (hK0 (h n) (hh n) (hh1 n) a ω).1)
    (fun n a => centJ_pos hγ hd (hh n) (hh1 n) hcD a (hCs n a))
  exact centKiii_of_delta_le hK (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG0)
    (centDelta_pos hF hd hh hh1 hDd0 ⟨Cs, hCs⟩) (Eventually.of_forall fun n a => hle n a) hKiii

end MLEJets.Bridge
