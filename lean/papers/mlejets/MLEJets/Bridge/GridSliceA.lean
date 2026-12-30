import MLEJets.Bridge.P3CentNuisModel
import MLEJets.AssFMVT
import MLEJets.Bridge.P3CentModel

/-!
# The `β = β₀` slice of an unknown-smoothness model with nuisance: uniform Assumptions A and F(i)

Paper `supp/part3.tex`, `ass:H`(ii): "for every `η ∈ H`, the model `ϑ ↦ f_{ϑ,η}` satisfies Assumptions A–B
(smoothness known) or E–F (smoothness unknown), with constants that do not depend on `η`". The Lean structure
`AssHS` asks for Assumptions E–F at every `η ∈ H` with constants that may depend on `η` (weaker than the paper).
For the slice lemma (the `β = β₀` slice of an `AssHS` model is a known-smoothness model `P3FoldModelABH`, which needs
constants uniform over `U × H`) this file shows which uniformity is **derived** from `AssHS` alone:

* **`slice_assA_unif`**: Assumption A on the slice, uniformly: there are `0 < c ≤ C` with
  `c(1+|ω|)^{-2β₀} ≤ f_{ϑ,η}(ω) ≤ C(1+|ω|)^{-2β₀}` for every `η ∈ H` and every `ϑ ∈ U`, `|ϑ - ϑ₀| < 1`, `β = β₀`
  (integrate `ass:H`(i) along `[η₀,η] ⊆ H'`, then Assumption F(i) at `η₀` along `[ϑ₀,ϑ]`; `H` compact);
* **`slice_assF1_unif`**: Assumption F(i) uniformly over `H`: `|∂_{θ_j}log f_{ϑ,η}| ≤ Cw_{γ_j}` and
  `|∂_β log f_{ϑ,η} + log(1+|ω|²)| ≤ C` for every `η ∈ H`, `ϑ ∈ U` (F(i) at `η₀` and `ass:H`(i) for `∂_η∂_a log f`).

What is **not** derivable from `AssHS`: uniformity over `η ∈ H` of Assumption F(ii) (the second `ϑ`-derivatives, which
give the `d2` clause of Assumption B): `ass:H`(i) bounds no `η`-derivative of `∂_a∂_b log f`. The paper assumes it
(the "constants that do not depend on `η`" clause).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean.Skeleton MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p r d : ℕ}

section slice

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `H` is bounded around `η₀`. -/
lemma AssHS.exists_radius (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ e ∈ H, ‖e - η0‖ ≤ R := by
  obtain ⟨R0, hR0⟩ := isBounded_iff_forall_norm_le.1 hH.H_compact.isBounded
  refine ⟨max R0 0 + ‖η0‖, by positivity, fun e he => ?_⟩
  calc ‖e - η0‖ ≤ ‖e‖ + ‖η0‖ := norm_sub_le _ _
    _ ≤ max R0 0 + ‖η0‖ := by linarith [hR0 e he, le_max_left R0 0]

lemma AssHS.γ'_nonneg (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) : 0 ≤ γ' := by
  have := hH.γ'_gt; have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith

/-- **`ass:H`(i) integrated along `[η₀,η]` at any `ϑ ∈ U`**: `|log f_{ϑ,η} - log f_{ϑ,η₀}| ≤ C_N|η-η₀|`. -/
theorem AssHS.L_diff (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {x : Jet p} (hx : x ∈ U) {e : P3Vec r}
    (he : e ∈ H) (ω : Fin d → ℝ) : |L e x ω - L η0 x ω| ≤ CN * ‖e - η0‖ := by
  have key := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => L e x ω)
    (f' := fun e => dηL e x ω) (fun e he => (hH.hasDeriv_L x hx e he ω).hasFDerivWithinAt)
    (fun e he => (hH.bd_L x hx e he ω).trans
      (mul_le_of_le_one_right hH.CN_nonneg (wEnv_le_one hH.γ'_nonneg ω))) (hH.H_sub hH.η0_mem) (hH.H_sub he)
  rwa [Real.norm_eq_abs] at key

/-- `ass:H`(i) for `∂_η∂_v log f`, integrated along `[η₀,η]` at any `ϑ ∈ U`. -/
theorem AssHS.pd_diff (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) {x : Jet p} (hx : x ∈ U) {e : P3Vec r}
    (he : e ∈ H) (v : Jet p) (ω : Fin d → ℝ) {B : ℝ} (hB : ∀ e ∈ H', ‖dηpd e x v ω‖ ≤ B) :
    |pd (L e) x v ω - pd (L η0) x v ω| ≤ B * ‖e - η0‖ := by
  have key := hH.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun e => pd (L e) x v ω)
    (f' := fun e => dηpd e x v ω) (fun e he => (hH.hasDeriv_pd x hx e he v ω).hasFDerivWithinAt) hB
    (hH.H_sub hH.η0_mem) (hH.H_sub he)
  rwa [Real.norm_eq_abs] at key

/-- **Assumption A on the `β = β₀` slice, uniformly over `η ∈ H`** (derived from `AssHS`). -/
theorem slice_assA_unif (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hx₀ : x₀ ∈ U) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ e ∈ H, ∀ x ∈ U, dist x x₀ < 1 → x.2.2 = x₀.2.2 → ∀ ω,
      c * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) ≤ Real.exp (L e x ω) ∧
      Real.exp (L e x ω) ≤ C * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) := by
  obtain ⟨C1, hC1, hmvt⟩ := logL_mvt (hH.F η0 hH.η0_mem) hU hUc hx₀ (hH.logScale η0 hH.η0_mem)
  obtain ⟨c0, C0, hc0, hC0, hb⟩ := (hH.E η0 hH.η0_mem).bounds
  obtain ⟨R, hR0, hR⟩ := hH.exists_radius
  set K := CN * R + 1 + C1 * p
  refine ⟨c0 * Real.exp (-K), C0 * Real.exp K, by positivity, by positivity, fun e he x hx hd hβ ω => ?_⟩
  obtain ⟨h1, h2, -⟩ := abs_sub_lt_of_dist hd
  have hA := hH.L_diff hx he ω
  have hB := hmvt x hx ω
  simp only [hβ, sub_self, zero_mul, add_zero, abs_zero, mul_zero] at hB
  have hsum : ∑ j, |x.2.1 j - x₀.2.1 j| ≤ p := by
    calc ∑ j, |x.2.1 j - x₀.2.1 j| ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun j _ => (h2 j).le
      _ = p := by simp
  have hRe : CN * ‖e - η0‖ ≤ CN * R := mul_le_mul_of_nonneg_left (hR e he) hH.CN_nonneg
  have hdiff : |L e x ω - L η0 x₀ ω| ≤ K := by
    have e1 : L e x ω - L η0 x₀ ω = (L e x ω - L η0 x ω) + (L η0 x ω - L η0 x₀ ω) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hsum hC1
    linarith
  obtain ⟨hlo, hhi⟩ := hb ω
  have hsplit : Real.exp (L e x ω) = Real.exp (L η0 x₀ ω) * Real.exp (L e x ω - L η0 x₀ ω) := by
    rw [← Real.exp_add]; ring_nf
  rw [abs_le] at hdiff
  have hw : 0 ≤ (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) := Real.rpow_nonneg (by linarith [Partials19b.eNorm_nonneg ω]) _
  have eK1 : Real.exp (-K) ≤ Real.exp (L e x ω - L η0 x₀ ω) := Real.exp_le_exp.2 hdiff.1
  have eK2 : Real.exp (L e x ω - L η0 x₀ ω) ≤ Real.exp K := Real.exp_le_exp.2 hdiff.2
  rw [hsplit]
  constructor
  · calc c0 * Real.exp (-K) * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2)
          = (c0 * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2)) * Real.exp (-K) := by ring
      _ ≤ Real.exp (L η0 x₀ ω) * Real.exp (L e x ω - L η0 x₀ ω) :=
        mul_le_mul hlo eK1 (Real.exp_pos _).le (Real.exp_pos _).le
  · calc Real.exp (L η0 x₀ ω) * Real.exp (L e x ω - L η0 x₀ ω)
          ≤ (C0 * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2)) * Real.exp K :=
        mul_le_mul hhi eK2 (Real.exp_pos _).le (by positivity)
      _ = C0 * Real.exp K * (1 + Partials19b.eNorm ω) ^ (-2 * x₀.2.2) := by ring

/-- **Assumption F(i), uniformly over `η ∈ H`** (derived from `AssHS`): one constant `C` with
`|∂_{θ_j}log f_{ϑ,η}| ≤ Cw_{γ_j}` and `|∂_β log f_{ϑ,η} + log(1+|ω|²)| ≤ C` for all `η ∈ H`, `ϑ ∈ U`. -/
theorem slice_assF1_unif (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) :
    ∃ C : ℝ, ∀ e ∈ H, ∀ x ∈ U, ∀ ω, (∀ j, |pd (L e) x (eTh j) ω| ≤ C * wEnv (γ j) ω) ∧
      |pd (L e) x eBe ω + Real.log (1 + nsq ω)| ≤ C := by
  obtain ⟨C1, hC1⟩ := (hH.F η0 hH.η0_mem).first
  obtain ⟨R, hR0, hR⟩ := hH.exists_radius
  have hCN := hH.CN_nonneg
  have hγ' := hH.γ'_nonneg
  refine ⟨C1 + CN * R, fun e he x hx ω => ⟨fun j => ?_, ?_⟩⟩
  · obtain ⟨hθ, -⟩ := hC1 x hx ω
    have hwj : 0 ≤ wEnv (γ j) ω := wEnv_nonneg _ _
    have hD := hH.pd_diff hx he (eTh j) ω (B := CN * wEnv (γ j) ω) fun e' he' =>
      (hH.bd_th x hx e' he' j ω).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hwj (wEnv_le_one hγ' ω)) hCN)
    have hRe : CN * wEnv (γ j) ω * ‖e - η0‖ ≤ CN * R * wEnv (γ j) ω := by
      have := mul_le_mul_of_nonneg_left (hR e he) (mul_nonneg hCN hwj)
      linarith [this]
    have e1 : pd (L e) x (eTh j) ω = (pd (L e) x (eTh j) ω - pd (L η0) x (eTh j) ω) + pd (L η0) x (eTh j) ω := by
      ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have := hθ j
    nlinarith
  · obtain ⟨-, hβ⟩ := hC1 x hx ω
    have hD := hH.pd_diff hx he eBe ω (B := CN) fun e' he' =>
      (hH.bd_be x hx e' he' ω).trans (mul_le_of_le_one_right hCN (wEnv_le_one hγ' ω))
    have hRe : CN * ‖e - η0‖ ≤ CN * R := mul_le_mul_of_nonneg_left (hR e he) hCN
    have e1 : pd (L e) x eBe ω + Real.log (1 + nsq ω) =
        (pd (L e) x eBe ω - pd (L η0) x eBe ω) + (pd (L η0) x eBe ω + Real.log (1 + nsq ω)) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith

end slice

end MLEJets.Bridge
