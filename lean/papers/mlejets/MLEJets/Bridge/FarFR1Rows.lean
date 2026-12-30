import MLEJets.Bridge.FarFR1
import MLEJets.FarBlockRowsPVec

/-!
# `FarBlockData` from (FR1) and the normalized bounds of a complex statistic (any design, with noise)

Paper: `supp/tool_far.tex`, proof of `cor:far`(c): (FR1) on the cover (`FarFR1`, e.g. `farFR1_noisy`), (FR2) from the
normalized bounds of the statistic `X_k = ∑_i w_{k,i}Y_i` on every `S ⊆ 𝒦` (`farBlockRows_split`, e.g. `lem:nlsparse`(a)
through `rowsOn_pVec_normalized`), and (FR3) the separation `c₀·2#𝒦/L² ≤ ∑_k min(x_k(Q)², 1)` of the centre values.

* **`farBlockData_of_rows`**: the `FarBlockData` with `s`, `δ` of the cover, `δ'`, `ε`, `ε'`, `L`, `𝒦` as given, the
  splitting `Σ⁺_Q = Σ_sig,Q + Σ_n,Q`, blocks on `𝒦₊(Q) = {x_k ≥ -1}`, `𝒦₋(Q)` with `x_k = log(D_{g,Q}(k)/D₀(k))`.
* `deltaPrime_fplus`: `|x_k(f⁺_Q) - x_k(f_Q)| ≤ 3C₄ρ log n` (the `hδ'` input for `f⁺_Q = f_Qe^{C₄ρX}`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.FarBlocks

open Matrix Real Finset GaussianLean
open scoped Matrix.Norms.L2Operator

/-- **`FarBlockData` from (FR1) + normalized bounds (FR2) + separation (FR3).** -/
theorem farBlockData_of_rows {Θ ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ} {dim : ℕ}
    {S₀ : Matrix (Fin dim) (Fin dim) ℝ} {Sig : Θ → Matrix (Fin dim) (Fin dim) ℝ} {Θfar : Set Θ}
    (A : FarFR1 Θ ι Sig Θfar) (Ssig Sn : ι → Matrix (Fin dim) (Fin dim) ℝ) (hsplit : ∀ Q, Ssig Q + Sn Q = A.Sp Q)
    (hS₀ : S₀.IsHermitian) (hSsig : ∀ Q, (Ssig Q).IsHermitian) (hSn : ∀ Q, (Sn Q).PosSemidef)
    (w : κ' → Fin dim → ℂ) (K : Finset κ') {D₀ : κ' → ℝ} {Dg : ι → κ' → ℝ} (hD₀ : ∀ k, 0 < D₀ k)
    (hDg : ∀ Q k, 0 < Dg Q k) {ε ε' L δ' : ℝ} (h0 : 0 ≤ ε) (h0' : 0 ≤ ε') (hε : ε + ε' ≤ 1 / 20)
    (hN : ∀ Q, ∀ S ⊆ K,
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * S₀ * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S) - 1‖ ≤ ε + ε' ∧
      ‖nrmDiag (nomOn (Dg Q) S) * (rowsOn w S * Ssig Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn (Dg Q) S) - 1‖ ≤ ε ∧
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * Sn Q * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S)‖ ≤ ε')
    (xc : ι → κ' → ℝ) (hδ' : ∀ Q ∈ A.s, ∀ k ∈ K, |Real.log (Dg Q k / D₀ k) - xc Q k| ≤ δ')
    (hsep : ∀ Q ∈ A.s, c₀ * (2 * K.card) / L ^ 2 ≤ ∑ k ∈ K, min (xc Q k ^ 2) 1) :
    ∃ B : FarBlockData Θ ι κ' c₀ S₀ Sig Θfar, B.s = A.s ∧ B.δ = A.δ ∧ B.δ' = δ' ∧ B.ε = ε ∧ B.ε' = ε' ∧
      B.L = L ∧ B.K = K := by
  have hε1 : ε + ε' < 1 := by linarith
  have H : ∀ Q, ∃ bp bm : FarBlock S₀ (Ssig Q) (Sn Q) ε ε',
      (∀ i, bp.d₀ i ≤ Real.exp 1 * bp.dg i) ∧ (∀ j, bm.dg j ≤ Real.exp (-1) * bm.d₀ j) ∧
      ∃ (kp : Fin bp.m → κ') (km : Fin bm.m → κ'), (∀ i, kp i ∈ K) ∧ (∀ j, km j ∈ K) ∧
        (∀ k ∈ K, (Finset.univ.filter fun i => kp i = k).card + (Finset.univ.filter fun j => km j = k).card = 2) ∧
        ∀ i, Real.log (bp.dg i / bp.d₀ i) = Real.log (Dg Q (kp i) / D₀ (kp i)) := fun Q =>
    farBlockRows_split w hS₀ (hSsig Q) (hSn Q) K hD₀ (hDg Q) hε1 (hN Q)
  choose bp bm hplus hminus kp km hkp hkm hcard hx using H
  exact ⟨A.toBlockData Ssig Sn hsplit δ' ε ε' L h0 h0' hε K (fun Q k => Real.log (Dg Q k / D₀ k)) xc hδ' hsep
    bp bm (fun Q _ => hplus Q) (fun Q _ => hminus Q) kp km (fun Q _ => hkp Q) (fun Q _ => hkm Q)
    (fun Q _ => hcard Q) (fun Q _ => hx Q), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`δ'` of (FR1)/(FR3) for the upper bracket `f⁺_Q = f_Q e^{C₄ρX}`**: with nominal variances `D_g(k) = c f⁺_Q(k)`,
`D₀(k) = c f₀(k)` and the centre value `x_k(Q) = log(f_Q(k)/f₀(k))`,
`|log(D_g(k)/D₀(k)) - x_k(Q)| = C₄ρ(1 + log(1+|k|)) ≤ 3C₄ρ log n` for `|k| ≤ n`. -/
theorem deltaPrime_fplus {E : Type*} [NormedAddCommGroup E] {c C₄ ρ n : ℝ} (hc : 0 < c) (hC₄ρ : 0 ≤ C₄ * ρ)
    (hn : 3 ≤ n) {f₀ fQ : E → ℝ} {k : E} (hf₀ : 0 < f₀ k) (hfQ : 0 < fQ k) (hk : ‖k‖ ≤ n) :
    |Real.log (c * (fQ k * exp (C₄ * ρ * (1 + Real.log (1 + ‖k‖)))) / (c * f₀ k)) -
        Real.log (fQ k / f₀ k)| ≤ 3 * C₄ * ρ * Real.log n := by
  have e : c * (fQ k * exp (C₄ * ρ * (1 + Real.log (1 + ‖k‖)))) / (c * f₀ k) =
      fQ k / f₀ k * exp (C₄ * ρ * (1 + Real.log (1 + ‖k‖))) := by
    field_simp
  rw [e, Real.log_mul (div_pos hfQ hf₀).ne' (exp_pos _).ne', Real.log_exp, add_sub_cancel_left]
  have hX : 0 ≤ 1 + Real.log (1 + ‖k‖) := by
    have := Real.log_nonneg (by linarith [norm_nonneg k] : (1 : ℝ) ≤ 1 + ‖k‖); linarith
  rw [abs_of_nonneg (mul_nonneg hC₄ρ hX)]
  exact GaussianLean.far_brackets_iii_deltaPrime hn hC₄ρ (norm_nonneg k) hk

end MLEJets.FarBlocks
