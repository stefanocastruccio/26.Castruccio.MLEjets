import MLEJets.Bridge.P1CorVerifyDQumleBall
import MLEJets.Bridge.P1CorVerifyDQumleWitnessG
import MLEJets.Bridge.FarUBlocks

/-!
# `prop:qumle` on the concrete Gaussian experiment with the far bound (U2) from the block inputs of `cor:far`

Paper: `supp/part1.tex` l.676-679 (`prop:qumle`, *Far region*: "Assumption `ass:nlbeta`(i) gives the bounds of
`sec:far-brackets` […] and (iii) is `eq:far-bandK`: this is (U2)").

* **`cor_verify_d_qumle_blocks`**: `cor_verify_d_qumle_ball` with the far bound (U2) (`farDensProb → 0`) derived from
  the block inputs of `cor:far` (`farDensProb_tendsto_of_blocks`): a `FarBlockData` at each `n` (cover of the far set
  by cubes, brackets (FR1), the two blocks of (FR2), the separation (FR3) = `eq:far-bandK` on a lattice), the budget
  of `prop:far`, `κₙ → ∞` and `log 𝒩ₙ = o(κₙ)`. The construction of these blocks for this model on quasi-uniform
  designs (`sec:far-brackets` with `ass:nlbeta`(i),(iii)) is **not** done.
* `cor_verify_all_51i_blocks`: `cor_verify_all_51i_ball` ∧ `cor_verify_d_qumle_blocks` ∧ `w2_near_inputs`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.R1 GaussianLean.L2Compression GaussianLean.L2CosSin
  MLEJets.QuClose MLEJets.Part1Lower GaussianLean.Taper
open scoped ENNReal

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`prop:qumle` on the concrete Gaussian experiment, far bound from the block inputs of `cor:far`** (see the
module docstring). -/
theorem cor_verify_d_qumle_blocks [MeasurableSpace (P2Vec r)]
    (hd : 1 ≤ d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => P.ℓ P.ϑ0 P.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (P.sc b))
    (hsenv : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, |P.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ P.iτ → b ≠ P.iβ → ∀ ω, ‖fderiv ℝ (P.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (P.sc P.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * P.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ P.iτ → b ≠ P.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), P.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |L n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn Θc : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball P.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHi : (intrinsicInterior ℝ H).Nonempty) (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hLK : LikThm ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc H
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) O)
    (hii : SlowVar P.f0) {Dc : Set E} (hDci : (interior Dc).Nonempty) (h : ℕ → ℝ) (hh : ∀ n, 0 < h n)
    (hh0 : Tendsto h atTop (𝓝 0)) (hfillc : ∀ᶠ n in atTop, ∀ y ∈ Dc, ∃ i, dist (x n i) y ≤ h n)
    (ρc : ℕ → ℝ) (hρT : Tendsto ρc atTop atTop) (hρK : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ρc n ≤ c / h n)
    {CG : ℝ} {Lg : (Fin q → ℝ) → E → (E →L[ℝ] ℝ)} (hG : P.QuNearG Θc γ CG Lg)
    (hhK : ∃ ch Ch' : ℝ, 0 < ch ∧ 0 < Ch' ∧ ∀ᶠ n in atTop,
      ch ≤ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ∧ h n * (Kd n : ℝ) ^ ((d : ℝ)⁻¹) ≤ Ch')
    (hρ1 : ∀ t : ℝ, 0 < t → Tendsto (fun n => ρc n ^ d * (1 + Real.log (1 + t / h n)) ^ 2 / (t / h n) ^ d)
      atTop (𝓝 0))
    (hρ2 : ∀ t : ℝ, 0 < t → ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      Tendsto (fun n => ρc n ^ d / bSqP d (γ a) (t / h n)) atTop (𝓝 0))
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (t / h n) ≤
          (∫ ω in closedBall (0 : E) (t / h n),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {U : ℕ → Set (Fin q → ℝ)} (hsub : ∀ n, P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n ⊆ U n)
    {Af : ℕ → Set ((Fin q → ℝ) × P2Vec r)}
    (hAf : ∀ n, (U n \ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n) ×ˢ H₁ ⊆ Af n)
    {ι κ' : Type*} [DecidableEq κ'] {c₀ : ℝ}
    (B : ∀ n, MLEJets.FarBlocks.FarBlockData ((Fin q → ℝ) × P2Vec r) ι κ' c₀
      (((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
        (P.DrC L (P.ΔP L Kd x hx))).Sig n 0
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
          (P.DrC L (P.ΔP L Kd x hx))).η₀)
      (fun θ => ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
        (P.DrC L (P.ΔP L Kd x hx))).Sig n θ.1 θ.2) (Af n))
    (hbud : ∀ᶠ n in atTop, (B n).budget) (hκB : Tendsto (fun n => (B n).kap) atTop atTop)
    (hlog : Tendsto (fun n => Real.log ((B n).s.card) / (B n).kap) atTop (𝓝 0))
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) U H₁ S) :
    ConvP (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Γ n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀)⁻¹ *ᵥ
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.Z n
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ ω‖) := by
  exact P.cor_verify_d_qumle_ball hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl hDb hxD
    hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 hHc hHcv hHi hH₁ hH₁c hH₁n Wh O hLK
    hii hDci h hh hh0 hfillc ρc hρT hρK hG hhK hρ1 hρ2 hc4 hIV hsub hAf hκB
    (MLEJets.FarBlocks.farDensProb_tendsto_of_blocks _ B hbud hκB hlog) hη₁ hS

end NlBetaFamily

end MLEJets.NlBeta

namespace MLEJets.Bridge

/-- ** summary, with (U2) from the block inputs of `cor:far`**. -/
theorem cor_verify_all_51i_blocks.{u, v, w, y, z} :
    (type_of% @cor_verify_all_51i_ball.{u, v, w, y, z}) ∧
      (type_of% @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_blocks) ∧
      (type_of% @MLEJets.NlBeta.Witness.w2_near_inputs) :=
  ⟨@cor_verify_all_51i_ball, @MLEJets.NlBeta.NlBetaFamily.cor_verify_d_qumle_blocks,
    MLEJets.NlBeta.Witness.w2_near_inputs⟩

end MLEJets.Bridge
