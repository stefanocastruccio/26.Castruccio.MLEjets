import AsymptoticStats.LAMGrid

/-!
# The local asymptotic minimax theorem for a.e.-measurable estimators

`lamStatement_holds` (`AsymptoticStats.LAMGrid`) is stated for (everywhere) measurable estimators `Tₙ`. Since the local
alternatives are absolutely continuous with respect to the base laws (`Qₙʰ ≪ Pₙ`), the risks of `Tₙ` only depend on its
`Pₙ`-a.e. class, so the bound holds for every estimator sequence that is `Pₙ`-a.e. measurable.

* `lam_of_aemeasurable`: the local asymptotic minimax bound for `Pₙ`-a.e. measurable `Tₙ`;
* `lam_inner_sq_of_aemeasurable`: its squared-error form for linear combinations `⟪a, Tₙ⟫`.

No `sorry`, no `axiom`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology ENNReal RealInnerProductSpace

namespace AsymptoticStats

variable {q : ℕ} {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
  [∀ n, IsProbabilityMeasure (P n)] (Q : EuclideanSpace ℝ (Fin q) → ∀ n, Measure (Ω n))
  [∀ h n, IsProbabilityMeasure (Q h n)]
  (Δ : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (Λ : EuclideanSpace ℝ (Fin q) → ∀ n, Ω n → ℝ)

/-- **Local asymptotic minimax theorem, a.e.-measurable estimators**: under LAN with `Γ ≻ 0` (`Qₙʰ ≪ Pₙ`,
`dQₙʰ/dPₙ = exp Λₙ(h)`, `Λₙ(h) = ⟪h, Δₙ⟫ - hᵀΓh/2 + o_P(1)`, `Δₙ ⇒ N(0,Γ)`), for every estimator sequence `Tₙ` that
is `Pₙ`-a.e. measurable and every bowl-shaped lower semicontinuous loss `ℓ`,
`∫ ℓ dN(0,Γ⁻¹) ≤ sup_{I finite} liminf_n max_{h ∈ I} E_{Qₙʰ} ℓ(Tₙ - h)`. -/
theorem lam_of_aemeasurable {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hΔ : TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ))
    (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (hT : ∀ n, AEMeasurable (T n) (P n))
    (ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞) (hℓ : IsBowlShaped ℓ) (hlsc : LowerSemicontinuous ℓ) :
    ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
        liminf (fun n => I.sup fun h => ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n)) atTop := by
  have key : ∀ n h, ∫⁻ ω, ℓ (T n ω - h) ∂(Q h n) = ∫⁻ ω, ℓ ((hT n).mk _ ω - h) ∂(Q h n) := fun n h =>
    lintegral_congr_ae (Filter.EventuallyEq.fun_comp ((hQP h n).ae_le (hT n).ae_eq_mk) (fun t => ℓ (t - h)))
  simp only [key]
  exact lamStatement_holds q P Q Δ Λ Γ hΓ hQP hΛ hLAN hΔ _ (fun n => (hT n).measurable_mk) ℓ hℓ hlsc

/-- **Squared-error form for linear combinations, a.e.-measurable estimators**: under the hypotheses of
`lam_of_aemeasurable`, for every direction `a`, the worst-case (over finite sets of local alternatives) asymptotic mean
squared error of `⟪a, Tₙ⟫` is at least `aᵀΓ⁻¹a`. -/
theorem lam_inner_sq_of_aemeasurable {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Γ.PosDef) (hQP : ∀ h n, Q h n ≪ P n)
    (hΛ : ∀ h n, ∀ᵐ ω ∂(P n), ((Q h n).rnDeriv (P n) ω).toReal = Real.exp (Λ h n ω))
    (hLAN : ∀ h, ConvP P (fun n ω => Λ h n ω - (⟪h, Δ n ω⟫ - h.ofLp ⬝ᵥ Γ *ᵥ h.ofLp / 2)))
    (hΔ : TendstoInDistribution Δ atTop id P (multivariateGaussian 0 Γ))
    (T : ∀ n, Ω n → EuclideanSpace ℝ (Fin q)) (hT : ∀ n, AEMeasurable (T n) (P n))
    (a : EuclideanSpace ℝ (Fin q)) :
    ENNReal.ofReal (a.ofLp ⬝ᵥ Γ⁻¹ *ᵥ a.ofLp) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
        liminf (fun n => I.sup fun h => ∫⁻ ω, ENNReal.ofReal (⟪a, T n ω - h⟫ ^ 2) ∂(Q h n)) atTop := by
  rw [← lintegral_inner_sq_multivariateGaussian hΓ.inv.posSemidef a]
  exact lam_of_aemeasurable P Q Δ Λ hΓ hQP hΛ hLAN hΔ T hT _ (isBowlShaped_inner_sq a)
    (lowerSemicontinuous_inner_sq a)

end AsymptoticStats
