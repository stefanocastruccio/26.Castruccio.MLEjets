import MLEJets.NlBetaMaternPhi
import MLEJets.NlBetaNoise
import MLEJets.NlBetaCross

/-!
# `prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`: the noise inputs discharged

`nlbeta_infoConcl_matern2` with the noise information `hee` (`nlbeta_noise_lower`, `prop:nlnoise`(i)) and the
decoupling `hcross` (`nlbeta_hcross`, `prop:nlnoise`(ii) with the logarithmic envelopes of `τ^c` and `β`,
`hB_tau_beta`) discharged.

* **`nlbeta_infoConcl_matern2_full`**: `NlBetaInfoConcl` for a family with jet `(τ, β)` and `s_β = −log(a₀ + |ω|²)`,
  from the design/scale hypotheses and the logarithmic envelope systems (`henv`, `hmlow`, `hmA`, `hoA`) only.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`**, with `ass:nlbeta`(ii), the norms of `phiK`, the
noise information and the decoupling discharged. -/
theorem nlbeta_infoConcl_matern2_full_K2r (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  refine P.nlbeta_infoConcl_matern2_K2r L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD hx A hK hii m hmd hβm h hh hh0 hfill Kp hKp
    hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr Cs g' mm o hgm hmm hom henv hcg hcm hmlow hmA hoA h2 ha₀ hsβ
    (ce := 1 / (4 * σ0sq ^ 2)) (by positivity)
    (P.nlbeta_noise_lower L K xd Δ hΔ σ0sq hσ hd hD hxD A hK)
    (P.nlbeta_hcross L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hK fun a => P.hB_tau_beta L K hL a (h2 a))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`**, with `ass:nlbeta`(ii), the norms of `phiK`, the
noise information and the decoupling discharged. -/
theorem nlbeta_infoConcl_matern2_full (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d :=
  nlbeta_infoConcl_matern2_full_K2r P L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD trivial A hK hii m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr Cs g' mm o hgm hmm hom henv hcg hcm hmlow hmA hoA h2 ha₀ hsβ

end NlBetaFamily

end MLEJets.NlBeta
