import MLEJets.NlBetaInfoPaper
import MLEJets.Bridge.LRc.Data
import MLEJets.Bridge.LRc.NlBetaJetLower

/-! Generated (version 51m): the theorems of `NlBetaInfoPaper.lean` used by
`thm:part2`(c) (a)(iii)+(b) (`affFamilyK_nlbeta_b`), restated on locally regular designs (`ass:nlregular`, bundled as
`NlRegData`; Construction 4 via `constr4_mixed_concrete`); names `…_LR51`. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module Matrix
open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.R1 GaussianLean.Taper
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`prop:nlbeta`(a) on the noisy model with the smoothness as a coordinate**, from the named inputs listed in
the module docstring. -/
theorem nlbeta_infoConcl_paper_LR51 (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) {K₁ : Set E} (hK₁c : IsCompact K₁) (hK₁i : (interior K₁).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    {c₁r C₁r : ℝ} (hc₁r : 0 < c₁r)
    (hreg : ∀ᶠ n in atTop, MLEJets.Part1Lower.NlRegularAt m (xd n) ((K n : ℕ) : ℝ) (h n) c₁r C₁r K₁)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, (1 + Kp n) ^ (2 * P.β0) / ((K n : ℕ) : ℝ) ≤ CK)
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
    (hND : AssNlBetaNondeg (fun Kf => (closedAnnulus 1 Kf : Set E)) P.phiK)
    {cφ : ℝ} (hcφ : 0 < cφ)
    (hφlow : ∀ᶠ Kf in atTop, ∀ b, cφ * Kf ^ d ≤ ∫ ω in (closedAnnulus 1 Kf : Set E), P.phiK Kf b ω ^ 2)
    {ce Cj : ℝ} (hce : 0 < ce)
    (hee : ∀ᶠ n in atTop, ce * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a, a ≠ Fin.last q →
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          a (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) a| ≤
        2 * δ * Real.sqrt (noiseFreq P.β0 (K n) ^ d * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ)))
    (hupJ : ∀ᶠ n in atTop, ∀ b : Fin q, b ≠ P.iτ → b ≠ P.iβ →
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.castSucc b) (Fin.castSucc b) ≤ Cj * noiseFreq P.β0 (K n) ^ d) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  set c : ℕ → (Fin (q + 1) → ℝ) → ℝ := fun n v => P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ
  obtain ⟨c₀, hc₀, hnd⟩ := P.hnd_of_nondeg L hd hND hcφ hφlow Kp ρ hKpT (hρT.eventually_ge_atTop 1) hρK hρr
  obtain ⟨c', hc', hjet⟩ := P.nlbeta_jet_lower_LR51 L K xd Δ hΔ σ0sq hσ hd A hii hK₁c hK₁i hx m hmd hβm h hh hh0 hc₁r hreg Kp hKp
    hKpT hKpN ρ hρT hρK Cs c g' mm o hgm hmm hom henv hcg hcm hmlow hmA hoA hc₀ hnd
  refine P.nlbeta_infoConcl_of_jet L K xd Δ hΔ σ0sq hσ hd hL hD hxD A hK Kp (fun n => 2 * (L n - Real.log (Kp n)))
    c hc' hcK hce (fun n v => ?_) hLK hKpN' hjet hee hcross hupJ
  simp only [c, yK, ite_true]
  ring

end NlBetaFamily
end MLEJets.NlBeta
end
