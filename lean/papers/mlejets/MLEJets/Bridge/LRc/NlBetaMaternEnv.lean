import MLEJets.NlBetaMaternEnv
import MLEJets.Bridge.LRc.Data
import MLEJets.Bridge.LRc.NlBetaMaternInfo

/-! Generated (version 51m): the theorems of `NlBetaMaternEnv.lean` used by
`thm:part2`(c) (a)(iii)+(b) (`affFamilyK_nlbeta_b`), restated on locally regular designs (`ass:nlregular`, bundled as
`NlRegData`; Construction 4 via `constr4_mixed_concrete`); names `…_LR51`. -/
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

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`, from the design and scale hypotheses only**:
`nlbeta_infoConcl_matern2_full` with the logarithmic envelope system `maternLa_envSys` of
`g'_{n,v} = v_βL_{a₀}(K'_n)`. -/
theorem nlbeta_infoConcl_matern2_scales_LR51 (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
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
    (hKp0 : ∀ n, 0 < Kp n)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  classical
  set iβ' := Fin.castSucc P.iβ
  have hCa := maternCa_nonneg ha₀
  have hCa2 : 2 ≤ maternCa a₀ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ a₀ + 1)
    unfold maternCa; have := abs_nonneg (Real.log (a₀ / (2 * (a₀ + 1)))); linarith
  have herase : Finset.univ.erase P.iτ = {P.iβ} := by
    rw [P.univ_eq_pair h2, Finset.erase_insert (by simpa using P.τβ)]
  have hSig1 : ∀ v : Fin (q + 1) → ℝ, ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| = |v iβ'| := fun v => by
    rw [herase, Finset.sum_singleton]
  set CA : ℝ := max (4 * maternCa a₀) (15 + 2 / a₀)
  refine P.nlbeta_infoConcl_matern2_full_LR51 L K xd Δ hΔ σ0sq hσ hd hL hD hK₁c hK₁i hxD hx A hK hii m hmd hβm h hh hh0 hc₁r hreg
    Kp hKp hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr 2 (fun n v ω => v iβ' * maternLa a₀ (Kp n) ω)
    (fun n v ω => 4 * maternCa a₀ * |v iβ'| * lamE (Kp n)⁻¹ ω)
    (fun n v ω => (15 + 2 / a₀) * |v iβ'| * (1 + ‖ω‖)⁻¹)
    (fun n v => measurable_const.mul (measurable_maternLa a₀ (Kp n)))
    (fun n v => measurable_const.mul (measurable_const.add
      ((Real.measurable_log.comp (measurable_const.mul (measurable_const.add measurable_norm))).abs)))
    (fun n v => measurable_const.mul ((measurable_const.add measurable_norm).inv))
    (fun n v S => maternLa_envSys hd ha₀ (hKp0 n) (v iβ') S) ?_ (cm := 4 * maternCa a₀) (CA := CA)
    (by positivity) ?_ ?_ ?_ h2 ha₀ hsβ
  · -- `c_v + g' = s_v`
    intro n v ω
    rw [P.symb_eq_split, herase, Finset.sum_singleton, hsβ]
    simp only [yK, ite_true, maternLa]
    have hK2 : (Kp n) ^ 2 ≠ 0 := pow_ne_zero 2 (hKp0 n).ne'
    rw [Real.log_div (by positivity) hK2, Real.log_pow]
    push_cast; ring
  · intro n v ω hω
    rw [hSig1]
    have := one_le_lamE (Kp n)⁻¹ ω
    have h0 : 0 ≤ 4 * maternCa a₀ * |v iβ'| := by positivity
    nlinarith
  · intro n v ω hω
    rw [hSig1]
    have h0 : 0 ≤ |v iβ'| * lamE (Kp n)⁻¹ ω := mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_lamE _ _))
    have := mul_le_mul_of_nonneg_right (le_max_left (4 * maternCa a₀) (15 + 2 / a₀)) h0
    simp only [CA]; linarith [show 4 * maternCa a₀ * |v iβ'| * lamE (Kp n)⁻¹ ω =
      4 * maternCa a₀ * (|v iβ'| * lamE (Kp n)⁻¹ ω) by ring,
      show max (4 * maternCa a₀) (15 + 2 / a₀) * |v iβ'| * lamE (Kp n)⁻¹ ω =
      max (4 * maternCa a₀) (15 + 2 / a₀) * (|v iβ'| * lamE (Kp n)⁻¹ ω) by ring]
  · intro n v ω hω
    rw [hSig1]
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have hw : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    have h0 : 0 ≤ |v iβ'| * (1 + ‖ω‖)⁻¹ := mul_nonneg (abs_nonneg _) hw
    have hCA : 15 + 2 / a₀ ≤ CA := le_max_right _ _
    have hCA0 : 0 ≤ CA := le_trans (by positivity) hCA
    calc (15 + 2 / a₀) * |v iβ'| * (1 + ‖ω‖)⁻¹ = (15 + 2 / a₀) * (|v iβ'| * (1 + ‖ω‖)⁻¹) := by ring
      _ ≤ CA * (|v iβ'| * (1 + ‖ω‖)⁻¹) := mul_le_mul_of_nonneg_right hCA h0
      _ ≤ CA * (|v iβ'| * (1 + ‖ω‖)⁻¹ * lamE (Kp n)⁻¹ ω) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h0 hl) hCA0
      _ = _ := by ring

end NlBetaFamily
end MLEJets.NlBeta
end
