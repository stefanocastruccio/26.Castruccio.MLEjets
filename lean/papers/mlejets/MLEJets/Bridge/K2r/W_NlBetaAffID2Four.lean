import MLEJets.W.NlBetaAffID2Four
import MLEJets.Bridge.K2r.NlBetaMaternAff

/-! Generated (version 51m): the theorems of `W/NlBetaAffID2Four.lean` used by
`thm:part2`(c), restated (names `…_K2r`) with two sets, `D` (bounded, holds the locations) and `D₂` (nonempty interior,
carries the fill-distance condition), and WITHOUT distinct locations: the injectivity hypothesis is replaced by
`(hx : True)` (it was only used for the whitening of the separated LPR sub-design in `constr2_mixed_concrete(_pow)`,
whose injectivity follows from the separation). Proofs as in the originals. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBetaW
open MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 1600000 in
/-- **(ID2) on the near region `P2near(1, L, 4, box)`** (as `affID2_near`, through `affID2_at4`) (the input `hID2` of `affFamilyK_nlbeta_c_box_ID2`): there is `C₂ ≥ 0` with
`tr(G⁻¹X_fG⁻¹X_f) ≤ C₂(u₀² + u₁² + 1)` eventually on `P2near(1, L, 4, box)`. -/
theorem affID2_near4_K2r (s : ℝ) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) {B : Fin (2 + 1) → ℝ} :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) 1 L 4
        (P2box ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) B) n,
      (((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω) *
        ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η0)⁻¹ *
        specCov volume ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).x n)
          (fun ω => (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n u η0 ω -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).F n 0 η0 ω)).trace ≤ C₂ * (u 0 ^ 2 + u 1 ^ 2 + 1) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set M := max P.Cβ 2
  have hM : 0 ≤ M := le_max_of_le_right zero_le_two
  have hPβ : P.β0 = β0 := rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdl : (d : ℝ) < 2 * β0 := by rw [← hPβ]; exact P.dim_lt
  have hβ0 : 0 < β0 := by linarith
  obtain ⟨Cm, hCm0, hat⟩ := affID2_at4 a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hxD
  obtain ⟨⟨c₁, C₁, hc₁, hord⟩, -⟩ := linkNlBeta_natΔ_orders_K2r a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq
    hσ hL hD hDi hxD hx A0 hK hfill
  set C₁' := max C₁ 0
  refine ⟨Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁', by positivity, ?_⟩
  have hLT := tendsto_L_of_K hβ0 hL hK
  have hgap : 0 < Wq.h := by (have := Wq.pos; have := Wq.lt; linarith)
  have hgap2 : 0 < β0 - d / 2 := by linarith
  filter_upwards [hK.eventually_ge_atTop 1, hord, hLT.eventually_gt_atTop 0,
    hLT.eventually_ge_atTop (4 / (Wq.h)), hLT.eventually_ge_atTop (8 * M / (β0 - d / 2))]
    with n hK1 hordn hL0 hLg hLδ u hu
  set Δ := P.natΔ L K xd σ0sq
  have hbox : ∀ i, |Δ n i * u i| ≤ B i := hu.1
  have hnear : |Δ n 1 * u 1| < 4 / L n := hu.2
  set v1 := Δ n 1 * u 1
  have hv1L : |v1| * L n ≤ 4 := by
    have := (lt_div_iff₀ hL0).1 hnear; linarith
  have h2L : 4 / L n ≤ Wq.h := by
    rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hgap] at hLg; linarith
  have hv1lo : -(Wq.h) ≤ v1 := by
    have := neg_abs_le v1; linarith
  have hδ : 2 * M * |v1| ≤ β0 - d / 2 := by
    have h4 : 8 * M / L n ≤ β0 - d / 2 := by
      rw [div_le_iff₀ hL0]; rw [div_le_iff₀ hgap2] at hLδ; linarith
    have : 2 * M * |v1| ≤ 2 * M * (4 / L n) := mul_le_mul_of_nonneg_left hnear.le (by positivity)
    calc 2 * M * |v1| ≤ 2 * M * (4 / L n) := this
      _ = 8 * M / L n := by ring
      _ ≤ _ := h4
  have h := hat n u (B 0) hK1 (hbox 0) hv1L hv1lo hδ
  refine h.trans ?_
  set N := noiseFreq β0 (K n)
  have hNd : N ^ (d : ℝ) = N ^ d := Real.rpow_natCast N d
  rw [hNd]
  have hN0 : 0 ≤ N ^ d := by
    have : 0 < N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < K n by omega)) _
    positivity
  have o0 : (Δ n 0 * u 0) ^ 2 * N ^ d ≤ C₁' * u 0 ^ 2 := by
    have := (hordn 0).2
    have e : (Δ n 0 * u 0) ^ 2 * N ^ d = (Δ n (Fin.castSucc 0) ^ 2 * N ^ d) * u 0 ^ 2 := by
      rw [show (Fin.castSucc (0 : Fin 2) : Fin (2 + 1)) = 0 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have o1 : (Δ n 1 * u 1) ^ 2 * N ^ d ≤ C₁' * u 1 ^ 2 := by
    have := (hordn 1).2
    have e : (Δ n 1 * u 1) ^ 2 * N ^ d = (Δ n (Fin.castSucc 1) ^ 2 * N ^ d) * u 1 ^ 2 := by
      rw [show (Fin.castSucc (1 : Fin 2) : Fin (2 + 1)) = 1 from rfl]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _)) (sq_nonneg _)
  have hC1 : 0 ≤ C₁' := le_max_right _ _
  have hE := (Real.exp_pos (2 * B 0)).le
  calc Real.exp (2 * B 0) * (2 * ((Δ n 0 * u 0) ^ 2 + M ^ 2 * (Δ n 1 * u 1) ^ 2)) * (Cm * N ^ d)
      = Real.exp (2 * B 0) * 2 * Cm * ((Δ n 0 * u 0) ^ 2 * N ^ d + M ^ 2 * ((Δ n 1 * u 1) ^ 2 * N ^ d)) := by ring
    _ ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * u 0 ^ 2 + M ^ 2 * (C₁' * u 1 ^ 2)) := by
        gcongr
    _ ≤ Real.exp (2 * B 0) * 2 * (1 + M ^ 2) * Cm * C₁' * (u 0 ^ 2 + u 1 ^ 2 + 1) := by
        have hX : 0 ≤ Real.exp (2 * B 0) * 2 * Cm * C₁' := by positivity
        have : C₁' * u 0 ^ 2 + M ^ 2 * (C₁' * u 1 ^ 2) ≤ C₁' * ((1 + M ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + 1)) := by
          have h0 := sq_nonneg (u 0); have h1 := sq_nonneg (u 1); have hm2 := sq_nonneg M
          have : u 0 ^ 2 + M ^ 2 * u 1 ^ 2 ≤ (1 + M ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + 1) := by nlinarith
          nlinarith
        calc Real.exp (2 * B 0) * 2 * Cm * (C₁' * u 0 ^ 2 + M ^ 2 * (C₁' * u 1 ^ 2))
            ≤ Real.exp (2 * B 0) * 2 * Cm * (C₁' * ((1 + M ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring

end MLEJets.NlBetaW
end
