import MLEJets.Bridge.ContrKEquiRepQ51y

/-!
# the contrast nuisance remainder for `repQ` from the chaos equicontinuity

`contrNuisRem_repQ_of_chaosEqui`: under the hypotheses of `nuisDm_trace_tendsto_repQ` and `AllHyp` of the full data
with `repQ` on `U, 𝒰, H_a, H₁`, for any injective contrast matrices `Aₙ`,
`ContrNuisRem (contrCov C A).toExper H₁` holds once the whitened contrast chaos field is asymptotically
equicontinuous on `{‖u‖ ≤ T} × H_a` (`CovChaosEqui`). The pointwise matrix limits (`contrNuisDm_trace_tendsto_repQ`,
`contrNuisK_tendsto_repQ`) and the equicontinuity of `𝒦ᴬ` (`contrKEqui_repQ`) are derived.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.Skeleton.LK GaussianLean.L2Compression GaussianLean.L2CosSin
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`ContrNuisRem` for the contrast data of `repQ` from the chaos equicontinuity** (pointwise part and
`𝒦ᴬ`-equicontinuity derived, see the module docstring). -/
theorem contrNuisRem_repQ_of_chaosEqui (hd : 0 < d) (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (Δ : ℕ → Fin q → ℝ) (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x Δ).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (b : ℕ → ℝ)
    (RΘ CF BH : ℝ) {Θc : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} (kl₁ kl₂ : ℕ → (Fin q → ℝ) → ℝ)
    (hN : P.QuNearF Θc H (fun j => GaussianLean.R1.wP (γ j)) RΘ CF BH)
    {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη) {K Dm : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ θ ∈ Θc, ∀ η ∈ H, ∀ ω, |P.ℓ θ η ω - P.ℓ θ P.η0 ω| ≤ K * GaussianLean.R1.wP γ' ω)
    (hDm : ∀ η ∈ H, ‖η - P.η0‖ ≤ Dm)
    (hdens : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n ω, (P.p1CovC L Kd x Δ).DT n ω ≤ ENNReal.ofReal C₀)
    (hΔ : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0)) (hΔL : Tendsto (fun n => Δ n P.iβ * L n) atTop (𝓝 0))
    {cs : ℝ} (hcs : 0 < cs) (hK1 : ∀ n, 1 ≤ Kd n)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {pbar bbar : ℝ} (hbbar : 0 ≤ bbar) (hpb : 2 * bbar ≤ pbar) (hs : (d : ℝ) < 2 * P.β0 - pbar)
    (hbn : ∀ᶠ n in atTop, b n ≤ bbar) (Atr : ℕ → ℝ) (hA1 : ∀ᶠ n in atTop, 1 ≤ Atr n)
    (hrate : Tendsto (fun n => (Kd n : ℝ) ^ (2 * P.β0 / d) * Atr n ^ ((d : ℝ) - (2 * P.β0 - pbar))) atTop (𝓝 0))
    (hΔA : Tendsto (fun n => Δ n P.iβ * Real.log (1 + Atr n)) atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0))
    {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (Kd n)) (Fin (k n)) ℝ) (hA : ∀ n, Function.Injective (A n).mulVec)
    (U 𝒰 : ℕ → Set (Fin q → ℝ)) (Ha H₁ : Set (P2Vec r))
    (hAll : AllHyp ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)).toExper
      (P.repQ L Kd x Δ Wh D2ℓ (fun j => GaussianLean.R1.wP (γ j)) b RΘ CF BH Θc H kl₁ kl₂) U 𝒰 Ha H₁)
    (hV : CovChaosEqui (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA) Ha) :
    ContrNuisRem (contrCov ((P.p1CovC L Kd x Δ).toCovData hx (P.p1CovC_pos L Kd x Δ) (P.DrC L Δ)) A hA).toExper H₁ := by
  have hP := hAll.1
  have hHk : IsCompact Ha := hP.2.2.2.2.1
  have hη0 : P.η0 ∈ Ha := hP.2.2.2.2.2.2.1
  have hH₁H : H₁ ⊆ Ha := hP.2.2.2.2.2.2.2.2.1
  have hH₁c : IsClosed H₁ := hP.2.2.2.2.2.2.2.2.2.1
  exact contrNuisRem_of_mat_equi _ hHk hη0 hH₁H hH₁c
    (fun u η hη => ⟨P.contrNuisDm_trace_tendsto_repQ hd L Kd x Δ hx Wh D2ℓ γ b RΘ CF BH kl₁ kl₂ hN (hSB := hSB) (hK := hK) (hdec := hdec) (hDm := hDm) (hdens := hdens) (hΔ := hΔ) (hΔL := hΔL) (hcs := hcs) (hK1 := hK1) (hsep := hsep) (hbbar := hbbar) (hpb := hpb) (hs := hs) (hbn := hbn) (Atr := Atr) (hA1 := hA1) (hrate := hrate) (hΔA := hΔA) (hb0 := hb0) (A := A) (hA := hA) U 𝒰 Ha H₁ hAll u η hη,
      P.contrNuisK_tendsto_repQ hd L Kd x Δ hx Wh D2ℓ γ b RΘ CF BH kl₁ kl₂ hN (hSB := hSB) (hK := hK) (hdec := hdec) (hDm := hDm) (hdens := hdens) (hΔ := hΔ) (hΔL := hΔL) (hcs := hcs) (hK1 := hK1) (hsep := hsep) (hbbar := hbbar) (hpb := hpb) (hs := hs) (hbn := hbn) (Atr := Atr) (hA1 := hA1) (hrate := hrate) (hΔA := hΔA) (hb0 := hb0) (A := A) (hA := hA) U 𝒰 Ha H₁ hAll u η hη⟩) hV
    (P.contrKEqui_repQ hd L Kd x Δ hx Wh D2ℓ γ b RΘ CF BH kl₁ kl₂ hN (hSB := hSB) (hK := hK) (hdec := hdec) (hDm := hDm) (hdens := hdens) (hb0 := hb0) (A := A) (hA := hA) U 𝒰 Ha H₁ hAll)

end NlBetaFamily

end MLEJets.NlBeta
