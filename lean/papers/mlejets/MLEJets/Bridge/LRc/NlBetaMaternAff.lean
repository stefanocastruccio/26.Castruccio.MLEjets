import MLEJets.NlBetaMaternAff
import MLEJets.Bridge.LRc.Data
import MLEJets.Bridge.LRc.NlBetaMaternDesign

/-! Generated (version 51m): the theorems of `NlBetaMaternAff.lean` used by
`thm:part2`(c) (a)(iii)+(b) (`affFamilyK_nlbeta_b`), restated on locally regular designs (`ass:nlregular`, bundled as
`NlRegData`; Construction 4 via `constr4_mixed_concrete`); names `…_LR51`. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
section Family
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)
end Family
section Info
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)
open MLEJets.Bridge GaussianLean.Taper in

open MLEJets.Bridge GaussianLean.Taper in
/-- **`prop:nlbeta`(a) for the Matérn family with any link** (in particular `affLinkData`): `NlBetaInfoConcl` for
its noisy model in centred coordinates, on designs in a bounded set with nonempty interior, distinct points, fill
distance `≤ C K_n^{-1/d}`, `K_n → ∞`, `L_n = log N_n`. No family hypothesis is left. -/
theorem nlbeta_infoConcl_linkFamily_LR51 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (Δ : ℕ → Fin (2 + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
    (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd) :
    NlBetaInfoConcl
      (fun n => (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0)
      (Fin.castSucc 0) (Fin.castSucc 1) (fun n => noiseFreq β0 (K n)) d :=
  (linkNlBeta a B ha hdm hmβ τ0 η0).nlbeta_infoConcl_matern2_design_LR51 L K xd Δ hΔ σ0sq hσ hd hL hD
    hxD hx A hK (linkNlBeta_slowVar a B ha hdm hmβ τ0 η0) hLR
    (fun b => by fin_cases b <;> simp [linkNlBeta]) (ha η0) (linkNlBeta_score_β a B ha hdm hmβ τ0 η0)

end Info
end MLEJets.NlBeta
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
section Family
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)
end Family
section Info
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)
open MLEJets.Bridge GaussianLean.Taper in
open GaussianLean.Taper in

open GaussianLean.Taper in
/-- **`HypNlBetaInfo` for the link family with the natural norming** (as `nlbeta_hypNlBetaInfo_maternFamily_nat`). -/
theorem nlbeta_hypNlBetaInfo_linkFamily_nat_LR51 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd)
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaInfo (Fin.last 2) := by
  have hc := fun Δ hΔ => nlbeta_infoConcl_linkFamily_LR51 a B ha hdm hmβ τ0 η0 hd L K xd Δ hΔ σ0sq hσ hL hD hxD
    hx A hK hLR
  intro _ _
  exact (linkNlBeta a B ha hdm hmβ τ0 η0).nlbeta_infoEps L K xd
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq)
    σ0sq hσ hd (linkNlBeta_jet a B ha hdm hmβ τ0 η0) hD hxD A hK hcK hKn (hc _ _)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_hnorm L K xd ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hd
      (linkNlBeta_jet a B ha hdm hmβ τ0 η0) hD hxD A hK (hc _ _)) Ds hCm hmenv

end Info
end MLEJets.NlBeta
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
section Family
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)
end Family
section Info
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)
open MLEJets.Bridge GaussianLean.Taper in
open GaussianLean.Taper in

/-- **The orders of the natural norming for the link family**: `Δₐ² ≍ N_n^{-d}` on the jet and `Δₐ log N_n → 0`
(`natΔ_orders`). -/
theorem linkNlBeta_natΔ_orders_LR51 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd) :
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ j : Fin 2,
      c₁ ≤ (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq β0 (K n) ^ d ∧
      (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) ^ 2 * noiseFreq β0 (K n) ^ d ≤ C₁) ∧
    ∀ j : Fin 2, Tendsto (fun n => (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n (Fin.castSucc j) *
      Real.log (noiseFreq β0 (K n))) atTop (𝓝 0) :=
  (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_orders L K xd (Δ := (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ hd (linkNlBeta_jet a B ha hdm hmβ τ0 η0) hD hxD
    A hK (nlbeta_infoConcl_linkFamily_LR51 a B ha hdm hmβ τ0 η0 hd L K xd _ _ σ0sq hσ hL hD hxD hx A hK hLR)

end Info
end MLEJets.NlBeta
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
section Family
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)
end Family
section Info
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)
open MLEJets.Bridge GaussianLean.Taper in
open GaussianLean.Taper in
open GaussianLean.Taper in

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the link family** (as `nlbeta_hypNlBetaLocal_maternFamily_nat`): local atoms read on an
`L²` representation `R` based at `η₀`; inputs `R.LocalM`, (F5) of `R`, the non-local atoms of (c) on `H`. -/
theorem nlbeta_hypNlBetaLocal_linkFamily_nat_LR51 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd)
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    {X : Type*} [MeasurableSpace X] (R : L2Rep (2 + 1) (P2Vec r) K X) (dl : ℕ) {C₀ : ℝ}
    (hη : R.η₀ = η0) (hLoc : R.LocalM) (h5 : R.HF5 C₀ dl)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel (A.withL2Local R dl)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  intro hb hdes
  obtain ⟨-, c, Cc, hc, hev⟩ := nlbeta_hypNlBetaInfo_linkFamily_nat_LR51 a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL
    hD hxD hx (A.withL2Local R dl) hK hLR hcK hKn Ds hCm hmenv hb hdes
  have hnz := (linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_noise L K xd σ0sq hσ hd hD hxD A hK
  exact P2GaussCovData.hypNlBetaLocal_of_l2 (D := ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss) A hη hLoc h5 (fun n => (K n : ℝ)) hc
    (hev.mono fun n hn => hn.2.2) (Cn := 4 * σ0sq ^ 2) (fun e he => by
      have he' : e = Fin.last 2 := (Option.some.inj he).symm
      subst he'
      exact hnz) H hH Ds hb hdes

end Info
end MLEJets.NlBeta
end

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.Skeleton MLEJets.Bridge
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
section Family
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0)
end Family
section Info
variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (B : SmLinkData βm β0) (ha : ∀ η, 0 < a η)
  (hdm : (d : ℝ) < 2 * βm) (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)
open MLEJets.Bridge GaussianLean.Taper in
open GaussianLean.Taper in
open GaussianLean.Taper in
open GaussianLean.Taper in

open GaussianLean.Taper in
/-- **`HypNlBetaLocal` for the link family on the concrete representation** (as
`nlbeta_hypNlBetaLocal_maternFamily_rep`): base point and (F5) discharged; remaining local input `LocalM`. -/
theorem nlbeta_hypNlBetaLocal_linkFamily_rep_LR51 (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → E)
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd)
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (DrE : ℕ → (Fin (2 + 1) → ℝ) → P2Vec r → (E × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (D2rE : ℕ → Fin (2 + 1) → (Fin (2 + 1) → ℝ) → P2Vec r → (E × Fin 2) ⊕ ℕ → ((Fin (2 + 1) → ℝ) →L[ℝ] ℝ))
    (Me : ℕ → Fin (2 + 1) → (E × Fin 2) ⊕ ℕ → ℝ)
    (hLoc : ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me).LocalM)
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design (((linkNlBeta a B ha hdm hmβ τ0 η0).noisyCov L K xd
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
        (A.withL2Local ((linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM L K xd
          ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me) d)))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d) :
    Ds.HypNlBetaLocal (fun n => (K n : ℝ)) H := by
  obtain ⟨C₀, h5⟩ := (linkNlBeta a B ha hdm hmβ τ0 η0).noisyRepM_hF5 L K xd
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
    ((linkNlBeta a B ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ DrE D2rE Me hd hD hxD
  exact nlbeta_hypNlBetaLocal_linkFamily_nat_LR51 a B ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hxD hx A hK
    hLR hcK hKn _ d (C₀ := C₀) rfl hLoc h5 H hH Ds hCm hmenv

end Info
end MLEJets.NlBeta
end
