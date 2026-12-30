import MLEJets.NlBetaQuLikThm
import MLEJets.Bridge.P1PropQumle51nFull

/-!
# `prop:qumle` with the nuisance known through the library's likelihood theorem `LikThm`

`likThm_repQ_eta0` proves `thm:lk-main` (`LikThm`, every part) for the concrete experiment and the
representation `repQ` with `H = {η₀}`; so's `prop_qumle_paper_51k'` (whose only named input was `LikThm`)
holds unconditionally with `H = H₁ = {η₀}`.

* `likNear_repQ_eta0`, `likD1_repQ_eta0`: the parts (c3), (d1) (structures `LikNear`, `LikD1`);
* **`prop_qumle_paper_51n_full_LK`**: `prop_qumle_paper_51k'` with `LikThm` discharged (same statement as
  `prop_qumle_paper_51n_full`, other proof).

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

/-- **`thm:lk-main`(c3), (d1) (`LikNear`) for the concrete experiment with the nuisance known.** -/
theorem likNear_repQ_eta0 [MeasurableSpace (P2Vec r)] (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (C0 RΘ CF BH : ℝ)
    (Θc : Set (Fin q → ℝ))
    (hD2 : ∀ θ ∈ Θc, ∀ ω b', HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single b' 1)) (D2ℓ θ P.η0 ω b') θ)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T,
      P.cptN L (P.ΔP L Kd x hx) n u ∈ Θc)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r)) :
    LikNear ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc {P.η0}
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) O :=
  (P.likThm_repQ_eta0 L Kd x hx Wh D2ℓ γ C0 RΘ CF BH Θc hD2 hD2c hball O).toNear

/-- **`thm:lk-main`(d1) (`LikD1`) for the concrete experiment with the nuisance known.** -/
theorem likD1_repQ_eta0 [MeasurableSpace (P2Vec r)] (L : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n)) (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)) (γ : Fin q → ℝ) (C0 RΘ CF BH : ℝ)
    (Θc : Set (Fin q → ℝ))
    (hD2 : ∀ θ ∈ Θc, ∀ ω b', HasFDerivAt (fun t => P.Dℓ t P.η0 ω (Pi.single b' 1)) (D2ℓ θ P.η0 ω b') θ)
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    (hball : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T,
      P.cptN L (P.ΔP L Kd x hx) n u ∈ Θc)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r)) :
    LikD1 ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
      (P.repQ L Kd x (P.ΔP L Kd x hx) Wh D2ℓ (fun j => wP (γ j)) (cutP (2 * C0) L) RΘ CF BH Θc {P.η0}
        (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)) O :=
  (P.likThm_repQ_eta0 L Kd x hx Wh D2ℓ γ C0 RΘ CF BH Θc hD2 hD2c hball O).toD1

/-- **`prop:qumle`, both claims, nuisance known, through `LikThm`**: `prop_qumle_paper_51k'` with
`hLK := likThm_repQ_eta0` (same hypotheses and conclusion as `prop_qumle_paper_51n_full`). -/
theorem prop_qumle_paper_51n_full_LK [MeasurableSpace (P2Vec r)]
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
    (hH0 : H = {P.η0}) (hH₁0 : H₁ = {P.η0})
    (Wh : (P.p1CovC L Kd x (P.ΔP L Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU L (P.ΔP L Kd x hx) Θn (cutP C0 L) n,
        c4 * P.QpT L (P.ΔP L Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC L Kd x (P.ΔP L Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (P.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (P.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.L
      (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀) (fun n => {u | P.cptN L (P.ΔP L Kd x hx) n u ∈ Θn}) H₁ S) :
    (ConvP (Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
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
      (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ ω‖)) ∧
      ∃ c CL : ℝ, 0 < c ∧
      Tendsto (fun n => Pb ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx
          (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx)) (P.DrC L (P.ΔP L Kd x hx))).toExper
        ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
          (P.DrC L (P.ΔP L Kd x hx))).toExper.η₀ n
        {ω | ∃ θ ∈ P.farSet L (P.ΔP L Kd x hx) Θn H₁ (cutP C0 L) n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
          ((P.p1CovC L Kd x (P.ΔP L Kd x hx)).toCovData hx (P.p1CovC_pos L Kd x (P.ΔP L Kd x hx))
            (P.DrC L (P.ΔP L Kd x hx))).toExper.L n θ.1 θ.2 ω})
        atTop (𝓝 0) := by
  subst hH0 hH₁0
  obtain ⟨hP, -⟩ := P.nlbetaN_near_paper hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl
    hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 isCompact_singleton (convex_singleton _)
    (by rw [intrinsicInterior_singleton]; exact singleton_nonempty _) subset_rfl isClosed_singleton
    (singleton_nonempty _) Wh (P.klG1 L Kd x hx) (P.klG2 L Kd x hx)
  have hball : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : Fin q → ℝ) T,
      P.cptN L (P.ΔP L Kd x hx) n u ∈ Θc := fun T =>
    (hP.2.1 T).mono fun n hn u hu => (hn hu).1
  exact P.prop_qumle_paper_51k' hd L Kd x hx Lω hCL hLd hLb γ hγ hsdiff hsenv hsgrad hβgrad hgr hbl
    hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ hΘn0 hmargin hC0 isCompact_singleton (convex_singleton _)
    (by rw [intrinsicInterior_singleton]; exact singleton_nonempty _) subset_rfl isClosed_singleton
    (singleton_nonempty _) Wh O
    (P.likThm_repQ_eta0 L Kd x hx Wh D2ℓ γ C0 RΘ CF BH Θc (fun θ hθ ω b' => hN2.D2 θ hθ P.η0 rfl ω b') hD2c
      hball O) hF3 hc4 hIV hFarB hMη hC0' hgradAll (mem_singleton _) hS

end NlBetaFamily

end MLEJets.NlBeta
