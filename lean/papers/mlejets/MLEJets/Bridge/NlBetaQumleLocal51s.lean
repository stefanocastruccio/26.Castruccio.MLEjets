import MLEJets.Bridge.NlBetaExtend51r
import MLEJets.Bridge.P1PropQumle51oFull

/-!
# `prop:qumle` for the paper's local family `NlBetaLocal`

Review 51r, recommendation R2. `NlBetaLocal.exists_extend` (`NlBetaExtend51r.lean`) extends the paper's family on
`Θ' × H'` to a global `NlBetaFamily` that agrees with it (`ℓ` and `Dℓ`) on `(Θc + B(0,δ)) × H'`. Here the transfer of
`prop:qumle` (`prop_qumle_paper_51o_gen_Full'`) to the local family is made formal:

* `NlBetaLocal.sc`, `NlBetaLocal.sigK`: the score symbols `s_b = ∂_b log f_{ϑ₀,η₀}` and `σ_K` of the local family.
* `NlBetaLocal.extend_ℓ0`, `extend_sc`, `extend_sigK`: any global family agreeing with `L` near `Θc × H'` (with
  `ϑ₀ ∈ Θc`) has the same `log f_{ϑ₀,η₀}`, `s_b`, `σ_K`.
* **`NlBetaLocal.prop_qumle_local_51s`**: for every such global family `P` (one exists: `exists_extend`), both claims
  of `prop:qumle` for the centred-coordinate model of `P` over `Θ × H₁`, with the truth-level hypotheses
  (`hLd`, `hsdiff`, `hsenv`, `hsgrad`, `hβgrad`, `hgr`, `hbl`), the centre ball `hΘn0` and the `ω`-gradient bound
  `hgradAll` on `Θc × H` (`H ⊆ H'`) stated on the local family `L`. The remaining structural hypotheses
  (`QuNearF`/`F2`/`F3w`, `QuNuisSB`, `QuFarB`, `hIV`, `hD2c`, `Wh`, `O`) and the model/maximiser are those of `P`;
  they involve `ℓ` only on `Θc × H'` (where `P = L`) or at the truth.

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

namespace NlBetaLocal

variable {q r : ℕ} (L : NlBetaLocal q r d)

/-- The score symbols `s_b = ∂_b log f_{ϑ₀,η₀}` of the local family. -/
def sc (b : Fin q) (ω : E) : ℝ := L.Dℓ L.ϑ0 L.η0 ω (Pi.single b 1)

/-- `σ_{K,b} = s_b + 2 log K · 1_{b = β}` for the local family. -/
def sigK (K : ℝ) (b : Fin q) (ω : E) : ℝ := L.sc b ω + if b = L.iβ then 2 * Real.log K else 0

lemma near_of_mem {Θc : Set (Fin q → ℝ)} {δ : ℝ} (hδ : 0 < δ) {θ : Fin q → ℝ} (hθ : θ ∈ Θc) :
    ∃ θ' ∈ Θc, ‖θ - θ'‖ < δ := ⟨θ, hθ, by simpa using hδ⟩

section Agree

variable {L} (P : NlBetaFamily q r d) {Θc : Set (Fin q → ℝ)} (h0 : L.ϑ0 ∈ Θc) {δ : ℝ} (hδ : 0 < δ)
  (hϑ : P.ϑ0 = L.ϑ0) (hη : P.η0 = L.η0) (hiβ : P.iβ = L.iβ)
  (hagree : ∀ θ : Fin q → ℝ, (∃ θ' ∈ Θc, ‖θ - θ'‖ < δ) → ∀ η ∈ L.H', ∀ ω,
      P.ℓ θ η ω = L.ℓ θ η ω ∧ P.Dℓ θ η ω = L.Dℓ θ η ω)
include h0 hδ hϑ hη hagree

lemma extend_ℓ0 : P.ℓ P.ϑ0 P.η0 = L.ℓ L.ϑ0 L.η0 := by
  funext ω; rw [hϑ, hη]; exact (hagree _ (near_of_mem hδ h0) _ L.η0_mem ω).1

lemma extend_sc (b : Fin q) : P.sc b = L.sc b := by
  funext ω
  show P.Dℓ P.ϑ0 P.η0 ω (Pi.single b 1) = L.Dℓ L.ϑ0 L.η0 ω (Pi.single b 1)
  rw [hϑ, hη, (hagree _ (near_of_mem hδ h0) _ L.η0_mem ω).2]

include hiβ in
lemma extend_sigK (K : ℝ) (b : Fin q) : P.sigK K b = L.sigK K b := by
  funext ω
  show P.sc b ω + (if b = P.iβ then 2 * Real.log K else 0) = L.sc b ω + if b = L.iβ then 2 * Real.log K else 0
  rw [extend_sc P h0 hδ hϑ hη hagree, hiβ]

omit h0 in
lemma extend_ℓ {θ : Fin q → ℝ} (hθ : θ ∈ Θc) {η} (hηH : η ∈ L.H') : P.ℓ θ η = L.ℓ θ η := by
  funext ω; exact (hagree _ (near_of_mem hδ hθ) _ hηH ω).1

end Agree

set_option maxHeartbeats 1600000 in
/-- **`prop:qumle` for the paper's local family** (both claims, over `Θ × H₁`, `H₁ ⊆ H` closed nonempty), for any
global `NlBetaFamily` `P` that agrees with `L` (`ℓ`, `Dℓ`, truth, coordinates) on `(Θc + B(0,δ)) × H'`; such a `P`
exists by `exists_extend`. The truth-level hypotheses and `hgradAll` are stated on `L`; see the module docstring. -/
theorem prop_qumle_local_51s [MeasurableSpace (P2Vec r)] (P : NlBetaFamily q r d) {Θc : Set (Fin q → ℝ)}
    (h0 : L.ϑ0 ∈ Θc) {δ : ℝ} (hδ : 0 < δ) (hϑ : P.ϑ0 = L.ϑ0) (hη : P.η0 = L.η0) (hiτ : P.iτ = L.iτ)
    (hiβ : P.iβ = L.iβ)
    (hagree : ∀ θ : Fin q → ℝ, (∃ θ' ∈ Θc, ‖θ - θ'‖ < δ) → ∀ η ∈ L.H', ∀ ω,
      P.ℓ θ η ω = L.ℓ θ η ω ∧ P.Dℓ θ η ω = L.Dℓ θ η ω)
    (hd : 1 ≤ d) (Lc : ℕ → ℝ) (Kd : ℕ → ℕ) (x : ∀ n, Fin (Kd n) → E)
    (hx : ∀ n, Function.Injective (x n))
    (Lω : E → (E →L[ℝ] ℝ)) {CL : ℝ} (hCL : 0 ≤ CL)
    (hLd : ∀ ω : E, ω ≠ 0 → HasFDerivAt (fun ω => L.ℓ L.ϑ0 L.η0 ω) (Lω ω) ω)
    (hLb : ∀ ω : E, ω ≠ 0 → ‖Lω ω‖ ≤ CL * wP 1 ω)
    (γ : Fin q → ℝ) (hγ : ∀ b, 0 ≤ γ b ∧ 2 * γ b ≤ d) {Ce Cg : ℝ}
    (hsdiff : ∀ b, Differentiable ℝ (L.sc b))
    (hsenv : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, |L.sc b ω| ≤ Ce * wP (γ b) ω)
    (hsgrad : ∀ b, b ≠ L.iτ → b ≠ L.iβ → ∀ ω, ‖fderiv ℝ (L.sc b) ω‖ ≤ Cg * wP (γ b + 1) ω)
    (hβgrad : ∀ ω, ‖fderiv ℝ (L.sc L.iβ) ω‖ ≤ Cg * (1 + ‖ω‖)⁻¹)
    (hgr : ∃ lam > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ w : Fin q → ℝ,
      lam * ∑ b, w b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), L.sigK K' b ω ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, w b * L.sigK K' b ω) ^ 2)
    (hbl : ∃ cb > (0 : ℝ), ∀ᶠ K' : ℝ in atTop, ∀ b, b ≠ L.iτ → b ≠ L.iβ →
      cb * bSqP d (γ b) K' ≤ ∫ ω in (closedAnnulus 1 K' : Set E), L.sc b ω ^ 2)
    {D : Set E} (hDb : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {K₂ : Set E} (hK₂ : (interior K₂).Nonempty) (hK : Tendsto (fun n => (Kd n : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ K₂, ∃ i, dist (x n i) y ≤ Ch * (Kd n : ℝ) ^ (-(1 / (d : ℝ))))
    {cs : ℝ} (hcs : 0 < cs)
    (hsep : ∀ n j k, j ≠ k → cs * (Kd n : ℝ) ^ (-(1 / (d : ℝ))) ≤ dist (x n j) (x n k))
    {BL : ℝ} (hL : ∀ n, |Lc n - Real.log (Kd n) / d| ≤ BL) (hK1 : ∀ n, 1 ≤ Kd n)
    {Θn : Set (Fin q → ℝ)} {H H₁ : Set (P2Vec r)} {RΘ CF BH : ℝ}
    (hN : P.QuNearF Θc H (fun j => wP (γ j)) RΘ CF BH)
    {D2ℓ : (Fin q → ℝ) → P2Vec r → E → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
    (hN2 : P.QuNearF2 Θc H (fun j => wP (γ j)) CF D2ℓ)
    {ρ : ℝ} (hρ : 0 < ρ) (hΘn0 : ball L.ϑ0 ρ ⊆ Θn) (hmargin : ∀ θ ∈ Θn, ball θ ρ ⊆ Θc)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hHc : IsCompact H) (hHcv : Convex ℝ H) (hHH' : H ⊆ L.H') (hH₁ : H₁ ⊆ H)
    (hH₁c : IsClosed H₁) (hH₁n : H₁.Nonempty)
    {H' : Set (P2Vec r)} {γ' Cη : ℝ} {Dη : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] ℝ)}
    {D2η : (Fin q → ℝ) → P2Vec r → E → (P2Vec r →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    {Dθη : (Fin q → ℝ) → P2Vec r → E → ((Fin q → ℝ) →L[ℝ] P2Vec r →L[ℝ] ℝ)}
    (hSB : P.QuNuisSB Θc H H' (fun j => GaussianLean.R1.wP (γ j)) γ' Cη Dη D2η Dθη)
    (Wh : (P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).Whitening)
    (O : Opq (fun n => EuclideanSpace ℝ (Fin (Kd n))) q (P2Vec r))
    (hD2c : ∀ ω b', ContinuousOn (fun θ => D2ℓ θ P.η0 ω b') Θc)
    {CG : ℝ} (hF3 : P.QuNearF3w Θc γ CG)
    {c4 C4 : ℝ} (hc4 : 0 < c4)
    (hIV : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ᶠ n in atTop,
      ∀ u ∈ P.calU Lc (P.ΔP Lc Kd x hx) Θn (cutP C0 Lc) n,
        c4 * P.QpT Lc (P.ΔP Lc Kd x hx) n u γ (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)) ≤
          (∫ ω in closedBall (0 : E) (s * (Kd n : ℝ) ^ ((d : ℝ)⁻¹)),
            (P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).rE n u P.η0 ω ^ 2) + C4)
    {βm βp cP CP Mη G cb K₀ : ℝ}
    (hFarB : P.QuFarB Θc Θn H H₁ βm βp cP CP Mη cb K₀) (hMη : 0 ≤ Mη) (hC0' : 1 < C0)
    (hgradAll : ∀ θ ∈ Θc, ∀ η ∈ H, Differentiable ℝ (L.ℓ θ η) ∧
      ∀ ω, ‖fderiv ℝ (L.ℓ θ η) ω‖ ≤ G * (1 + ‖ω‖)⁻¹)
    {η₁ : P2Vec r} (hη₁ : η₁ ∈ H₁)
    {S : ∀ n, EuclideanSpace ℝ (Fin (Kd n)) → (Fin q → ℝ) × P2Vec r}
    (hS : MaxSel ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.L
      (Pb ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀) (fun n => {u | P.cptN Lc (P.ΔP Lc Kd x hx) n u ∈ Θn}) H₁ S) :
    (ConvP (Pb ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀)
      (fun n ω => ‖(S n ω).1 - (((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.Γ n
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀)⁻¹ *ᵥ
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.Z n
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
      (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀ ω‖)) ∧
      ∃ c CL : ℝ, 0 < c ∧
      Tendsto (fun n => Pb ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx
          (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx)) (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper
        ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
          (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.η₀ n
        {ω | ∃ θ ∈ P.farSet Lc (P.ΔP Lc Kd x hx) Θn H₁ (cutP C0 Lc) n, -(c / 2 * Kd n * Real.log (Kd n) ^ (-CL)) ≤
          ((P.p1CovC Lc Kd x (P.ΔP Lc Kd x hx)).toCovData hx (P.p1CovC_pos Lc Kd x (P.ΔP Lc Kd x hx))
            (P.DrC Lc (P.ΔP Lc Kd x hx))).toExper.L n θ.1 θ.2 ω})
        atTop (𝓝 0) := by
  have hℓ0 := extend_ℓ0 P h0 hδ hϑ hη hagree
  have hsc := extend_sc P h0 hδ hϑ hη hagree
  have hsig := extend_sigK P h0 hδ hϑ hη hiβ hagree
  refine P.prop_qumle_paper_51o_gen_Full' hd Lc Kd x hx Lω hCL ?_ hLb γ hγ (Ce := Ce) (Cg := Cg) (G := G) ?_ ?_ ?_ ?_ ?_ ?_
    hDb hxD hK₂ hK hfill hcs hsep hL hK1 hN hN2 hρ (by rw [hϑ]; exact hΘn0) hmargin hC0 hHc hHcv hH₁ hH₁c hH₁n
    hSB Wh O hD2c hF3 hc4 hIV hFarB hMη hC0' ?_ hη₁ hS
  · intro ω hω; rw [hℓ0]; exact hLd ω hω
  · intro b; rw [hsc]; exact hsdiff b
  · intro b h1 h2 ω; rw [hsc]; exact hsenv b (hiτ ▸ h1) (hiβ ▸ h2) ω
  · intro b h1 h2 ω; rw [hsc]; exact hsgrad b (hiτ ▸ h1) (hiβ ▸ h2) ω
  · intro ω; rw [hiβ, hsc]; exact hβgrad ω
  · simpa only [hsig] using hgr
  · obtain ⟨cb, hcb, hev⟩ := hbl
    refine ⟨cb, hcb, hev.mono fun K' hK' b h1 h2 => ?_⟩
    rw [hsc]; exact hK' b (hiτ ▸ h1) (hiβ ▸ h2)
  · intro θ hθ η hηH
    rw [extend_ℓ P hδ hϑ hη hagree hθ (hHH' hηH)]; exact hgradAll θ hθ η hηH

end NlBetaLocal

end MLEJets.NlBeta
