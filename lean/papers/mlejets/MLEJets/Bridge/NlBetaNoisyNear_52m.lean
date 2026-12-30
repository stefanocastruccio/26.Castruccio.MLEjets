import MLEJets.Bridge.NlBetaNoisyStab_52m
import MLEJets.Bridge.P2L2LocalAtoms
import MLEJets.Bridge.P2NlBetaC2

/-!
# `prop:nlbeta`(c), near region, general family: (E) and the local hypotheses at the model level

Paper: `supp/part2.tex`, proof of (b) and of the near region in (c) (l.594–613): "Fix `C₀ ≥ 2` and
`Θ_near = Θ ∩ {|β−β₀| < C₀/L}`; we verify Section `sec:lk-hyp` in centred coordinates with `Uₙ` the image of
`Θ_near × S` and `𝒰ₙ` that of `(Θ' ∩ {|β−β₀| < 2C₀/L}) × S'` […] (F1)–(F5), (E), (N), (B) by Theorem `thm:lk-verify`,
truncated case."

For the noisy model `(P.noisyCov …).toModel (A.withL2Local R dl)` of a GENERAL `NlBetaFamily`, with the local atoms read
on the concrete representation `R = noisyRepB_52m` (`NlBetaNoisySymb_52m`):

* `noisyRawU_52m`: the image of `Θ_c × {σ₀²e^t : |t| ≤ κ}` in centred local coordinates (`Θ_c = Θ'` in the paper);
* `P2near_subset_noisyCalU_52m`: `P2near(C, noisyRawU) ⊆ noisyCalU` with the band `bₙ = max(C/Lₙ, 0)`;
* **`nlbeta_hypE_near_52m`**: (E) on `𝒰ₙ × H` at the model level, `𝒰ₙ = P2near(2C₀, noisyRawU)` (any `C₀`, the paper's
  `2C₀`), from `ass:F`(i)–(ii) on `Θ' × H` (`QuNearF`, `QuNearF2`, given by `NlBetaAss_52m`);
* **`nlbeta_hypNlBetaLocal_52m`**: `HypNlBetaLocal` (local hypotheses (F2)–(F4), (F5) and (B)-atoms on `H`) of the
  model, from `LocalM` (`noisyRepB_localM_52m`), (F5) (`noisyRepM_hF5`), the eigenvalue bounds of `Γₙ` and the noise
  clause (both from `prop:nlbeta`(a)) and the non-local atoms on `H`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
  (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (b : ℕ → ℝ) (κ Cs : ℝ)

/-- **The image of `Θ_c × S'` in centred local coordinates**, `S' = {σ₀²e^t : |t| ≤ κ}`:
`{u : ϑ(n, jet u) ∈ Θ_c, |Δₙₑuₑ/σ₀²| ≤ κ}`. -/
def noisyRawU_52m (Θc : Set (Fin q → ℝ)) (n : ℕ) : Set (P2Vec (q + 1)) :=
  {u | P.cptN L (jetΔ Δ) n (jetRest q u.ofLp) ∈ Θc ∧ |nc Δ σ0sq n * u (Fin.last q)| ≤ κ}

/-- `P2near(C, noisyRawU) ⊆ noisyCalU` with the band `bₙ = max(C/Lₙ, 0)`. -/
lemma P2near_subset_noisyCalU_52m (A : P2Atoms (q + 1) r K) (Θc : Set (Fin q → ℝ)) (C0 : ℝ) (n : ℕ)
    {u : P2Vec (q + 1)}
    (hu : u ∈ P2near ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A) (Fin.castSucc P.iβ) L C0
      (P.noisyRawU_52m L Δ σ0sq κ Θc) n) :
    u.ofLp ∈ P.noisyCalU_52m L Δ σ0sq Θc (fun n => max (C0 / L n) 0) κ n := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu
  refine ⟨⟨h1, ?_⟩, h2⟩
  have e : jetΔ Δ n P.iβ * jetRest q u.ofLp P.iβ = Δ n (Fin.castSucc P.iβ) * u (Fin.castSucc P.iβ) := rfl
  rw [e]
  exact h3.le.trans (le_max_left _ _)

/-- **(E) on the near region at the model level** (`thm:lk-verify`, truncated case): for the model whose local atoms
are read on `noisyRepB_52m` (band `bₙ = max(2C₀/Lₙ, 0)`), (E) holds on `P2near(2C₀, noisyRawU) × H` for every
`C₀`, from `ass:F`(i)–(ii) on `Θ_c × H` and `C_* ≥ max(CsN R C_F B_H, 1)`. -/
theorem nlbeta_hypE_near_52m (A : P2Atoms (q + 1) r K) (dl : ℕ) {Θc : Set (Fin q → ℝ)} {H : Set (P2Vec r)}
    {R CF BH : ℝ} (hN : P.QuNearF Θc H w R CF BH) (hN2 : P.QuNearF2 Θc H w CF D2ℓ) (hκ : 0 ≤ κ)
    (C0 : ℝ) (hCs : max (CsN R CF BH) 1 ≤ Cs) :
    let M := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel
      (A.withL2Local (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * C0 / L n) 0) κ Cs) dl)
    M.HypE (P2near M (Fin.castSucc P.iβ) L (2 * C0) (P.noisyRawU_52m L Δ σ0sq κ Θc)) H := by
  intro M
  have hE := P.noisyRepB_HE_52m D2ℓ w L K xd Δ hΔ σ0sq hσ (fun n => max (2 * C0 / L n) 0) κ Cs hN hN2
    (fun n => le_max_right _ _) hκ hCs
  filter_upwards [hE] with n hn u hu η hη
  exact hn u.ofLp (P.P2near_subset_noisyCalU_52m L K xd Δ hΔ σ0sq hσ κ _ Θc (2 * C0) n hu) η hη

/-- **`HypNlBetaLocal` of the general-family model** with the local atoms read on `noisyRepB_52m`: from `LocalM`
of the representation, (F5) (designs in a bounded set, `d ≥ 1`), the eigenvalue bounds of `Γₙ(η₀)` and the noise
clause `Δₙₑ²nobsₙ ≤ C`, `Δₙₑ → 0` (`prop:nlbeta`(a)), and the non-local atoms on `H`. -/
theorem nlbeta_hypNlBetaLocal_52m (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hL : (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs).LocalM) (nobs : ℕ → ℝ) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel
      (A.withL2Local (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs) d)).Γn n P.η0) c C)
    {Cn : ℝ} (hnoise : (∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * nobs n ≤ Cn) ∧
      Tendsto (fun n => Δ n (Fin.last q)) atTop (𝓝 0))
    (H : Set (P2Vec r))
    (hH : ∀ η ∈ H, (∃ c1 C1 : ℝ, 0 < c1 ∧ ∀ᶠ n in atTop, c1 ≤ A.specLo n 0 η ∧ A.specHi n 0 η ≤ C1) ∧
      (∀ᶠ n in atTop, ∀ η' ∈ segment ℝ P.η0 η, A.nuis1 n 0 η') ∧ A.baseB η)
    (Ds : P2Design ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel
      (A.withL2Local (P.noisyRepB_52m D2ℓ w L K xd Δ hΔ σ0sq hσ b κ Cs) d))) :
    Ds.HypNlBetaLocal nobs H := by
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 L K xd Δ hΔ σ0sq hσ (P.noisyDrB_52m L Δ σ0sq) (P.noisyD2rB_52m D2ℓ L Δ σ0sq)
    (fun n a z => Cs * (Δ n a * P.noisyEnvB_52m w L b σ0sq κ n a z)) hd hD hxD
  exact P2GaussCovData.hypNlBetaLocal_of_l2 (D := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toGauss) A rfl hL h5 nobs hc
    hEig (Cn := Cn) (fun e he => by
      have he' : e = Fin.last q := (Option.some.inj he).symm
      subst he'
      exact hnoise) H hH Ds

end NlBetaFamily

end MLEJets.NlBeta
