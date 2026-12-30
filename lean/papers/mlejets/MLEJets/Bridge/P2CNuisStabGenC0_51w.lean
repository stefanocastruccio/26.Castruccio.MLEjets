import MLEJets.Bridge.P2CNuisStabGen_51p

/-!
# `thm:part2`(c), general family: the condition `cₙₐ → 0` of `noisy_stab_eta`

`noisy_stab_eta` asks `cₙₐ = ∑ⱼ|cdirₙₐⱼ| → 0` for every coordinate. For ANY `NlBetaFamily` this follows
from the norming rates `Δₙₐ → 0` (every jet coordinate) and `Δₙ,β Lₙ → 0` (the centring of `τ` at `Lₙ`), which are the
rates of `prop:nlbeta`(a) (`Δ_{n,ββ} ≍ N_n^{-d/2} = o(1/Lₙ)`, supp/part2.tex l.595–597).

* **`NlBetaFamily.cdirSum_tendsto_zero`**;
* **`NlBetaFamily.noisy_stab_eta_rates`**: `noisy_stab_eta` with the input `cₙₐ → 0` replaced by these rates.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology Set MeasureTheory GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **`cₙₐ → 0` from the norming rates**, any `NlBetaFamily`. -/
theorem cdirSum_tendsto_zero (L : ℕ → ℝ) (Δ : ℕ → Fin (q + 1) → ℝ)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0)) (a : Fin (q + 1)) :
    Tendsto (fun n => P.cdirSum L Δ n a) atTop (𝓝 0) := by
  by_cases h : a = Fin.last q
  · simp [cdirSum, h]
  · simp only [cdirSum, h]
    set b := a.castPred h
    have hj : ∀ j, Tendsto (fun n => P.cdir L Δ n b j) atTop (𝓝 0) := fun j => by
      have e : ∀ n, P.cdir L Δ n b j = Δ n (Fin.castSucc b) * (Pi.single b 1 : Fin q → ℝ) j +
          2 * (Δ n (Fin.castSucc b) * L n) * ((Pi.single b 1 : Fin q → ℝ) P.iβ *
            (Pi.single P.iτ 1 : Fin q → ℝ) j) := fun n => by
        simp only [cdir, uncentreCLM_apply, P1ScoreFamily.jetΔ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      simp_rw [e]
      have h1 : Tendsto (fun n => Δ n (Fin.castSucc b) * (Pi.single b 1 : Fin q → ℝ) j) atTop (𝓝 0) := by
        simpa using (hΔ0 (Fin.castSucc b)).mul_const ((Pi.single b 1 : Fin q → ℝ) j)
      have h2 : Tendsto (fun n => 2 * (Δ n (Fin.castSucc b) * L n) * ((Pi.single b 1 : Fin q → ℝ) P.iβ *
          (Pi.single P.iτ 1 : Fin q → ℝ) j)) atTop (𝓝 0) := by
        by_cases hb : b = P.iβ
        · rw [hb]
          simpa using (hΔL.const_mul 2).mul_const ((Pi.single P.iβ 1 : Fin q → ℝ) P.iβ *
            (Pi.single P.iτ 1 : Fin q → ℝ) j)
        · have : (Pi.single b 1 : Fin q → ℝ) P.iβ = 0 := by simp [Ne.symm hb]
          simp [this]
      simpa using h1.add h2
    have := tendsto_finsetSum (Finset.univ : Finset (Fin q)) fun j _ => (hj j).abs
    simpa using this

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  (DrE : ℕ → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (D2rE : ℕ → Fin (q + 1) → (Fin (q + 1) → ℝ) → P2Vec r → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ →
    ((Fin (q + 1) → ℝ) →L[ℝ] ℝ))
  (Me : ℕ → Fin (q + 1) → (EuclideanSpace ℝ (Fin d) × Fin 2) ⊕ ℕ → ℝ)

/-- **`noisy_stab_eta` from the norming rates**: (c1), (c2), (c3) and the `P_{ϑ₀,η}` score difference at a nuisance
value `η` for ANY `NlBetaFamily`, with the input `cₙₐ → 0` discharged by `Δₙ → 0`, `Δₙ,βLₙ → 0`. -/
theorem noisy_stab_eta_rates (A : P2Atoms (q + 1) r K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    (hDr0 : ∀ n a z, DrE n 0 P.η0 z (Pi.single a 1) =
      P2CovData.dSymb (P.noisyBase L K xd Δ hΔ σ0sq hσ) n a z)
    (hL : (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).LocalM)
    (hR : (P.noisyRepM L K xd Δ hΔ σ0sq hσ DrE D2rE Me).RegL4)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hΔL : Tendsto (fun n => Δ n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0))
    {η : P2Vec r} {γ' Cη : ℝ} (hN : P.NuisDecayScore η γ' Cη) :
    let M := (P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A
    Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
    TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 ∧
    P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 M.η0) ∧
    TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0 :=
  P.noisy_stab_eta L K xd Δ hΔ σ0sq hσ DrE D2rE Me A hd hD hxD hDr0 hL hR
    (P.cdirSum_tendsto_zero L Δ hΔ0 hΔL) hN

end NlBetaFamily

end MLEJets.NlBeta
