import MLEJets.Bridge.P2NoisyJoint

/-!
# Part 2: maximum likelihood on the noisy model at every nuisance value, with attainment of the bound

Paper: `sections/part2.tex`, `thm:part2`(b): the maximum likelihood estimator of `ϑ^ε = (ϑ, σ_ε²)` (the nuisance fixed
or maximised jointly) is asymptotically efficient "whatever the value of the nuisance": under `P_{ϑ₀,η}`,
`Δₙ⁻¹(ϑ̂^ε - ϑ^ε₀) = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` and the bound of `thm:efficiency` at `η` is attained.

* `CovData.logLik_withη`, `CovData.maxSel_withη` (general): changing the reference point of covariance data changes
  the log-likelihood ratio by a function of the data only, so the maximizers are the same.
* `CovData.attainsAt_withη`, `CovData.convP_withη` (general): `AttainsAt` and the expansion at `η` do not see the
  reference point.
* **`noisy_attainsAt_eta`**: on the noisy model with (V3), an estimator with `T = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under
  `P_{ϑ₀,η}` attains the bound at `η` (for every `η ∈ H'`; LAN of the re-based family, `attainsAt_of_cov`).
* **`noisy_mle_joint_eta`**: joint maximum likelihood over `Uₙ × H` with data from `P_{ϑ₀,η}`, `η ∈ H`: expansion
  around `Γₙ(η)⁻¹Zₙ(η)` and attainment at `η` (`noisy_mle_joint` for `P.rebase`).
* **`noisy_mle_joint_eta_paper`**, **`noisy_mle_joint_paper'`**, **`noisy_mle_fixed_eta_paper''`**: the paper
  versions (natural norming of the truth, the parameter set `noisyLocSet Θ`), with `AttainsAt`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.L2Compression GaussianLean.L2CosSin
open GaussianLean.L2Noisy GaussianLean.Skeleton GaussianLean.Skeleton.LK

set_option linter.unusedSectionVars false
set_option autoImplicit false

noncomputable section

namespace CovData

variable {m : ℕ → ℕ} {q' : ℕ} {N : Type*}

/-- The log-likelihood ratio relative to `η` is the one relative to `η₀` plus a function of the data. -/
lemma logLik_withη (C : CovData m q' N) (η : N) (n : ℕ) (u : Fin q' → ℝ) (e : N)
    (y : EuclideanSpace ℝ (Fin (m n))) :
    ({ C with η₀ := η } : CovData m q' N).logLik n u e y = C.logLik n u e y +
      (Real.log (GaussianLean.Density.mvGaussianPDFReal (C.Sig n 0 C.η₀) y) -
        Real.log (GaussianLean.Density.mvGaussianPDFReal (C.Sig n 0 η) y)) := by
  simp only [CovData.logLik]
  rw [Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n _ e) y).ne'
      (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n 0 η) y).ne',
    Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n _ e) y).ne'
      (GaussianLean.Density.mvGaussianPDFReal_pos (C.Sig_pd n 0 C.η₀) y).ne']
  ring

/-- Maximizers of the log-likelihood do not depend on the reference point. -/
lemma isMaxOn_withη (C : CovData m q' N) (η : N) (n : ℕ) (U : Set (Fin q' → ℝ)) (H : Set N)
    (y : EuclideanSpace ℝ (Fin (m n))) (s : (Fin q' → ℝ) × N) :
    LK.IsMaxOn (fun u e => ({ C with η₀ := η } : CovData m q' N).logLik n u e y) U H s ↔
      LK.IsMaxOn (fun u e => C.logLik n u e y) U H s := by
  simp only [LK.IsMaxOn, logLik_withη, add_le_add_iff_right]

lemma maxSel_withη (C : CovData m q' N) (η : N) (Pm : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n))))
    (U : ℕ → Set (Fin q' → ℝ)) (H : Set N) (S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q' → ℝ) × N) :
    MaxSel ({ C with η₀ := η } : CovData m q' N).toExper.L Pm U H S ↔ MaxSel C.toExper.L Pm U H S := by
  unfold MaxSel
  have : ∀ n, {ω | ¬ LK.IsMaxOn (fun u e => ({ C with η₀ := η } : CovData m q' N).toExper.L n u e ω) (U n) H
      (S n ω)} = {ω | ¬ LK.IsMaxOn (fun u e => C.toExper.L n u e ω) (U n) H (S n ω)} := fun n => by
    ext ω; exact not_congr (isMaxOn_withη C η n (U n) H ω (S n ω))
  simp only [this]

lemma maxSel_of_eq {C₁ C₂ : CovData m q' N} {η : N} (hC : C₁ = { C₂ with η₀ := η })
    (η' : N) (U : ℕ → Set (Fin q' → ℝ)) (H : Set N)
    (S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q' → ℝ) × N) :
    MaxSel C₁.toExper.L (Pb C₁.toExper η') U H S ↔ MaxSel C₂.toExper.L (Pb C₂.toExper η') U H S := by
  subst hC; exact maxSel_withη C₂ η (Pb C₂.toExper η') U H S

/-- `AttainsAt` does not see the reference point. -/
lemma attainsAt_withη {C₁ C₂ : CovData m q' N} {η : N} (hC : C₁ = { C₂ with η₀ := η })
    (T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q' → ℝ) (η' : N) :
    AttainsAt C₁.toExper T η' ↔ AttainsAt C₂.toExper T η' := by
  subst hC; exact Iff.rfl

/-- The expansion at `η` around `Γₙ(η)⁻¹Zₙ(η)` does not see the reference point. -/
lemma convP_withη {C₁ C₂ : CovData m q' N} {η : N} (hC : C₁ = { C₂ with η₀ := η })
    (T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q' → ℝ) (η' : N) :
    ConvP (Pb C₁.toExper η') (fun n ω => ‖T n ω - (C₁.toExper.Γ n η')⁻¹ *ᵥ C₁.toExper.Z n η' ω‖) ↔
      ConvP (Pb C₂.toExper η') (fun n ω => ‖T n ω - (C₂.toExper.Γ n η')⁻¹ *ᵥ C₂.toExper.Z n η' ω‖) := by
  subst hC; exact Iff.rfl

end CovData

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The bridge of the re-based family is the original bridge with reference point `η`. -/
lemma covData_rebase_eq {η : P2Vec r} (hη : η ∈ P.H') :
    ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData =
      { (P.noisyCov K x Δ hΔ σ0sq hσ).covData with η₀ := η } :=
  CovData.eq_withη (P.covData_rebase_Sig K x Δ hΔ σ0sq hσ hη) (P.covData_rebase_dSig K x Δ hΔ σ0sq hσ hη)

/-- `JointC2` (`ass:score`(a)) does not depend on the reference point. -/
lemma jointC2_rebase {η : P2Vec r} (hη : η ∈ P.H') (hJ : P.JointC2) : (P.rebase hη).JointC2 := hJ

/-- **Attainment of the bound at every `η ∈ H'`** on the noisy model with norming `Δ` satisfying (V3): if
`Tₙ = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}`, then `T` is regular and attains the bound at `η`. Route: the LAN
conditions at the truth of the re-based family (`noisy_gaussCond0`), `attainsAt_of_cov`, and the change of
reference point. -/
theorem noisy_attainsAt_eta [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn) {η : P2Vec r} (hη : η ∈ P.H')
    {T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : ConvP (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η)
      (fun n ω => ‖T n ω - ((P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
        (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.Z n η ω‖)) :
    AttainsAt (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper T η := by
  set C' := (P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ
  have hC := P.covData_rebase_eq K x Δ hΔ σ0sq hσ hη
  have h0 := (P.rebase hη).noisy_gaussCond0 K x Δ hΔ σ0sq hσ (P2Atoms.triv (q + 1) r K) hU hD hxD hK hΔ0 hnJ hnE
  have g0 := C'.gaussCond0_covData (P2Atoms.triv (q + 1) r K) h0
  have hT' := (CovData.convP_withη hC T η).2 hT
  have := attainsAt_of_cov C'.covData.isCovExper_toExper g0.lan g0.hnorm
    (fun i j => tendsto_const_nhds.congr fun n => (sub_self _).symm) (T := T) hT'
  exact (CovData.attainsAt_withη hC T η).1 this

variable {H : Set (P2Vec r)}

/-- **`thm:part2`(b), joint maximum likelihood under `P_{ϑ₀,η}` for every `η ∈ H`**, norming `Δ` with (V3): every
selection of maximizers over `Uₙ × H` of the likelihood (data from `P_{ϑ₀,η}`) satisfies
`ϑ̂ = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` and attains the bound at `η`. Named: `hJ` (`ass:score`(a)), `hkl` (`ass:identeps` at the
truth `(ϑ₀,η)`, i.e. for the re-based family), `hEig` (field (F4) at `η`). -/
theorem noisy_mle_joint_eta (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    (hJ : P.JointC2) (hHc : IsCompact H) (hHv : Convex ℝ H) {η : P2Vec r} (hηH : η ∈ H) (hH : H ⊆ P.H')
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η' ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ ((P.rebase (hH hηH)).noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η')
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n η)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η) U H S) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hη := hH hηH
  have hC := P.covData_rebase_eq K x Δ hΔ σ0sq hσ hη
  have hS' : MaxSel ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData.toExper η) U H S := by
    exact (CovData.maxSel_of_eq hC η _ _ S).2 hS
  have hEig' : EigBdd fun n => ((P.rebase hη).noisyCov K x Δ hΔ σ0sq hσ).covData.info n (P.rebase hη).η0 := by
    simpa only [P.covData_rebase_info K x Δ hΔ σ0sq hσ hη, rebase_η0] using hEig
  have hexp := (P.rebase hη).noisy_mle_joint K x Δ hΔ σ0sq hσ hU hd hD hxD hK hΔ0 hnJ hnE
    (P.jointC2_rebase hη hJ) hHc hHv hηH hH hUball hhull hkl hEig' hS'
  have h1 := (CovData.convP_withη hC (fun n ω => (S n ω).1) η).1 hexp
  exact ⟨h1, P.noisy_attainsAt_eta K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE hη h1⟩

section Paper

open MLEJets.NlMass Metric GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:part2`(b), joint maximum likelihood "whatever the value of the nuisance", from the paper's conditions**:
natural norming of the truth, the parameter set `noisyLocSet Θ`, `H ⊆ H'` compact convex, data from `P_{ϑ₀,η}` with
`η ∈ H`. Conclusion: `ϑ̂ = Γₙ(η)⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and attainment of the bound at `η`.
Named, all paper assumptions: the conditions of `ass:nlnondeg` at `(ϑ₀,η₀)` and at `(ϑ₀,η)`, `hJ` (`ass:score`(a)),
`hkl` (`ass:identeps` at the truth `(ϑ₀,η)`). -/
theorem noisy_mle_joint_eta_paper (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hJ : P.JointC2) (hHc : IsCompact H) (hHv : Convex ℝ H) (hH : H ⊆ P.H') {η : P2Vec r} (hηH : η ∈ H)
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η' ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤
        ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η')
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hEig := P.noisy_eigBdd_eta K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD (hH hηH)
    hslowη hdiffη hgradη hblη hgrη
  exact P.noisy_mle_joint_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hJ hHc hHv hηH hH
    (P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ) (P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU)
    hkl hEig hS

include hσ in
/-- **`thm:part2`(b), joint maximum likelihood at the truth `η₀`, with attainment**: `noisy_mle_joint_paper` plus
`AttainsAt` at `η₀` (same hypotheses). -/
theorem noisy_mle_joint_paper' (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hJ : P.JointC2) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper P.η0)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ExpandsUnder X (fun n ω => (S n ω).1) P.η0 P.η0 ∧ AttainsAt X (fun n ω => (S n ω).1) P.η0 := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have h1 := P.noisy_mle_joint_paper K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD hΘ hΘU
    hJ hHc hHv hη₀ hH hkl hS
  exact ⟨h1, P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE P.η0_mem h1⟩

include hσ in
/-- **`thm:part2`(b), maximum likelihood with the nuisance fixed at `η ∈ H'`, under `P_{ϑ₀,η}`, with attainment**:
`noisy_mle_fixed_eta_paper'` restated for the original bridge (the likelihood ratio relative to the truth `η₀`, which
has the same maximizers), plus `AttainsAt` at `η`. -/
theorem noisy_mle_fixed_eta_paper'' (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    (hdiff : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1))
    (hgrad : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hbl : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2)
    (hgr : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 P.η0 ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 P.η0 ω (Pi.single b 1)) ^ 2)
    {D : Set E} (hDi : (interior D).Nonempty) (hx : ∀ n, Function.Injective (x n))
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (x n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) {η : P2Vec r} (hη : η ∈ P.H')
    (hslowη : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 η ω))
    (hdiffη : ∀ b, Differentiable ℝ fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1))
    (hgradη : ∃ Cg : ℝ, ∀ b (ω : E),
      ‖fderiv ℝ (fun ω : E => P.Dℓ P.θ0 η ω (Pi.single b 1)) ω‖ ≤ Cg * wP (P.γ b + 1) ω)
    (hblη : ∃ cb > 0, ∀ᶠ K' : ℝ in atTop, ∀ b, cb * ∫ ω in (closedAnnulus 1 K' : Set E), (1 + ‖ω‖) ^ (-(2 * P.γ b)) ≤
      ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2)
    (hgrη : ∃ lam > 0, ∀ᶠ K' : ℝ in atTop, ∀ vj : Fin q → ℝ,
      lam * ∑ b, vj b ^ 2 * ∫ ω in (closedAnnulus 1 K' : Set E), P.Dℓ P.θ0 η ω (Pi.single b 1) ^ 2 ≤
        ∫ ω in (closedAnnulus 1 K' : Set E), (∑ b, vj b * P.Dℓ P.θ0 η ω (Pi.single b 1)) ^ 2)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
      ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η)
    {S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ConvP (Pb X η) (fun n ω => ‖(S n ω).1 - (X.Γ n η)⁻¹ *ᵥ X.Z n η ω‖) ∧
      AttainsAt X (fun n ω => (S n ω).1) η := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.noisy_hinfo K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill)
  have hC := P.covData_rebase_eq K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hη
  have hS' : MaxSel ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
      (Pb ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
      (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S := by
    exact (CovData.maxSel_of_eq hC η _ _ S).2 hS
  have hexp := P.noisy_mle_fixed_eta_paper' K x σ0sq hσ hU hd hγd hslow hdiff hgrad hbl hgr hDi hx hK hfill hD hxD
    hη hslowη hdiffη hgradη hblη hgrη hΘ hΘU hkl hS'
  have h1 := (CovData.convP_withη hC (fun n ω => (S n ω).1) η).1 hexp
  exact ⟨h1, P.noisy_attainsAt_eta K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hD hxD
    (hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn) hΔ0 hnJ hnE hη h1⟩

end Paper

end P1ScoreFamily

end

end MLEJets.Bridge
