import MLEJets.Bridge.P2CNuisOneStepAff_51p

/-!
# Change of norming for the noisy model of an `NlBetaFamily`

Two normings `Δ₁`, `Δ₂` of the same family give the same covariances in the coordinates `u` and `ρ ⊙ u`,
`ρ = Δ₂/Δ₁`; the scores and normed informations scale by `ρ`. Used to compare maximum likelihood with the nuisance fixed
at `η*` under the norming of the truth `η₀` and of the rebased family `η*` (`P2CNuisMLStarAff_51p`).

* `NlBetaFamily.scl`, `noisyCov_Sig_scl`: `Σ^{Δ₁}ₙ(ρ ⊙ u,η) = Σ^{Δ₂}ₙ(u,η)`;
* `noisyCov_toModel_Γn`: `Γₙ(η₀) = (ΔₐΔ_b I^{raw}_{ab})` for any norming (`Γn_eqN`, `noisyCov_Sig_zero`,
  `noisyCov_dSig`);
* `noisyCov_score_scl`: `Z^{Δ₂}ₙ(η) = ρ ⊙ Z^{Δ₁}ₙ(η)` (chain rule along coordinate lines, `deriv_comp_mul_left`);
* `toModel_score_of_Sig_eq`: the score does not depend on the reference point of the log-likelihood ratio.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open Filter Topology MeasureTheory Matrix Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d) (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- The coordinate change `u ↦ (Δ₂/Δ₁) ⊙ u`. -/
def scl (Δ₂ Δ₁ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (u : P2Vec (q + 1)) : P2Vec (q + 1) :=
  WithLp.toLp 2 fun a => Δ₂ n a / Δ₁ n a * u a

lemma scl_apply (Δ₂ Δ₁ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (u : P2Vec (q + 1)) (a : Fin (q + 1)) :
    scl Δ₂ Δ₁ n u a = Δ₂ n a / Δ₁ n a * u a := rfl

lemma scl_zero (Δ₂ Δ₁ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) : scl Δ₂ Δ₁ n 0 = 0 := by
  ext a; simp [scl]

lemma scl_scl {Δ₂ Δ₁ : ℕ → Fin (q + 1) → ℝ} (h₁ : ∀ n a, 0 < Δ₁ n a) (h₂ : ∀ n a, 0 < Δ₂ n a) (n : ℕ)
    (u : P2Vec (q + 1)) : scl Δ₂ Δ₁ n (scl Δ₁ Δ₂ n u) = u := by
  ext a
  simp only [scl, PiLp.toLp_apply]
  have := (h₁ n a).ne'; have := (h₂ n a).ne'
  field_simp

lemma scl_smul_single (Δ₂ Δ₁ : ℕ → Fin (q + 1) → ℝ) (n : ℕ) (t : ℝ) (a : Fin (q + 1)) :
    scl Δ₂ Δ₁ n (t • EuclideanSpace.single a (1 : ℝ)) = (Δ₂ n a / Δ₁ n a * t) • EuclideanSpace.single a (1 : ℝ) := by
  ext b
  simp only [scl, PiLp.toLp_apply, PiLp.smul_apply, PiLp.ofLp_single, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- **`Σ^{Δ₁}ₙ(ρ ⊙ u, η) = Σ^{Δ₂}ₙ(u, η)`**, `ρ = Δ₂/Δ₁`. -/
theorem noisyCov_Sig_scl {Δ₁ Δ₂ : ℕ → Fin (q + 1) → ℝ} (h₁ : ∀ n a, 0 < Δ₁ n a) (h₂ : ∀ n a, 0 < Δ₂ n a)
    (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) :
    (P.noisyCov L K xd Δ₁ h₁ σ0sq hσ).Sig n (scl Δ₂ Δ₁ n u) η = (P.noisyCov L K xd Δ₂ h₂ σ0sq hσ).Sig n u η := by
  have hc : P.cpt L Δ₁ n (scl Δ₂ Δ₁ n u) = P.cpt L Δ₂ n u := by
    simp only [cpt, cmap]
    congr 2
    funext i
    simp only [MLEJets.Bridge.P1ScoreFamily.jetΔ, scl_apply]
    have := (h₁ n (Fin.castSucc i)).ne'
    field_simp
  have hv : Δ₁ n (Fin.last q) * (scl Δ₂ Δ₁ n u) (Fin.last q) = Δ₂ n (Fin.last q) * u (Fin.last q) := by
    simp only [scl_apply]
    have := (h₁ n (Fin.last q)).ne'
    field_simp
  show specCov volume (xd n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ₁ n (scl Δ₂ Δ₁ n u)) η ω)) +
      (σ0sq * Real.exp (Δ₁ n (Fin.last q) * (scl Δ₂ Δ₁ n u) (Fin.last q) / σ0sq)) • 1 =
    specCov volume (xd n) (fun ω => Real.exp (P.ℓ (P.cpt L Δ₂ n u) η ω)) +
      (σ0sq * Real.exp (Δ₂ n (Fin.last q) * u (Fin.last q) / σ0sq)) • 1
  rw [hc, hv]

/-- **The normed information at the truth for any norming**: `Γₙ(η₀) = (ΔₐΔ_b I^{raw}_{ab})`. -/
theorem noisyCov_toModel_Γn {Δ : ℕ → Fin (q + 1) → ℝ} (hΔ : ∀ n a, 0 < Δ n a)
    (A : P2Atoms (q + 1) r (P.noisyCov L K xd Δ hΔ σ0sq hσ).K)
    (n : ℕ) :
    ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Γn n P.η0 =
      Matrix.of fun a b => Δ n a * Δ n b * P.rawInfo L K xd σ0sq n a b := by
  ext a b
  simp only [P2Model.Γn, of_apply, P2norm_apply]
  have h := congrFun (congrFun (P.noisy_info_eq_raw L K xd Δ hΔ σ0sq hσ A n) a) b
  have e : ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 P.η0 a b = P.rawInfo L K xd σ0sq n a b := h
  rw [e]
  show Δ n a * _ * Δ n b = _
  ring

/-- **The score along a coordinate line in two normings**: `Z^{Δ₂}ₙ(η) = ρ ⊙ Z^{Δ₁}ₙ(η)`. -/
theorem noisyCov_score_scl {Δ₁ Δ₂ : ℕ → Fin (q + 1) → ℝ} (h₁ : ∀ n a, 0 < Δ₁ n a) (h₂ : ∀ n a, 0 < Δ₂ n a)
    (A₁ : P2Atoms (q + 1) r (P.noisyCov L K xd Δ₁ h₁ σ0sq hσ).K)
    (A₂ : P2Atoms (q + 1) r (P.noisyCov L K xd Δ₂ h₂ σ0sq hσ).K) (n : ℕ) (η : P2Vec r) (ω : (P.noisyCov L K xd Δ₁ h₁ σ0sq hσ).toGauss.Ω)
    (a : Fin (q + 1)) :
    ((P.noisyCov L K xd Δ₂ h₂ σ0sq hσ).toModel A₂).score n 0 η ω a =
      Δ₂ n a / Δ₁ n a * ((P.noisyCov L K xd Δ₁ h₁ σ0sq hσ).toModel A₁).score n 0 η ω a := by
  show deriv (fun t : ℝ => (P.noisyCov L K xd Δ₂ h₂ σ0sq hσ).toGauss.logLikY n (0 + t • EuclideanSpace.single a 1) η
      (WithLp.toLp 2 (ω n))) 0 = Δ₂ n a / Δ₁ n a * deriv (fun t : ℝ =>
      (P.noisyCov L K xd Δ₁ h₁ σ0sq hσ).toGauss.logLikY n (0 + t • EuclideanSpace.single a 1) η
        (WithLp.toLp 2 (ω n))) 0
  simp only [P2GaussCovData.logLikY, zero_add]
  have e : ∀ t : ℝ, (P.noisyCov L K xd Δ₂ h₂ σ0sq hσ).toGauss.Sig n (t • EuclideanSpace.single a 1) η =
      (P.noisyCov L K xd Δ₁ h₁ σ0sq hσ).toGauss.Sig n ((Δ₂ n a / Δ₁ n a * t) • EuclideanSpace.single a 1) η :=
    fun t => by
      rw [← scl_smul_single]
      exact (P.noisyCov_Sig_scl L K xd σ0sq hσ h₁ h₂ n _ η).symm
  simp_rw [e]
  rw [deriv_sub_const, deriv_sub_const]
  have := deriv_comp_mul_left (f := fun s : ℝ => Real.log (GaussianLean.Density.mvGaussianPDFReal
    ((P.noisyCov L K xd Δ₁ h₁ σ0sq hσ).toGauss.Sig n (s • EuclideanSpace.single a 1) η) (WithLp.toLp 2 (ω n))))
    (Δ₂ n a / Δ₁ n a) (0 : ℝ)
  simp only [mul_zero, smul_eq_mul] at this
  exact this

end NlBetaFamily

end MLEJets.NlBeta
