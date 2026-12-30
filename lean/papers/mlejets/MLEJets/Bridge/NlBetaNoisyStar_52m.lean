import MLEJets.Bridge.NlBetaNoisyStabNat_52m
import MLEJets.Bridge.P2CNuisMLStarFin_51p

/-!
# `prop:nlbeta`(c) with the nuisance fixed at `η*`, general family: reduction to the family rebased at `η*`

Paper: `supp/part2.tex` l.538 (maximisation over `Θ × H₁ × S` with `H₁ = {η*}`), `prop:nlbeta`(c) (l.572–574).

For a GENERAL `NlBetaFamily` `P` and a nuisance value `η*`, the family rebased at `η*` (`rebase_52m`: the same
log-density with reference nuisance `η*`) has the same covariances; maximum likelihood over `Θ × {η*} × S` for `P`
(natural norming of `P`) is maximum likelihood for the rebased family (its own natural norming), after the rescaling
`scl`. This file transfers the expansion (the general-family version of 51p's `affFamilyK_nlbeta_c_star_51p`):

* `rebase_52m`, `NlBetaAss_52m.rebaseFam_52m`: the rebased family (from the package: the two-sided bound and
  `ass:F`(i) at `(ϑ₀,η*)`);
* `cpt_scl_52m`, `noisyRawSet_scl_52m`: the local image of `Θ × S` does not see the change of norming;
* `P2act_diagonal_eq_scl_52m`;
* **`nlbeta_c_star_transfer_52m`**: if every stage-statistic maximiser over `Θ × {η*} × S` of the REBASED model expands
  under its truth `P_{ϑ₀,η*}` (e.g. by `nlbeta_c_eta0_G_52m` for the rebased family), the eigenvalues of `Γₙ(η₀)` are
  in `[c,C]` and (c1)–(c3) hold at `η*` (`nlbeta_stab_eta_nat_52m`), then every maximiser over `Θ × {η*} × S` of the
  ORIGINAL model that is a statistic of the stage data is efficient under `P₀`: `Expand ϑ̂ η₀`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open AsymptoticStats (ConvP BddP toEuclideanCLM_toEuclideanCLM)
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

/-- **The family rebased at `η*`**: the same log-density, reference nuisance `η*` (with the bounds at `(ϑ₀,η*)`). -/
def rebase_52m (ηs : P2Vec r) (c0' C0' Cβ' : ℝ) (hc0 : 0 < c0')
    (hlo : ∀ ω, c0' * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ Real.exp (P.ℓ P.ϑ0 ηs ω))
    (hhi : ∀ ω, Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ C0' * (1 + ‖ω‖) ^ (-(2 * P.β0)))
    (hsβ : ∀ ω, |P.Dℓ P.ϑ0 ηs ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ') : NlBetaFamily q r d :=
  { P with η0 := ηs, c0 := c0', C0 := C0', c0_pos := hc0, lo := hlo, hi := hhi, Cβ := Cβ', score_β := hsβ }

variable {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}

/-- **The rebased family from the package**, at `η* ∈ H'` (`ass:nlbeta`(i) and `ass:F`(i) at `(ϑ₀,η*)`). -/
def NlBetaAss_52m.rebaseFam_52m (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C) (ηs : P2Vec r)
    (hηs : ηs ∈ H') : NlBetaFamily q r d :=
  P.rebase_52m ηs c C (C + Real.log 2) h.c_pos
    (fun ω => by
      have := (h.twoSided P.ϑ0 h.ϑ0_mem_52m ηs hηs ω).1
      rwa [P.β0_eq] at this)
    (fun ω => by
      have := (h.twoSided P.ϑ0 h.ϑ0_mem_52m ηs hηs ω).2
      rwa [P.β0_eq] at this)
    (fun ω => by
      have h1 := h.Fβ P.ϑ0 h.ϑ0_mem_52m ηs hηs ω
      have h2 := log_one_add_sq_le_52m ‖ω‖ (norm_nonneg ω)
      calc |P.Dℓ P.ϑ0 ηs ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)|
          = |(P.Dℓ P.ϑ0 ηs ω (Pi.single P.iβ 1) + Real.log (1 + ‖ω‖ ^ 2)) +
              (2 * Real.log (1 + ‖ω‖) - Real.log (1 + ‖ω‖ ^ 2))| := by ring_nf
        _ ≤ C + Real.log 2 := (abs_add_le _ _).trans (add_le_add h1 h2))

/-! ### The change of norming -/

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

lemma cptN_scl_52m {Δ₁ Δ₂ : ℕ → Fin (q + 1) → ℝ} (h₁ : ∀ n a, 0 < Δ₁ n a) (n : ℕ) (u : P2Vec (q + 1)) :
    P.cptN L (jetΔ Δ₁) n (jetRest q (scl Δ₂ Δ₁ n u).ofLp) = P.cptN L (jetΔ Δ₂) n (jetRest q u.ofLp) := by
  rw [← P.cpt_toLp_52m, ← P.cpt_toLp_52m]
  simp only [cpt, cmap]
  congr 2
  funext i
  simp only [MLEJets.Bridge.P1ScoreFamily.jetΔ, scl_apply]
  have := (h₁ n (Fin.castSucc i)).ne'
  field_simp

/-- **The local image of `Θ × S` does not see the change of norming.** -/
lemma noisyRawSet_scl_52m {Δ₁ Δ₂ : ℕ → Fin (q + 1) → ℝ} (h₁ : ∀ n a, 0 < Δ₁ n a) (Θc : Set (Fin q → ℝ))
    (S : Set ℝ) (n : ℕ) (u : P2Vec (q + 1)) :
    scl Δ₂ Δ₁ n u ∈ P.noisyRawSet_52m L Δ₁ σ0sq Θc S n ↔ u ∈ P.noisyRawSet_52m L Δ₂ σ0sq Θc S n := by
  have hv : nc Δ₁ σ0sq n * (scl Δ₂ Δ₁ n u) (Fin.last q) = nc Δ₂ σ0sq n * u (Fin.last q) := by
    simp only [nc, scl_apply]
    have := (h₁ n (Fin.last q)).ne'
    field_simp
  simp only [noisyRawSet_52m, Set.mem_ofPred_eq, P.cptN_scl_52m L h₁ n u, hv]

lemma P2act_diagonal_eq_scl_52m {Δ₁ Δ₂ : ℕ → Fin (q + 1) → ℝ} (n : ℕ) (x : P2Vec (q + 1)) :
    P2act (Matrix.diagonal fun a => Δ₂ n a / Δ₁ n a) x = scl Δ₂ Δ₁ n x := by
  ext a
  simp [P2act_apply, scl, Matrix.diagonal_apply]

/-- The rebased family has the same covariances and derivatives. -/
lemma rebase_Sig_52m (ηs : P2Vec r) {c0' C0' Cβ' : ℝ} (hc0 : 0 < c0')
    (hlo : ∀ ω, c0' * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ Real.exp (P.ℓ P.ϑ0 ηs ω))
    (hhi : ∀ ω, Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ C0' * (1 + ‖ω‖) ^ (-(2 * P.β0)))
    (hsβ : ∀ ω, |P.Dℓ P.ϑ0 ηs ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ')
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (n : ℕ) (u : P2Vec (q + 1)) (η : P2Vec r) (a : Fin (q + 1)) :
    ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).Sig n u η ∧
    ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).noisyCov L K xd Δ hΔ σ0sq hσ).dSig n η a =
      (P.noisyCov L K xd Δ hΔ σ0sq hσ).dSig n η a := ⟨rfl, rfl⟩


set_option maxHeartbeats 1000000 in
/-- **ML with the nuisance fixed at `η*`, general family: transfer from the rebased family** (see the module doc).
`Ps = P.rebase_52m η* …` is the rebased family. -/
theorem nlbeta_c_star_transfer_52m (ηs : P2Vec r) {c0' C0' Cβ' : ℝ} (hc0 : 0 < c0')
    (hlo : ∀ ω, c0' * (1 + ‖ω‖) ^ (-(2 * P.β0)) ≤ Real.exp (P.ℓ P.ϑ0 ηs ω))
    (hhi : ∀ ω, Real.exp (P.ℓ P.ϑ0 ηs ω) ≤ C0' * (1 + ‖ω‖) ^ (-(2 * P.β0)))
    (hsβ : ∀ ω, |P.Dℓ P.ϑ0 ηs ω (Pi.single P.iβ 1) + 2 * Real.log (1 + ‖ω‖)| ≤ Cβ')
    (A As : P2Atoms (q + 1) r K) (Θc : Set (Fin q → ℝ)) (S : Set ℝ)
    (hMLs : ∀ uh eh, (((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).noisyCov L K xd ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).natΔ L K xd σ0sq) ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel As).IsMax
      (((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).noisyCov L K xd ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).natΔ L K xd σ0sq) ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel As).L
      ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).noisyRawSet_52m L ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).natΔ L K xd σ0sq) σ0sq Θc S) {ηs} uh eh →
      (((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).noisyCov L K xd ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).natΔ L K xd σ0sq) ((P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ).natΔ_pos L K xd σ0sq) σ0sq hσ).toModel As).Expand uh ηs)
    {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel
      A).Γn n P.η0) c C)
    (hΓ : Tendsto (fun n => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Γn n
      ηs - ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Γn n P.η0)
      atTop (𝓝 0))
    (hZ : TendstoInMeasure (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).QM
      P.η0) (fun n ω => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Z n
        ηs ω - ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Z n P.η0 ω)
      atTop 0)
    (hcon : P2MutContig
      (fun n => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Pn n 0 ηs)
      (fun n => ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Pn n 0 P.η0)) :
    let M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θc S) {ηs} uh eh →
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh →
      M.Expand uh M.η0 := by
  intro M uh eh hmax hst
  set Ps := P.rebase_52m ηs c0' C0' Cβ' hc0 hlo hhi hsβ with hPsdef
  set Δ0 := P.natΔ L K xd σ0sq with hΔ0
  set Δs := Ps.natΔ L K xd σ0sq with hΔs
  have h0 : ∀ n b, 0 < Δ0 n b := P.natΔ_pos L K xd σ0sq
  have hs' : ∀ n b, 0 < Δs n b := Ps.natΔ_pos L K xd σ0sq
  set Ms := (Ps.noisyCov L K xd Δs hs' σ0sq hσ).toModel As with hMs
  set uh' : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) := fun n ω => scl Δ0 Δs n (uh n ω) with huh'
  have hscl : ∀ n v, scl Δs Δ0 n (scl Δ0 Δs n v) = v := fun n v => scl_scl h0 hs' n v
  -- the covariances of the two models coincide after rescaling
  have hSigP : ∀ n u η, (Ps.noisyCov L K xd Δs hs' σ0sq hσ).Sig n u η = (P.noisyCov L K xd Δs hs' σ0sq hσ).Sig n u η := by
    intro n u η; exact (P.rebase_Sig_52m L K xd σ0sq hσ ηs hc0 hlo hhi hsβ Δs hs' n u η 0).1
  have hSig : ∀ n u η, Ms.Sig n u η = M.Sig n (scl Δs Δ0 n u) η := fun n u η => by
    have := (P.noisyCov_Sig_scl L K xd σ0sq hσ h0 hs' n u η).symm
    exact (hSigP n u η).trans this
  -- (1) the rescaled selection is a maximiser for the rebased model
  have hmax' : Ms.IsMax Ms.L (Ps.noisyRawSet_52m L Δs σ0sq Θc S) {ηs} uh' eh := by
    intro n (ω : ∀ n, Fin (K n) → ℝ)
    obtain ⟨h1, h2, h3⟩ := hmax n ω
    have hset : ∀ v, v ∈ Ps.noisyRawSet_52m L Δs σ0sq Θc S n ↔ v ∈ P.noisyRawSet_52m L Δs σ0sq Θc S n := by
      intro v; rfl
    have hLrel : ∀ v, Ms.L n v ηs ω - M.L n (scl Δs Δ0 n v) ηs ω =
        Ms.L n 0 ηs ω - M.L n (scl Δs Δ0 n 0) ηs ω := by
      intro v
      have hLL : ∀ y : EuclideanSpace ℝ (Fin (K n)),
          (Ps.noisyCov L K xd Δs hs' σ0sq hσ).toGauss.logLikY n v ηs y -
            (P.noisyCov L K xd Δ0 h0 σ0sq hσ).toGauss.logLikY n (scl Δs Δ0 n v) ηs y =
          (Ps.noisyCov L K xd Δs hs' σ0sq hσ).toGauss.logLikY n 0 ηs y -
            (P.noisyCov L K xd Δ0 h0 σ0sq hσ).toGauss.logLikY n (scl Δs Δ0 n 0) ηs y := by
        intro y
        have hG : ∀ u, (Ps.noisyCov L K xd Δs hs' σ0sq hσ).toGauss.Sig n u ηs =
            (P.noisyCov L K xd Δ0 h0 σ0sq hσ).toGauss.Sig n (scl Δs Δ0 n u) ηs := fun u => hSig n u ηs
        have key : ∀ x b c e : ℝ, (x - b) - (x - e) = (c - b) - (c - e) := fun _ _ _ _ => by ring
        simp only [P2GaussCovData.logLikY]
        rw [hG v, hG 0]
        exact key _ _ _ _
      exact hLL (WithLp.toLp 2 (ω n))
    refine ⟨?_, h2, fun u' hu' η hη => ?_⟩
    · show uh' n ω ∈ Ps.noisyRawSet_52m L Δs σ0sq Θc S n
      rw [hset, P.noisyRawSet_scl_52m L σ0sq hs' Θc S n]; exact h1
    · rw [Set.mem_singleton_iff.1 hη, Set.mem_singleton_iff.1 h2]
      have hu'' : scl Δs Δ0 n u' ∈ P.noisyRawSet_52m L Δ0 σ0sq Θc S n := by
        rw [P.noisyRawSet_scl_52m L σ0sq h0 Θc S n, ← hset]; exact hu'
      have h4 := h3 _ hu'' ηs rfl
      rw [Set.mem_singleton_iff.1 h2] at h4
      have e1 := hLrel u'
      have e2 := hLrel (uh' n ω)
      rw [hscl] at e2
      linarith
  have hE' : Ms.Expand uh' ηs := hMLs uh' eh hmax'
  -- (2) scores and informations rescale
  have hZs : ∀ n (ω : ∀ n, Fin (K n) → ℝ), Ms.Z n ηs ω = scl Δs Δ0 n (M.Z n ηs ω) := fun n ω => by
    ext b
    have h := P.noisyCov_score_scl L K xd σ0sq hσ h0 hs' A As n ηs ω b
    refine Eq.trans ?_ h
    show deriv (fun t : ℝ => (Ps.noisyCov L K xd Δs hs' σ0sq hσ).toGauss.logLikY n
        (0 + t • EuclideanSpace.single b 1) ηs (WithLp.toLp 2 (ω n))) 0 =
      deriv (fun t : ℝ => (P.noisyCov L K xd Δs hs' σ0sq hσ).toGauss.logLikY n
        (0 + t • EuclideanSpace.single b 1) ηs (WithLp.toLp 2 (ω n))) 0
    simp only [P2GaussCovData.logLikY]
    rw [deriv_sub_const, deriv_sub_const]
    rfl
  have hρ0 : ∀ n b, 0 < Δs n b / Δ0 n b := fun n b => div_pos (hs' n b) (h0 n b)
  have hGM : ∀ n, M.Γn n ηs = Matrix.of fun i j => Δ0 n i * Δ0 n j * Ps.rawInfo L K xd σ0sq n i j := fun n => by
    have h1 := ((P.noisyCov L K xd Δ0 h0 σ0sq hσ).isCovModel A).Γn_eqN n ηs
    have h2 := ((Ps.noisyCov L K xd Δ0 h0 σ0sq hσ).isCovModel A).Γn_eqN n ηs
    have h3 := Ps.noisyCov_toModel_Γn L K xd σ0sq hσ h0 A n
    rw [h1]
    refine Eq.trans ?_ h3
    refine Eq.trans ?_ h2.symm
    ext a b'
    simp only [Matrix.of_apply]
    rw [(P.rebase_Sig_52m L K xd σ0sq hσ ηs hc0 hlo hhi hsβ Δ0 h0 n 0 ηs a).1,
      (P.rebase_Sig_52m L K xd σ0sq hσ ηs hc0 hlo hhi hsβ Δ0 h0 n 0 ηs a).2,
      (P.rebase_Sig_52m L K xd σ0sq hσ ηs hc0 hlo hhi hsβ Δ0 h0 n 0 ηs b').2]
    rfl
  have hGMs : ∀ n, Ms.Γn n ηs = Matrix.of fun i j => Δs n i * Δs n j * Ps.rawInfo L K xd σ0sq n i j := fun n =>
    Ps.noisyCov_toModel_Γn L K xd σ0sq hσ hs' As n
  have hΓs : ∀ n, Ms.Γn n ηs = Matrix.diagonal (fun b => Δs n b / Δ0 n b) * M.Γn n ηs *
      Matrix.diagonal (fun b => Δs n b / Δ0 n b) := by
    intro n
    rw [hGMs, hGM]
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have := (h0 n i).ne'; have := (h0 n j).ne'
    field_simp
  have hDg : ∀ n, IsUnit (Matrix.diagonal (fun b => Δs n b / Δ0 n b)).det := fun n => by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_pos fun b _ => hρ0 n b).ne'.isUnit
  have halg : ∀ n (ω : ∀ n, Fin (K n) → ℝ), uh n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω) =
      P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (uh' n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)) := by
    intro n ω
    have e1 : P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (uh' n ω) = uh n ω := by
      rw [P2act_diagonal_eq_scl_52m]; exact hscl n (uh n ω)
    have e2 : P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)) =
        P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω) := by
      rw [hZs, ← P2act_diagonal_eq_scl_52m, hΓs]
      unfold P2act
      rw [toEuclideanCLM_toEuclideanCLM, toEuclideanCLM_toEuclideanCLM]
      have hmat : Matrix.diagonal (fun b => Δs n b / Δ0 n b) * (Matrix.diagonal (fun b => Δs n b / Δ0 n b) *
          M.Γn n ηs * Matrix.diagonal (fun b => Δs n b / Δ0 n b))⁻¹ * Matrix.diagonal (fun b => Δs n b / Δ0 n b) =
          (M.Γn n ηs)⁻¹ := by
        have hu := hDg n
        generalize Matrix.diagonal (fun b => Δs n b / Δ0 n b) = Dm at hu ⊢
        generalize M.Γn n ηs = G
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
      rw [hmat]
    rw [map_sub, e1, e2]
  have hρΓ : ∀ n b, 0 < M.Γn n ηs b b → (Δs n b / Δ0 n b) ^ 2 * M.Γn n ηs b b = 1 := by
    intro n b hpos
    rw [hGM n] at hpos ⊢
    simp only [Matrix.of_apply] at hpos ⊢
    have hri : 0 < Ps.rawInfo L K xd σ0sq n b b :=
      pos_of_mul_pos_right hpos (mul_pos (h0 n b) (h0 n b)).le
    have hds : Δs n b = (Real.sqrt (Ps.rawInfo L K xd σ0sq n b b))⁻¹ := by
      rw [hΔs]; unfold NlBetaFamily.natΔ; simp only [hri, ↓reduceIte]
    have hsq := Real.sq_sqrt hri.le
    have hsp := Real.sqrt_pos.2 hri
    have := (h0 n b).ne'
    rw [hds]
    field_simp
    rw [hsq]
  -- (3) `Zₙ(η₀) = O_P(1)` and `ρ` bounded
  have hG : M.IsGaussian _ _ _ := (P2GaussCovData.isCovAt_toModel
    (P.noisyCov L K xd Δ0 h0 σ0sq hσ).toGauss _).isGaussian
  have hBinf := hG.bddP_Z (C := C) (hEig.mono fun n hn b => MLEJets.NlBetaW.diag_le_of_P2EigIn' hn b)
  have hB0 : BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖M.Z n M.η0 ω‖) := by
    refine ((BddP.const (P := fun _ => M.QM M.η0) (c := fun _ => Real.sqrt ((q + 1 : ℕ) : ℝ))
      (Real.sqrt ((q + 1 : ℕ) : ℝ)) (fun n => le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _)))).mul hBinf).of_abs_le
      fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    exact MLEJets.NlBetaW.norm_le_sqrt_card_mul_ofLp (M.Z n M.η0 ω)
  have hdiag : ∀ b, Tendsto (fun n => M.Γn n ηs b b - M.Γn n M.η0 b b) atTop (𝓝 0) := fun b => by
    have hcb : Continuous fun A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ => A b b :=
      (continuous_apply b).comp (continuous_apply b)
    have h : Tendsto (fun n => (M.Γn n ηs - M.Γn n M.η0) b b) atTop
        (𝓝 ((0 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) b b)) :=
      ((hcb.tendsto (0 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)).comp hΓ)
    exact h
  have hc2 : 0 < c / 2 := by linarith
  have hρ : ∀ᶠ n in atTop, ∀ b, (Δs n b / Δ0 n b) ^ 2 ≤ Real.sqrt (2 / c) ^ 2 := by
    have hev2 : ∀ᶠ n in atTop, ∀ b, |M.Γn n ηs b b - M.Γn n M.η0 b b| < c / 2 := by
      rw [eventually_all]
      intro b
      refine (Metric.tendsto_nhds.1 (hdiag b) (c / 2) hc2).mono fun n hn => ?_
      rw [Real.dist_eq, sub_zero] at hn
      exact hn
    filter_upwards [hEig, hev2] with n hn hn2 b
    have hlo : c ≤ M.Γn n M.η0 b b := MLEJets.NlBetaW.le_diag_of_P2EigIn' hn b
    have hab := (abs_lt.1 (hn2 b)).1
    have hpos : c / 2 < M.Γn n ηs b b := by linarith
    have h1 := hρΓ n b (by linarith)
    rw [Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ hc]
    have hq := sq_nonneg (Δs n b / Δ0 n b)
    nlinarith
  -- (4) the rebased residual is `o_P(1)` under `P₀`
  have hR : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => ‖uh' n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)‖) := by
    let f : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1) :=
      fun n ω => uh' n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)
    have hS : ∀ n, (Ps.noisyCov L K xd Δs hs' σ0sq hσ).Sig n 0 ηs = (P.noisyCov L K xd Δ0 h0 σ0sq hσ).Sig n 0 ηs :=
      fun n => by
        have h := hSig n 0 ηs
        rw [scl_zero] at h
        exact h
    have h1 : TendstoInMeasure (Measure.infinitePi fun n =>
        (ProbabilityTheory.multivariateGaussian 0 ((Ps.noisyCov L K xd Δs hs' σ0sq hσ).Sig n 0 ηs)).map
          WithLp.ofLp) f atTop 0 := hE'
    have hfun : (fun n => (ProbabilityTheory.multivariateGaussian 0
          ((Ps.noisyCov L K xd Δs hs' σ0sq hσ).Sig n 0 ηs)).map WithLp.ofLp) =
        (fun n => (ProbabilityTheory.multivariateGaussian 0
          ((P.noisyCov L K xd Δ0 h0 σ0sq hσ).Sig n 0 ηs)).map WithLp.ofLp) := by
      funext n; rw [hS n]; rfl
    rw [hfun] at h1
    have h2 : TendstoInMeasure (M.QM ηs : Measure (∀ n, Fin (K n) → ℝ)) f atTop 0 := h1
    have h3 := (tendstoInMeasure_zero_iff_convP_norm _ _).1 h2
    have hX : (P.noisyCov L K xd Δ0 h0 σ0sq hσ).toGauss.IsStageStat (fun n ω => ‖f n ω‖) := by
      intro n ω ω' hω
      have hZs' : M.score n 0 ηs ω = M.score n 0 ηs ω' :=
        (P.noisyCov L K xd Δ0 h0 σ0sq hσ).toGauss.isStageStat_score _ (fun _ => 0) ηs n ω ω' hω
      have e1 := halg n ω
      have e2 := halg n ω'
      have e : P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (f n ω) =
          P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (f n ω') := by
        show P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (uh' n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)) =
          P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (uh' n ω' - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω'))
        rw [← e1, ← e2, hst n ω ω' hω]
        exact congrArg (fun z => uh n ω' - P2act (M.Γn n ηs)⁻¹ z) hZs'
      have e' : f n ω = f n ω' := by
        ext b
        have := congrArg (fun v : P2Vec (q + 1) => v b) e
        simp only [P2act_apply, PiLp.toLp_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true] at this
        exact mul_left_cancel₀ (hρ0 n b).ne' this
      show ‖f n ω‖ = ‖f n ω'‖
      rw [e']
    exact (P.noisyCov L K xd Δ0 h0 σ0sq hσ).toGauss.convP_stage_transfer' _ hcon.1 hX h3
  exact MLEJets.Bridge.P2Model.expand_of_rebased M hc hEig hΓ hZ hB0 (Real.sqrt_nonneg _) hρ hR halg

end NlBetaFamily

end MLEJets.NlBeta
