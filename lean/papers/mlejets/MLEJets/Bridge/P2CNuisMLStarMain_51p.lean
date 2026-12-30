import MLEJets.Bridge.P2CNuisMLStarAff_51p

/-!
# `thm:part2`(c): maximum likelihood with the nuisance fixed at `η*`, main theorem

See `MLEJets.Bridge.P2CNuisMLStarAff_51p` for the paper references and the route.

* `affK_Sig_scl`, `affK_score_scl`, `affK_Γn_eta`: the change of norming between the model of the truth `η₀` and the
  model rebased at `η*`;
* `affK_Γn_eta_s`, `affK_QM_eq`, `norm_P2act_diagonal_le`, `le_diag_of_P2EigIn'`, `P2EigIn.mono_lo`;
* **`affFamilyK_nlbeta_c_star_rebased_51p`**: the rebasing step for maximum likelihood with the nuisance fixed at `η*`
  (the efficiency statement under `P₀` is `affFamilyK_nlbeta_c_star_51p` in `P2CNuisMLStarFin_51p`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge Matrix
open AsymptoticStats (ConvP BddP toEuclideanCLM_toEuclideanCLM)

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The score of the rebased model is the score of the model of the truth, rescaled. -/
lemma affK_score_scl (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (ηs : P2Vec r) (A₁ A₂ : P2Atoms (2 + 1) r K) (n : ℕ) (η : P2Vec r)
    (ω : (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.Ω) :
    ((affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).toModel A₂).score n 0 η ω =
      NlBetaFamily.scl ((linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).natΔ L K xd σ0sq)
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) n
        (((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toModel A₁).score n 0 η ω) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Ps := linkNlBeta a Wq.data ha hdm hmβ τ0 ηs
  ext b
  have h := P.noisyCov_score_scl L K xd σ0sq hσ (P.natΔ_pos L K xd σ0sq) (Ps.natΔ_pos L K xd σ0sq) A₁ A₂ n η ω b
  refine Eq.trans ?_ h
  show deriv (fun t : ℝ => (affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).toGauss.logLikY n
      (0 + t • EuclideanSpace.single b 1) η (WithLp.toLp 2 (ω n))) 0 =
    deriv (fun t : ℝ => (P.noisyCov L K xd (Ps.natΔ L K xd σ0sq) (Ps.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.logLikY n
      (0 + t • EuclideanSpace.single b 1) η (WithLp.toLp 2 (ω n))) 0
  simp only [P2GaussCovData.logLikY]
  rw [deriv_sub_const, deriv_sub_const]
  rfl

/-- The normed information at `η*` in the model of the truth (norming `Δ(η₀)`), through the raw information of the
family rebased at `η*`. -/
lemma affK_Γn_eta (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (ηs : P2Vec r) (A₁ : P2Atoms (2 + 1) r K) (n : ℕ) :
    ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toModel A₁).Γn n ηs =
      Matrix.of fun i j => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n i *
        (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n j *
        (linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).rawInfo L K xd σ0sq n i j := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Ps := linkNlBeta a Wq.data ha hdm hmβ τ0 ηs
  have h1 := ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).isCovModel A₁).Γn_eqN n ηs
  have h2 := ((Ps.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).isCovModel A₁).Γn_eqN n ηs
  have h3 := Ps.noisyCov_toModel_Γn L K xd σ0sq hσ (P.natΔ_pos L K xd σ0sq) A₁ n
  rw [h1]
  refine Eq.trans ?_ h3
  exact h2.symm

/-- The normed information at `η*` in the model rebased at `η*` (its own natural norming). -/
lemma affK_Γn_eta_s (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (ηs : P2Vec r) (A₂ : P2Atoms (2 + 1) r K) (n : ℕ) :
    ((affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).toModel A₂).Γn n ηs =
      Matrix.of fun i j => (linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).natΔ L K xd σ0sq n i *
        (linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).natΔ L K xd σ0sq n j *
        (linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).rawInfo L K xd σ0sq n i j :=
  (linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).noisyCov_toModel_Γn L K xd σ0sq hσ
    ((linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).natΔ_pos L K xd σ0sq) A₂ n

/-- The laws of the data at `(ϑ₀,η)` do not depend on the reference nuisance of the family. -/
lemma affK_QM_eq (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (ηs : P2Vec r) (A₁ A₂ : P2Atoms (2 + 1) r K) (η : P2Vec r) :
    ((affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).toModel A₂).QM η =
      ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toModel A₁).QM η := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set Ps := linkNlBeta a Wq.data ha hdm hmβ τ0 ηs
  have hS : ∀ n, (affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).Sig n 0 η =
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η := fun n => by
    have h := P.noisyCov_Sig_scl L K xd σ0sq hσ (P.natΔ_pos L K xd σ0sq) (Ps.natΔ_pos L K xd σ0sq) n 0 η
    rw [NlBetaFamily.scl_zero] at h
    exact h.symm
  show (Measure.infinitePi fun n =>
      (ProbabilityTheory.multivariateGaussian 0 ((affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).Sig n 0 η)).map
        WithLp.ofLp) =
    Measure.infinitePi fun n =>
      (ProbabilityTheory.multivariateGaussian 0 ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 η)).map
        WithLp.ofLp
  simp_rw [hS]
  rfl

/-- `‖diag(ρ)x‖ ≤ B‖x‖` when `ρ_b² ≤ B²`. -/
lemma norm_P2act_diagonal_le {q : ℕ} {ρ : Fin q → ℝ} {B : ℝ} (hB : 0 ≤ B) (hρ : ∀ b, ρ b ^ 2 ≤ B ^ 2)
    (x : P2Vec q) : ‖P2act (Matrix.diagonal ρ) x‖ ≤ B * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [P2act_apply, PiLp.toLp_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (hρ i) (sq_nonneg _)

/-- Lower bound on the diagonal from `P2EigIn`. -/
lemma le_diag_of_P2EigIn' {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (h : P2EigIn A c C) (b : Fin q) :
    c ≤ A b b := by
  have := (h (WithLp.toLp 2 (Pi.single b 1))).1
  rw [norm_toLp_sq, P2qf_toLp] at this
  simpa [mulVec_single, dotProduct_single] using this

/-- Monotonicity of `P2EigIn` in the lower constant. -/
lemma P2EigIn.mono_lo {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {c c' C : ℝ} (h : P2EigIn A c C) (hc : c' ≤ c) :
    P2EigIn A c' C := fun u => ⟨le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (h u).1, (h u).2⟩

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), maximum likelihood with the nuisance FIXED at `η*`: the rebasing step**: on prop:nlorders designs
(locations in a bounded `D`, repeats allowed, fill distance `≤ CK^{-1/d}` on some `D₂` with nonempty interior,
`K n ≥ c·n`), for every `η*` and every raw parameter set `Θr` inside a box with the truth in its interior, every exact
maximiser `(ϑ̂, η*)` over `Θr × {η*}` is, after the change of norming `ρ = Δ(η*)/Δ(η₀)`, an exact maximiser for the
family rebased at `η*`; it therefore expands there (`Expand uh' η*` under `P_{ϑ₀,η*}`), and
`ϑ̂ − Γₙ(η*)⁻¹Zₙ(η*) = diag(ρₙ)(ϑ̂' − Γ'ₙ⁻¹Z'ₙ)` in the model of the truth, with `ρ²Γₙ(η*)_{bb} = 1`.
The efficiency statement under `P₀` is `affFamilyK_nlbeta_c_star_51p`. -/
theorem affFamilyK_nlbeta_c_star_rebased_51p (hd : 1 ≤ d) (s : ℝ) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hblo : 0 ≤ blo) (hbhi : 0 ≤ bhi)
    (hbW : blo ≤ Wq.h) (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq]) (ηs : P2Vec r) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ uh eh, M.IsMax M.L (fun n => {v : P2Vec (2 + 1) | rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr})
        {ηs} uh eh →
      ∃ (uh' : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (2 + 1)) (ρ : ℕ → Fin (2 + 1) → ℝ), (∀ n b, 0 < ρ n b) ∧
        (∀ n b, 0 < M.Γn n ηs b b → ρ n b ^ 2 * M.Γn n ηs b b = 1) ∧
        (affModelK a ha hdm hmβ Wq τ0 ηs s₀ L K xd σ0sq hσ A0 w Cn).Expand uh' ηs ∧
        ∀ n (ω : ∀ n, Fin (K n) → ℝ), uh n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω) =
          P2act (Matrix.diagonal (ρ n)) (uh' n ω -
            P2act ((affModelK a ha hdm hmβ Wq τ0 ηs s₀ L K xd σ0sq hσ A0 w Cn).Γn n ηs)⁻¹
              ((affModelK a ha hdm hmβ Wq τ0 ηs s₀ L K xd σ0sq hσ A0 w Cn).Z n ηs ω)) := by
  intro M
  obtain ⟨s₀, hs₀, hML⟩ := affFamilyK_nlbeta_c_raw_paper_nlorders_51m a ha hdm hmβ Wq τ0 ηs hd L K xd σ0sq hσ hL
    hD hDi hxD A0 hK hfill hcK' hKn w Cn hw hCn hCh Θr hblo hbhi hbW hslo hΘr hΘ0
  refine ⟨s₀, hs₀, fun uh eh hmax => ?_⟩
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0 with hP
  set Ps := linkNlBeta a Wq.data ha hdm hmβ τ0 ηs with hPs
  set Δ0 := P.natΔ L K xd σ0sq with hΔ0
  set Δs := Ps.natΔ L K xd σ0sq with hΔs
  have h0 : ∀ n b, 0 < Δ0 n b := P.natΔ_pos L K xd σ0sq
  have hs' : ∀ n b, 0 < Δs n b := Ps.natΔ_pos L K xd σ0sq
  set Ms := affModelK a ha hdm hmβ Wq τ0 ηs s₀ L K xd σ0sq hσ A0 w Cn with hMs
  set uh' : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (2 + 1) := fun n ω => NlBetaFamily.scl Δ0 Δs n (uh n ω) with huh'
  have hscl : ∀ n v, NlBetaFamily.scl Δs Δ0 n (NlBetaFamily.scl Δ0 Δs n v) = v := fun n v =>
    NlBetaFamily.scl_scl h0 hs' n v
  have hSig : ∀ n u η, Ms.Sig n u η = M.Sig n (NlBetaFamily.scl Δs Δ0 n u) η := fun n u η =>
    (P.noisyCov_Sig_scl L K xd σ0sq hσ h0 hs' n u η).symm
  -- (1) the selection is a maximiser for the rebased model
  have hmax' : Ms.IsMax Ms.L (fun n => {v : P2Vec (2 + 1) | rawV Δs σ0sq L n v.ofLp ∈ Θr}) {ηs} uh' eh := by
    intro n (ω : ∀ n, Fin (K n) → ℝ)
    obtain ⟨h1, h2, h3⟩ := hmax n ω
    have hrv : ∀ v : P2Vec (2 + 1), rawV Δs σ0sq L n (NlBetaFamily.scl Δ0 Δs n v).ofLp =
        rawV Δ0 σ0sq L n v.ofLp := fun v => rawV_scl (q' := 0) P hs' σ0sq L n v
    have hrv' : ∀ v : P2Vec (2 + 1), rawV Δ0 σ0sq L n (NlBetaFamily.scl Δs Δ0 n v).ofLp =
        rawV Δs σ0sq L n v.ofLp := fun v => rawV_scl (q' := 0) P h0 σ0sq L n v
    have hLrel : ∀ v, Ms.L n v ηs ω - M.L n (NlBetaFamily.scl Δs Δ0 n v) ηs ω =
        Ms.L n 0 ηs ω - M.L n (NlBetaFamily.scl Δs Δ0 n 0) ηs ω := by
      intro v
      have hLL : ∀ y : EuclideanSpace ℝ (Fin (K n)),
          (affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).toGauss.logLikY n v ηs y -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.logLikY n (NlBetaFamily.scl Δs Δ0 n v) ηs y =
          (affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).toGauss.logLikY n 0 ηs y -
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.logLikY n (NlBetaFamily.scl Δs Δ0 n 0) ηs y := by
        intro y
        have hG : ∀ u, (affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).toGauss.Sig n u ηs =
            (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.Sig n (NlBetaFamily.scl Δs Δ0 n u) ηs :=
          fun u => hSig n u ηs
        have key : ∀ x b c e : ℝ, (x - b) - (x - e) = (c - b) - (c - e) := fun _ _ _ _ => by ring
        simp only [P2GaussCovData.logLikY]
        rw [hG v, hG 0]
        exact key _ _ _ _
      exact hLL (WithLp.toLp 2 (ω n))
    refine ⟨?_, h2, fun u' hu' η hη => ?_⟩
    · show rawV Δs σ0sq L n (uh' n ω).ofLp ∈ Θr
      rw [hrv]; exact h1
    · rw [Set.mem_singleton_iff.1 hη, Set.mem_singleton_iff.1 h2]
      have hu'' : NlBetaFamily.scl Δs Δ0 n u' ∈ {v : P2Vec (2 + 1) | rawV Δ0 σ0sq L n v.ofLp ∈ Θr} := by
        show rawV Δ0 σ0sq L n _ ∈ Θr
        rw [hrv']; exact hu'
      have h4 := h3 _ hu'' ηs rfl
      rw [Set.mem_singleton_iff.1 h2] at h4
      have e1 := hLrel u'
      have e2 := hLrel (uh' n ω)
      rw [hscl] at e2
      linarith
  have hE' : Ms.Expand uh' ηs := hML s₀ le_rfl uh' eh hmax'
  -- (2) the laws at `η*` coincide; scores and informations rescale
  have hS0 : ∀ n, Ms.Sig n 0 ηs = M.Sig n 0 ηs := fun n => by rw [hSig, NlBetaFamily.scl_zero]
  have hZ : ∀ n (ω : ∀ n, Fin (K n) → ℝ), Ms.Z n ηs ω = NlBetaFamily.scl Δs Δ0 n (M.Z n ηs ω) := fun n ω =>
    affK_score_scl a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ ηs _ _ n ηs ω
  have hρ0 : ∀ n b, 0 < Δs n b / Δ0 n b := fun n b => div_pos (hs' n b) (h0 n b)
  have hGM : ∀ n, M.Γn n ηs = Matrix.of fun i j => Δ0 n i * Δ0 n j * Ps.rawInfo L K xd σ0sq n i j := fun n =>
    affK_Γn_eta a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ ηs _ n
  have hGMs : ∀ n, Ms.Γn n ηs = Matrix.of fun i j => Δs n i * Δs n j * Ps.rawInfo L K xd σ0sq n i j := fun n =>
    affK_Γn_eta_s a ha hdm hmβ Wq τ0 L K xd σ0sq hσ ηs _ n
  have hΓ : ∀ n, Ms.Γn n ηs = Matrix.diagonal (fun b => Δs n b / Δ0 n b) * M.Γn n ηs *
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
      rw [P2act_diagonal_eq_scl]; exact hscl n (uh n ω)
    have e2 : P2act (Matrix.diagonal (fun b => Δs n b / Δ0 n b)) (P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)) =
        P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω) := by
      rw [hZ, ← P2act_diagonal_eq_scl, hΓ]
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
      rw [hΔs]; unfold NlBetaFamily.natΔ; rw [ite_eq_left hri]
    have hsq := Real.sq_sqrt hri.le
    have hsp := Real.sqrt_pos.2 hri
    have := (h0 n b).ne'
    rw [hds]
    field_simp
    rw [hsq]
  exact ⟨uh', fun n b => Δs n b / Δ0 n b, hρ0, hρΓ, hE', halg⟩

end MLEJets.NlBetaW
