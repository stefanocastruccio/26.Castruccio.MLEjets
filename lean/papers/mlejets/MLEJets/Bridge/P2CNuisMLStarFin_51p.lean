import MLEJets.Bridge.P2CNuisMLStarMain_51p

/-!
# `thm:part2`(c): maximum likelihood with the nuisance fixed at `η*` is efficient under `P₀`

* `P2Model.expand_of_rebased`: generic assembly. If `ϑ̂ − Γₙ(η*)⁻¹Zₙ(η*) = diag(ρₙ)Rₙ` with `ρₙ` bounded and
  `Rₙ = o_P(1)` under `P₀`, and (c1), (c2) of `thm:lk-main` hold at `η*` with the eigenvalues of `Γₙ(η₀)` in `[c,C]` and
  `Zₙ(η₀) = O_P(1)`, then `ϑ̂` is efficient: `Expand ϑ̂ η₀`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix
open AsymptoticStats (ConvP BddP)

namespace P2Model

variable {q r : ℕ} (M : P2Model q r)

/-- **Generic assembly** of the expansion of a maximiser with the nuisance fixed at `η*`. -/
theorem expand_of_rebased {ηs : P2Vec r} {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn (M.Γn n M.η0) c C)
    (hΓ : Tendsto (fun n => M.Γn n ηs - M.Γn n M.η0) atTop (𝓝 0))
    (hZ : TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n ηs ω - M.Z n M.η0 ω) atTop 0)
    (hB0 : BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖M.Z n M.η0 ω‖))
    {uh R : ℕ → M.Ω → P2Vec q} {ρ : ℕ → Fin q → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hρ : ∀ᶠ n in atTop, ∀ b, ρ n b ^ 2 ≤ B ^ 2)
    (hR : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖R n ω‖))
    (halg : ∀ n ω, uh n ω - P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω) = P2act (Matrix.diagonal (ρ n)) (R n ω)) :
    M.Expand uh M.η0 := by
  unfold P2Model.Expand
  rw [tendstoInMeasure_zero_iff_convP_norm]
  rw [tendstoInMeasure_zero_iff_convP_norm] at hZ
  -- the operator norm of `Γₙ(η*) − Γₙ(η₀)` tends to zero
  have hop : Tendsto (fun n => ‖P2act (M.Γn n ηs - M.Γn n M.η0)‖) atTop (𝓝 0) := by
    have h1 := ((continuous_P2act q).tendsto 0).comp hΓ
    have h0 : P2act (0 : Matrix (Fin q) (Fin q) ℝ) = 0 := by
      unfold P2act; exact map_zero _
    rw [Function.comp_def, h0] at h1
    have h2 := (continuous_norm.tendsto _).comp h1
    rw [norm_zero] at h2
    exact h2
  have hsmall : ∀ᶠ n in atTop, ‖P2act (M.Γn n ηs - M.Γn n M.η0)‖ ≤ c / 2 :=
    (tendsto_order.1 hop).2 _ (by linarith) |>.mono fun n hn => hn.le
  have hc2 : 0 < c / 2 := by linarith
  have hT1 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => B * ‖R n ω‖) := hR.const_mul B
  have hT2 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => (c / 2)⁻¹ * ‖M.Z n ηs ω - M.Z n M.η0 ω‖) := hZ.const_mul _
  have hT3 : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => (c / 2)⁻¹ * ‖P2act (M.Γn n ηs - M.Γn n M.η0)‖ * c⁻¹ * ‖M.Z n M.η0 ω‖) := by
    have hl := (hop.const_mul ((c / 2)⁻¹)).mul_const c⁻¹
    rw [mul_zero, zero_mul] at hl
    exact (ConvP.of_tendsto (P := fun _ => M.QM M.η0) hl).mul_bddP hB0
  refine ((hT1.add hT2).add hT3).of_abs_le_ae ((hEig.and (hsmall.and hρ)).mono fun n hn =>
    ae_of_all _ fun ω => ?_)
  obtain ⟨hE0, hs, hρn⟩ := hn
  have hEs : P2EigIn (M.Γn n ηs) (c / 2) (C + c / 2) := by
    have h := P2EigIn_of_near hE0 hs
    have e : c - c / 2 = c / 2 := by ring
    rwa [e] at h
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  have e : uh n ω - P2act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω) =
      P2act (Matrix.diagonal (ρ n)) (R n ω) + P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω - M.Z n M.η0 ω) +
        (P2act (M.Γn n ηs)⁻¹ (M.Z n M.η0 ω) - P2act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)) := by
    rw [← halg, map_sub]; abel
  rw [e]
  have h1 := MLEJets.NlBetaW.norm_P2act_diagonal_le hB hρn (R n ω)
  have h2 := P2_inv_bound hc2 hEs (M.Z n ηs ω - M.Z n M.η0 ω)
  have h3 := P2act_inv_sub_le hc2 hc hEs hE0 (M.Z n M.η0 ω)
  have h4 : ‖P2act (M.Γn n M.η0 - M.Γn n ηs)‖ = ‖P2act (M.Γn n ηs - M.Γn n M.η0)‖ := by
    rw [← neg_sub, show P2act (-(M.Γn n ηs - M.Γn n M.η0)) = -P2act (M.Γn n ηs - M.Γn n M.η0) by
      unfold P2act; exact map_neg _ _, norm_neg]
  rw [h4] at h3
  calc _ ≤ ‖P2act (Matrix.diagonal (ρ n)) (R n ω) + P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω - M.Z n M.η0 ω)‖ +
        ‖P2act (M.Γn n ηs)⁻¹ (M.Z n M.η0 ω) - P2act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)‖ := norm_add_le _ _
    _ ≤ ‖P2act (Matrix.diagonal (ρ n)) (R n ω)‖ + ‖P2act (M.Γn n ηs)⁻¹ (M.Z n ηs ω - M.Z n M.η0 ω)‖ +
        ‖P2act (M.Γn n ηs)⁻¹ (M.Z n M.η0 ω) - P2act (M.Γn n M.η0)⁻¹ (M.Z n M.η0 ω)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

end P2Model

end MLEJets.Bridge

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix
open AsymptoticStats (ConvP BddP)

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- Upper bound on the diagonal from `P2EigIn`. -/
lemma diag_le_of_P2EigIn' {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ} {c C : ℝ} (h : P2EigIn A c C) (b : Fin q) :
    A b b ≤ C := by
  have := (h (WithLp.toLp 2 (Pi.single b 1))).2
  rw [norm_toLp_sq, P2qf_toLp] at this
  simpa [mulVec_single, dotProduct_single] using this

/-- `‖x‖₂ ≤ √q ‖x‖_∞`. -/
lemma norm_le_sqrt_card_mul_ofLp {q : ℕ} (x : P2Vec q) : ‖x‖ ≤ Real.sqrt q * ‖WithLp.ofLp x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (WithLp.ofLp x)), ← Real.sqrt_mul (Nat.cast_nonneg q)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin q, ‖WithLp.ofLp x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp x) i) 2
    _ = q * ‖WithLp.ofLp x‖ ^ 2 := by simp

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), maximum likelihood with the nuisance FIXED at `η*`, `d ≤ 3`**: on prop:nlorders designs (locations
in a bounded `D`, repeats allowed, fill distance `≤ CK^{-1/d}` on some `D₂` with nonempty interior, `K n ≥ c·n`), for
every `η*` (not only `η₀`) and every raw parameter set `Θr` inside a box with the truth in its interior (the paper's
`Θ × S`, `β₋ > d/2` through `b₋ ≤ Wq.h`), every exact maximiser `(ϑ̂, η*)` of the likelihood over `Θr × {η*}` that is a
statistic of the stage data is efficient under `P₀`: `Δₙ⁻¹(ϑ̂^{c,ε} − ϑ^{c,ε}₀) = Γₙ⁻¹Zₙ(η₀) + o_P(1)`. -/
theorem affFamilyK_nlbeta_c_star_51p (hd3 : d ≤ 3) (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ) (K : ℕ → ℕ)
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
    ∀ uh eh, M.IsMax M.L (fun n => {v : P2Vec (2 + 1) | rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr})
        {ηs} uh eh →
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh →
      M.Expand uh M.η0 := by
  intro M uh eh hmax hst
  obtain ⟨s₀, hs₀, hreb⟩ := affFamilyK_nlbeta_c_star_rebased_51p a ha hdm hmβ Wq τ0 η0 hd s L K xd σ0sq hσ hL
    hD hDi hxD A0 hK hfill hcK' hKn w Cn hw hCn hCh Θr hblo hbhi hbW hslo hΘr hΘ0 ηs
  obtain ⟨uh', ρ, hρpos, hρΓ, hE', halg⟩ := hreb uh eh hmax
  obtain ⟨hinfo, -, -, -⟩ := affFamilyK_nlbeta_b_nlorders_paper_51m a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ
    hL hD hDi hxD A0 hK hfill hcK' hKn w Cn hw hCn
  obtain ⟨-, c, C, hc, hev⟩ := hinfo
  obtain ⟨hΓ, hZ, hcon, -, -⟩ := affModelK_c_eta_51p a ha hdm hmβ Wq τ0 η0 hd3 s hs hd L K xd σ0sq hσ hL hD hDi
    hxD A0 hK hfill w Cn ηs
  have hEig : ∀ᶠ n in atTop, P2EigIn (M.Γn n M.η0) c C := hev.mono fun n hn => hn.2.2
  set Ms := affModelK a ha hdm hmβ Wq τ0 ηs s₀ L K xd σ0sq hσ A0 w Cn with hMs
  -- the eigenvalue bounds give `Zₙ(η₀) = O_P(1)`
  have hG : M.IsGaussian _ _ _ := (P2GaussCovData.isCovAt_toModel
    (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss _).isGaussian
  have hBinf := hG.bddP_Z (C := C) (hEig.mono fun n hn b => diag_le_of_P2EigIn' hn b)
  have hB0 : BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖M.Z n M.η0 ω‖) := by
    refine ((BddP.const (P := fun _ => M.QM M.η0) (c := fun _ => Real.sqrt ((2 + 1 : ℕ) : ℝ)) (Real.sqrt ((2 + 1 : ℕ) : ℝ))
      (fun n => le_of_eq (abs_of_nonneg (Real.sqrt_nonneg _)))).mul hBinf).of_abs_le fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    exact norm_le_sqrt_card_mul_ofLp (M.Z n M.η0 ω)
  -- the coefficients `ρ` are bounded
  have hdiag : ∀ b, Tendsto (fun n => M.Γn n ηs b b - M.Γn n M.η0 b b) atTop (𝓝 0) := fun b => by
    have hcb : Continuous fun A : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ => A b b :=
      (continuous_apply b).comp (continuous_apply b)
    have h : Tendsto (fun n => (M.Γn n ηs - M.Γn n M.η0) b b) atTop
        (𝓝 ((0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) b b)) :=
      ((hcb.tendsto (0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ)).comp hΓ)
    exact h
  have hc2 : 0 < c / 2 := by linarith
  have hρ : ∀ᶠ n in atTop, ∀ b, ρ n b ^ 2 ≤ Real.sqrt (2 / c) ^ 2 := by
    have hev2 : ∀ᶠ n in atTop, ∀ b, |M.Γn n ηs b b - M.Γn n M.η0 b b| < c / 2 := by
      rw [eventually_all]
      intro b
      refine (Metric.tendsto_nhds.1 (hdiag b) (c / 2) hc2).mono fun n hn => ?_
      rw [Real.dist_eq, sub_zero] at hn
      exact hn
    filter_upwards [hEig, hev2] with n hn hn2 b
    have hlo := le_diag_of_P2EigIn' hn b
    have hab := (abs_lt.1 (hn2 b)).1
    have hpos : c / 2 < M.Γn n ηs b b := by linarith
    have h1 := hρΓ n b (by linarith)
    rw [Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ hc]
    have hq := sq_nonneg (ρ n b)
    nlinarith
  -- the rebased residual is `o_P(1)` under `P₀`
  have hR : ConvP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n ω => ‖uh' n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)‖) := by
    let f : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (2 + 1) :=
      fun n ω => uh' n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)
    have hS : ∀ n, (affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).Sig n 0 ηs =
        (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 ηs := fun n => by
      have h := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyCov_Sig_scl L K xd σ0sq hσ
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq)
        ((linkNlBeta a Wq.data ha hdm hmβ τ0 ηs).natΔ_pos L K xd σ0sq) n 0 ηs
      rw [NlBetaFamily.scl_zero] at h
      exact h.symm
    have h1 : TendstoInMeasure (Measure.infinitePi fun n =>
        (ProbabilityTheory.multivariateGaussian 0
          ((affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).Sig n 0 ηs)).map WithLp.ofLp) f atTop 0 := hE'
    have hfun : (fun n => (ProbabilityTheory.multivariateGaussian 0
          ((affCNat a ha hdm hmβ Wq τ0 ηs L K xd σ0sq hσ).Sig n 0 ηs)).map WithLp.ofLp) =
        (fun n => (ProbabilityTheory.multivariateGaussian 0
          ((affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).Sig n 0 ηs)).map WithLp.ofLp) := by
      funext n; rw [hS n]; rfl
    rw [hfun] at h1
    have h2 : TendstoInMeasure (M.QM ηs : Measure (∀ n, Fin (K n) → ℝ)) f atTop 0 := h1
    have h3 := (tendstoInMeasure_zero_iff_convP_norm _ _).1 h2
    have hX : (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat (fun n ω => ‖f n ω‖) := by
      intro n ω ω' hω
      have hZs : M.score n 0 ηs ω = M.score n 0 ηs ω' :=
        (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.isStageStat_score _ (fun _ => 0) ηs n ω ω' hω
      have e1 := halg n ω
      have e2 := halg n ω'
      have e : P2act (Matrix.diagonal (ρ n)) (f n ω) = P2act (Matrix.diagonal (ρ n)) (f n ω') := by
        show P2act (Matrix.diagonal (ρ n)) (uh' n ω - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω)) =
          P2act (Matrix.diagonal (ρ n)) (uh' n ω' - P2act (Ms.Γn n ηs)⁻¹ (Ms.Z n ηs ω'))
        rw [← e1, ← e2, hst n ω ω' hω]
        exact congrArg (fun z => uh n ω' - P2act (M.Γn n ηs)⁻¹ z) hZs
      have e' : f n ω = f n ω' := by
        ext b
        have := congrArg (fun v : P2Vec (2 + 1) => v b) e
        simp only [P2act_apply, PiLp.toLp_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true] at this
        exact mul_left_cancel₀ (hρpos n b).ne' this
      show ‖f n ω‖ = ‖f n ω'‖
      rw [e']
    exact (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.convP_stage_transfer' _ hcon.1 hX h3
  exact MLEJets.Bridge.P2Model.expand_of_rebased M hc hEig hΓ hZ hB0 (Real.sqrt_nonneg _) hρ hR halg

end MLEJets.NlBetaW
