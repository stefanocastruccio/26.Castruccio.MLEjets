import MLEJets.NlBoundaryCurve

/-!
# `thm:part2`(a)(i), boundary order: no estimator beats `2β/(dκ_J log n)` on any design (noisy model)

Paper: `sections/part2.tex`, `thm:part2`(a)(i), last sentence: "no estimator of a term of the boundary order, on any
design, can have mean squared error below `2β/(dκ_J log n)`, the inverse of this bound, uniformly near the truth".

Route (van Trees, `AsymptoticStats.GaussSub.gaussian_minimax_any`): the Gaussian submodel `t ↦ N(0, Σ[f_{θ₀+te_J}] +
σ₀²I)` of the noisy model is reparametrised by a `LocalReparam` `φ` (values in `[-δ/2, δ/2]`, `φ = id` near `0`,
as in `designs_iii_local`) so that its regularity is needed only where `ass:score`(a) gives it; the uniform information
bound is `noisy_curve_info_unif`.

* `hasDerivAt_fJ`: `∂_u f_{θ₀+ue_J} = s_u f_u`;
* `fJ_le_exp`, `abs_sJ_le`: `f_u ≤ e^{Cℓδ}f₀`, `|s_u| ≤ Cℓ` on the ball;
* `hasDerivAt_curve_entry`: `∂_u Σ[f_u] = Σ[s_u f_u]`, entrywise, for `|u| ≤ δ/2` (`hasDerivAt_specCov`);
* `continuous_curve_score`: `t ↦ Σ[s_{φ t} f_{φ t}]` is continuous (dominated convergence);
* `window_le`: the window `M/√L` is inside `[-δ/8, δ/8]` once `L ≥ (8M/δ)²`;
* **`noisy_mse_boundary_any`**: the single inequality
  `lim_M liminf_n log K_n · sup_{|t|≤M/√log K_n} E_{θ₀+te_J}(θ̂_n − θ_{0J} − t)² ≥ 1/κ`, `κ = κ_J d/(2β)`, every
  measurable estimator, every design in `D`;
* `noisyCov_Sig_thJ`, **`noisy_mse_boundary_model`**: the same, with the risk under the concrete noisy model
  `(P.noisyCov K x Δ hΔ σ₀² hσ).Sig n u η₀` at the point `u` of `θ₀ + te_J`, `σ² = σ₀²`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix Metric Set GaussianLean GaussianLean.Skeleton GaussianLean.R1
  GaussianLean.Taper MLEJets.Part1Lower MLEJets.NlMass
open scoped ENNReal RealInnerProductSpace

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `∂_u f_{θ₀+ue_J}(ω) = s_u(ω) f_u(ω)`. -/
lemma hasDerivAt_fJ (J : Fin q) (u : ℝ) (ω : E) :
    HasDerivAt (fun v => P.fJ J v ω) (P.sJ J u ω * P.fJ J u ω) u := by
  have h := ((P.d1 (P.thJ J u) P.η0 ω).comp_hasDerivAt u (P.hasDerivAt_thJ J u)).exp
  rw [mul_comm] at h
  exact h

/-- `u ↦ s_u(ω)` is differentiable, hence continuous. -/
lemma continuous_sJ (J : Fin q) (ω : E) : Continuous fun u => P.sJ J u ω :=
  continuous_iff_continuousAt.2 fun u =>
    ((P.d2 J (P.thJ J u) P.η0 ω).comp_hasDerivAt u (P.hasDerivAt_thJ J u)).continuousAt

lemma continuous_fJ (J : Fin q) (ω : E) : Continuous fun u => P.fJ J u ω :=
  continuous_iff_continuousAt.2 fun u => (P.hasDerivAt_fJ J u ω).continuousAt

/-- `f_u ≤ e^{Cℓδ} f₀` for `|u| ≤ δ`. -/
lemma fJ_le_exp (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {u : ℝ} (hu : |u| ≤ δ) (ω : E) :
    P.fJ J u ω ≤ Real.exp (P.Cℓ * δ) * Real.exp (P.ℓ P.θ0 P.η0 ω) := by
  have h := (abs_le.1 (P.ell_thJ_sub J hδU hu ω)).2
  have h2 : P.Cℓ * |u| ≤ P.Cℓ * δ := mul_le_mul_of_nonneg_left hu P.Cℓ_nonneg
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- `|s_u| ≤ Cℓ` for `|u| ≤ δ`. -/
lemma abs_sJ_le (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {u : ℝ} (hu : |u| ≤ δ) (ω : E) :
    |P.sJ J u ω| ≤ P.Cℓ :=
  (P.b1 _ (P.thJ_mem J hδU hu) P.η0 P.η0_mem J ω).trans
    (by simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg J) ‖ω‖) P.Cℓ_nonneg)

lemma abs_sJ_fJ_le (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {u : ℝ} (hu : |u| ≤ δ) (ω : E) :
    |P.sJ J u ω * P.fJ J u ω| ≤ P.Cℓ * (Real.exp (P.Cℓ * δ) * Real.exp (P.ℓ P.θ0 P.η0 ω)) := by
  rw [abs_mul, abs_of_pos (P.fJ_pos J u ω)]
  exact mul_le_mul (P.abs_sJ_le J hδU hu ω) (P.fJ_le_exp J hδU hu ω) (P.fJ_pos J u ω).le P.Cℓ_nonneg

lemma integrable_curve_bound (δ : ℝ) :
    Integrable fun ω : E => P.Cℓ * (Real.exp (P.Cℓ * δ) * Real.exp (P.ℓ P.θ0 P.η0 ω)) :=
  ((P.integrable_exp P.θ0 P.η0).const_mul _).const_mul _

open scoped Matrix.Norms.L2Operator in
/-- **`∂_u Σ[f_u] = Σ[s_u f_u]`** entrywise at every `|u₀| ≤ δ/2`, `B̄(θ₀,δ) ⊆ U`, any design. -/
theorem hasDerivAt_curve_entry (J : Fin q) {δ : ℝ} (hδ : 0 < δ) (hδU : closedBall P.θ0 δ ⊆ P.U) {u0 : ℝ}
    (hu0 : |u0| ≤ δ / 2) {m : ℕ} (y : Fin m → E) (i j : Fin m) :
    HasDerivAt (fun u => specCov volume y (P.fJ J u) i j)
      (specCov volume y (fun ω => P.sJ J u0 ω * P.fJ J u0 ω) i j) u0 := by
  have hmeasf : ∀ u, Measurable (P.fJ J u) := fun u => Real.measurable_exp.comp (P.meas _ _)
  have h0 := hasDerivAt_specCov (μ := volume) y (w := fun s => P.fJ J (u0 + s))
    (w' := fun ω => P.sJ J u0 ω * P.fJ J u0 ω)
    (b := fun ω => P.Cℓ * (Real.exp (P.Cℓ * δ) * Real.exp (P.ℓ P.θ0 P.η0 ω)))
    (ε := δ / 2) (by positivity) (fun s _ => (hmeasf _).aestronglyMeasurable)
    (P.integrable_exp _ _) (((P.measurable_sJ J u0).mul (hmeasf u0)).aestronglyMeasurable)
    (P.integrable_curve_bound δ)
    (Eventually.of_forall fun ω s hs => by
      have hs' : |s| ≤ δ / 2 := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le
      have := abs_sub_le_of_deriv (h := fun v => P.fJ J (u0 + v) ω)
        (h' := fun v => P.sJ J (u0 + v) ω * P.fJ J (u0 + v) ω) (δ := δ / 2)
        (L := P.Cℓ * (Real.exp (P.Cℓ * δ) * Real.exp (P.ℓ P.θ0 P.η0 ω)))
        (fun v _ => HasDerivAt.comp_const_add u0 v (P.hasDerivAt_fJ J (u0 + v) ω))
        (fun v hv => P.abs_sJ_fJ_le J hδU (by linarith [abs_add_le u0 v]) ω) hs'
      exact this)
    (Eventually.of_forall fun ω =>
      HasDerivAt.comp_const_add u0 0 (by rw [add_zero]; exact P.hasDerivAt_fJ J u0 ω))
  have h1 := GaussianLean.Density.hasDerivAt_entry_of_hasDerivAt h0 i j
  have h2 := HasDerivAt.comp_sub_const u0 u0 (by rw [sub_self]; exact h1)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show specCov volume y (P.fJ J t) i j = specCov volume y (P.fJ J (u0 + (t - u0))) i j
  rw [add_sub_cancel]

/-- `t ↦ Σ[s_{φ t} f_{φ t}]` is continuous when `φ` is continuous with values in `[-δ, δ]`. -/
theorem continuous_curve_score (J : Fin q) {δ : ℝ} (hδU : closedBall P.θ0 δ ⊆ P.U) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ t, |φ t| ≤ δ) {m : ℕ} (y : Fin m → E) :
    Continuous fun t => specCov volume y (fun ω => P.sJ J (φ t) ω * P.fJ J (φ t) ω) := by
  refine continuous_matrix fun i j => ?_
  simp only [specCov, Matrix.of_apply]
  refine continuous_of_dominated
    (bound := fun ω => P.Cℓ * (Real.exp (P.Cℓ * δ) * Real.exp (P.ℓ P.θ0 P.η0 ω)))
    (fun t => ?_) (fun t => Eventually.of_forall fun ω => ?_) (P.integrable_curve_bound δ)
    (Eventually.of_forall fun ω => ?_)
  · exact ((by fun_prop : Continuous fun ω : E => Real.cos ⟪ω, y i - y j⟫).measurable.mul
      ((P.measurable_sJ J _).mul (Real.measurable_exp.comp (P.meas _ _)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (P.abs_sJ_fJ_le J hδU (hφ t) ω)
  · exact continuous_const.mul (((P.continuous_sJ J ω).comp hφc).mul ((P.continuous_fJ J ω).comp hφc))

/-- The window `[-M/√L, M/√L]` lies in `[-δ/8, δ/8]` once `L ≥ (8M/δ)²`. -/
lemma window_le {M δ L t : ℝ} (hδ : 0 < δ) (hL : (8 * M / δ) ^ 2 ≤ L)
    (ht : t ∈ Icc (-(M / √L)) (M / √L)) : |t| ≤ δ / 8 := by
  have hs : 8 * M / δ ≤ √L := Real.le_sqrt_of_sq_le hL
  have hMs : M / √L ≤ δ / 8 := by
    rcases (Real.sqrt_nonneg L).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; positivity
    · rw [div_le_iff₀ h0]
      rw [div_le_iff₀ hδ] at hs
      linarith
  exact (abs_le.2 ⟨by linarith [ht.1], ht.2⟩).trans hMs

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(a)(i), last sentence, every design**: for a coordinate `J` of the boundary order
(`d ≤ 2γ_J`, `limsup|ω|^d s_J² ≤ A`, `A > 0`), `log f₀` slowly varying, every design of `K_n → ∞` points of a bounded
`D` (repeats allowed) and every measurable estimator `θ̂_n`,
`lim_M liminf_n log K_n · sup_{|t|≤M/√log K_n} E_{θ₀+te_J}(θ̂_n − θ_{0J} − t)² ≥ 1/κ`,
`κ = |D̄|(2π)^{-d}A|B₁|(d/(2β))/2 = κ_J d/(2β)`, stated as: for every `c < 1/κ`, eventually in `M`, eventually in `n`,
some `|t| ≤ M/√log K_n` has `c < log K_n · E(θ̂_n − θ_{0J} − t)²`. The risk is the `[0,∞]`-valued integral under
`N(0, Σ[f_{θ₀+te_J}] + σ₀²I)`. -/
theorem noisy_mse_boundary_any {σ0sq : ℝ} (hσ : 0 < σ0sq) [Nontrivial E] (J : Fin q) (hU : P.U ∈ 𝓝 P.θ0)
    (hγJ : (d : ℝ) ≤ 2 * P.γ J) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (x : ∀ n, Fin (K n) → E) (hxD : ∀ n j, x n j ∈ D)
    {θhat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → ℝ} (hT : ∀ n, Measurable (θhat n))
    {c : ℝ} (hc : c < 1 / ((volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) *
      (d / P.s) / 2)) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ t ∈ Icc (-(M / √(Real.log (K n)))) (M / √(Real.log (K n))),
      ENNReal.ofReal c < ENNReal.ofReal (Real.log (K n)) *
        ∫⁻ y, ENNReal.ofReal ((θhat n y - P.θ0 J - t) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
          (specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))) := by
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, closedBall P.θ0 δ ⊆ P.U := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩
  obtain ⟨R⟩ := exists_localReparam (show 0 < δ / 2 by positivity)
  have hfr : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have hd : 0 < d := by have := (Module.finrank_pos (R := ℝ) (M := E)); rwa [hfr] at this
  have hsP : 0 < P.s := by have := P.s_gt; have : (0 : ℝ) < d := Nat.cast_pos.2 hd; linarith
  set κ := (volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) * (d / P.s) / 2
    with hκdef
  have hκ : 0 < κ := by
    have : 0 < volume.real (ball (0 : E) 1) := GaussianLean.Christoffel.ball_real_pos
    have : (0 : ℝ) < d := Nat.cast_pos.2 hd
    positivity
  set Sig : ∀ n, ℝ → Matrix (Fin (K n)) (Fin (K n)) ℝ :=
    fun n t => specCov volume (x n) (P.fJ J (R.φ t)) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) with hSig
  set Sig' : ∀ n, ℝ → Matrix (Fin (K n)) (Fin (K n)) ℝ :=
    fun n t => deriv R.φ t • specCov volume (x n) (fun ω => P.sJ J (R.φ t) ω * P.fJ J (R.φ t) ω) with hSig'
  have hpd : ∀ n t, (Sig n t).PosDef := fun n t =>
    posDef_add_noise (specCov_posSemidef (μ := volume) (x n) (fun ω => (P.fJ_pos J _ ω).le)
      (P.integrable_exp _ _)) hσ
  have hdv : ∀ n t i j, HasDerivAt (fun s => Sig n s i j) (Sig' n t i j) t := by
    intro n t i j
    have h := (P.hasDerivAt_curve_entry J hδ hδU (R.bdd t) (x n) i j).comp t (R.hasDerivAt t)
    have h2 := h.add_const ((σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ)) i j)
    have e : Sig' n t i j =
        specCov volume (x n) (fun ω => P.sJ J (R.φ t) ω * P.fJ J (R.φ t) ω) i j * deriv R.φ t := by
      simp only [hSig', Matrix.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact h2
  have hc' : ∀ n, Continuous (Sig' n) := fun n =>
    R.continuous_deriv.smul (P.continuous_curve_score J hδU R.differentiable.continuous
      (fun t => (R.bdd t).trans (by linarith)) (x n))
  have hsym : ∀ n t, (Sig' n t)ᵀ = Sig' n t := fun n t => by
    simp only [hSig', transpose_smul, specCov_symm]
  have hrate : Tendsto (fun n => Real.log (K n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have h := AsymptoticStats.GaussSub.gaussian_minimax_any (Sig := Sig) (Sig' := Sig') hpd hdv hc' hsym hT
    (θ0 := P.θ0 J) hκ hrate (fun M hM ε hε => by
      obtain ⟨C, N, hCN⟩ := P.noisy_curve_info_unif K x σ0sq hσ J hδ hδU hγJ hA hlim hslow hD hvol hxD
        M hM ε hε
      refine ⟨C, ?_⟩
      filter_upwards [hK.eventually_ge_atTop N, hrate.eventually_ge_atTop ((8 * M / δ) ^ 2)] with n hn hlog t ht
      have hsmall := window_le hδ hlog ht
      have htabs : |t| ≤ M / √(Real.log (K n)) := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      have hφ : R.φ t = t := R.id_near t (by linarith)
      have hφ' : deriv R.φ t = 1 := R.deriv_near (by linarith)
      have e : AsymptoticStats.GaussSub.gInfo (Sig n) (Sig' n) t = (1 / 2) *
          ((specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹ *
          specCov volume (x n) (fun ω => P.sJ J t ω * P.fJ J t ω) *
          (specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ))⁻¹ *
          specCov volume (x n) (fun ω => P.sJ J t ω * P.fJ J t ω)).trace := by
        simp only [AsymptoticStats.GaussSub.gInfo, hSig, hSig', hφ, hφ', one_smul]
      rw [e]
      exact hCN n hn t htabs) hc
  filter_upwards [h] with M hM
  filter_upwards [hM, hrate.eventually_ge_atTop ((8 * M / δ) ^ 2)] with n hn hlog
  obtain ⟨t, htI, hlt⟩ := hn
  refine ⟨t, htI, ?_⟩
  have hsmall := window_le hδ hlog htI
  have e : Sig n t = specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) := by
    simp only [hSig, R.id_near t (by linarith)]
  rw [e] at hlt
  exact hlt

/-- **The point of the concrete noisy model on the curve**: at `u = (t/Δₙ,J) e_J` (noise coordinate `0`),
`(P.noisyCov K x Δ hΔ σ₀² hσ).Sig n u η₀ = Σ[f_{θ₀+te_J}] + σ₀²I`. -/
lemma noisyCov_Sig_thJ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    {σ0sq : ℝ} (hσ : 0 < σ0sq) (J : Fin q) (n : ℕ) (t : ℝ) :
    (P.noisyCov K x Δ hΔ σ0sq hσ).Sig n ((t / Δ n J.castSucc) • EuclideanSpace.single J.castSucc 1) P.η0 =
      specCov volume (x n) (P.fJ J t) + σ0sq • (1 : Matrix (Fin (K n)) (Fin (K n)) ℝ) := by
  have hΔJ := (hΔ n J.castSucc).ne'
  have hθ : p3Loc P.θ0 (jetΔ Δ n) (fun i => ((t / Δ n J.castSucc) •
      EuclideanSpace.single J.castSucc (1 : ℝ) : P2Vec (q + 1)) (Fin.castSucc i)) = P.thJ J t := by
    funext a
    simp only [p3Loc, thJ, jetΔ, Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.castSucc_inj, smul_eq_mul, Pi.single_apply]
    split_ifs <;> subst_vars <;> field_simp <;> ring
  have hnv : ((t / Δ n J.castSucc) • EuclideanSpace.single J.castSucc (1 : ℝ) : P2Vec (q + 1)) (Fin.last q) = 0 := by
    simp [(Fin.castSucc_lt_last J).ne']
  simp only [P2CovData.Sig, noisyCov, hθ, hnv, mul_zero, zero_div, Real.exp_zero, mul_one]
  rfl

set_option maxHeartbeats 1000000 in
/-- **`thm:part2`(a)(i), last sentence, on the concrete noisy model**: `noisy_mse_boundary_any` with the risk under
`N(0, Σₙ(u_t, η₀))`, `Σₙ = (P.noisyCov K x Δ hΔ σ₀² hσ).Sig`, `u_t` the point of `θ₀ + te_J` (`σ² = σ₀²`). -/
theorem noisy_mse_boundary_model {σ0sq : ℝ} (hσ : 0 < σ0sq) [Nontrivial E] (J : Fin q) (hU : P.U ∈ 𝓝 P.θ0)
    (hγJ : (d : ℝ) ≤ 2 * P.γ J) {A : ℝ} (hA : 0 < A)
    (hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η)
    (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (x : ∀ n, Fin (K n) → E) (hxD : ∀ n j, x n j ∈ D)
    (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
    {θhat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → ℝ} (hT : ∀ n, Measurable (θhat n))
    {c : ℝ} (hc : c < 1 / ((volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) *
      (d / P.s) / 2)) :
    ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ t ∈ Icc (-(M / √(Real.log (K n)))) (M / √(Real.log (K n))),
      ENNReal.ofReal c < ENNReal.ofReal (Real.log (K n)) *
        ∫⁻ y, ENNReal.ofReal ((θhat n y - P.θ0 J - t) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
          ((P.noisyCov K x Δ hΔ σ0sq hσ).Sig n ((t / Δ n J.castSucc) • EuclideanSpace.single J.castSucc 1)
            P.η0)) := by
  refine (P.noisy_mse_boundary_any hσ J hU hγJ hA hlim hslow hD hvol K hK x hxD hT hc).mono fun M hM =>
    hM.mono fun n ⟨t, ht, hlt⟩ => ⟨t, ht, ?_⟩
  rwa [P.noisyCov_Sig_thJ K x Δ hΔ hσ J n t]

end MLEJets.Bridge.P1ScoreFamily
