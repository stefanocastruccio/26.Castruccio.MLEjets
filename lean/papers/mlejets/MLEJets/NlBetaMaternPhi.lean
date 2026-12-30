import MLEJets.NlBetaInfoPaper
import MLEJets.NlBetaMaternCorr

/-!
# `ass:nlbeta`(ii) and the norms of `phiK` for a Matérn-type family with jet `(τ, β)`

For a family whose jet coordinates are `τ` and `β` only (the range a nuisance, Matérn with `d ≤ 3`) and whose
`β`-score at the truth is the Matérn one, `s_β(ω) = −log(a₀ + |ω|²)`, the functions `phiK` of `ass:nlbeta`(ii) are
`1` and `L_{a₀} = −log{(a₀+|ω|²)/K²}` (`phiK_beta_eq`).

* **`phiK_nondeg_matern`**: `AssNlBetaNondeg` for `phiK` on `{1 ≤ |ω| ≤ K}` (`matern_assNlBetaNondeg`), the input
  `hND` of `hnd_of_nondeg` / `nlbeta_infoConcl_paper`.
* **`phiK_low_matern`**: `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d` for both coordinates, the input `hφlow`.
* **`nlbeta_infoConcl_matern2`**: `nlbeta_infoConcl_paper` with these inputs discharged (and `hupJ` vacuous).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)

lemma univ_eq_pair (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) :
    (Finset.univ : Finset (Fin q)) = {P.iτ, P.iβ} := by
  ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact h2 b

lemma phiK_beta_eq {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) {K : ℝ} (hK : 0 < K) (ω : E) :
    P.phiK K P.iβ ω = maternLa a₀ K ω := by
  simp only [phiK, ite_eq_right P.τβ.symm, ite_true, hsβ, maternLa]
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring

lemma phiK_tau_eq (K : ℝ) (ω : E) : P.phiK K P.iτ ω = 1 := by simp [phiK]

lemma phiK_beta_bound {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) {K : ℝ} (hK : 1 ≤ K) (ω : E)
    (hω : ‖ω‖ ≤ 2 * K) : |P.phiK K P.iβ ω| ≤ maternCa a₀ * (1 + Real.log 3 + Real.log K) := by
  have hK0 : 0 < K := by linarith
  rw [P.phiK_beta_eq ha₀ hsβ hK0]
  exact (maternLa_abs_le ha₀ hK0 ω).trans (mul_le_mul_of_nonneg_left (MLEJets.NlBeta.lamE_inv_le hK hω) (maternCa_nonneg ha₀))

/-- **`ass:nlbeta`(ii) for a Matérn-type family with jet `(τ, β)`**. -/
theorem phiK_nondeg_matern (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    AssNlBetaNondeg (fun K => (closedAnnulus 1 K : Set E)) P.phiK := by
  obtain ⟨c, K₀, hc, hM⟩ := matern_assNlBetaNondeg (d := d) hd ha₀
  refine ⟨c, max K₀ 1, hc, fun K hK y => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hK)
  have h := hM K ((le_max_left _ _).trans hK) ![y P.iτ, y P.iβ]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [P.univ_eq_pair h2]
  simp only [Finset.sum_pair P.τβ]
  have e1 : ∀ ω : E, y P.iτ * P.phiK K P.iτ ω + y P.iβ * P.phiK K P.iβ ω =
      y P.iτ * 1 + y P.iβ * maternLa a₀ K ω := fun ω => by
    rw [P.phiK_tau_eq, P.phiK_beta_eq ha₀ hsβ hK0]
  have e2 : (fun ω : E => P.phiK K P.iτ ω ^ 2) = fun _ => (1 : ℝ) ^ 2 := by
    funext ω; rw [P.phiK_tau_eq]
  have e3 : (fun ω : E => P.phiK K P.iβ ω ^ 2) = fun ω => maternLa a₀ K ω ^ 2 := by
    funext ω; rw [P.phiK_beta_eq ha₀ hsβ hK0]
  simp_rw [e1]
  rw [show (∫ ω in (closedAnnulus 1 K : Set E), P.phiK K P.iτ ω ^ 2) = ∫ ω in (closedAnnulus 1 K : Set E), (1 : ℝ) ^ 2
    from congrArg _ e2, show (∫ ω in (closedAnnulus 1 K : Set E), P.phiK K P.iβ ω ^ 2) =
      ∫ ω in (closedAnnulus 1 K : Set E), maternLa a₀ K ω ^ 2 from congrArg _ e3]
  exact h

/-- **The norms of `phiK`**: `∫_{1≤|ω|≤K}φ_{K,b}² ≥ c_φK^d` for `b ∈ {τ, β}`, eventually. -/
theorem phiK_low_matern (hd : 1 ≤ d) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    ∃ cφ : ℝ, 0 < cφ ∧ ∀ᶠ K in atTop, ∀ b, cφ * K ^ d ≤ ∫ ω in (closedAnnulus 1 K : Set E), P.phiK K b ω ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set c1 : ℝ := (1 / 4 : ℝ) ^ d - (1 / 8) ^ d
  set c2 : ℝ := 1 - (1 / 2 : ℝ) ^ d
  have hc1 : 0 < c1 := by
    have : (1 / 8 : ℝ) ^ d < (1 / 4) ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    simp only [c1]; linarith
  have hc2 : 0 < c2 := by
    have : (1 / 2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    simp only [c2]; linarith
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  refine ⟨min c2 (Real.log 8 ^ 2 * c1) * V, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 8 (4 * Real.sqrt a₀))] with K hK b
  have hK8 : 8 ≤ K := (le_max_left _ _).trans hK
  have hK0 : 0 < K := by linarith
  have hSm : MeasurableSet (closedAnnulus 1 K : Set E) := closedAnnulus_measurableSet _ _
  have hSsub : (closedAnnulus 1 K : Set E) ⊆ closedBall (0 : E) K := fun ω hω => mem_closedBall_zero_iff.2 hω.2
  have hSf : volume (closedAnnulus 1 K : Set E) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hSsub)
  set S₁ : Set E := {ω : E | 1 / 8 * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ 1 / 4 * K}
  set S₂ : Set E := {ω : E | 1 / 2 * K ≤ ‖ω‖ ∧ ‖ω‖ ≤ 1 * K}
  have hS1m : MeasurableSet S₁ :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hS2m : MeasurableSet S₂ :=
    (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hS1S : S₁ ⊆ closedAnnulus 1 K := annulus_sub hK0 (by linarith) (by norm_num)
  have hS2S : S₂ ⊆ closedAnnulus 1 K := annulus_sub hK0 (by linarith) le_rfl
  have hS1f : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hS1S)
  have hS2f : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hS2S)
  have hv1 := vol_annulus (d := d) hd (α := 1 / 8) (α' := 1 / 4) (by norm_num) (by norm_num) hK0
  have hv2 := vol_annulus (d := d) hd (α := 1 / 2) (α' := 1) (by norm_num) (by norm_num) hK0
  rw [one_pow] at hv2
  have hKd : 0 < K ^ d := by positivity
  rcases h2 b with rfl | rfl
  · -- `φ_τ = 1`
    simp only [P.phiK_tau_eq, one_pow]
    rw [setIntegral_const, smul_eq_mul, mul_one]
    calc min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d ≤ c2 * K ^ d * V := by
          have := mul_le_mul_of_nonneg_right (min_le_left c2 (Real.log 8 ^ 2 * c1)) (mul_nonneg hV.le hKd.le)
          linarith [show min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d = min c2 (Real.log 8 ^ 2 * c1) * (V * K ^ d) by ring,
            show c2 * K ^ d * V = c2 * (V * K ^ d) by ring]
      _ = volume.real S₂ := hv2.symm
      _ ≤ _ := measureReal_mono hS2S hSf
  · -- `φ_β = L_{a₀} ≥ log 8` on `S₁`
    have hK16 : 16 * a₀ ≤ K ^ 2 := by
      have h4 : 4 * Real.sqrt a₀ ≤ K := (le_max_right _ _).trans hK
      have := Real.sq_sqrt ha₀.le
      nlinarith [Real.sqrt_nonneg a₀]
    have hlow : ∀ ω ∈ S₁, Real.log 8 ^ 2 ≤ P.phiK K P.iβ ω ^ 2 := fun ω hω => by
      rw [P.phiK_beta_eq ha₀ hsβ hK0]
      have hx := hω.2
      have hy0 : 0 < (a₀ + ‖ω‖ ^ 2) / K ^ 2 := by positivity
      have hy : (a₀ + ‖ω‖ ^ 2) / K ^ 2 ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : ‖ω‖ ^ 2 ≤ (1 / 4 * K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        nlinarith
      have := Real.log_le_log hy0 hy
      rw [one_div, Real.log_inv] at this
      have hL : Real.log 8 ≤ maternLa a₀ K ω := by simp only [maternLa]; linarith
      exact pow_le_pow_left₀ hl8.le hL 2
    -- integrability of `φ_β²` on the annulus
    have hgb : ∀ ω ∈ (closedAnnulus 1 K : Set E), |P.phiK K P.iβ ω| ≤ maternCa a₀ * (1 + Real.log 3 + Real.log K) :=
      fun ω hω => P.phiK_beta_bound ha₀ hsβ (by linarith) ω (by linarith [hω.2])
    have hmeas : Measurable fun ω : E => P.phiK K P.iβ ω ^ 2 := by
      have : (fun ω : E => P.phiK K P.iβ ω ^ 2) = fun ω => maternLa a₀ K ω ^ 2 :=
        funext fun ω => by rw [P.phiK_beta_eq ha₀ hsβ hK0]
      rw [this]; exact (measurable_maternLa a₀ K).pow_const 2
    have hint : IntegrableOn (fun ω : E => P.phiK K P.iβ ω ^ 2) (closedAnnulus 1 K) := by
      refine Measure.integrableOn_of_bounded (M := (maternCa a₀ * (1 + Real.log 3 + Real.log K)) ^ 2) hSf
        hmeas.aestronglyMeasurable ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun ω hω => ?_))
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hgb ω hω) 2
    have h1 := setIntegral_ge_of_const_le_real hS1m hS1f hlow (hint.mono_set hS1S)
    have h2' : ∫ ω in S₁, P.phiK K P.iβ ω ^ 2 ≤ ∫ ω in (closedAnnulus 1 K : Set E), P.phiK K P.iβ ω ^ 2 :=
      setIntegral_mono_set hint (ae_of_all _ fun ω => sq_nonneg _) (Eventually.of_forall hS1S)
    rw [hv1] at h1
    calc min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d ≤ Real.log 8 ^ 2 * (c1 * K ^ d * V) := by
          have := mul_le_mul_of_nonneg_right (min_le_right c2 (Real.log 8 ^ 2 * c1)) (mul_nonneg hV.le hKd.le)
          linarith [show min c2 (Real.log 8 ^ 2 * c1) * V * K ^ d = min c2 (Real.log 8 ^ 2 * c1) * (V * K ^ d) by ring,
            show Real.log 8 ^ 2 * (c1 * K ^ d * V) = Real.log 8 ^ 2 * c1 * (V * K ^ d) by ring]
      _ ≤ _ := h1.trans h2'

variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`** (range a nuisance, `d ≤ 3`): as
`nlbeta_infoConcl_paper`, with `ass:nlbeta`(ii) and the norms of `phiK` discharged (`phiK_nondeg_matern`,
`phiK_low_matern`) from `s_β = −log(a₀ + |ω|²)`, and no other jet coordinate. -/
theorem nlbeta_infoConcl_matern2_K2r (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D D₂ : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : True) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2))
    {ce : ℝ} (hce : 0 < ce)
    (hee : ∀ᶠ n in atTop, ce * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a, a ≠ Fin.last q →
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          a (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) a| ≤
        2 * δ * Real.sqrt (noiseFreq P.β0 (K n) ^ d * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ))) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  obtain ⟨cφ, hcφ, hφlow⟩ := P.phiK_low_matern hd h2 ha₀ hsβ
  refine P.nlbeta_infoConcl_paper_K2r L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD hx A hK hii m hmd hβm h hh hh0 hfill Kp hKp
    hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr Cs g' mm o hgm hmm hom henv hcg hcm hmlow hmA hoA
    (P.phiK_nondeg_matern hd h2 ha₀ hsβ) hcφ hφlow (Cj := 0) hce hee hcross
    (Eventually.of_forall fun n b hτ hβ => absurd (h2 b) (by tauto))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`** (range a nuisance, `d ≤ 3`): as
`nlbeta_infoConcl_paper`, with `ass:nlbeta`(ii) and the norms of `phiK` discharged (`phiK_nondeg_matern`,
`phiK_low_matern`) from `s_β = −log(a₀ + |ω|²)`, and no other jet coordinate. -/
theorem nlbeta_infoConcl_matern2 (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
    {D : Set E} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty) (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A : P2Atoms (q + 1) r K) (hK : Tendsto K atTop atTop)
    (hii : SlowVar P.f0)
    (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ h n)
    (Kp : ℕ → ℝ) (hKp : ∀ᶠ n in atTop, Kp n ≤ h n ^ (-(1 - GaussianLean.Taper.closeExp d m)))
    (hKpT : Tendsto Kp atTop atTop)
    {CK : ℝ} (hKpN : ∀ᶠ n in atTop, h n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK)
    {cK Λ : ℝ} (hcK : 0 < cK) (hKpN' : ∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n)
    (hLK : ∀ n, |2 * (L n - Real.log (Kp n))| ≤ Λ)
    (ρ : ℕ → ℝ) (hρT : Tendsto ρ atTop atTop) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0))
    (Cs : ℝ) (g' mm o : ℕ → (Fin (q + 1) → ℝ) → E → ℝ)
    (hgm : ∀ n v, Measurable (g' n v)) (hmm : ∀ n v, Measurable (mm n v)) (hom : ∀ n v, Measurable (o n v))
    (henv : ∀ n v (S : Set E), EnvSys S (g' n v) (mm n v) (o n v) Cs)
    (hcg : ∀ n v ω, P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ + g' n v ω =
      P.symb L n (fun b => v (Fin.castSucc b)) ω)
    {cm CA : ℝ} (hcm : 0 < cm)
    (hmlow : ∀ n v (ω : E), ‖ω‖ ≤ Kp n → cm * ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| ≤ mm n v ω)
    (hmA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      mm n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω)
    (hoA : ∀ n v (ω : E), ‖ω‖ ≤ 2 * Kp n →
      o n v ω ≤ CA * (∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)|) * lamE (Kp n)⁻¹ ω * (1 + ‖ω‖)⁻¹)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2))
    {ce : ℝ} (hce : 0 < ce)
    (hee : ∀ᶠ n in atTop, ce * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ) ≤
      ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
        (Fin.last q) (Fin.last q))
    (hcross : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ a, a ≠ Fin.last q →
      |((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          a (Fin.last q) +
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0 ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0
          (Fin.last q) a| ≤
        2 * δ * Real.sqrt (noiseFreq P.β0 (K n) ^ d * (((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).N n : ℝ))) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d :=
  nlbeta_infoConcl_matern2_K2r P L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD trivial A hK hii m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr Cs g' mm o hgm hmm hom henv hcg hcm hmlow hmA hoA h2 ha₀ hsβ hce hee hcross

end NlBetaFamily

end MLEJets.NlBeta
