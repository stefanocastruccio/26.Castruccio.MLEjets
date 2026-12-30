import MLEJets.Bridge.NlBetaNoisyField_52u
import GaussianLean.Lattice.BallPowerDiverge
import GaussianLean.Matrices.BlockEigen

/-!
# `prop:nlbeta`(a) ⟹ the norming inputs of (c): rates and eigenvalues from `ass:infoeps` (general family)

Paper: `supp/notation.tex` l.72–75 (`ass:infoeps`: for every jet coordinate `I_{n,aa} ≥ c∫_{|ω|≤N_n}m_a²`,
`I_{n,εε} ≥ cn`, and `λ_min(Γₙ) ≥ c`, `Γₙ = ΔₙIₙΔₙ`, `Δₙ = diag(Iₙ)^{-1/2}`), which is the conclusion of
`prop:nlbeta`(a) (`supp/part2.tex` l.570), with `m_τ = 1`, `m_β = 1 + |log{(1+|ω|)/N_n}|`, `m_j = w_{γ_j}`; and the
proof of `prop:nlbeta`(b) l.604–606 ("(V3): the eigenvalues of `Γₙ` lie in `[c,C]` by (a)"; `Δ_{n,ββ} ≍ N_n^{-d/2} =
o(1/Lₙ)`, "the other `Δ_{n,aa} → 0`").

* `NlBetaInfoEps_52u`: the jet and eigenvalue clauses of `ass:infoeps` for the noisy information `Iₙ = P.rawInfo` of a
  general `NlBetaFamily` (the noise clause is a theorem on every design in a bounded set, `nlbeta_noise_lower`).
* **`nlbeta_infoEps_rates_52u`**: from it, with the envelope orders `0 ≤ γ_j ≤ d/2` and `Lₙ = log N_n`, `Kₙ → ∞`:
  `Δₙₐ → 0` for every jet coordinate, `Δₙ_βLₙ → 0`, and `λ(Γₙ) ∈ [c, q+1]` for the model of any atoms.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open scoped Matrix
open Matrix

variable {d : ℕ}

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **`ass:infoeps` (jet diagonal and eigenvalue clauses) for the general family**, envelopes `menvC`
(`m_τ = 1`, `m_β = 1 + |log(1+|ω|) − Lₙ|`, `m_j = w_j`), `N_n = noiseFreq β₀ Kₙ`. -/
def NlBetaInfoEps_52u (w : Fin q → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ a : Fin q,
    c * ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) (noiseFreq P.β0 (K n)), P.menvC w L n a ω ^ 2 ≤
      P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a)) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P2Vec (q + 1),
    c * ‖u‖ ^ 2 ≤ P2qf (P2norm (P.natΔ L K xd σ0sq n) (P.rawInfo L K xd σ0sq n)) u

/-- The envelope `menvC` dominates the power `(1+|ω|)^{-γ'}`, `γ' = 0` for `τ, β`, `γ_j` otherwise. -/
lemma menvC_sq_ge_52u (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) (ω : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖ω‖) ^ (-(2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a))) ≤
      P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 := by
  have h1 : (0 : ℝ) < 1 + ‖ω‖ := by positivity
  unfold menvC
  by_cases haτ : a = P.iτ
  · simp [haτ]
  by_cases haβ : a = P.iβ
  · subst haβ
    simp only [P.τβ.symm, or_true, ite_true, ite_false, mul_zero, neg_zero, Real.rpow_zero]
    have : (1 : ℝ) ≤ 1 + |Real.log (1 + ‖ω‖) - L n| := by linarith [abs_nonneg (Real.log (1 + ‖ω‖) - L n)]
    nlinarith
  · simp only [haτ, haβ, or_self, ite_false, GaussianLean.R1.wP]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    norm_num
    ring_nf; exact le_rfl

/-- `menvC` is continuous for power envelopes. -/
lemma continuous_menvC_52u (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) :
    Continuous (fun ω : EuclideanSpace ℝ (Fin d) => P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω) := by
  have h1 : ∀ ω : EuclideanSpace ℝ (Fin d), (1 + ‖ω‖) ≠ 0 := fun ω => by positivity
  unfold menvC
  split_ifs
  · exact continuous_const
  · exact continuous_const.add ((((continuous_const.add continuous_norm).log h1).sub continuous_const).abs)
  · unfold GaussianLean.R1.wP
    exact (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (h1 ω)

/-- `∫_{|ω|≤N}m_a² ≥ ∫_{|ω|<N}(1+|ω|)^{-2γ'}`. -/
lemma integral_menvC_sq_ge_52u (γ : Fin q → ℝ) (n : ℕ) (a : Fin q) (R : ℝ) :
    ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (1 + ‖ω‖) ^ (-(2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a))) ≤
      ∫ ω in closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 := by
  have hc : Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
      P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 := (P.continuous_menvC_52u L γ n a).pow 2
  have hint : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) =>
      P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2) (closedBall 0 R) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  have hc2 : Continuous fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖ω‖) ^ (-(2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a))) :=
    (continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by positivity : (0:ℝ) < 1 + ‖ω‖).ne'
  have hint2 : IntegrableOn (fun ω : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖ω‖) ^ (-(2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a)))) (ball 0 R) :=
    (hc2.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  calc ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) R,
        (1 + ‖ω‖) ^ (-(2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a)))
      ≤ ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) R, P.menvC (fun j => GaussianLean.R1.wP (γ j)) L n a ω ^ 2 :=
        setIntegral_mono_on hint2 (hint.mono_set ball_subset_closedBall) measurableSet_ball
          fun ω _ => P.menvC_sq_ge_52u L γ n a ω
    _ ≤ _ := setIntegral_mono_set hint (Eventually.of_forall fun ω => sq_nonneg _)
          (Eventually.of_forall ball_subset_closedBall)

/-- `N_n = K_n^{1/(2β₀)} → ∞`. -/
lemma noiseFreq_tendsto_52u (hd : 1 ≤ d) (hK : Tendsto K atTop atTop) :
    Tendsto (fun n => noiseFreq P.β0 (K n)) atTop atTop := by
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [P.dim_lt]
  exact (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)

set_option maxHeartbeats 1000000 in
/-- **The norming inputs of `prop:nlbeta`(c) from `ass:infoeps`** (see the module doc). -/
theorem nlbeta_infoEps_rates_52u (hd : 1 ≤ d) (γ : Fin q → ℝ) (hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hI : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j))) :
    (∀ a : Fin q, Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc a)) atTop (𝓝 0)) ∧
    Tendsto (fun n => P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) * L n) atTop (𝓝 0) ∧
    ∃ cE : ℝ, 0 < cE ∧ ∀ (A : P2Atoms (q + 1) r K), ∀ᶠ n in atTop,
      P2EigIn (((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A).Γn n P.η0)
        cE ((q + 1 : ℕ) : ℝ) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨⟨c, hc, hJ⟩, cE, hcE, hEig⟩ := hI
  have hN := P.noiseFreq_tendsto_52u K hd hK
  have hfr : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  -- `I_{aa} → ∞`
  have hγ' : ∀ a : Fin q, 0 ≤ (if a = P.iτ ∨ a = P.iβ then 0 else γ a) ∧
      2 * (if a = P.iτ ∨ a = P.iβ then 0 else γ a) ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := fun a => by
    rw [hfr]; split_ifs
    · exact ⟨le_rfl, by simp⟩
    · exact hγ a
  have hItop : ∀ a : Fin q,
      Tendsto (fun n => P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a)) atTop atTop := fun a => by
    have hball := ((tendsto_integral_ball_wpow_atTop (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (hγ' a).1 (hγ' a).2).comp hN).const_mul_atTop hc
    refine tendsto_atTop_mono' atTop ?_ hball
    filter_upwards [hJ] with n hn
    exact (mul_le_mul_of_nonneg_left (P.integral_menvC_sq_ge_52u L γ n a _) hc.le).trans (hn a)
  have hpos : ∀ a : Fin q, ∀ᶠ n in atTop, 0 < P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a) :=
    fun a => (hItop a).eventually_gt_atTop 0
  have hnat : ∀ a : Fin q, ∀ᶠ n in atTop, P.natΔ L K xd σ0sq n (Fin.castSucc a) =
      (Real.sqrt (P.rawInfo L K xd σ0sq n (Fin.castSucc a) (Fin.castSucc a)))⁻¹ :=
    fun a => (hpos a).mono fun n h => by simp only [natΔ, h, ite_true]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · exact ((Real.tendsto_sqrt_atTop.comp (hItop a)).inv_tendsto_atTop).congr' ((hnat a).mono fun n h => h.symm)
  · -- `I_{ββ} ≥ cV N^d` and `Lₙ = log N_n`
    set V := (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 1)
    have hV : 0 < V := by
      simp only [V, measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have hlow : ∀ᶠ n in atTop, c * V * noiseFreq P.β0 (K n) ^ (d : ℝ) ≤
        P.rawInfo L K xd σ0sq n (Fin.castSucc P.iβ) (Fin.castSucc P.iβ) := by
      filter_upwards [hJ, hN.eventually_gt_atTop 0] with n hn hN0
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left (P.integral_menvC_sq_ge_52u L γ n P.iβ _) hc.le).trans
        (hn P.iβ))
      have e : ∫ ω in ball (0 : EuclideanSpace ℝ (Fin d)) (noiseFreq P.β0 (K n)),
          (1 + ‖ω‖) ^ (-(2 * (if P.iβ = P.iτ ∨ P.iβ = P.iβ then (0 : ℝ) else γ P.iβ))) =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 (noiseFreq P.β0 (K n))) := by
        simp
      rw [e]
      have hb : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (ball 0 (noiseFreq P.β0 (K n))) =
          noiseFreq P.β0 (K n) ^ (d : ℝ) * V := by
        simp only [measureReal_def, V]
        rw [Measure.addHaar_ball_of_pos _ _ hN0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          finrank_euclideanSpace_fin, Real.rpow_natCast]
      rw [hb]; nlinarith [hc]
    have hNd : Tendsto (fun n => Real.log (noiseFreq P.β0 (K n)) / noiseFreq P.β0 (K n) ^ ((d : ℝ) / 2))
        atTop (𝓝 0) := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
      exact (isLittleO_log_rpow_atTop hd2).tendsto_div_nhds_zero.comp hN
    have hlim := hNd.const_mul (Real.sqrt (c * V))⁻¹
    rw [mul_zero] at hlim
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hN.eventually_ge_atTop 1] with n hN1
      have : 0 ≤ L n := by rw [hLn n]; exact Real.log_nonneg hN1
      exact mul_nonneg (P.natΔ_pos L K xd σ0sq n _).le this
    · filter_upwards [hlow, hnat P.iβ, hN.eventually_ge_atTop 1] with n hl hn hN1
      set N := noiseFreq P.β0 (K n)
      have hN0 : 0 < N := by linarith
      have hL : L n = Real.log N := by rw [hLn n]; rfl
      rw [hn, hL]
      have hcV : 0 < c * V := mul_pos hc hV
      have hNp : 0 < N ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hN0 _
      have hsq : Real.sqrt (c * V) * N ^ ((d : ℝ) / 2) ≤
          Real.sqrt (P.rawInfo L K xd σ0sq n (Fin.castSucc P.iβ) (Fin.castSucc P.iβ)) := by
        have e : Real.sqrt (c * V) * N ^ ((d : ℝ) / 2) = Real.sqrt (c * V * N ^ (d : ℝ)) := by
          rw [Real.sqrt_mul hcV.le, Real.sqrt_eq_rpow (N ^ (d : ℝ)), ← Real.rpow_mul hN0.le]; ring_nf
        rw [e]; exact Real.sqrt_le_sqrt hl
      have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
      have hs0 : 0 < Real.sqrt (c * V) * N ^ ((d : ℝ) / 2) := by positivity
      calc (Real.sqrt (P.rawInfo L K xd σ0sq n (Fin.castSucc P.iβ) (Fin.castSucc P.iβ)))⁻¹ * Real.log N
          ≤ (Real.sqrt (c * V) * N ^ ((d : ℝ) / 2))⁻¹ * Real.log N :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hs0 hsq) hlog
        _ = (Real.sqrt (c * V))⁻¹ * (Real.log N / N ^ ((d : ℝ) / 2)) := by
            rw [mul_inv]; ring
  · refine ⟨cE, hcE, fun A => ?_⟩
    filter_upwards [hEig] with n hn u
    set M := (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A
    have hI : M.Info n 0 M.η0 = P.rawInfo L K xd σ0sq n :=
      P.noisy_info_eq_raw L K xd _ (P.natΔ_pos L K xd σ0sq) σ0sq hσ A n
    have hΓ : M.Γn n P.η0 = P2norm (P.natΔ L K xd σ0sq n) (P.rawInfo L K xd σ0sq n) := by
      show P2norm (M.Δ n) (M.Info n 0 M.η0) = _
      rw [hI]; rfl
    rw [hΓ]
    refine ⟨hn u, ?_⟩
    -- the upper bound: `Γ ⪰ 0` with unit diagonal at most
    have hpsd : (P.rawInfo L K xd σ0sq n).PosSemidef := by
      rw [← hI]; exact P2CovData.info_psd _ A n
    set δ := P.natΔ L K xd σ0sq n
    have hΓpsd : (P2norm δ (P.rawInfo L K xd σ0sq n)).PosSemidef := by
      have hd' : (P2diag δ)ᴴ = P2diag δ := by
        ext i j
        simp only [conjTranspose_apply, star_trivial, P2diag]
        by_cases h : i = j
        · subst h; rfl
        · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
      have := hpsd.conjTranspose_mul_mul_same (P2diag δ)
      rwa [hd'] at this
    have hdiag : ∀ a, P2norm δ (P.rawInfo L K xd σ0sq n) a a ≤ 1 := fun a => by
      rw [P2norm_apply]
      by_cases h : 0 < P.rawInfo L K xd σ0sq n a a
      · have := P.natΔ_sq_mul L K xd σ0sq h
        simp only [δ] at this ⊢; nlinarith
      · have hδ1 : δ a = 1 := by simp only [δ, natΔ, h, ite_false]
        rw [hδ1]; linarith [not_lt.1 h]
    have := GaussianLean.psd_quad_le_of_diag_le hΓpsd hdiag (WithLp.ofLp u)
    rw [P2qf_eq_dot, P2_norm_sq_eq]
    simpa using this

end NlBetaFamily

end MLEJets.NlBeta
