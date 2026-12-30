import MLEJets.Bridge.NlBetaNoisyInfoTB_53c

/-!
# `prop:nlbeta`(c) for a general family with a `(τ, β)` jet: (ID1) and `ass:infoeps` derived

* **`nlbeta_c_eta0_paper_K_53c`**: `nlbeta_c_eta0_paper_J_53c` with `ass:infoeps` (R1) derived for a `(τ, β)` jet
  (`h2 : ∀ b, b = iτ ∨ b = iβ`): Construction 2 at `K' = max(N_n,1)` (`nlbeta_infoConcl_paper_K2r`) with
  - `hND` from the `gram` field (`assNlBetaNondeg_53c`), `hφlow` from `score_β` (`phiK_low_TB_53c`),
  - the logarithmic envelope system of the score symbol from `QuNearF3w` (`envTB_53c`),
  - `SlowVar f₀` (`slowVar_f0_53c`), the noise inputs (`nlbeta_noise_lower`, `nlbeta_hcross`),
  - the scales `scales_sat_53c`, `rho_sat2_53c`,
  and `infoEps_of_concl_53c`. The only input of `prop:nlbeta`(c) left beyond `NlBetaAss_52m`, `QuNearF3w`, a
  quasi-uniform design and the design predicates is `cor:far`(c) (`P2HypCorFarNoise2`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 8000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family with a `(τ, β)` jet: (ID1) and `ass:infoeps` derived.**
`nlbeta_c_eta0_paper_J_53c` with `ass:infoeps` derived from Construction 2 (`nlbeta_infoConcl_paper_K2r` at
`K' = max(N_n,1)`, with `hND` from the `gram` field, `hφlow` from `score_β`, the logarithmic envelope system of the
score symbol from `QuNearF3w`, the noise inputs `nlbeta_noise_lower`/`nlbeta_hcross`, and `infoEps_of_concl_53c`).
The only remaining input beyond `NlBetaAss_52m`, `QuNearF3w` and a quasi-uniform design is `cor:far`(c). -/
theorem nlbeta_c_eta0_paper_K_53c
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    -- a quasi-uniform design: fill distance `≤ C_h max(Kₙ,1)^{-1/d}` on `D₂` (Construction 2 at `K' = N_n`)
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_J_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill hfar hb hdes
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [P.dim_lt]
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  -- the scales of Construction 2 for `prop:nlbeta`(a): `K' = max(N_n, 1)`
  obtain ⟨hfpos, hf0, hKp, hKpT, hKpN, hKK, -, -, -, -, -⟩ := scales_sat_53c hd P.dim_lt hK hCh hm
  set N : ℕ → ℝ := fun n => noiseFreq P.β0 (K n)
  set Kp1 : ℕ → ℝ := fun n => max (N n) 1
  have hKp1 : ∀ n, 0 < Kp1 n := fun n => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNge : ∀ᶠ n in atTop, Kp1 n = N n := by
    filter_upwards [hKpT.eventually_ge_atTop 1] with n hn
    exact max_eq_left hn
  have hKp1' : ∀ᶠ n in atTop, Kp1 n ≤ (Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) ^ (-(1 - closeExp d m)) := by
    filter_upwards [hNge, hKp] with n h1 h2; rw [h1]; exact h2
  have hKp1T : Tendsto Kp1 atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) hKpT
  have hKp1N : ∀ᶠ n in atTop, (Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) ^ d * (1 + Kp1 n) ^ (2 * P.β0) ≤
      Ch ^ d * 2 ^ (2 * P.β0) := by
    filter_upwards [hNge, hKpN] with n h1 h2; rw [h1]; exact h2
  have hKp1N' : ∀ᶠ n in atTop, 1 * noiseFreq P.β0 (K n) ≤ Kp1 n :=
    Eventually.of_forall fun n => by rw [one_mul]; exact le_max_left _ _
  have hlogK : ∀ n, Real.log (Kp1 n) = Lsc P.β0 (K n) := fun n => by
    rcases Nat.eq_zero_or_pos (K n) with h0 | h0
    · have hN0 : N n = 0 := by
        simp only [N, noiseFreq, h0, Nat.cast_zero]; exact Real.zero_rpow (by positivity)
      have : Kp1 n = 1 := by simp only [Kp1, hN0]; norm_num
      rw [this, Real.log_one, Lsc]
      rw [show noiseFreq P.β0 (K n) = N n from rfl, hN0, Real.log_zero]
    · have hN1 : 1 ≤ N n := Real.one_le_rpow (by exact_mod_cast h0) (by positivity)
      have : Kp1 n = N n := max_eq_left hN1
      rw [this]; rfl
  have hLK : ∀ n, |2 * (L n - Real.log (Kp1 n))| ≤ 0 := fun n => by
    rw [hLn n, hlogK n, sub_self, mul_zero, abs_zero]
  -- the excision radius
  obtain ⟨ρ, hρT, hρK, -, -, hρr⟩ := rho_sat2_53c hd P.iτ (fun a => a ≠ P.iτ ∧ a ≠ P.iβ) hKpT
    (fun a n => bSqP d (γ a) (noiseFreq P.β0 (K n)))
    (fun a _ => (bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp hKpT)
  have hρK1 : ∀ᶠ n in atTop, ρ n ≤ Kp1 n := by
    filter_upwards [hρK] with n hn; exact hn.trans (le_max_left _ _)
  have hρr1 : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp1 n) + Real.log (1 + ρ n)) ^ 2 / Kp1 n ^ d) atTop
      (𝓝 0) := by
    refine hρr.congr' ?_
    filter_upwards [hNge] with n hn; rw [hn]
  -- the envelope system of the score symbol
  obtain ⟨henv, hcg, hM, hmlow, hmA, hoA⟩ := P.envTB_53c hd h2 h.ϑ0_mem_52m hF3 L Kp1 hKp1
  set M : ℝ := 4 * max P.Cβ 2 + 2 * CG
  -- `prop:nlbeta`(a)
  obtain ⟨cφ, hcφ, hφlow⟩ := P.phiK_low_TB_53c hd h2
  have hconcl := P.nlbeta_infoConcl_paper_K2r L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hLn
    hD hD₂ hxD trivial A0 hK (NlBetaAss_52m.slowVar_f0_53c P h) m hmd hβm _ hfpos hf0 hfill Kp1 hKp1' hKp1T
    hKp1N one_pos hKp1N' hLK ρ hρT hρK1 hρr1 ((2 : ℝ) ^ ((d : ℝ) / 2 + 1))
    (fun n v ω => v (Fin.castSucc P.iβ) * (P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) + 2 * Real.log (Kp1 n)))
    (fun n v ω => M * (|v (Fin.castSucc P.iβ)| * lamE (Kp1 n)⁻¹ ω))
    (fun n v ω => M * (|v (Fin.castSucc P.iβ)| * (1 + ‖ω‖)⁻¹))
    (fun n v => ((P.measD _ _ _).add_const _).const_mul _)
    (fun n v => (Measurable.const_mul (by unfold lamE; fun_prop) _).const_mul _)
    (fun n v => ((measurable_const.add measurable_norm).inv.const_mul _).const_mul _)
    henv hcg hM hmlow hmA hoA (NlBetaAss_52m.assNlBetaNondeg_53c P h) hcφ hφlow
    (ce := 1 / (4 * σ0sq ^ 2)) (by positivity)
    (P.nlbeta_noise_lower L K xd _ _ σ0sq hσ hd hD hxD A0 hK)
    (P.nlbeta_hcross L K xd _ _ σ0sq hσ hd hLn hD hxD A0 hK fun a => P.hB_tau_beta L K hLn a (h2 a))
    (Cj := 0) (Eventually.of_forall fun n b hτ hβ => absurd (h2 b) (by tauto))
  have hIE := P.infoEps_of_concl_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd h2 hLn hD hxD
    A0 hK hconcl (fun j => GaussianLean.R1.wP (γ j))
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm hm hCh hfill hfar hb hdes


end NlBetaFamily

end MLEJets.NlBeta
