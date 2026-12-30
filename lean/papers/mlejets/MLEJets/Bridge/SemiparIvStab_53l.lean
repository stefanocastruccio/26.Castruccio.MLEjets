import MLEJets.Bridge.SemiparIvJets_53l
import MLEJets.Bridge.NlBetaNoisyTB_53c
import MLEJets.Bridge.NlBetaNoisyStabNatEv_52u

/-!
# `thm:semipar` branch (iv): (c1)–(c3) between the working truth and `f_⋆`; the working ML centred at `Z⋆`

Paper: `supp/semipar.tex`, proof of `thm:semipar`(a) ("By Theorem `thm:lk-main`(c1)–(c2), `Γₙ` and the normalised
score at `(ϑ₀,η,t)` do not depend, to first order, on `(η,t)`: the score of the working family at `(ϑ₀,η₀)`, which is
the score of the augmented family at `(ϑ₀,η₀,0)`, differs by `o_P(1)` under the truth from the score `Z⋆ₙ` …, and
the two normalised informations differ by `o(1)`") and (c) ("`Δₙ⁻¹(ϑ̂−ϑ₀) = Γₙ⁻¹Z⋆ₙ + o_P(1)`").

* **`NlBetaAss_52m.infoEps_TB_53l`**: `ass:infoeps` for a `(τ,β)` jet, from the package, `QuNearF3w` and a
  quasi-uniform design (the derivation inside `nlbeta_c_eta0_paper_K_53c`, extracted as a lemma);
* **`augW_stab_53l`**: for the augmented family with the working reference `(η₀,0)` and the truth `(η₀,1)`:
  (c1) `Γₙ(η₀,1) − Γₙ → 0`, (c2) `Zₙ(η₀,1) − Zₙ → 0` under `f_⋆` (and under the working truth), (c3) mutual
  contiguity, with `Γₙ`, `Zₙ` the WORKING ones (working norming), from `ass:infoeps` of the working family
  (`nlbeta_stab_eta_nat_ev_52u` applied to the augmented family);
* **`semipar_iv_working_star_J_53l`** (general jets, `ass:infoeps` of the working family as input) and
  **`semipar_iv_working_star_53l`** (`(τ,β)` jets, no input beyond those of `nlbeta_c_paper_53h`): the working
  maximiser, nuisance fixed at `η₀`, satisfies under `f_⋆`
  `ûₙ = Γₙ⁻¹Z⋆ₙ + o_P(1)`, `Z⋆ₙ` the normalised score at the truth `(ϑ₀,η₀,1)` (the score of the model
  `ϑ ↦ f_{ϑ,η₀}(1+h_⋆)`) on the working scale, together with (c1), (c2).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower
open MLEJets.Bridge.SemiparGrid52e (augJ augP augL augSet augP_J augL_J augJ_mem_augSet)

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 8000000 in
/-- **`ass:infoeps` for a `(τ,β)` jet** (`prop:nlbeta`(a)), from `NlBetaAss_52m`, `QuNearF3w` and a quasi-uniform
design: Construction 2 at `K' = max(N_n,1)`, as in the proof of `nlbeta_c_eta0_paper_K_53c`. -/
theorem NlBetaAss_52m.infoEps_TB_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (A0 : P2Atoms (q + 1) r K)
    (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D)
    {D₂ : Set E} (hD₂ : (interior D₂).Nonempty) (m : ℕ) (hmd : d ≤ m) (hβm : 2 * P.β0 < 2 * (m : ℝ) + 2)
    (hm : closeExp d m < 1 - d / (2 * P.β0)) {Ch : ℝ} (hCh : 0 < Ch)
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) :
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) := by
  have hβ0 : 0 < P.β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith [P.dim_lt]
  have hγ : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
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
  obtain ⟨ρ, hρT, hρK, -, -, hρr⟩ := rho_sat2_53c hd P.iτ (fun a => a ≠ P.iτ ∧ a ≠ P.iβ) hKpT
    (fun a n => bSqP d (γ a) (noiseFreq P.β0 (K n)))
    (fun a _ => (bSqP_tendsto_atTop hd (hγ a).1 (hγ a).2).comp hKpT)
  have hρK1 : ∀ᶠ n in atTop, ρ n ≤ Kp1 n := by
    filter_upwards [hρK] with n hn; exact hn.trans (le_max_left _ _)
  have hρr1 : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp1 n) + Real.log (1 + ρ n)) ^ 2 / Kp1 n ^ d) atTop
      (𝓝 0) := by
    refine hρr.congr' ?_
    filter_upwards [hNge] with n hn; rw [hn]
  obtain ⟨henv, hcg, hM, hmlow, hmA, hoA⟩ := P.envTB_53c hd h2 h.ϑ0_mem_52m hF3 L Kp1 hKp1
  set M : ℝ := 4 * max P.Cβ 2 + 2 * CG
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
  exact P.infoEps_of_concl_53c L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd h2 hLn hD hxD
    A0 hK hconcl (fun j => GaussianLean.R1.wP (γ j))

/-- `T − G⁻¹Z = o_P(1)` and `Z⋆ − Z = o_P(1)`, with the eigenvalues of `G` bounded below, give `T − G⁻¹Z⋆ = o_P(1)`. -/
lemma star_combine_53l {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (μ : Measure Ω) (T Z Zs : ℕ → Ω → P2Vec k)
    (G : ℕ → Matrix (Fin k) (Fin k) ℝ) {c C : ℝ} (hc : 0 < c) (hG : ∀ᶠ n in atTop, P2EigIn (G n) c C)
    (h1 : TendstoInMeasure μ (fun n ω => T n ω - P2act (G n)⁻¹ (Z n ω)) atTop 0)
    (h2 : TendstoInMeasure μ (fun n ω => Zs n ω - Z n ω) atTop 0) :
    TendstoInMeasure μ (fun n ω => T n ω - P2act (G n)⁻¹ (Zs n ω)) atTop 0 := by
  rw [tendstoInMeasure_zero_iff_convP_norm] at h1 h2 ⊢
  have hY := h1.add (h2.const_mul c⁻¹)
  refine hY.of_abs_le_ae (hG.mono fun n hn => ae_of_all _ fun ω => ?_)
  rw [abs_norm]
  refine le_trans ?_ (le_abs_self _)
  have e : T n ω - P2act (G n)⁻¹ (Zs n ω) =
      (T n ω - P2act (G n)⁻¹ (Z n ω)) + P2act (G n)⁻¹ (Z n ω - Zs n ω) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((P2_inv_bound hc hn _).trans (le_of_eq ?_)))
  rw [norm_sub_rev]

variable {γ' : ℝ} (hs : HStar d γ') (hγ : 0 ≤ γ') (σ0sq : ℝ) (hσ : 0 < σ0sq)

/-- **(c1)–(c3) of `thm:lk-main` for the augmented family between the working reference `(η₀,0)` and the truth
`(η₀,1)`**, norming `Δ`: `Γₙ(η₀,1) − Γₙ(η₀,0) → 0`; `Zₙ(η₀,1) − Zₙ(η₀,0) → 0` under the working truth and under
`f_⋆`; mutual contiguity. -/
def AugStabConcl_53l (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (A : P2Atoms (q + 1) (r + 1) K) : Prop :=
  Tendsto (fun n => (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Γn n (augJ P.η0 1) -
    (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Γn n
      (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) atTop (𝓝 0) ∧
  TendstoInMeasure ((((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).QM
      (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0)
    (fun n ω => (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Z n (augJ P.η0 1) ω -
      (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Z n
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 ω) atTop 0 ∧
  P2MutContig (fun n => (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Pn n 0 (augJ P.η0 1))
    (fun n => (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Pn n 0
      (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) ∧
  TendstoInMeasure ((((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).QM (augJ P.η0 1))
    (fun n ω => (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Z n (augJ P.η0 1) ω -
      (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Z n
        (((P.augW_53l hs hγ).noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0 ω) atTop 0

lemma augStabConcl_congr_53l {Δ₁ Δ₂ : ℕ → Fin (q + 1) → ℝ} (e : Δ₁ = Δ₂) (hΔ₁ : ∀ n a, 0 < Δ₁ n a)
    (hΔ₂ : ∀ n a, 0 < Δ₂ n a) (A : P2Atoms (q + 1) (r + 1) K)
    (h : P.AugStabConcl_53l L K xd hs hγ σ0sq hσ Δ₁ hΔ₁ A) : P.AugStabConcl_53l L K xd hs hγ σ0sq hσ Δ₂ hΔ₂ A := by
  subst e; exact h

/-- **`thm:semipar`(a), (c1)–(c3) between the working truth and `f_⋆`, branch (iv)**, working natural norming:
from the working family's package, `ass:infoeps` of the working family and the gradient bound of `h_⋆`
(`nlbeta_stab_eta_nat_ev_52u` for the augmented family at `η = (η₀,1) ∈ H × [0,1]`). -/
theorem augW_stab_53l
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ ω : EuclideanSpace ℝ (Fin d), ∃ G : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ, HasFDerivAt hs.h G ω ∧
      ‖G‖ ≤ Cg * (GaussianLean.R1.wP γ' ω * (1 + ‖ω‖)⁻¹))
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop)
    (hIE : P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)))
    (A : P2Atoms (q + 1) (r + 1) K) (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, xd n j ∈ D) :
    P.AugStabConcl_53l L K xd hs hγ σ0sq hσ (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) A := by
  have hA := NlBetaAss_52m.aug_53l P hs hγ 0 ⟨le_rfl, zero_le_one⟩ h hCg hg
  have hIEa := P.augW_infoEps_53l hs hγ L K xd σ0sq _ hIE
  have hγj : ∀ j, 0 ≤ γ j ∧ 2 * γ j ≤ d := fun j => ⟨h.γ_nonneg j, by linarith [h.γ_le j]⟩
  obtain ⟨hΔj, hβL, -⟩ := (P.augW_53l hs hγ).nlbeta_infoEps_rates_52u (L := L) (K := K) (xd := xd)
    (σ0sq := σ0sq) (hσ := hσ) hd γ hγj hLn hK hIEa
  have hω := (P.augW_53l hs hγ).hω_of_infoEps_52u (L := L) (K := K) (σ0sq := σ0sq) (hσ := hσ) (xd := xd)
    hd γ hγj hLn hK hIEa
  have hη : augJ P.η0 1 ∈ augSet H (Icc (0 : ℝ) 1) := augJ_mem_augSet.2 ⟨h.η0mem, ⟨zero_le_one, le_rfl⟩⟩
  have hst := (P.augW_53l hs hγ).nlbeta_stab_eta_nat_ev_52u (augD2ℓ_52o D2ℓ) L K xd σ0sq hσ hA hLn hK A hd hD
    hxD one_pos hΔj hβL hω hη
  exact P.augStabConcl_congr_53l L K xd hs hγ σ0sq hσ (P.augW_natΔ_53l hs hγ L K xd σ0sq) _ _ A hst

end NlBetaFamily

end MLEJets.NlBeta
