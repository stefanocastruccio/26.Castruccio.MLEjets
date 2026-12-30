import MLEJets.Bridge.NlBetaNoisyID1Ident_53c
import MLEJets.Bridge.NlBetaFieldE_53m

/-!
# the (ID1) field bound of the 53c chain, stage F

Generated from `NlBetaNoisyID1Ident_53c` (`w53m/gen.py`): the statement of `nlbeta_c_eta0_paper_F_53c` without the far-region
and design-atom inputs, concluding the remainder-form field bound (ID1) instead of the expansion. Used for the
joint-over-`H` theorem `nlbeta_c_jointH_paper_53m`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
namespace MLEJets.NlBeta
open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Skeleton MLEJets.Bridge Module
open GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.L2Noisy GaussianLean.R1 MLEJets.QuClose
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc)
open scoped Matrix
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace NlBetaFamily
variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- The (ID1) field bound (remainder form) produced by the round-53c chain at stage F (`nlbeta_c_eta0_paper_F_53c` with the
conclusion replaced by the field bound fed to `nlbeta_c_eta0_paper_A_52u`). -/
theorem nlbeta_field_F_53m
    (D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ))
    (σ0sq : ℝ) (hσ : 0 < σ0sq)
    {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ}
    {γ : Fin q → ℝ} {γ' c C : ℝ} (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hS : S ∈ 𝓝 σ0sq) {κ0 : ℝ} (hSκ : ∀ s ∈ S, |Real.log (s / σ0sq)| ≤ κ0)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) :
    ∃ Cs0 : ℝ, ∀ Cs κ : ℝ, Cs0 ≤ Cs → κ0 < κ →
    ∀ (A0 : P2Atoms (q + 1) r K) (wN : ℝ → ℝ) (Cn : ℝ), (∀ t, 0 ≤ wN t) → 0 ≤ Cn →
    1 ≤ d → ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, Bornology.IsBounded D → (∀ n j, xd n j ∈ D) →
    P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) →
    -- Construction 2 data
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    ∀ (hf : ℕ → ℝ), (∀ n, 0 < hf n) → Tendsto hf atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ hf n) →
    ∀ (Kp : ℕ → ℝ), (∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - closeExp d m))) → Tendsto Kp atTop atTop →
    ∀ {CK : ℝ}, (∀ᶠ n in atTop, hf n ^ d * (1 + Kp n) ^ (2 * P.β0) ≤ CK) →
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) →
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ Kp n) →
    -- the truncation radius
    ∀ (Atr : ℕ → ℝ) {Bb : ℝ}, (∀ᶠ n in atTop, 2 / L n * Real.log (1 + Atr n) ≤ Bb) →
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) →
    -- `ass:nlbeta`(iv) at `K'`: the window `|β − β₀| ≤ C₀/log K'` and a slowly growing excision radius `ρ`
    ∀ {C0 : ℝ}, (∀ᶠ n in atTop, 2 / L n ≤ C0 / Real.log (Kp n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + Kp n)) ^ 2 ≤ Kp n ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (Kp n)) →
    -- `K'ₙ ≍ N_n` and the norming condition of the power coordinates
    ∀ {cK CKp : ℝ}, 0 < cK →
    (∀ᶠ n in atTop, cK * noiseFreq P.β0 (K n) ≤ Kp n ∧ Kp n ≤ CKp * noiseFreq P.β0 (K n)) →
    ∀ {cb : ℝ}, 0 < cb →
    (∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (Kp n)) →
    ∀ {CT : ℝ},
    (∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      (Integrable fun ω => P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω * P.f0 ω) ∧
      (Integrable fun ω => (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * P.f0 ω) ∧
      ∫ ω, (P.fieldSymb_52u L (P.natΔ L K xd σ0sq) n u ω - P.nSym_53c L K xd (P.natΔ L K xd σ0sq) Atr n u ω) ^ 2 * gramDensEps volume (xd n) P.f0 σ0sq ω ≤ CT) →
    ∃ (c₁ C₁ : ℝ) (ε : ℕ → ℝ), 0 < c₁ ∧ Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧
    ∀ᶠ n in atTop, ∀ u ∈ P2near (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
        (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn) (Fin.castSucc P.iβ) L 2
        (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) n,
      c₁ * (∑ a : Fin q, u (Fin.castSucc a) ^ 2) - C₁ -
          ε n * ((K n : ℝ) * ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).nv n u -
            σ0sq) ^ 2) ≤
        ((P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp *
        (P.repG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq)
          σ0sq hσ κ Cs).E n u.ofLp).trace := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_field_E_53m L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE D₂ hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT CK
    hKpN hKK ρ hρT hρK Atr Bb hbA hKA C0 hC0 hρ1 hρ2 cK CKp hcK hKN cb hcb hbnorm CT hY
  have hKA' : ∀ᶠ n in atTop, Kp n ≤ Atr n := by
    filter_upwards [hKA, hKpT.eventually_ge_atTop 0] with n h1 h2
    linarith
  obtain ⟨cB, CB, hcB, hband⟩ := P.band_of_nearID_53c L K xd hd D2ℓ σ0sq hσ h (S := S) κ Cs A0 wN Cn Kp ρ Atr
    hKpT (hρT.eventually_ge_atTop 0) hρK hKA' hbA hC0 hρ1 hρ2
  -- the `τ`, `β` norming conditions
  obtain ⟨Cτ, hCτ⟩ := P.info_τ_upper L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hLn hD hxD A0
  obtain ⟨Cβ, hCβ⟩ := P.info_β_upper L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ hd hLn hD hxD A0
  have hcτ : 0 < cK ^ d / max Cτ 1 := by positivity
  have hcβ : 0 < cK ^ d / max Cβ 1 := by positivity
  have hnorm : ∀ᶠ n in atTop, cK ^ d / max Cτ 1 ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc P.iτ) ^ 2 ∧
      cK ^ d / max Cβ 1 ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc P.iβ) ^ 2 ∧
      (∀ a, a ≠ P.iτ → a ≠ P.iβ → cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (Kp n)) ∧
      |L n - Real.log (Kp n)| ≤ |Real.log cK| + |Real.log CKp| := by
    filter_upwards [hK.eventually_ge_atTop 1, hKN, hbnorm] with n hK1 hKNn hbn
    have hKr : (1 : ℝ) ≤ K n := by exact_mod_cast hK1
    set N := noiseFreq P.β0 (K n)
    have hβ0 : 0 < P.β0 := by
      have := P.dim_lt
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hN1 : 1 ≤ N := Real.one_le_rpow hKr (by positivity)
    have hN0 : 0 < N := by linarith
    have hKp0 : 0 < Kp n := lt_of_lt_of_le (by positivity) hKNn.1
    have hNd : N ^ (d : ℝ) = N ^ d := Real.rpow_natCast N d
    have key : ∀ (a : Fin q) (Ca : ℝ),
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).Info n 0
          ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toModel A0).η0
          (Fin.castSucc a) (Fin.castSucc a) ≤ Ca * N ^ (d : ℝ) →
        cK ^ d / max Ca 1 ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 := fun a Ca hI => by
      rw [P.noisy_info_eq_raw L K xd _ _ σ0sq hσ A0 n, hNd] at hI
      have h1 := P.natΔ_sq_ge_53c L K xd σ0sq hN1 hI
      have hC1 : 0 < max Ca 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hKpN : (cK * N) ^ d ≤ Kp n ^ d := pow_le_pow_left₀ (by positivity) hKNn.1 d
      have hNdpos : 0 < N ^ d := by positivity
      calc cK ^ d / max Ca 1 = (cK * N) ^ d * (1 / (max Ca 1 * N ^ d)) := by
            rw [mul_pow]; field_simp
        _ ≤ Kp n ^ d * P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 :=
            mul_le_mul hKpN h1 (by positivity) (by positivity)
    refine ⟨key P.iτ Cτ (hCτ n hK1), key P.iβ Cβ (hCβ n hK1), hbn, ?_⟩
    have hL : L n = Real.log N := by rw [hLn n]; rfl
    have hlo : Real.log cK ≤ Real.log (Kp n) - Real.log N := by
      rw [← Real.log_div hKp0.ne' hN0.ne']
      exact Real.log_le_log hcK (by rw [le_div_iff₀ hN0]; exact hKNn.1)
    have hCKp : 0 < CKp := by
      have := hKNn.2; by_contra hneg; push_neg at hneg
      have : CKp * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hN0.le
      linarith
    have hhi : Real.log (Kp n) - Real.log N ≤ Real.log CKp := by
      rw [← Real.log_div hKp0.ne' hN0.ne']
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hN0]; exact hKNn.2)
    rw [hL, abs_le]
    constructor <;> linarith [le_abs_self (Real.log cK), neg_abs_le (Real.log cK), le_abs_self (Real.log CKp),
      neg_abs_le (Real.log CKp)]
  obtain ⟨cU, CU, hcU, hI⟩ := P.ident_of_band_53c L K xd hd D2ℓ σ0sq hσ h (S := S) κ Cs A0 wN Cn Kp ρ Atr hKpT
    hKA' hbA hcB hband hcτ hcβ hcb hnorm
  exact hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE hD₂ m hmd hβm hf hfpos hf0 hfill Kp hKp hKpT hKpN
    hKK ρ hρT hρK Atr hbA hKA hC0 hρ1 hρ2 hcU hI hY

end NlBetaFamily

end MLEJets.NlBeta
