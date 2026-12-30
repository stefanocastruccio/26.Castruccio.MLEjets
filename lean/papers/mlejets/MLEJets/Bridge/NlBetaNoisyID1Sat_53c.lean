import MLEJets.Bridge.NlBetaNoisyID1Trunc_53c

/-!
# Satisfiability of the scale hypotheses of `nlbeta_c_eta0_paper_G_53c`

The design-scale hypotheses added (Construction 2 at `K'ₙ`, the truncation radius `Aₙ`, the window
constant `C₀`, `K'ₙ ≍ N_n`) are jointly satisfiable on a quasi-uniform design (fill distance `≤ C_hK_n^{-1/d}`):

* **`nlbeta_c_eta0_paper_H_53c`**: `nlbeta_c_eta0_paper_G_53c` on a quasi-uniform design with these choices.
* **`scales_sat_53c`**: with `hₙ = C_h max(Kₙ,1)^{-1/d}`, `K'ₙ = N_n = K_n^{1/(2β₀)}` and `Aₙ = K_n^{1/(β₀−d/2)}`, for
  every `m` with `closeExp d m < 1 − d/(2β₀)`: `hₙ > 0`, `hₙ → 0`, `K'ₙ ≤ hₙ^{-(1-a)}`, `K'ₙ → ∞`,
  `hₙ^d(1+K'ₙ)^{2β₀} ≤ C_h^d2^{2β₀}`, `b₀(K'ₙ)/Kₙ → 0`, `(2/Lₙ)log(1+Aₙ) ≤ 4β₀(1 + 1/(β₀−d/2))`,
  `3K'ₙ/2 ≤ Aₙ`, `KₙAₙ^{d−(β₀+d/2)} ≤ 1` and `2/Lₙ ≤ 2/log K'ₙ` (`C₀ = 2`), all eventually.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean
open GaussianLean.R1 MLEJets.QuClose MLEJets.Part1Lower

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `x^a ≤ C x^b` eventually as `x → ∞` when `a < b`, `C > 0`. -/
lemma rpow_le_const_mul_rpow_ev_53c {a b C : ℝ} (hab : a < b) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, x ^ a ≤ C * x ^ b := by
  have ht := tendsto_rpow_atTop (sub_pos.2 hab)
  filter_upwards [ht.eventually_ge_atTop C⁻¹, eventually_gt_atTop 0] with x hx hx0
  have e : x ^ b = x ^ a * x ^ (b - a) := by rw [← Real.rpow_add hx0]; ring_nf
  rw [e]
  have h1 : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
  have h2 : 1 ≤ C * x ^ (b - a) := by
    have := mul_le_mul_of_nonneg_left hx hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **The scale hypotheses are satisfiable** (see the module docstring). -/
theorem scales_sat_53c (hd : 1 ≤ d) {β0 : ℝ} (hβ : (d : ℝ) < 2 * β0) {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {Ch : ℝ} (hCh : 0 < Ch) {m : ℕ} (hm : GaussianLean.Taper.closeExp d m < 1 - d / (2 * β0)) :
    let hf : ℕ → ℝ := fun n => Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))
    let Kp : ℕ → ℝ := fun n => noiseFreq β0 (K n)
    let Atr : ℕ → ℝ := fun n => (K n : ℝ) ^ (1 / (β0 - d / 2))
    (∀ n, 0 < hf n) ∧ Tendsto hf atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, Kp n ≤ hf n ^ (-(1 - GaussianLean.Taper.closeExp d m))) ∧ Tendsto Kp atTop atTop ∧
    (∀ᶠ n in atTop, hf n ^ d * (1 + Kp n) ^ (2 * β0) ≤ Ch ^ d * 2 ^ (2 * β0)) ∧
    Tendsto (fun n => bSqP d 0 (Kp n) / (K n : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 2 / Lsc β0 (K n) * Real.log (1 + Atr n) ≤ 4 * β0 * (1 + 1 / (β0 - d / 2))) ∧
    (∀ᶠ n in atTop, 3 / 2 * Kp n ≤ Atr n) ∧
    (∀ᶠ n in atTop, (K n : ℝ) * Atr n ^ ((d : ℝ) - (β0 + d / 2)) ≤ 1) ∧
    (∀ᶠ n in atTop, 2 / Lsc β0 (K n) ≤ 2 / Real.log (Kp n)) ∧
    (∀ᶠ n in atTop, 1 * noiseFreq β0 (K n) ≤ Kp n ∧ Kp n ≤ 1 * noiseFreq β0 (K n)) := by
  intro hf Kp Atr
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ0 : 0 < β0 := by linarith
  have hg : 0 < β0 - d / 2 := by linarith
  set c : ℝ := 1 / (β0 - d / 2) with hc
  have hc0 : 0 < c := by positivity
  set e : ℝ := 1 / (2 * β0) with he
  have he0 : 0 < e := by positivity
  have hec : e < c := by
    simp only [e, c]; rw [one_div_lt_one_div (by positivity) hg]; linarith
  have hKr : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hK2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ K n := hKr.eventually_ge_atTop 2
  -- `hf = C_hK^{-1/d}` eventually
  have hfeq : ∀ᶠ n in atTop, hf n = Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) := by
    filter_upwards [hK2] with n hn
    simp only [hf, max_eq_left (by linarith : (1 : ℝ) ≤ K n)]
  have hfpos : ∀ n, 0 < hf n := fun n => by
    have : 0 < max (K n : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    simp only [hf]
    positivity
  refine ⟨hfpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hₙ → 0`
    have hmax : Tendsto (fun n => max (K n : ℝ) 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_max_left _ _) hKr
    have := ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / d)).comp hmax).const_mul Ch
    simpa [hf] using this
  · -- `K' ≤ h^{-(1-a)}`
    set a := GaussianLean.Taper.closeExp d m
    have hexp : e < (1 - a) / d := by
      rw [lt_div_iff₀ hd0]; simp only [e]
      have : 1 / (2 * β0) * d = d / (2 * β0) := by ring
      rw [this]; linarith
    filter_upwards [hfeq, hKr.eventually (rpow_le_const_mul_rpow_ev_53c hexp
      (Real.rpow_pos_of_pos hCh (-(1 - a)))), hK2] with n hn h1 hn2
    have hk0 : (0 : ℝ) < K n := by linarith
    rw [hn, Real.mul_rpow hCh.le (Real.rpow_nonneg hk0.le _), ← Real.rpow_mul hk0.le]
    have : -(1 / (d : ℝ)) * -(1 - a) = (1 - a) / d := by ring
    rw [this]
    exact h1
  · exact (tendsto_rpow_atTop he0).comp hKr
  · -- `h^d(1+K')^{2β₀} ≤ C_h^d2^{2β₀}`
    filter_upwards [hfeq, hK2] with n hn hn2
    have hk0 : (0 : ℝ) < K n := by linarith
    have hN1 : 1 ≤ Kp n := Real.one_le_rpow (by linarith) he0.le
    have hNp : Kp n ^ (2 * β0) = K n := by
      simp only [Kp, noiseFreq]
      rw [← Real.rpow_mul hk0.le, show 1 / (2 * β0) * (2 * β0) = 1 by field_simp, Real.rpow_one]
    have hhd : hf n ^ d = Ch ^ d * (K n : ℝ)⁻¹ := by
      rw [hn, mul_pow, ← Real.rpow_natCast ((K n : ℝ) ^ _), ← Real.rpow_mul hk0.le]
      rw [show -(1 / (d : ℝ)) * (d : ℝ) = -1 by rw [neg_mul, one_div, inv_mul_cancel₀ hd0.ne'], Real.rpow_neg_one]
    have h2 : (1 + Kp n) ^ (2 * β0) ≤ 2 ^ (2 * β0) * K n := by
      calc (1 + Kp n) ^ (2 * β0) ≤ (2 * Kp n) ^ (2 * β0) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
        _ = 2 ^ (2 * β0) * K n := by rw [Real.mul_rpow (by norm_num) (by linarith), hNp]
    rw [hhd]
    calc Ch ^ d * (K n : ℝ)⁻¹ * (1 + Kp n) ^ (2 * β0) ≤ Ch ^ d * (K n : ℝ)⁻¹ * (2 ^ (2 * β0) * K n) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Ch ^ d * 2 ^ (2 * β0) := by field_simp
  · -- `b₀(K')/K → 0`
    set V := (volume (ball (0 : E) 1)).toReal
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    have hexp : 0 < 1 - d * e := by
      simp only [e]; rw [sub_pos, show (d : ℝ) * (1 / (2 * β0)) = d / (2 * β0) by ring, div_lt_one (by positivity)]
      exact hβ
    have hlim : Tendsto (fun n => V * (K n : ℝ) ^ (-(1 - d * e))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hexp).comp hKr).const_mul V
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hK2] with n hn
      exact div_nonneg (bSqP_nonneg_53c _ _) (by linarith)
    · filter_upwards [hK2] with n hn
      have hk0 : (0 : ℝ) < K n := by linarith
      have hN0 : 0 ≤ Kp n := Real.rpow_nonneg hk0.le _
      have h1 := bSqP_zero_le_53c (d := d) hN0
      have hNd : Kp n ^ d = (K n : ℝ) ^ (d * e) := by
        simp only [Kp, noiseFreq]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, mul_comm]
      rw [div_le_iff₀ hk0]
      calc bSqP d 0 (Kp n) ≤ V * Kp n ^ d := h1
        _ = V * ((K n : ℝ) ^ (-(1 - d * e)) * K n) := by
            rw [hNd]; congr 1
            rw [show (K n : ℝ) ^ (-(1 - d * e)) * K n = (K n : ℝ) ^ (-(1 - d * e)) * (K n : ℝ) ^ (1 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hk0]
            ring_nf
        _ = _ := by ring
  · -- `(2/L)log(1+A) ≤ 4β₀(1+c)`
    filter_upwards [hK2] with n hn
    have hk0 : (0 : ℝ) < K n := by linarith
    have hlog2 : Real.log 2 ≤ Real.log (K n) := Real.log_le_log (by norm_num) hn
    have hl0 : 0 < Real.log (K n) := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2
    have hA1 : 1 ≤ (K n : ℝ) ^ c := Real.one_le_rpow (by linarith) hc0.le
    have hlA : Real.log (1 + (K n : ℝ) ^ c) ≤ Real.log 2 + c * Real.log (K n) := by
      calc Real.log (1 + (K n : ℝ) ^ c) ≤ Real.log (2 * (K n : ℝ) ^ c) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + c * Real.log (K n) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hk0]
    rw [Lsc_eq]
    have hL : 2 / (Real.log (K n) / (2 * β0)) = 4 * β0 / Real.log (K n) := by field_simp; ring
    rw [hL, div_mul_eq_mul_div, div_le_iff₀ hl0]
    have : 4 * β0 * (Real.log 2 + c * Real.log (K n)) ≤ 4 * β0 * (1 + c) * Real.log (K n) := by
      have : Real.log 2 + c * Real.log (K n) ≤ (1 + c) * Real.log (K n) := by nlinarith
      nlinarith
    calc 4 * β0 * Real.log (1 + Atr n) ≤ 4 * β0 * (Real.log 2 + c * Real.log (K n)) :=
          mul_le_mul_of_nonneg_left hlA (by positivity)
      _ ≤ _ := this
  · -- `3K'/2 ≤ A`
    filter_upwards [hKr.eventually (rpow_le_const_mul_rpow_ev_53c hec (by norm_num : (0 : ℝ) < 2 / 3)),
      hK2] with n h1 hn
    simp only [Kp, Atr, noiseFreq]
    linarith
  · -- `KA^{d−s₀} ≤ 1`
    filter_upwards [hK2] with n hn
    have hk0 : (0 : ℝ) < K n := by linarith
    simp only [Atr]
    rw [← Real.rpow_mul hk0.le, show 1 / (β0 - d / 2) * ((d : ℝ) - (β0 + d / 2)) = -1 by
      rw [show (d : ℝ) - (β0 + d / 2) = -(β0 - d / 2) by ring, mul_neg, one_div_mul_cancel hg.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hk0.ne']
  · exact Eventually.of_forall fun n => le_of_eq rfl
  · exact Eventually.of_forall fun n => ⟨by simp [Kp], by simp [Kp]⟩

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option maxHeartbeats 4000000 in
/-- **`prop:nlbeta`(c), `H₁ = {η₀}`, general family, quasi-uniform designs**: `nlbeta_c_eta0_paper_G_53c` with
the scales chosen (`scales_sat_53c`): Construction 2 at `K'ₙ = N_n`, fill distance `C_hK_n^{-1/d}`, truncation
radius `Aₙ = K_n^{1/(β₀−d/2)}`, `C₀ = 2`. The (ID1)-specific inputs left: `QuNearF3w` (`ass:F`(iii)), the excision
radius `ρₙ` and the norming condition of the power coordinates (vacuous for a `(τ, β)` jet). -/
theorem nlbeta_c_eta0_paper_H_53c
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
    ∀ (Ds : P2Design (P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn)),
    -- a quasi-uniform design: fill distance `≤ C_h max(Kₙ,1)^{-1/d}` on `D₂` (Construction 2 at `K' = N_n`)
    ∀ {D₂ : Set E}, (interior D₂).Nonempty → ∀ (m : ℕ), d ≤ m → 2 * P.β0 < 2 * (m : ℝ) + 2 →
    closeExp d m < 1 - d / (2 * P.β0) → ∀ {Ch : ℝ}, 0 < Ch →
    (∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * max (K n : ℝ) 1 ^ (-(1 / (d : ℝ)))) →
    -- the excision radius (`ρₙ → ∞` slowly)
    ∀ (ρ : ℕ → ℝ), Tendsto ρ atTop atTop → (∀ᶠ n in atTop, ρ n ≤ noiseFreq P.β0 (K n)) →
    (∀ M : ℝ, ∀ᶠ n in atTop, M * ρ n ^ d * (1 + Real.log (1 + noiseFreq P.β0 (K n))) ^ 2 ≤ noiseFreq P.β0 (K n) ^ d) →
    (∀ M : ℝ, ∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ → M * ρ n ^ d ≤ bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    -- the norming condition of the power coordinates (vacuous for a `(τ, β)` jet)
    ∀ {cb : ℝ}, 0 < cb →
    (∀ᶠ n in atTop, ∀ a, a ≠ P.iτ → a ≠ P.iβ →
      cb ≤ P.natΔ L K xd σ0sq n (Fin.castSucc a) ^ 2 * bSqP d (γ a) (noiseFreq P.β0 (K n))) →
    P2HypCorFarNoise2 Ds (Fin.castSucc P.iβ) L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} →
    Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) →
    let M := P.modelG_52m D2ℓ (fun j => GaussianLean.R1.wP (γ j)) L K xd (P.natΔ L K xd σ0sq)
      (P.natΔ_pos L K xd σ0sq) σ0sq hσ κ Cs A0 wN Cn
    ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) {P.η0} uh eh → M.Expand uh P.η0 := by
  obtain ⟨Cs0, hmain⟩ := P.nlbeta_c_eta0_paper_G_53c L K xd D2ℓ σ0sq hσ h hF3 hS hSκ hLn hK
  refine ⟨Cs0, ?_⟩
  intro Cs κ hCs hκ A0 wN Cn hwN hCn hd D hD hxD hIE Ds D₂ hD₂ m hmd hβm hm Ch hCh hfill ρ hρT hρK hρ1 hρ2
    cb hcb hbnorm hfar hb hdes
  obtain ⟨hfpos, hf0, hKp, hKpT, hKpN, hKK, hbA, hKA, hCA, hC0, hKN⟩ :=
    scales_sat_53c hd P.dim_lt hK hCh hm
  refine hmain Cs κ hCs hκ A0 wN Cn hwN hCn hd hD hxD hIE Ds hD₂ m hmd hβm _ hfpos hf0 hfill _ hKp hKpT hKpN hKK
    ρ hρT hρK _ (Bb := 4 * P.β0 * (1 + 1 / (P.β0 - d / 2))) ?_ hKA (C0 := 2) ?_ hρ1 hρ2 one_pos hKN hcb hbnorm
    hCA hfar hb hdes
  · filter_upwards [hbA] with n hn
    rw [hLn n]
    exact hn
  · filter_upwards [hC0] with n hn
    rw [hLn n]
    exact hn

end NlBetaFamily

end MLEJets.NlBeta
