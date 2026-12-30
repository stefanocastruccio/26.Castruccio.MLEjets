import MLEJets.NlBetaAffBandU
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffEnvLow
import MLEJets.W.NlBetaAffBandK

/-!
# `htr` of `thm:part2`(c) for `affModelK`: the main term `∫(e^{s} − 1)²` in the jet coordinates `v₀, v₁`

Paper: `supp/part2.tex`, proof of `prop:nlkl`, (ID1): the band integral of the field symbol bounds `v₀² + v₁²`.

* `pb_lower_absorb_add`: `pb_lower_absorb` with additive remainders in `E_lat`, `E_diag`.
* `lamE_inv_le_add`, **`affEnv_dom`**: the envelope `(affEnvM, affEnvO)` is logarithmic at scale `K'`, with constant
  `C|v₁|` (the inputs of `elat_log_le`, `ediag_log_le`).
* `vsq_Kp_ge`: `c₁c_K^d(u₀² + u₁²) ≤ (v₀² + v₁²)K'^d` from the natural orders `c₁ ≤ Δⱼ²N^d`, `c_KN ≤ K'`.
* **`aff_band_lower`**: `linkNlBeta_band_expm1` with `linkNlBeta_yK_sq_ge`: if `|2(Lₙ − log K')| ≤ Λ` and
  `|s| ≤ B` on the band, then `e^{−2B}c₀(2Λ²+2)⁻¹(v₀² + v₁²)K'^d ≤ ∫_{ρ≤|ω|≤K'}(e^{s} − 1)²` (`affG`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean MLEJets.Bridge GaussianLean.Skeleton

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

include ha hdm hmβ Wq τ0 in
/-- **The main term in the jet coordinates** (see the module docstring). -/
theorem aff_band_lower (hd : 1 ≤ d) (L : ℕ → ℝ) (Kp ρ : ℕ → ℝ) (hKpT : Tendsto Kp atTop atTop)
    (hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ n) (hρK : ∀ᶠ n in atTop, ρ n ≤ Kp n)
    (hρr : Tendsto (fun n => ρ n ^ d * (1 + Real.log (Kp n) + Real.log (1 + ρ n)) ^ 2 / Kp n ^ d) atTop (𝓝 0)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n in atTop, ∀ v0 v1 B Λ : ℝ, |2 * (L n - Real.log (Kp n))| ≤ Λ →
      (∀ ω ∈ (closedAnnulus (ρ n) (Kp n) : Set E),
        |v0 + v1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2))| ≤ B) →
      Real.exp (-(2 * B)) * c₀ / (2 * Λ ^ 2 + 2) * (v0 ^ 2 + v1 ^ 2) * Kp n ^ d ≤
        ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), affG (a η0) v0 v1 (L n) ω ^ 2 := by
  obtain ⟨c₀, hc₀, H⟩ := linkNlBeta_band_expm1 a ha hdm hmβ Wq τ0 η0 hd L Kp ρ hKpT hρ1 hρK hρr
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [H, hρ1, hρK] with n hn hρ1n hρKn v0 v1 B Λ hΛ hB
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  set v : Fin (2 + 1) → ℝ := ![v0, v1, 0]
  have hv : v (Fin.last 2) = 0 := rfl
  have hvj : ∀ ω : E, P.symb L n (fun b => v (Fin.castSucc b)) ω = v0 + v1 * (2 * L n - Real.log (a η0 + ‖ω‖ ^ 2)) :=
    fun ω => by
      rw [linkNlBeta_symb_eq]
      simp only [v]
      have h0 : (![v0, v1, 0] : Fin 3 → ℝ) (Fin.castSucc (0 : Fin 2)) = v0 := rfl
      have h1 : (![v0, v1, 0] : Fin 3 → ℝ) (Fin.castSucc (1 : Fin 2)) = v1 := rfl
      rw [h0, h1]; ring
  have hB' : ∀ ω ∈ (closedAnnulus (ρ n) (Kp n) : Set E), |P.symb L n (fun b => v (Fin.castSucc b)) ω| ≤ B :=
    fun ω hω => by rw [hvj]; exact hB ω hω
  have h := hn v hv B hB'
  have hY := linkNlBeta_yK_sq_ge a ha hdm hmβ Wq τ0 η0 (L n) (Kp n) Λ hΛ (fun b => v (Fin.castSucc b))
  have h0 : v (Fin.castSucc 0) = v0 := rfl
  have h1 : v (Fin.castSucc 1) = v1 := rfl
  rw [h0, h1] at hY
  have hint : (∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E),
      (Real.exp (P.symb L n (fun b => v (Fin.castSucc b)) ω) - 1) ^ 2) =
      ∫ ω in (closedAnnulus (ρ n) (Kp n) : Set E), affG (a η0) v0 v1 (L n) ω ^ 2 := by
    simp_rw [hvj]; rfl
  rw [hint] at h
  set Y := (P.yK (L n) (Kp n) (fun b => v (Fin.castSucc b)) P.iτ) ^ 2 +
    (∑ b ∈ Finset.univ.erase P.iτ, |(fun b => v (Fin.castSucc b)) b|) ^ 2
  have hK0 : 0 ≤ Kp n ^ d := pow_nonneg (by linarith) d
  have hΛ2 : 0 < 2 * Λ ^ 2 + 2 := by positivity
  have hq : (v0 ^ 2 + v1 ^ 2) / (2 * Λ ^ 2 + 2) ≤ Y := by rw [div_le_iff₀ hΛ2]; linarith
  have hE : 0 ≤ Real.exp (-(2 * B)) * c₀ := by positivity
  calc Real.exp (-(2 * B)) * c₀ / (2 * Λ ^ 2 + 2) * (v0 ^ 2 + v1 ^ 2) * Kp n ^ d
      = Real.exp (-(2 * B)) * c₀ * ((v0 ^ 2 + v1 ^ 2) / (2 * Λ ^ 2 + 2)) * Kp n ^ d := by ring
    _ ≤ Real.exp (-(2 * B)) * c₀ * Y * Kp n ^ d := by gcongr
    _ = Real.exp (-(2 * B)) * (c₀ * Y * Kp n ^ d) := by ring
    _ ≤ _ := h


/-- **`pb_lower_absorb` with additive remainders** (`η = ½`): with `E_lat ≤ o_LB + E'_lat` and
`E_diag ≤ C_bR²o_DB + C_b(τ_R² + ε'²)C_SB + E'_diag`, `κc₀B/8 − κ(E'_lat/2 + 2E'_diag) ≤ κ{½(X − E_lat) − 2E_diag}`.
The remainders carry the parts of the envelope that are not proportional to the scale `B` (the noise shift). -/
theorem pb_lower_absorb_add {κ Cb CS c₀ : ℝ} (hκ : 0 < κ) (hCb : 0 ≤ Cb) (hCS : 0 ≤ CS) (hc₀ : 0 < c₀)
    {τ : ℝ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {X El Ed B oL oD ε' El' Ed' : ℝ}, 0 ≤ B → c₀ * B ≤ X → El ≤ oL * B + El' →
      Ed ≤ Cb * (R ^ 2 * oD * B) + Cb * ((τ R ^ 2 + ε' ^ 2) * CS * B) + Ed' → oL ≤ c₀ / 16 →
      2 * Cb * R ^ 2 * oD ≤ c₀ / 16 → 2 * Cb * ε' ^ 2 * CS ≤ c₀ / 16 →
      κ * c₀ / 8 * B - κ * (El' / 2 + 2 * Ed') ≤ κ * ((1 - 1 / 2) * (X - El) - (1 / 2 : ℝ)⁻¹ * Ed) := by
  obtain ⟨R, hR, H⟩ := pb_lower_absorb hκ hCb hCS hc₀ hτ
  refine ⟨R, hR, fun {X El Ed B oL oD ε' El' Ed'} hB hX hEl hEd hoL hoD hε => ?_⟩
  have h := H (X := X) (El := El - El') (Ed := Ed - Ed') hB hX (by linarith) (by linarith) hoL hoD hε
  have e : κ * ((1 - 1 / 2) * (X - (El - El')) - (1 / 2 : ℝ)⁻¹ * (Ed - Ed')) =
      κ * ((1 - 1 / 2) * (X - El) - (1 / 2 : ℝ)⁻¹ * Ed) + κ * (El' / 2 + 2 * Ed') := by
    norm_num; ring
  linarith

/-- `Λ_{N⁻¹} ≤ Λ_{K⁻¹} + |log(K/N)|`. -/
lemma lamE_inv_le_add {N Kb : ℝ} (hN : 0 < N) (hK : 0 < Kb) (ω : E) :
    lamE N⁻¹ ω ≤ lamE Kb⁻¹ ω + |Real.log (Kb / N)| := by
  unfold lamE
  have hp : 0 < 1 + ‖ω‖ := by positivity
  have e : N⁻¹ * (1 + ‖ω‖) = Kb⁻¹ * (1 + ‖ω‖) * (Kb / N) := by field_simp
  rw [e, Real.log_mul (by positivity) (by positivity)]
  linarith [abs_add_le (Real.log (Kb⁻¹ * (1 + ‖ω‖))) (Real.log (Kb / N))]

/-- **The concrete envelope is logarithmic at scale `K'`**: on `|ω| ≤ 2K'`, with `|v₀| ≤ B₀`,
`|log(K'/N)| ≤ Λ₁` and `C_a|v₁|(1 + log 3 + log K' + Λ₁) ≤ Λ₂`, both `m ≤ C|v₁|Λ_{K'}` and
`o ≤ C|v₁|Λ_{K'}(1+|ω|)⁻¹` (the inputs `hmA`, `hoA` of `elat_log_le`, `ediag_log_le`). -/
theorem affEnv_dom {a N Kb : ℝ} (ha : 0 < a) (hN : 0 < N) (hK : 1 ≤ Kb) {v0 v1 B0 Λ₁ Λ₂ : ℝ}
    (hv0 : |v0| ≤ B0) (hΛ₁ : |Real.log (Kb / N)| ≤ Λ₁)
    (hΛ₂ : maternCa a * |v1| * (1 + Real.log 3 + Real.log Kb + Λ₁) ≤ Λ₂) (ω : E) (hω : ‖ω‖ ≤ 2 * Kb) :
    affEnvM a N v0 v1 ω ≤
        ((Real.exp 1 * (1 + 4 / (d : ℝ)) * (6 * maternCa a * (1 + Λ₁)) + Real.exp 2 * (15 + 2 / a)) *
          Real.exp B0 * Real.exp Λ₂ * |v1|) * lamE Kb⁻¹ ω ∧
      affEnvO a N v0 v1 ω ≤
        ((Real.exp 1 * (1 + 4 / (d : ℝ)) * (6 * maternCa a * (1 + Λ₁)) + Real.exp 2 * (15 + 2 / a)) *
          Real.exp B0 * Real.exp Λ₂ * |v1|) * lamE Kb⁻¹ ω * (1 + ‖ω‖)⁻¹ := by
  have hK0 : 0 < Kb := by linarith
  have hCa := maternCa_pos ha
  have hΛ₁0 : 0 ≤ Λ₁ := (abs_nonneg _).trans hΛ₁
  have hlK := lamE_inv_le (d := d) hK hω
  have hlN : lamE N⁻¹ ω ≤ lamE Kb⁻¹ ω + Λ₁ := (lamE_inv_le_add hN hK0 ω).trans (by linarith)
  have hl1 := one_le_lamE Kb⁻¹ ω
  have hlN' : lamE N⁻¹ ω ≤ (1 + Λ₁) * lamE Kb⁻¹ ω := by nlinarith
  have hML : |v1 * maternLa a N ω| ≤ Λ₂ := by
    rw [abs_mul]
    have h1 := maternLa_abs_le (d := d) ha hN ω
    calc |v1| * |maternLa a N ω| ≤ |v1| * (maternCa a * (lamE Kb⁻¹ ω + Λ₁)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hlN hCa.le)) (abs_nonneg _)
      _ ≤ |v1| * (maternCa a * (1 + Real.log 3 + Real.log Kb + Λ₁)) := by gcongr
      _ = _ := by ring
      _ ≤ Λ₂ := hΛ₂
  have hE : |Real.exp v0| * Real.exp |v1 * maternLa a N ω| ≤ Real.exp B0 * Real.exp Λ₂ := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self v0).trans hv0)) (Real.exp_le_exp.2 hML)
      (Real.exp_pos _).le (Real.exp_pos _).le
  have hE0 : 0 ≤ |Real.exp v0| * Real.exp |v1 * maternLa a N ω| := by positivity
  set Q := Real.exp B0 * Real.exp Λ₂
  have hQ0 : 0 ≤ Q := by positivity
  set c1 := Real.exp 1 * (1 + 4 / (d : ℝ)) * (6 * maternCa a * (1 + Λ₁))
  set c2 := Real.exp 2 * (15 + 2 / a)
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hv := abs_nonneg v1
  have hw : 0 < (1 + ‖ω‖)⁻¹ := by positivity
  have hw1 : (1 + ‖ω‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg ω])
  constructor
  · unfold affEnvM
    have hin : 4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1| ≤
        6 * maternCa a * (1 + Λ₁) * |v1| * lamE Kb⁻¹ ω := by
      have := mul_le_mul_of_nonneg_left hlN' (by positivity : (0 : ℝ) ≤ 4 * maternCa a * |v1|)
      have h2 : 2 * maternCa a * |v1| ≤ 2 * maternCa a * (1 + Λ₁) * |v1| * lamE Kb⁻¹ ω := by
        have : 1 ≤ (1 + Λ₁) * lamE Kb⁻¹ ω := by nlinarith
        nlinarith [mul_nonneg hCa.le hv]
      nlinarith
    have hin0 : 0 ≤ 4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1| := by
      have := one_le_lamE N⁻¹ ω; positivity
    calc Real.exp 1 * (1 + 4 / (d : ℝ)) * |Real.exp v0| * Real.exp |v1 * maternLa a N ω| *
          (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|)
        = Real.exp 1 * (1 + 4 / (d : ℝ)) * (|Real.exp v0| * Real.exp |v1 * maternLa a N ω|) *
          (4 * maternCa a * |v1| * lamE N⁻¹ ω + 2 * maternCa a * |v1|) := by ring
      _ ≤ Real.exp 1 * (1 + 4 / (d : ℝ)) * Q * (6 * maternCa a * (1 + Λ₁) * |v1| * lamE Kb⁻¹ ω) := by
          gcongr
      _ = c1 * Q * |v1| * lamE Kb⁻¹ ω := by simp only [c1]; ring
      _ ≤ (c1 + c2) * Q * |v1| * lamE Kb⁻¹ ω := by gcongr; linarith
      _ = _ := by simp only [Q]; ring
  · unfold affEnvO
    calc Real.exp 2 * |Real.exp v0| * Real.exp |v1 * maternLa a N ω| * ((15 + 2 / a) * |v1| * (1 + ‖ω‖)⁻¹)
        = Real.exp 2 * (|Real.exp v0| * Real.exp |v1 * maternLa a N ω|) * ((15 + 2 / a) * |v1| * (1 + ‖ω‖)⁻¹) := by
          ring
      _ ≤ Real.exp 2 * Q * ((15 + 2 / a) * |v1| * (1 + ‖ω‖)⁻¹) := by gcongr
      _ = c2 * Q * |v1| * (1 + ‖ω‖)⁻¹ := by simp only [c2]; ring
      _ ≤ (c1 + c2) * Q * |v1| * lamE Kb⁻¹ ω * (1 + ‖ω‖)⁻¹ := by
          have h0 : 0 ≤ Q * |v1| * (1 + ‖ω‖)⁻¹ := by positivity
          have : c2 ≤ (c1 + c2) * lamE Kb⁻¹ ω := by nlinarith
          nlinarith
      _ = _ := by simp only [Q]; ring

/-- **Back to the parameter coordinates**: `c₁ ≤ Δⱼ²N^d` and `c_KN ≤ K'` give
`c₁c_K^d(u₀² + u₁²) ≤ ((Δ₀u₀)² + (Δ₁u₁)²)K'^d`. -/
lemma vsq_Kp_ge {Δ0 Δ1 u0 u1 N Kb c₁ cK : ℝ} (hN : 0 ≤ N) (hcK : 0 ≤ cK) (hK : cK * N ≤ Kb)
    (h0 : c₁ ≤ Δ0 ^ 2 * N ^ d) (h1 : c₁ ≤ Δ1 ^ 2 * N ^ d) :
    c₁ * cK ^ d * (u0 ^ 2 + u1 ^ 2) ≤ ((Δ0 * u0) ^ 2 + (Δ1 * u1) ^ 2) * Kb ^ d := by
  have hKd : cK ^ d * N ^ d ≤ Kb ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hcK hN) hK d
  have hcd : 0 ≤ cK ^ d := pow_nonneg hcK d
  have a0 : c₁ * cK ^ d * u0 ^ 2 ≤ (Δ0 * u0) ^ 2 * Kb ^ d := by
    calc c₁ * cK ^ d * u0 ^ 2 ≤ (Δ0 ^ 2 * N ^ d) * cK ^ d * u0 ^ 2 := by gcongr
      _ = u0 ^ 2 * Δ0 ^ 2 * (cK ^ d * N ^ d) := by ring
      _ ≤ u0 ^ 2 * Δ0 ^ 2 * Kb ^ d := by gcongr
      _ = _ := by ring
  have a1 : c₁ * cK ^ d * u1 ^ 2 ≤ (Δ1 * u1) ^ 2 * Kb ^ d := by
    calc c₁ * cK ^ d * u1 ^ 2 ≤ (Δ1 ^ 2 * N ^ d) * cK ^ d * u1 ^ 2 := by gcongr
      _ = u1 ^ 2 * Δ1 ^ 2 * (cK ^ d * N ^ d) := by ring
      _ ≤ u1 ^ 2 * Δ1 ^ 2 * Kb ^ d := by gcongr
      _ = _ := by ring
  nlinarith

end MLEJets.NlBetaW
