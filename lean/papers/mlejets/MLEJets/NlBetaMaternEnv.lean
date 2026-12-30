import MLEJets.NlBetaMaternInfo

/-!
# The logarithmic envelope system of the Matérn `s_β^{(K)}` and `prop:nlbeta`(a) from the scales only

For `g' = v L_a`, `L_a = −log{(a+|ω|²)/K²}` (`maternLa`), the logarithmic envelope system of the paper is
`m = C_m|v|Λ_K` (`Λ_K = lamE K⁻¹`) and `o = C_o|v|(1+|ω|)^{-1}`, with `C_* = 2`:

* `lamE_comp`, `inv_comp`: comparability on `|ω − k| ≤ |k|/2`;
* (S1a) from `maternLa_abs_le`; (S1b) from `|log((1+|ω|)/(1+|k|))| ≤ log(1+|ω−k|) ≤ 2(1+|ω−k|)^{d/2}`;
* (S2) from `abs_log_sub_log_le` (`L_a` is radial).

* **`maternLa_envSys`**.
* **`nlbeta_infoConcl_matern2_scales`**: `nlbeta_infoConcl_matern2_full` with the envelope system family discharged:
  for a family with jet `(τ, β)` and `s_β = −log(a₀ + |ω|²)`, `NlBetaInfoConcl` from the design and scale hypotheses.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean Module GaussianLean.R1

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma abs_log_ratio_le_log {ω k : E} :
    |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ Real.log (1 + ‖ω - k‖) := by
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  have h1 : 1 + ‖ω‖ ≤ (1 + ‖k‖) * (1 + ‖ω - k‖) := by
    have := norm_le_insert' ω k; nlinarith [norm_nonneg k, norm_nonneg (ω - k)]
  have h2 : 1 + ‖k‖ ≤ (1 + ‖ω‖) * (1 + ‖ω - k‖) := by
    have := norm_le_insert' k ω
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg ω, norm_nonneg (ω - k)]
  rw [Real.log_div hω.ne' hk.ne', abs_le]
  have l1 := Real.log_le_log hω h1
  have l2 := Real.log_le_log hk h2
  rw [Real.log_mul hk.ne' (by positivity)] at l1
  rw [Real.log_mul hω.ne' (by positivity)] at l2
  constructor <;> linarith

lemma lamE_inv_sub_le {K : ℝ} (hK : 0 < K) (ω k : E) :
    lamE K⁻¹ ω ≤ lamE K⁻¹ k + Real.log (1 + ‖ω - k‖) := by
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hk : 0 < 1 + ‖k‖ := by positivity
  unfold lamE
  have e : Real.log (K⁻¹ * (1 + ‖ω‖)) = Real.log (K⁻¹ * (1 + ‖k‖)) + Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) := by
    rw [Real.log_mul (inv_pos.2 hK).ne' hω.ne', Real.log_mul (inv_pos.2 hK).ne' hk.ne',
      Real.log_div hω.ne' hk.ne']; ring
  rw [e]
  have := abs_add_le (Real.log (K⁻¹ * (1 + ‖k‖))) (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))
  have := abs_log_ratio_le_log (ω := ω) (k := k)
  linarith

lemma log_one_add_le_two_rpow (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ 2 * (1 + t) ^ ((d : ℝ) / 2) := by
  have h1 : (1 : ℝ) ≤ 1 + t := by linarith
  have hs : Real.log (1 + t) = 2 * Real.log (Real.sqrt (1 + t)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have hsq : Real.log (Real.sqrt (1 + t)) ≤ Real.sqrt (1 + t) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
  have hpow : Real.sqrt (1 + t) ≤ (1 + t) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  linarith

/-- **The logarithmic envelope system of `vL_a`**. -/
theorem maternLa_envSys (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) {K : ℝ} (hK : 0 < K) (v : ℝ) (S : Set E) :
    EnvSys S (fun ω => v * maternLa a K ω) (fun ω => 4 * maternCa a * |v| * lamE K⁻¹ ω)
      (fun ω => (15 + 2 / a) * |v| * (1 + ‖ω‖)⁻¹) 2 := by
  have hCa := maternCa_nonneg ha
  have hCo : 0 ≤ 15 + 2 / a := by positivity
  -- comparability
  have hcomp : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → ‖k‖ / 2 ≤ ‖ω‖ ∧ ‖ω‖ ≤ 3 / 2 * ‖k‖ := fun ω k h => by
    have h1 := norm_le_insert' ω k
    have h2 := norm_le_insert' k ω
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  have hlr : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → lamE K⁻¹ ω ≤ 2 * lamE K⁻¹ k := fun ω k h => by
    have := lamE_inv_sub_le hK ω k
    -- `log(1+|ω−k|) ≤ log 2 + |log(K⁻¹(1+|k|))| + log K`... use the ratio form instead
    have hr := abs_log_ratio_le_log (ω := ω) (k := k)
    have hq : |Real.log ((1 + ‖ω‖) / (1 + ‖k‖))| ≤ Real.log 2 := by
      obtain ⟨c1, c2⟩ := hcomp ω k h
      have hω : 0 < 1 + ‖ω‖ := by positivity
      have hk : 0 < 1 + ‖k‖ := by positivity
      rw [abs_le, Real.log_div hω.ne' hk.ne']
      have u1 : 1 + ‖ω‖ ≤ 2 * (1 + ‖k‖) := by linarith
      have u2 : 1 + ‖k‖ ≤ 2 * (1 + ‖ω‖) := by linarith
      have l1 := Real.log_le_log hω u1
      have l2 := Real.log_le_log hk u2
      rw [Real.log_mul (by norm_num) hk.ne'] at l1
      rw [Real.log_mul (by norm_num) hω.ne'] at l2
      constructor <;> linarith
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hk1 := one_le_lamE K⁻¹ k
    unfold lamE at hk1 ⊢
    have e : Real.log (K⁻¹ * (1 + ‖ω‖)) = Real.log (K⁻¹ * (1 + ‖k‖)) + Real.log ((1 + ‖ω‖) / (1 + ‖k‖)) := by
      rw [Real.log_mul (inv_pos.2 hK).ne' (by positivity), Real.log_mul (inv_pos.2 hK).ne' (by positivity),
        Real.log_div (by positivity) (by positivity)]; ring
    rw [e]
    have := abs_add_le (Real.log (K⁻¹ * (1 + ‖k‖))) (Real.log ((1 + ‖ω‖) / (1 + ‖k‖)))
    linarith
  have hlr' : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → lamE K⁻¹ k ≤ 2 * lamE K⁻¹ ω := fun ω k h => by
    have hq : |Real.log ((1 + ‖k‖) / (1 + ‖ω‖))| ≤ Real.log 2 := by
      obtain ⟨c1, c2⟩ := hcomp ω k h
      have hω : 0 < 1 + ‖ω‖ := by positivity
      have hk : 0 < 1 + ‖k‖ := by positivity
      rw [abs_le, Real.log_div hk.ne' hω.ne']
      have u1 : 1 + ‖ω‖ ≤ 2 * (1 + ‖k‖) := by linarith
      have u2 : 1 + ‖k‖ ≤ 2 * (1 + ‖ω‖) := by linarith
      have l1 := Real.log_le_log hω u1
      have l2 := Real.log_le_log hk u2
      rw [Real.log_mul (by norm_num) hk.ne'] at l1
      rw [Real.log_mul (by norm_num) hω.ne'] at l2
      constructor <;> linarith
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hw1 := one_le_lamE K⁻¹ ω
    unfold lamE at hw1 ⊢
    have e : Real.log (K⁻¹ * (1 + ‖k‖)) = Real.log (K⁻¹ * (1 + ‖ω‖)) + Real.log ((1 + ‖k‖) / (1 + ‖ω‖)) := by
      rw [Real.log_mul (inv_pos.2 hK).ne' (by positivity), Real.log_mul (inv_pos.2 hK).ne' (by positivity),
        Real.log_div (by positivity) (by positivity)]; ring
    rw [e]
    have := abs_add_le (Real.log (K⁻¹ * (1 + ‖ω‖))) (Real.log ((1 + ‖k‖) / (1 + ‖ω‖)))
    linarith
  refine ⟨fun ω => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCa) (abs_nonneg v))
      (zero_le_one.trans (one_le_lamE _ _)), fun ω => by positivity, fun ω k h => ?_, fun ω k h => ?_, fun ω hω => ?_,
    fun k _ ω => ?_, fun k _ ω h => ?_⟩
  · -- `m` comparable
    have h1 := hlr ω k h
    have h2 := hlr' ω k h
    have hc : 0 ≤ 4 * maternCa a * |v| := by positivity
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hc
      have e : (2 : ℝ)⁻¹ * (4 * maternCa a * |v| * lamE K⁻¹ k) = 4 * maternCa a * |v| * lamE K⁻¹ k / 2 := by ring
      rw [e]; linarith
    · have := mul_le_mul_of_nonneg_left h1 hc
      linarith
  · -- `o` comparable
    obtain ⟨c1, c2⟩ := hcomp ω k h
    have hω : 0 < 1 + ‖ω‖ := by positivity
    have hk : 0 < 1 + ‖k‖ := by positivity
    have hc : 0 ≤ (15 + 2 / a) * |v| := by positivity
    have i1 : (1 + ‖k‖)⁻¹ ≤ 2 * (1 + ‖ω‖)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hω, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hk]; linarith
    have i2 : (1 + ‖ω‖)⁻¹ ≤ 2 * (1 + ‖k‖)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hk, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hω]; linarith
    constructor
    · have := mul_le_mul_of_nonneg_left i1 hc
      have e : (2 : ℝ)⁻¹ * ((15 + 2 / a) * |v| * (1 + ‖k‖)⁻¹) = (15 + 2 / a) * |v| * (1 + ‖k‖)⁻¹ / 2 := by ring
      rw [e]; linarith
    · have := mul_le_mul_of_nonneg_left i2 hc
      linarith
  · -- (S1a)
    have h1 := maternLa_abs_le ha hK ω
    have hl1 := one_le_lamE K⁻¹ ω
    rw [abs_mul]
    calc |v| * |maternLa a K ω| ≤ |v| * (maternCa a * lamE K⁻¹ ω) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ 4 * maternCa a * |v| * lamE K⁻¹ ω := by
          have hX : 0 ≤ maternCa a * |v| * lamE K⁻¹ ω :=
            mul_nonneg (mul_nonneg hCa (abs_nonneg v)) (by linarith)
          linarith
  · -- (S1b)
    have h1 := maternLa_abs_le ha hK ω
    have h2 := maternLa_abs_le ha hK k
    have h3 := lamE_inv_sub_le hK ω k
    have h4 := log_one_add_le_two_rpow (d := d) hd (norm_nonneg (ω - k))
    have hk1 := one_le_lamE K⁻¹ k
    have hp1 : 1 ≤ (1 + ‖ω - k‖) ^ ((d : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [norm_nonneg (ω - k)]) (by positivity)
    have hfr : ((finrank ℝ E : ℕ) : ℝ) / 2 = (d : ℝ) / 2 := by rw [finrank_euclideanSpace_fin]
    rw [hfr, ← mul_sub, abs_mul]
    set P := (1 + ‖ω - k‖) ^ ((d : ℝ) / 2)
    have hdiff : |maternLa a K ω - maternLa a K k| ≤ maternCa a * (2 * lamE K⁻¹ k + 2 * P) := by
      refine (abs_sub _ _).trans ?_
      nlinarith
    have hPL : 2 * lamE K⁻¹ k + 2 * P ≤ 4 * P * lamE K⁻¹ k := by nlinarith
    calc |v| * |maternLa a K ω - maternLa a K k| ≤ |v| * (maternCa a * (4 * P * lamE K⁻¹ k)) :=
          mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul_of_nonneg_left hPL hCa)) (abs_nonneg _)
      _ = P * (4 * maternCa a * |v| * lamE K⁻¹ k) := by ring
  · -- (S2): `L_a` is radial
    obtain ⟨c1, c2⟩ := hcomp ω k h
    set r := ‖ω‖
    set s := ‖k‖
    have hρ : 0 < a + s ^ 2 / 4 := by positivity
    have hx : a + s ^ 2 / 4 ≤ a + r ^ 2 := by nlinarith [norm_nonneg k]
    have hy : a + s ^ 2 / 4 ≤ a + s ^ 2 := by nlinarith
    have hlog := abs_log_sub_log_le hρ hx hy
    have hL : maternLa a K ω - maternLa a K k = -(Real.log (a + r ^ 2) - Real.log (a + s ^ 2)) := by
      unfold maternLa
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity)]; ring
    have hrs : |r - s| ≤ ‖ω - k‖ := abs_norm_sub_norm_le ω k
    have hsq : |(a + r ^ 2) - (a + s ^ 2)| ≤ ‖ω - k‖ * (5 / 2 * s) := by
      have e : (a + r ^ 2) - (a + s ^ 2) = (r - s) * (r + s) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r + s)]
      exact mul_le_mul hrs (by linarith) (by positivity) (norm_nonneg _)
    have hk : 0 < 1 + s := by positivity
    have hkey : 5 / 2 * s / (a + s ^ 2 / 4) ≤ (15 + 2 / a) * (1 + s)⁻¹ := by
      have hs0 : 0 ≤ s := norm_nonneg k
      have h2a : (2 / a) * a = 2 := by field_simp
      have hA : 0 ≤ (2 / a) * (s ^ 2 / 4) := by positivity
      have hmain : 5 / 2 * s * (1 + s) ≤ (15 + 2 / a) * (a + s ^ 2 / 4) := by
        nlinarith [sq_nonneg (s - 1), sq_nonneg s]
      rw [← div_eq_mul_inv, div_le_div_iff₀ hρ hk]
      linarith
    rw [← mul_sub, abs_mul, hL, abs_neg]
    calc |v| * |Real.log (a + r ^ 2) - Real.log (a + s ^ 2)|
        ≤ |v| * (‖ω - k‖ * (5 / 2 * s) / (a + s ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (hlog.trans (div_le_div_of_nonneg_right hsq hρ.le)) (abs_nonneg _)
      _ = ‖ω - k‖ * |v| * (5 / 2 * s / (a + s ^ 2 / 4)) := by ring
      _ ≤ ‖ω - k‖ * |v| * ((15 + 2 / a) * (1 + s)⁻¹) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by ring

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
variable (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin (q + 1) → ℝ)
  (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`, from the design and scale hypotheses only**:
`nlbeta_infoConcl_matern2_full` with the logarithmic envelope system `maternLa_envSys` of
`g'_{n,v} = v_βL_{a₀}(K'_n)`. -/
theorem nlbeta_infoConcl_matern2_scales_K2r (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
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
    (hKp0 : ∀ n, 0 < Kp n)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d := by
  classical
  set iβ' := Fin.castSucc P.iβ
  have hCa := maternCa_nonneg ha₀
  have hCa2 : 2 ≤ maternCa a₀ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ a₀ + 1)
    unfold maternCa; have := abs_nonneg (Real.log (a₀ / (2 * (a₀ + 1)))); linarith
  have herase : Finset.univ.erase P.iτ = {P.iβ} := by
    rw [P.univ_eq_pair h2, Finset.erase_insert (by simpa using P.τβ)]
  have hSig1 : ∀ v : Fin (q + 1) → ℝ, ∑ b ∈ Finset.univ.erase P.iτ, |v (Fin.castSucc b)| = |v iβ'| := fun v => by
    rw [herase, Finset.sum_singleton]
  set CA : ℝ := max (4 * maternCa a₀) (15 + 2 / a₀)
  refine P.nlbeta_infoConcl_matern2_full_K2r L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD hx A hK hii m hmd hβm h hh hh0 hfill
    Kp hKp hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr 2 (fun n v ω => v iβ' * maternLa a₀ (Kp n) ω)
    (fun n v ω => 4 * maternCa a₀ * |v iβ'| * lamE (Kp n)⁻¹ ω)
    (fun n v ω => (15 + 2 / a₀) * |v iβ'| * (1 + ‖ω‖)⁻¹)
    (fun n v => measurable_const.mul (measurable_maternLa a₀ (Kp n)))
    (fun n v => measurable_const.mul (measurable_const.add
      ((Real.measurable_log.comp (measurable_const.mul (measurable_const.add measurable_norm))).abs)))
    (fun n v => measurable_const.mul ((measurable_const.add measurable_norm).inv))
    (fun n v S => maternLa_envSys hd ha₀ (hKp0 n) (v iβ') S) ?_ (cm := 4 * maternCa a₀) (CA := CA)
    (by positivity) ?_ ?_ ?_ h2 ha₀ hsβ
  · -- `c_v + g' = s_v`
    intro n v ω
    rw [P.symb_eq_split, herase, Finset.sum_singleton, hsβ]
    simp only [yK, ite_true, maternLa]
    have hK2 : (Kp n) ^ 2 ≠ 0 := pow_ne_zero 2 (hKp0 n).ne'
    rw [Real.log_div (by positivity) hK2, Real.log_pow]
    push_cast; ring
  · intro n v ω hω
    rw [hSig1]
    have := one_le_lamE (Kp n)⁻¹ ω
    have h0 : 0 ≤ 4 * maternCa a₀ * |v iβ'| := by positivity
    nlinarith
  · intro n v ω hω
    rw [hSig1]
    have h0 : 0 ≤ |v iβ'| * lamE (Kp n)⁻¹ ω := mul_nonneg (abs_nonneg _) (zero_le_one.trans (one_le_lamE _ _))
    have := mul_le_mul_of_nonneg_right (le_max_left (4 * maternCa a₀) (15 + 2 / a₀)) h0
    simp only [CA]; linarith [show 4 * maternCa a₀ * |v iβ'| * lamE (Kp n)⁻¹ ω =
      4 * maternCa a₀ * (|v iβ'| * lamE (Kp n)⁻¹ ω) by ring,
      show max (4 * maternCa a₀) (15 + 2 / a₀) * |v iβ'| * lamE (Kp n)⁻¹ ω =
      max (4 * maternCa a₀) (15 + 2 / a₀) * (|v iβ'| * lamE (Kp n)⁻¹ ω) by ring]
  · intro n v ω hω
    rw [hSig1]
    have hl := one_le_lamE (Kp n)⁻¹ ω
    have hw : 0 ≤ (1 + ‖ω‖)⁻¹ := by positivity
    have h0 : 0 ≤ |v iβ'| * (1 + ‖ω‖)⁻¹ := mul_nonneg (abs_nonneg _) hw
    have hCA : 15 + 2 / a₀ ≤ CA := le_max_right _ _
    have hCA0 : 0 ≤ CA := le_trans (by positivity) hCA
    calc (15 + 2 / a₀) * |v iβ'| * (1 + ‖ω‖)⁻¹ = (15 + 2 / a₀) * (|v iβ'| * (1 + ‖ω‖)⁻¹) := by ring
      _ ≤ CA * (|v iβ'| * (1 + ‖ω‖)⁻¹) := mul_le_mul_of_nonneg_right hCA h0
      _ ≤ CA * (|v iβ'| * (1 + ‖ω‖)⁻¹ * lamE (Kp n)⁻¹ ω) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h0 hl) hCA0
      _ = _ := by ring

open MLEJets.Bridge GaussianLean.Skeleton GaussianLean.Taper in
set_option linter.unusedVariables false in
/-- **`prop:nlbeta`(a) for a Matérn-type family with jet `(τ, β)`, from the design and scale hypotheses only**:
`nlbeta_infoConcl_matern2_full` with the logarithmic envelope system `maternLa_envSys` of
`g'_{n,v} = v_βL_{a₀}(K'_n)`. -/
theorem nlbeta_infoConcl_matern2_scales (hd : 1 ≤ d) (hL : ∀ n, L n = Lsc P.β0 (K n))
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
    (hKp0 : ∀ n, 0 < Kp n)
    (h2 : ∀ b : Fin q, b = P.iτ ∨ b = P.iβ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsβ : ∀ ω : E, P.Dℓ P.ϑ0 P.η0 ω (Pi.single P.iβ 1) = -Real.log (a₀ + ‖ω‖ ^ 2)) :
    NlBetaInfoConcl (fun n => ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).Info n 0
        ((P.noisyCov L K xd Δ hΔ σ0sq hσ).toModel A).η0) (Fin.castSucc P.iτ) (Fin.castSucc P.iβ)
      (fun n => noiseFreq P.β0 (K n)) d :=
  nlbeta_infoConcl_matern2_scales_K2r P L K xd Δ hΔ σ0sq hσ hd hL hD hDi hxD trivial A hK hii m hmd hβm h hh hh0 hfill Kp hKp hKpT hKpN hcK hKpN' hLK ρ hρT hρK hρr hKp0 h2 ha₀ hsβ

end NlBetaFamily

end MLEJets.NlBeta
