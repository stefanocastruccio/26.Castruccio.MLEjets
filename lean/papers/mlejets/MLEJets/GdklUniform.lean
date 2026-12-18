/-
`lem:gdkl` (`supp/part1.tex` l.387-401): the band step, with every threshold in `n` uniform in the parameter.
`d p = |θ - θ₀|²` (bounded on the compact `Θ`), `Iband p K = ∫_{ρ₀ ≤ |ω| ≤ K}(g_θ/g_{θ₀} - 1)²`,
`B n p = ∫_{ρₙ ≤ |ω| ≤ Kₙ} g_{θ̃}²` (the band integral), `tr n p = tr{(Πg_{θ̃}Π)²}`.
Inputs, as in the paper's proof:
* `hiv`: Assumption `ass:L`(iv) with a threshold `K₀` NOT depending on `θ` (see the note in `INPUTS_mlejets.md`,
  round 39c: the paper's "for `θ` in the projection of `Θ` and all large `K`" must be read this way);
* `hB`: `B ≥ c_e (Iband(Kₙ) - C_low d log ρₙ)` (`e^{2(τ-τ₀)} ≥ c_e` on `Θ`, and `∫_{ρ₀}^{ρ} ≤ C d log ρ` by (ii));
* `hsingle`: `pa-eq:single` with `η = 1/2` and `g = g_{θ̃}`, `B² ∝ d`, for every `R`, with a factor `κ ≥ κ₀`
  (`κ_Uϖ^{-1}`, which does not depend on `θ`: the test vectors do not);
* `log ρₙ = o(log Kₙ)`, `log Kₙ ≥ c_K log n`, `Kₙ → ∞`, `εₙ → 0`, `τ_R → 0`.
Conclusion: `tr ≥ c' d log n - C'` for all `p` and all large `n`, with the threshold in `n` uniform in `p`.
-/
import Mathlib

open Filter Topology Real

namespace MLEJets

theorem gdkl_band_uniform {P : Type*} (d : P → ℝ) {D0 : ℝ} (hd0 : ∀ p, 0 ≤ d p) (hdD : ∀ p, d p ≤ D0)
    (Iband : P → ℝ → ℝ) {c C : ℝ} (hc : 0 < c)
    (hiv : ∃ K0 : ℝ, ∀ p, ∀ K ≥ K0, c * d p * Real.log K - C ≤ Iband p K)
    (K ρ ε : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (hρ : ∀ δ > 0, ∀ᶠ n in atTop, Real.log (ρ n) ≤ δ * Real.log (K n))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * Real.log n ≤ Real.log (K n))
    (hε : Tendsto ε atTop (𝓝 0)) (τR : ℝ → ℝ) (hτ : Tendsto τR atTop (𝓝 0))
    (B tr : ℕ → P → ℝ) {ce Clow : ℝ} (hce : 0 < ce) (hClow : 0 ≤ Clow)
    (hB : ∀ᶠ n in atTop, ∀ p, ce * (Iband p (K n) - Clow * d p * Real.log (ρ n)) ≤ B n p)
    (htr0 : ∀ n p, 0 ≤ tr n p) {κ0 CB : ℝ} (hκ0 : 0 < κ0) (hCB : 0 ≤ CB)
    (hsingle : ∀ R > 0, ∀ᶠ n in atTop, ∀ p, ∃ κ ≥ κ0,
      κ * ((1 / 2) * B n p - CB * d p * (1 + 2 * R ^ 2 + 2 * (τR R ^ 2 + ε n ^ 2) * Real.log (K n))) ≤ tr n p) :
    ∃ c' > 0, ∃ C', ∀ᶠ n : ℕ in atTop, ∀ p, c' * d p * Real.log n - C' ≤ tr n p := by
  obtain ⟨K0, hK0⟩ := hiv
  -- the target size of the error coefficient
  set s : ℝ := ce * c / 16 with hs
  have hs0 : 0 < s := by positivity
  -- choose `R` with `2 CB τ_R² ≤ s`
  have hτ2 : Tendsto (fun R => 2 * CB * τR R ^ 2) atTop (𝓝 0) := by
    simpa using (hτ.pow 2).const_mul (2 * CB)
  obtain ⟨R, hR1, hRs⟩ : ∃ R : ℝ, 0 < R ∧ 2 * CB * τR R ^ 2 ≤ s := by
    have h1 := (hτ2.eventually (gt_mem_nhds hs0)).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨R, hR⟩ := h1.exists
    exact ⟨R, hR.2, hR.1.le⟩
  have hε2 : Tendsto (fun n => 2 * CB * ε n ^ 2) atTop (𝓝 0) := by
    simpa using (hε.pow 2).const_mul (2 * CB)
  set δ : ℝ := c / (2 * (Clow + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hCδ : Clow * δ ≤ c / 2 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set C2 : ℝ := ce * C / 2 + CB * D0 * (1 + 2 * R ^ 2) with hC2
  refine ⟨κ0 * s * cK, by positivity, κ0 * C2, ?_⟩
  have hlogK : ∀ᶠ n in atTop, 0 ≤ Real.log (K n) := by
    filter_upwards [hK.eventually (eventually_ge_atTop 1)] with n hn
    exact Real.log_nonneg hn
  filter_upwards [hsingle R hR1, hB, hρ δ hδ0, hKn, hK.eventually (eventually_ge_atTop K0),
    hε2.eventually (ge_mem_nhds hs0), hlogK] with n hsn hBn hρn hKnn hK0n hεn hlogKn
  intro p
  obtain ⟨κ, hκ, htr⟩ := hsn p
  set L := Real.log (K n)
  set Q := d p * L with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (hd0 p) hlogKn
  have hiv' := hK0 p (K n) hK0n
  have hBp := hBn p
  -- `Clow d log ρ ≤ (c/2) d log K`
  have hlow : Clow * d p * Real.log (ρ n) ≤ c / 2 * Q := by
    have h1 : Clow * d p * Real.log (ρ n) ≤ Clow * d p * (δ * L) :=
      mul_le_mul_of_nonneg_left hρn (mul_nonneg hClow (hd0 p))
    have h2 : Clow * d p * (δ * L) = (Clow * δ) * Q := by rw [hQ]; ring
    have h3 : (Clow * δ) * Q ≤ c / 2 * Q := mul_le_mul_of_nonneg_right hCδ hQ0
    linarith
  -- band integral: `B ≥ c_e((c/2)Q - C)`
  have hBQ : ce * (c / 2 * Q - C) ≤ B n p := by
    have : c / 2 * Q - C ≤ Iband p (K n) - Clow * d p * Real.log (ρ n) := by
      have : c * d p * L = c * Q := by rw [hQ]; ring
      linarith
    exact (mul_le_mul_of_nonneg_left this hce.le).trans hBp
  -- the error of `pa-eq:single`
  have herr : CB * d p * (1 + 2 * R ^ 2 + 2 * (τR R ^ 2 + ε n ^ 2) * L)
      ≤ CB * D0 * (1 + 2 * R ^ 2) + 2 * s * Q := by
    have e1 : CB * d p * (1 + 2 * R ^ 2) ≤ CB * D0 * (1 + 2 * R ^ 2) := by
      have := mul_le_mul_of_nonneg_left (hdD p) hCB
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have e2 : CB * d p * (2 * (τR R ^ 2 + ε n ^ 2) * L) = (2 * CB * τR R ^ 2 + 2 * CB * ε n ^ 2) * Q := by
      rw [hQ]; ring
    have e3 : (2 * CB * τR R ^ 2 + 2 * CB * ε n ^ 2) * Q ≤ 2 * s * Q :=
      mul_le_mul_of_nonneg_right (by linarith) hQ0
    nlinarith
  -- `X ≥ s Q - C2` where `X` is the bracket
  set X := (1 / 2) * B n p - CB * d p * (1 + 2 * R ^ 2 + 2 * (τR R ^ 2 + ε n ^ 2) * L)
  have hX : 2 * s * Q - C2 ≤ X := by
    have : ce * (c / 2 * Q - C) = 8 * s * Q - ce * C := by rw [hs]; ring
    simp only [X, hC2]
    linarith
  -- `tr ≥ κ₀ X` (if `X < 0`, use `tr ≥ 0`)
  have htrX : κ0 * X ≤ tr n p := by
    rcases le_or_gt 0 X with h | h
    · exact (mul_le_mul_of_nonneg_right hκ h).trans htr
    · exact (mul_nonpos_of_nonneg_of_nonpos hκ0.le h.le).trans (htr0 n p)
  -- `Q ≥ c_K d log n`
  have hQn : cK * d p * Real.log n ≤ Q := by
    have := mul_le_mul_of_nonneg_left hKnn (hd0 p)
    rw [hQ]; nlinarith
  have hfin : κ0 * s * cK * d p * Real.log n ≤ κ0 * s * Q := by
    have := mul_le_mul_of_nonneg_left hQn (mul_nonneg hκ0.le hs0.le)
    nlinarith
  have hsQ : κ0 * s * Q ≤ κ0 * (2 * s * Q) := by nlinarith [mul_nonneg hκ0.le (mul_nonneg hs0.le hQ0)]
  nlinarith [mul_le_mul_of_nonneg_left hX hκ0.le]

/-- `lem:kl-main`(e) with `lem:gdhs`(d), uniformly in the parameter: from
`tr{(Πr Π)²} = n c_τ² + 2c_τ M + T` with `|M| ≤ C_m d^{1/2}(1 + n^{1/2})` (`M = ∫g dμ_T`, `d = |θ - θ₀|² ≤ D₀`) and the
band bound `T ≥ c' d log n - C'` (`gdkl_band_uniform`), `tr{(ΠrΠ)²} ≥ ½nc_τ² + c' d log n - (C' + 8C_m²D₀)`: the
hypothesis `htr` of `gdkl_combine`, for all `p` and all large `n`. -/
theorem gdkl_constant_part {P : Type*} (d : P → ℝ) {D0 : ℝ} (hd0 : ∀ p, 0 ≤ d p) (hdD : ∀ p, d p ≤ D0)
    (trr T M cτ : ℕ → P → ℝ) {Cm c' C' : ℝ}
    (hid : ∀ n p, trr n p = n * cτ n p ^ 2 + 2 * cτ n p * M n p + T n p)
    (hM : ∀ n p, |M n p| ≤ Cm * √(d p) * (1 + √n))
    (hT : ∀ᶠ n : ℕ in atTop, ∀ p, c' * d p * Real.log n - C' ≤ T n p) :
    ∀ᶠ n : ℕ in atTop, ∀ p,
      (1 / 2) * n * cτ n p ^ 2 + c' * d p * Real.log n - (C' + 8 * Cm ^ 2 * D0) ≤ trr n p := by
  filter_upwards [hT, eventually_ge_atTop 1] with n hTn hn p
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  -- `M² ≤ 4 C_m² D₀ n`
  have hM2 : M n p ^ 2 ≤ 4 * Cm ^ 2 * D0 * n := by
    have h1 : M n p ^ 2 ≤ (Cm * √(d p) * (1 + √n)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n p) 2
    have h2 : (Cm * √(d p) * (1 + √n)) ^ 2 = Cm ^ 2 * d p * (1 + √n) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hd0 p)]
    have hsn : 1 ≤ √(n : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hn'
    have h3 : (1 + √(n : ℝ)) ^ 2 ≤ 4 * n := by
      have := Real.sq_sqrt hnpos.le
      nlinarith
    have h4 : Cm ^ 2 * d p * (1 + √n) ^ 2 ≤ Cm ^ 2 * D0 * (4 * n) := by
      have hc : 0 ≤ Cm ^ 2 := sq_nonneg _
      calc Cm ^ 2 * d p * (1 + √n) ^ 2 ≤ Cm ^ 2 * D0 * (1 + √n) ^ 2 := by gcongr; exact hdD p
        _ ≤ Cm ^ 2 * D0 * (4 * n) := by
          have : 0 ≤ D0 := (hd0 p).trans (hdD p)
          gcongr
    nlinarith
  -- AM-GM: `n c² + 2cM ≥ ½ n c² - 2M²/n`
  have hamgm : (1 / 2) * n * cτ n p ^ 2 - 2 * M n p ^ 2 / n ≤ n * cτ n p ^ 2 + 2 * cτ n p * M n p := by
    have : 0 ≤ (n * cτ n p + 2 * M n p) ^ 2 / (2 * n) := by positivity
    have e : (n * cτ n p + 2 * M n p) ^ 2 / (2 * n)
        = (n * cτ n p ^ 2 + 2 * cτ n p * M n p) - ((1 / 2) * n * cτ n p ^ 2 - 2 * M n p ^ 2 / n) := by
      field_simp; ring
    linarith
  have hM2n : 2 * M n p ^ 2 / n ≤ 8 * Cm ^ 2 * D0 := by
    rw [div_le_iff₀ hnpos]; nlinarith
  have := hTn p
  rw [hid n p]
  linarith

end MLEJets
