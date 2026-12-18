import GaussianLean.Tapers.BandBounds

/-!
# Test vectors: low/high frequencies and band-`L²` accuracy (`gd-lem:high`, `gd-eq:low`, `lem:quL2`)

Paper-shaped statements for `sec:tv-lpr` and `sec:tv-band` of `source/tool_test.tex`, assembled from the general
library `GaussianLean/Tapers/BandBounds.lean`. Setting: weights `u_j` at locations `t_j` satisfying (W1)–(W4)
(`IsLPRWeights t u K₁ h C_W κ m`), `a_j(g) = ∫ u_j g` (`lprCoef`), `𝓜g(ω) = ∑_j a_j(g) e^{i⟨t_j,ω⟩}` (`lprM`),
`𝓕g = angFT g`; `d = finrank ℝ V`.

* `gd_lem_high_a`: `∫_{|ω|≤ϱ} |𝓜g|² ≤ C (1+ϱh)^d ‖g‖₂²` (any `ϱ > 0`; `C = C₀ C_W`, `C₀ = C₀(d)`).
* `gd_lem_high_b_i`, `gd_lem_high_b_ii`, `gd_lem_high_b_iii`, `gd_lem_high_b_iv`: the four cases of (b), with
  explicit `Ψ` (integrals in `ℝ≥0∞`, `f ≤ C_f (1+|ω|)^{-2β}`, `2β > d`).
* `gd_eq_low`: `|𝓜g(ω) - 𝓕g(ω)| ≤ C ‖g‖₁ min{1, (h|ω|)^{m+1}}`, `C = max(C_W+1, C_W^{m+2}(m+3))`.
* `lem_quL2`: `∫_{|ω|≤Ω} |𝓜g - 𝓕g|² ≤ C (hΩ)^{2m+2} ‖g‖₂²` for `1 ≤ Ω ≤ 1/h`, `K₁` compact.

Hypotheses added with respect to the paper (all automatic in its setting): `g` integrable in `gd-eq:low` and
`lem:quL2` (`g ∈ L²` supported in the compact `K₁`), `K₁` compact in `lem:quL2`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory GaussianLean.Taper
open scoped ENNReal

universe u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem continuous_lprM {ι : Type*} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (g : V → ℂ) :
    Continuous (lprM t u g) :=
  continuous_trigSum Finset.univ (lprCoef u g) t

/-- **`gd-lem:high`(a)**. -/
theorem gd_lem_high_a : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ {ϱ : ℝ}, 0 < ϱ → ∀ g : V → ℂ, MemLp g 2 → (∀ x, x ∉ K₁ → g x = 0) →
      ∫ ω in Metric.closedBall (0 : V) ϱ, ‖lprM t u g ω‖ ^ 2 ≤
        C₀ * CW * (1 + ϱ * h) ^ Module.finrank ℝ V * ∫ x, ‖g x‖ ^ 2 :=
  lprM_band_le.{u}

/-- **`gd-lem:high`(b)(iv)**: `W ≤ (i+1)² W_*` on the dyadic shells, `Ωh ≤ 1`:
`∫_{|ω|≥Ω} W f |𝓜g|² ≤ C W_* Ω^{-2β} ‖g‖₂²`, `C = 3^d S(d,β) C_f C₀ C_W`. -/
theorem gd_lem_high_b_iv : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ g : V → ℂ, MemLp g 2 → (∀ x, x ∉ K₁ → g x = 0) →
    ∀ {Ω β Cf Wst : ℝ}, 0 < Ω → Ω * h ≤ 1 → 0 ≤ Cf → 0 ≤ Wst → (Module.finrank ℝ V : ℝ) < 2 * β →
    ∀ {f W : V → ℝ}, (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
    (∀ i : ℕ, ∀ ω : V, 2 ^ i * Ω ≤ ‖ω‖ → ‖ω‖ < 2 ^ (i + 1) * Ω → W ω ≤ ((i : ℝ) + 1) ^ 2 * Wst) →
      ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (W ω * f ω) * ‖lprM t u g ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β * (Wst * Cf) *
          Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, hband⟩ := lprM_band_le.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW g hg hgs Ω β Cf Wst hΩ hΩh hCf hWst hβ f W hf0 hf hWs => ?_⟩
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact tail_case_iv (continuous_lprM t u g) hΩ hW.h_nonneg hΩh
    (mul_nonneg (mul_nonneg hC₀ hW.CW_nonneg) hI) hCf hWst hβ
    (fun R hR => (hband t u K₁ h CW κ m hW hR g hg hgs).trans (le_of_eq (by ring))) hf0 hf hWs

/-- **`gd-lem:high`(b)(i)**: `W = (1+|ω|)^{-2γ}`, `γ ≥ 0`, `Ωh ≤ 1`: `Ψ = W(Ω) Ω^{-2β}`. -/
theorem gd_lem_high_b_i : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ g : V → ℂ, MemLp g 2 → (∀ x, x ∉ K₁ → g x = 0) →
    ∀ {Ω β Cf γ : ℝ}, 0 < Ω → Ω * h ≤ 1 → 0 ≤ Cf → 0 ≤ γ → (Module.finrank ℝ V : ℝ) < 2 * β →
    ∀ {f : V → ℝ}, (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (-(2 * γ)) * f ω) * ‖lprM t u g ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β *
          ((1 + Ω) ^ (-(2 * γ)) * Cf) * Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, hband⟩ := lprM_band_le.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW g hg hgs Ω β Cf γ hΩ hΩh hCf hγ hβ f hf0 hf => ?_⟩
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact tail_case_i (continuous_lprM t u g) hΩ hW.h_nonneg hΩh
    (mul_nonneg (mul_nonneg hC₀ hW.CW_nonneg) hI) hCf hγ hβ
    (fun R hR => (hband t u K₁ h CW κ m hW hR g hg hgs).trans (le_of_eq (by ring))) hf0 hf

/-- **`gd-lem:high`(b)(ii)**: `W = log²(2+|ω|)`, `Ωh ≤ 1`: `Ψ = log²(2+Ω) Ω^{-2β}`. -/
theorem gd_lem_high_b_ii : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ g : V → ℂ, MemLp g 2 → (∀ x, x ∉ K₁ → g x = 0) →
    ∀ {Ω β Cf : ℝ}, 0 < Ω → Ω * h ≤ 1 → 0 ≤ Cf → (Module.finrank ℝ V : ℝ) < 2 * β →
    ∀ {f : V → ℝ}, (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal (Real.log (2 + ‖ω‖) ^ 2 * f ω) * ‖lprM t u g ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (3 ^ Module.finrank ℝ V * dyadicSum (Module.finrank ℝ V) β *
          (4 * Real.log (2 + Ω) ^ 2 * Cf) * Ω ^ (-(2 * β)) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, hband⟩ := lprM_band_le.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW g hg hgs Ω β Cf hΩ hΩh hCf hβ f hf0 hf => ?_⟩
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact tail_case_ii (continuous_lprM t u g) hΩ hW.h_nonneg hΩh
    (mul_nonneg (mul_nonneg hC₀ hW.CW_nonneg) hI) hCf hβ
    (fun R hR => (hband t u K₁ h CW κ m hW hR g hg hgs).trans (le_of_eq (by ring))) hf0 hf

/-- **`gd-lem:high`(b)(iii)**: `W = (1+|ω|)^{2ε}`, `2β - 2ε - d ≥ ε₀ > 0`, any `Ω > 0`:
`Ψ = (1+Ωh)^d Ω^{2ε-2β}`, constant `2^d C_f C₀ C_W/(1-2^{-ε₀})`. -/
theorem gd_lem_high_b_iii : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ)
    (K₁ : Set V) (h CW κ : ℝ) (m : ℕ), IsLPRWeights t u K₁ h CW κ m →
    ∀ g : V → ℂ, MemLp g 2 → (∀ x, x ∉ K₁ → g x = 0) →
    ∀ {Ω β Cf ε ε₀ : ℝ}, 0 < Ω → 0 ≤ Cf → 0 < ε₀ → ε₀ ≤ 2 * β - 2 * ε - (Module.finrank ℝ V : ℝ) →
    ∀ {f : V → ℝ}, (∀ ω, f ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * β))) →
      ∫⁻ ω in {ω : V | Ω ≤ ‖ω‖}, ENNReal.ofReal ((1 + ‖ω‖) ^ (2 * ε) * f ω) * ‖lprM t u g ω‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ Module.finrank ℝ V * (1 + Ω * h) ^ Module.finrank ℝ V * Cf *
          Ω ^ (2 * ε - 2 * β) * (C₀ * CW * ∫ x, ‖g x‖ ^ 2) / (1 - (2 : ℝ) ^ (-ε₀))) := by
  obtain ⟨C₀, hC₀, hband⟩ := lprM_band_le.{u} (V := V)
  refine ⟨C₀, hC₀, fun t u K₁ h CW κ m hW g hg hgs Ω β Cf ε ε₀ hΩ hCf hε₀ hβ f hf => ?_⟩
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact tail_case_iii (continuous_lprM t u g) hΩ hW.h_nonneg
    (mul_nonneg (mul_nonneg hC₀ hW.CW_nonneg) hI) hCf hε₀ hβ
    (fun R hR => (hband t u K₁ h CW κ m hW hR g hg hgs).trans (le_of_eq (by ring))) hf

/-- **`gd-eq:low`**: `|𝓜g(ω) - 𝓕g(ω)| ≤ C ‖g‖₁ min{1, (h|ω|)^{m+1}}` with `C = max(C_W+1, C_W^{m+2}(m+3))`. -/
theorem gd_eq_low {ι : Type*} [Fintype ι] {t : ι → V} {u : ι → V → ℝ} {K₁ : Set V} {h CW κ : ℝ} {m : ℕ}
    (hW : IsLPRWeights t u K₁ h CW κ m) {g : V → ℂ} (hg : Integrable g) (hgs : ∀ x, x ∉ K₁ → g x = 0)
    (ω : V) :
    ‖lprM t u g ω - angFT g ω‖ ≤
      max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * (∫ x, ‖g x‖) * min 1 ((h * ‖ω‖) ^ (m + 1)) := by
  have hCW := hW.CW_nonneg
  have hh := hW.h_nonneg
  have hI : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  refine (hW.norm_lprM_sub_angFT_le hg hgs ω).trans ?_
  have key : min (CW + 1) (CW * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1))) ≤
      max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * min 1 ((h * ‖ω‖) ^ (m + 1)) := by
    rcases le_total 1 ((h * ‖ω‖) ^ (m + 1)) with h1 | h1
    · rw [min_eq_left h1, mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
    · rw [min_eq_right h1]
      refine (min_le_right _ _).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)))
      rw [mul_assoc CW h, mul_pow, mul_pow]; ring
  calc (∫ x, ‖g x‖) * min (CW + 1) (CW * (((m : ℝ) + 3) * (CW * h * ‖ω‖) ^ (m + 1)))
      ≤ (∫ x, ‖g x‖) * (max (CW + 1) (CW ^ (m + 2) * ((m : ℝ) + 3)) * min 1 ((h * ‖ω‖) ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left key hI
    _ = _ := by ring

/-- **`lem:quL2`**: for `1 ≤ Ω ≤ 1/h` and `g ∈ L²` (and `L¹`) vanishing off the compact `K₁`,
`∫_{|ω|≤Ω} |𝓜g - 𝓕g|² ≤ C (hΩ)^{2m+2} ‖g‖₂²`, `C = C(d, C_W, m)`. -/
theorem lem_quL2 (CW : ℝ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ι : Type u} [Fintype ι] (t : ι → V) (u : ι → V → ℝ) (K₁ : Set V) (h κ : ℝ),
      IsLPRWeights t u K₁ h CW κ m → IsCompact K₁ → 0 < h → ∀ {Ω : ℝ}, 1 ≤ Ω → Ω ≤ 1 / h →
      ∀ g : V → ℂ, MemLp g 2 → Integrable g → (∀ x, x ∉ K₁ → g x = 0) →
        ∫ ω in Metric.closedBall (0 : V) Ω, ‖lprM t u g ω - angFT g ω‖ ^ 2 ≤
          C * (h * Ω) ^ (2 * m + 2) * ∫ x, ‖g x‖ ^ 2 := by
  obtain ⟨C, hC, hq⟩ := lprM_sub_angFT_band_le.{u} (V := V) CW m
  refine ⟨C, hC, fun t u K₁ h κ hW hK₁ hh Ω hΩ1 hΩh g hg2 hg hgs => ?_⟩
  exact hq t u K₁ h κ hW hK₁ (by linarith) (by rwa [le_div_iff₀ hh] at hΩh) g hg2 hg hgs

end GaussianLean.Taper
