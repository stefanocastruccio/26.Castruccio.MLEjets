import MLEJets.GridTaper.TaperLemma
import GaussianLean.Tapers.GridCross

/-!
# `lem:taper` (1) and (2) from hypothesis (ii) (gradient bound)

Hypotheses (i), (iii), (iv) of `sec:taper` are `GridHyp`; hypothesis (ii) `|∇ log F_h| ≤ C m₁` is `GridGrad`
(`GaussianLean.Tapers.GridSlowVariation`). The local slow variation `LocSlow` used before as a hypothesis is now derived
(`locSlow_of_gridGrad`).

* `locSlow_of_grad`: `GridGrad F C_g → LocSlow F δ`;
* `taper_one_grad`: **`lem:taper`(1)** under (i)–(iv);
* `taper_two_second`: **`lem:taper`(2), second claim**: `⟨u_k,u_ℓ⟩ = ĉ(ℓ-k)/ĉ(0) + o(1)` for `|k-ℓ| ≤ R'`; here in the
  form `⟨Φa^l,Φa^k⟩/(‖Φa^k‖‖Φa^l‖) = ĉ(k-l)/ĉ(0) + o(1)` (`Pkl F h χ k l = ⟨Φa^l, Φa^k⟩`, i.e. the paper's claim with
  `k ↔ ℓ`), `o(1)` in the paper's sense: for every `η > 0` there are `ρ`, `h₀` with error `≤ η` for `h ≤ h₀`,
  `k, ℓ ∈ C_h^δ`, `|k| ≥ ρ`.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Hypothesis (ii) gives the local slow variation `LocSlow`. -/
theorem locSlow_of_grad {F : ℝ → E → ℝ} {β Cf c0 CI Cg δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) (hδ : 0 < δ) : LocSlow F δ :=
  locSlow_of_gridGrad hg (fun h hh hh1 => (hF.ratio h hh hh1).pos) hδ

/-- **`lem:taper`(1)** under hypotheses (i)–(iv) of `sec:taper`: for every `η > 0` there are `ρ`, `h₀ > 0` with
`|‖Φa^k‖² - (2π)^d‖χ‖₂²F_h(k)| ≤ η (2π)^d‖χ‖₂²F_h(k)` for `h ≤ h₀`, `k ∈ C_h^δ`, `|k| ≥ ρ`. -/
theorem taper_one_grad {F : ℝ → E → ℝ} {β Cf c0 CI Cg δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, ρ ≤ ‖k‖ →
      |Nk (F h) h χ k - (2 * π) ^ d * (∫ x, χ x ^ 2) * F h k| ≤
        η * ((2 * π) ^ d * (∫ x, χ x ^ 2) * F h k) :=
  taper_one hF (locSlow_of_grad hF hg hδ) hχ hne hδ hδ1

set_option maxHeartbeats 1000000 in
/-- **`lem:taper`(2), second claim**, under (i)–(iv): for every `R' ≥ 0` and `η > 0` there are `ρ` and `h₀ > 0` with
`|⟨Φa^l,Φa^k⟩/(‖Φa^k‖‖Φa^l‖) - ĉ(k-l)/ĉ(0)| ≤ η` for `h ≤ h₀`, `k, l ∈ C_h^δ`, `|k| ≥ ρ`, `|k-l| ≤ R'`. -/
theorem taper_two_second {F : ℝ → E → ℝ} {β Cf c0 CI Cg δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (R' : ℝ) (hR' : 0 ≤ R') :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, ∀ l ∈ Chd h δ, ρ ≤ ‖k‖ →
      ‖k - l‖ ≤ R' →
      ‖Pkl (F h) h χ k l / ((Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) : ℝ) : ℂ) -
        chat χ (k - l) / chat χ 0‖ ≤ η := by
  intro η hη
  have hslow := locSlow_of_grad hF hg hδ
  have hCf := hF.Cf_pos
  have hCI := hF.CI_nonneg
  have hβ := hF.beta_nonneg
  have hc0 := hF.c0_pos
  set I2 := ∫ x, χ x ^ 2
  set N0 := ∫ ζ, ‖chiHat χ ζ‖ ^ 2
  have hN0 : 0 < N0 := integral_norm_sq_chiHat_pos hχ hne
  have hN0e : N0 = (2 * π) ^ d * I2 := integral_norm_sq_chiHat hχ
  have hI2 : 0 < I2 := by
    have : 0 < (2 * π) ^ d := by positivity
    rw [hN0e] at hN0; exact pos_of_mul_pos_right hN0 this.le
  set η1 := min (1 / 2) (η / 4)
  have hη1 : 0 < η1 := lt_min (by norm_num) (by positivity)
  have hη1h : η1 ≤ 1 / 2 := min_le_left _ _
  have hη1q : η1 ≤ η / 4 := min_le_right _ _
  set η2 := η1 / 3
  have hη2 : 0 < η2 := by positivity
  obtain ⟨ρ1, h1, hh1, hone⟩ := taper_one hF hslow hχ hne hδ hδ1 η2 hη2
  obtain ⟨CT, hCT, htau⟩ := tauT_le hχ (2 * β) 1 zero_le_one
  set a := (1 + R') ^ (2 * β)
  have ha : 1 ≤ a := Real.one_le_rpow (by linarith) (by positivity)
  set D := 8 * (Cf + 1) * (1 + a) * (CT + 1) / (η1 * N0)
  have hD : 0 < D := by positivity
  set R := R' + D
  have hR : 0 ≤ R := by positivity
  obtain ⟨ρs, hs, hhs, hslowR⟩ := hslow R hR η2 hη2
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (2 * β + 1) (by positivity)
  obtain ⟨B, hB, hBb⟩ := chiHat_bdd hχ
  set hA := η1 * N0 * c0 / (2 * (CE * (2 * B + CE) * CI + 1))
  have hApos : 0 < hA := by positivity
  refine ⟨max (ρ1 + R') ρs, min (min 1 h1) (min hs (min hA (δ * π / (R + 1)))), by positivity, ?_⟩
  intro h hh hh0 k hk l hl hkρ hkl
  have hle1 : h ≤ 1 := hh0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle_1 : h ≤ h1 := hh0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle_s : h ≤ hs := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle_A : h ≤ hA := hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle_R : h ≤ δ * π / (R + 1) :=
    hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hRh : R ≤ δ * π / h := by
    rw [le_div_iff₀ hh]
    rw [le_div_iff₀ (by positivity)] at hle_R
    nlinarith [Real.pi_pos]
  have hFh := hF.ratio h hh hle1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hFk := hFh.pos k
  have hFl := hFh.pos l
  have hkρ1 : ρ1 + R' ≤ ‖k‖ := (le_max_left _ _).trans hkρ
  have hkρs : ρs ≤ ‖k‖ := (le_max_right _ _).trans hkρ
  have hlρ1 : ρ1 ≤ ‖l‖ := by
    have : ‖k‖ ≤ ‖l‖ + ‖k - l‖ := by
      calc ‖k‖ = ‖l + (k - l)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have e2pi : (2 * π) ^ d * I2 * F h k = N0 * F h k := by rw [hN0e]
  -- (K) and (L)
  have hK : |Nk (F h) h χ k - N0 * F h k| ≤ η1 * (N0 * F h k) := by
    have := hone h hh hle_1 k hk (by linarith)
    rw [e2pi] at this
    refine this.trans ?_
    gcongr; simp only [η2]; linarith
  have hslk : |F h l - F h k| ≤ η2 * F h k := by
    have := hslowR h hh hle_s k hk hkρs (l - k) (by rw [norm_sub_rev]; linarith)
    simpa using this
  have hL : |Nk (F h) h χ l - N0 * F h k| ≤ η1 * (N0 * F h k) := by
    have h1' := hone h hh hle_1 l hl hlρ1
    have e2l : (2 * π) ^ d * I2 * F h l = N0 * F h l := by rw [hN0e]
    rw [e2l] at h1'
    have hFl' : F h l ≤ (1 + η2) * F h k := by
      have := (abs_le.mp hslk).2; linarith
    have e : Nk (F h) h χ l - N0 * F h k = (Nk (F h) h χ l - N0 * F h l) + N0 * (F h l - F h k) := by ring
    rw [e]
    calc |(Nk (F h) h χ l - N0 * F h l) + N0 * (F h l - F h k)|
        ≤ |Nk (F h) h χ l - N0 * F h l| + |N0 * (F h l - F h k)| := abs_add_le _ _
      _ ≤ η2 * (N0 * F h l) + N0 * (η2 * F h k) := by
          rw [abs_mul, abs_of_pos hN0]; gcongr
      _ ≤ η2 * (N0 * ((1 + η2) * F h k)) + N0 * (η2 * F h k) := by gcongr
      _ ≤ η1 * (N0 * F h k) := by
          have : η2 ≤ 1 := by simp only [η2]; linarith
          have hNF : 0 < N0 * F h k := by positivity
          have e3 : η1 = 3 * η2 := by simp only [η2]; ring
          rw [e3]; nlinarith [mul_pos hη2 hNF]
  -- (P1) aliasing
  set Eb := CE * h ^ (2 * β + 1)
  have hEb0 : 0 ≤ Eb := by have := Real.rpow_nonneg hh.le (2 * β + 1); positivity
  have hEbCE : Eb ≤ CE := by
    have : h ^ (2 * β + 1) ≤ 1 := Real.rpow_le_one hh.le hle1 (by positivity)
    calc Eb ≤ CE * 1 := mul_le_mul_of_nonneg_left this hCE
      _ = CE := mul_one _
  have hEk : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ Eb :=
    fun ω hω => halias h hh hle1 ω k hω hk
  have hEl : ∀ ω ∈ Ch h, ‖gridFT h χ l ω - chiHat χ (ω - l)‖ ≤ Eb :=
    fun ω hω => halias h hh hle1 ω l hω hl
  have hP1 := norm_Pkl_sub_le hFh hχ hh hBb hEk hEl
  have hP1' : Eb * (2 * B + Eb) * ∫ ω in Ch h, F h ω ≤ η1 / 2 * (N0 * F h k) := by
    have hIF := hF.intC h hh hle1
    have hFk' : c0 * h ^ (2 * β) ≤ F h k := hF.lower h hh hle1 k hkC
    have hpow : h ^ (2 * β + 1) = h ^ (2 * β) * h := by rw [Real.rpow_add hh, Real.rpow_one]
    have hhb : 0 ≤ h ^ (2 * β) := Real.rpow_nonneg hh.le _
    have hint0 : 0 ≤ ∫ ω in Ch h, F h ω :=
      setIntegral_nonneg (measurableSet_Ch h) fun ω _ => (hFh.pos ω).le
    calc Eb * (2 * B + Eb) * ∫ ω in Ch h, F h ω ≤ Eb * (2 * B + CE) * CI := by gcongr
      _ = h ^ (2 * β) * (h * (CE * (2 * B + CE) * CI)) := by simp only [Eb]; rw [hpow]; ring
      _ ≤ h ^ (2 * β) * (hA * (CE * (2 * B + CE) * CI + 1)) := by
          apply mul_le_mul_of_nonneg_left _ hhb
          calc h * (CE * (2 * B + CE) * CI) ≤ h * (CE * (2 * B + CE) * CI + 1) := by nlinarith
            _ ≤ hA * (CE * (2 * B + CE) * CI + 1) := by gcongr
      _ = η1 / 2 * N0 * (c0 * h ^ (2 * β)) := by simp only [hA]; field_simp
      _ ≤ η1 / 2 * N0 * F h k := by gcongr
      _ = η1 / 2 * (N0 * F h k) := by ring
  -- (P2) slow variation on `B(k,R)`
  have hball : ∀ ω, ‖ω - k‖ ≤ R → ω ∈ Ch h := fun ω hω => mem_Ch_of_norm_sub_le hk (hω.trans hRh)
  have hε : ∀ ζ : E, ‖ζ‖ ≤ R → |F h (ζ + k) - F h k| ≤ η2 * F h k :=
    fun ζ hζ => hslowR h hh hle_s k hk hkρs ζ hζ
  have hP2 := qinner_set_sub_le hFh (chiHat_rapid hχ) (chiHat_continuous hχ) k l (measurableSet_Ch h) hR hball hε
  rw [integral_conj_chiHat_shift hχ] at hP2
  have hkl' : ‖k - l‖ ≤ R := by simp only [R]; linarith
  have htail : (Cf + 1) * ((tauT χ (2 * β) R + (1 + ‖k - l‖) ^ (2 * β) * tauT χ (2 * β) (R - ‖k - l‖)) / 2) ≤
      η1 * N0 / 8 := by
    have hRl : D ≤ R - ‖k - l‖ := by simp only [R]; linarith
    have t1 : tauT χ (2 * β) R ≤ (CT + 1) / D := by
      refine (htau R hR).trans ?_
      calc CT * (1 + R) ^ (-(1 : ℝ)) ≤ CT * (1 / R) :=
            mul_le_mul_of_nonneg_left (one_add_rpow_neg_one_le (by positivity)) hCT
        _ ≤ (CT + 1) / D := by
            rw [mul_one_div]
            apply div_le_div₀ (by positivity) (by linarith) hD (by simp only [R]; linarith)
    have t2 : tauT χ (2 * β) (R - ‖k - l‖) ≤ (CT + 1) / D := by
      have h0 : 0 < R - ‖k - l‖ := lt_of_lt_of_le hD hRl
      refine (htau _ h0.le).trans ?_
      calc CT * (1 + (R - ‖k - l‖)) ^ (-(1 : ℝ)) ≤ CT * (1 / (R - ‖k - l‖)) :=
            mul_le_mul_of_nonneg_left (one_add_rpow_neg_one_le h0) hCT
        _ ≤ (CT + 1) / D := by
            rw [mul_one_div]
            exact div_le_div₀ (by positivity) (by linarith) hD hRl
    have hpa : (1 + ‖k - l‖) ^ (2 * β) ≤ a :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have hτ0 := tauT_nonneg χ (2 * β) (R - ‖k - l‖)
    have hτ0' := tauT_nonneg χ (2 * β) R
    calc (Cf + 1) * ((tauT χ (2 * β) R + (1 + ‖k - l‖) ^ (2 * β) * tauT χ (2 * β) (R - ‖k - l‖)) / 2)
        ≤ (Cf + 1) * (((CT + 1) / D + a * ((CT + 1) / D)) / 2) := by gcongr
      _ ≤ (Cf + 1) * ((1 + a) * ((CT + 1) / D)) := by
          gcongr; have : 0 ≤ (CT + 1) / D := by positivity
          nlinarith
      _ = η1 * N0 / 8 := by simp only [D]; field_simp
  have hP2' : ‖(∫ ω in Ch h, ((F h ω : ℝ) : ℂ) * ((starRingEnd ℂ) (chiHat χ (ω - k)) * chiHat χ (ω - l))) -
      ((F h k : ℝ) : ℂ) * (((2 * π) ^ d : ℝ) * chat χ (k - l))‖ ≤ (η1 / 3 + η1 / 8) * (N0 * F h k) := by
    refine hP2.trans ?_
    have : η2 * N0 = η1 / 3 * N0 := rfl
    have hh2 : F h k * ((Cf + 1) * ((tauT χ (2 * β) R + (1 + ‖k - l‖) ^ (2 * β) *
        tauT χ (2 * β) (R - ‖k - l‖)) / 2)) ≤ F h k * (η1 * N0 / 8) := by gcongr
    calc F h k * (η2 * N0 + (Cf + 1) * ((tauT χ (2 * β) R + (1 + ‖k - l‖) ^ (2 * β) *
          tauT χ (2 * β) (R - ‖k - l‖)) / 2))
        = F h k * (η2 * N0) + F h k * ((Cf + 1) * ((tauT χ (2 * β) R + (1 + ‖k - l‖) ^ (2 * β) *
          tauT χ (2 * β) (R - ‖k - l‖)) / 2)) := by ring
      _ ≤ F h k * (η2 * N0) + F h k * (η1 * N0 / 8) := by linarith
      _ = (η1 / 3 + η1 / 8) * (N0 * F h k) := by simp only [η2]; ring
  -- (P) combined, and the target `b A₀`
  set b := chat χ (k - l) / chat χ 0
  have hc0' : chat χ 0 = ((I2 : ℝ) : ℂ) := chat_zero χ
  have hbA : b * (((N0 * F h k : ℝ)) : ℂ) = ((F h k : ℝ) : ℂ) * (((2 * π) ^ d : ℝ) * chat χ (k - l)) := by
    simp only [b, hc0', hN0e]
    have : ((I2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hI2.ne'
    field_simp
    push_cast; ring
  have hP : ‖Pkl (F h) h χ k l - b * (((N0 * F h k : ℝ)) : ℂ)‖ ≤ η1 * (N0 * F h k) := by
    rw [hbA]
    have e : Pkl (F h) h χ k l - ((F h k : ℝ) : ℂ) * (((2 * π) ^ d : ℝ) * chat χ (k - l)) =
        (Pkl (F h) h χ k l - ∫ ω in Ch h, ((F h ω : ℝ) : ℂ) * ((starRingEnd ℂ) (chiHat χ (ω - k)) *
          chiHat χ (ω - l))) +
        ((∫ ω in Ch h, ((F h ω : ℝ) : ℂ) * ((starRingEnd ℂ) (chiHat χ (ω - k)) * chiHat χ (ω - l))) -
          ((F h k : ℝ) : ℂ) * (((2 * π) ^ d : ℝ) * chat χ (k - l))) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have hNF : 0 < N0 * F h k := by positivity
    nlinarith
  have hb : ‖b‖ ≤ 1 := by
    simp only [b, norm_div, hc0', Complex.norm_real, Real.norm_of_nonneg hI2.le]
    rw [div_le_one hI2]; exact norm_chat_le χ _
  have hfin := norm_div_sqrt_sub_le (A0 := N0 * F h k) (by positivity) hη1.le hη1h hK hL hP hb
  linarith

end GaussianLean.TaperGrid

/-! ### `lem:taper` (3) -/

namespace GaussianLean.TaperGrid
open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`lem:taper`(3)**, under (i)–(iv), for `χ` supported in a cube `Q` of side `L` and `Λ = (2π/L)ℤ^d`
(`lat L n = (2π/L)n`): for every `η > 0` there are `ρ`, `h₀ > 0` such that for `h ≤ h₀`, every `k = lat L n₀ ∈ C_h^δ`
with `|k| ≥ ρ` and every finite set `S` of lattice points in `C_h^δ` (e.g. `S = K`),
`∑_{ℓ∈S} |⟨u_k,u_ℓ⟩|² ≤ L^d ∫χ⁴/(∫χ²)² + η`, with `|⟨u_k,u_ℓ⟩| = |⟨Φa^ℓ,Φa^k⟩|/(‖Φa^k‖‖Φa^ℓ‖)`. -/
theorem taper_three {F : ℝ → E → ℝ} {β Cf c0 CI Cg δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hg : GridGrad F Cg) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ n0 : Fin d → ℤ, lat L n0 ∈ Chd h δ →
      ρ ≤ ‖lat L n0‖ → ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, lat L n ∈ Chd h δ) →
      ∑ n ∈ S, (‖Pkl (F h) h χ (lat L n0) (lat L n)‖ /
          Real.sqrt (Nk (F h) h χ (lat L n0) * Nk (F h) h χ (lat L n))) ^ 2 ≤
        L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 + η := by
  intro η hη
  have hcχ : Continuous χ := hχ.smooth.continuous
  obtain ⟨Bχ, hBχ⟩ := hcχ.bounded_above_of_compact_support hχ.compact
  have hBχ' : ∀ x, |χ x| ≤ Bχ := fun x => by simpa [Real.norm_eq_abs] using hBχ x
  set I2 := ∫ x, χ x ^ 2
  set I4 := ∫ x, χ x ^ 4
  have hI2 : 0 < I2 := by
    have hN0 := integral_norm_sq_chiHat_pos hχ hne
    rw [integral_norm_sq_chiHat hχ] at hN0
    exact pos_of_mul_pos_right hN0 (by positivity)
  have hI4 : 0 ≤ I4 := integral_nonneg fun x => by positivity
  set M : ℝ := (d : ℝ) + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨C2, hC2, h2, hh2, htwo⟩ := taper_two hF hχ hne hδ hδ1 M hM
  obtain ⟨Cs, hCs, hsep⟩ := lattice_sep_sum (d := d) (M := 2 * M - 1) (by simp only [M]; linarith)
  set aL := 2 * π / L
  have haL : 0 < aL := by positivity
  set Ctail := 2 * C2 ^ 2 * (Cs * aL ^ (-(2 * M - 1)))
  have hCtail : 0 ≤ Ctail := by positivity
  set R' := 3 * Ctail / η
  have hR' : 0 ≤ R' := by positivity
  set Q := (R' * L / π + 1) ^ d
  have hQ : 0 ≤ Q := by positivity
  set η3 := min 1 (η / (9 * (Q + 1)))
  have hη3 : 0 < η3 := lt_min one_pos (by positivity)
  have hη31 : η3 ≤ 1 := min_le_left _ _
  have hη3Q : 3 * η3 * Q ≤ η / 3 := by
    have : η3 ≤ η / (9 * (Q + 1)) := min_le_right _ _
    have h9 : 0 < 9 * (Q + 1) := by positivity
    rw [le_div_iff₀ h9] at this
    nlinarith
  obtain ⟨ρ, h3, hh3, hsec⟩ := taper_two_second hF hg hχ hne hδ hδ1 R' hR' η3 hη3
  set hB := η / (6 * C2 ^ 2 * (L + 1) ^ d + 1)
  have hBpos : 0 < hB := by positivity
  refine ⟨ρ, min (min 1 h2) (min h3 hB), by positivity, ?_⟩
  intro h hh hh0 n0 hk hkρ S hS
  have hle1 : h ≤ 1 := hh0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : h ≤ h2 := hh0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : h ≤ h3 := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleB : h ≤ hB := hh0.trans ((min_le_right _ _).trans (min_le_right _ _))
  set k := lat L n0
  set x : (Fin d → ℤ) → ℝ := fun n =>
    ‖Pkl (F h) h χ k (lat L n)‖ / Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ (lat L n))
  have hx0 : ∀ n, 0 ≤ x n := fun n => by positivity
  have hdiff : ∀ n, k - lat L n = lat L (n0 - n) := fun n => (lat_sub L n n0).symm
  -- split near / far
  set Sn := S.filter fun n => ‖k - lat L n‖ ≤ R'
  set Sf := S.filter fun n => ¬ ‖k - lat L n‖ ≤ R'
  have hsplit : ∑ n ∈ S, x n ^ 2 = ∑ n ∈ Sn, x n ^ 2 + ∑ n ∈ Sf, x n ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hinj : ∀ T : Finset (Fin d → ℤ), Set.InjOn (fun n => n0 - n) (T : Set (Fin d → ℤ)) :=
    fun T x _ y _ hxy => sub_right_injective hxy
  -- near part
  have hnear_pt : ∀ n ∈ Sn, x n ^ 2 ≤ ‖chat χ (lat L (n0 - n))‖ ^ 2 / I2 ^ 2 + 3 * η3 := by
    intro n hn
    obtain ⟨hnS, hnR⟩ := Finset.mem_filter.mp hn
    have hs := hsec h hh hle3 k hk (lat L n) (hS n hnS) hkρ hnR
    set s := Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ (lat L n))
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hxe : x n = ‖Pkl (F h) h χ k (lat L n) / ((s : ℝ) : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs0]
    set b := chat χ (k - lat L n) / chat χ 0
    have hb : ‖b‖ = ‖chat χ (lat L (n0 - n))‖ / I2 := by
      simp only [b, norm_div, chat_zero, Complex.norm_real, hdiff]
      rw [Real.norm_of_nonneg hI2.le]
    have hb1 : ‖b‖ ≤ 1 := by
      rw [hb, div_le_one hI2]; exact norm_chat_le χ _
    have hxb : x n ≤ ‖b‖ + η3 := by
      rw [hxe]
      have := norm_le_norm_add_norm_sub' (Pkl (F h) h χ k (lat L n) / ((s : ℝ) : ℂ)) b
      linarith
    have hb0 := norm_nonneg b
    calc x n ^ 2 ≤ (‖b‖ + η3) ^ 2 := pow_le_pow_left₀ (hx0 n) hxb 2
      _ ≤ ‖b‖ ^ 2 + 3 * η3 := by nlinarith
      _ = _ := by rw [hb, div_pow]
  have hnear : ∑ n ∈ Sn, x n ^ 2 ≤ L ^ d * I4 / I2 ^ 2 + η / 3 := by
    have hcard : (Sn.card : ℝ) ≤ Q := by
      rw [← Finset.card_image_of_injOn (hinj Sn)]
      refine card_lat_le_of_norm_le hL hR' fun m hm => ?_
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      rw [← hdiff]; exact (Finset.mem_filter.mp hn).2
    have hbes : ∑ n ∈ Sn, ‖chat χ (lat L (n0 - n))‖ ^ 2 ≤ L ^ d * I4 := by
      rw [← Finset.sum_image (f := fun m => ‖chat χ (lat L m)‖ ^ 2) (hinj Sn)]
      exact taper_bessel a hL hcχ hBχ' hsupp _
    calc ∑ n ∈ Sn, x n ^ 2 ≤ ∑ n ∈ Sn, (‖chat χ (lat L (n0 - n))‖ ^ 2 / I2 ^ 2 + 3 * η3) :=
          Finset.sum_le_sum hnear_pt
      _ = (∑ n ∈ Sn, ‖chat χ (lat L (n0 - n))‖ ^ 2) / I2 ^ 2 + Sn.card * (3 * η3) := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
      _ ≤ L ^ d * I4 / I2 ^ 2 + Q * (3 * η3) := by gcongr
      _ ≤ L ^ d * I4 / I2 ^ 2 + η / 3 := by linarith
  -- far part
  have hfar_pt : ∀ n ∈ Sf, x n ^ 2 ≤
      2 * C2 ^ 2 * ((1 + R') ^ (-(1 : ℝ)) * (1 + ‖lat L (n0 - n)‖) ^ (-(2 * M - 1))) +
        2 * C2 ^ 2 * h ^ (2 * M) := by
    intro n hn
    obtain ⟨hnS, hnR⟩ := Finset.mem_filter.mp hn
    push Not at hnR
    have ht := htwo h hh hle2 k hk (lat L n) (hS n hnS)
    rw [hdiff] at ht hnR
    set y := 1 + ‖lat L (n0 - n)‖
    have hy : 1 + R' < y := by simp only [y]; linarith
    have hy0 : 0 < y := by linarith
    have hxt : x n ≤ C2 * y ^ (-M) + C2 * h ^ M := ht
    have hyM : 0 ≤ y ^ (-M) := (Real.rpow_pos_of_pos hy0 _).le
    have hhM : 0 ≤ h ^ M := Real.rpow_nonneg hh.le _
    have hsq : x n ^ 2 ≤ 2 * C2 ^ 2 * (y ^ (-M)) ^ 2 + 2 * C2 ^ 2 * (h ^ M) ^ 2 := by
      have := pow_le_pow_left₀ (hx0 n) hxt 2
      nlinarith [sq_nonneg (C2 * y ^ (-M) - C2 * h ^ M)]
    have e1 : (y ^ (-M)) ^ 2 = y ^ (-(1 : ℝ)) * y ^ (-(2 * M - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, ← Real.rpow_add hy0]; congr 1; push_cast; ring
    have e2 : (h ^ M) ^ 2 = h ^ (2 * M) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
    have hyy : y ^ (-(1 : ℝ)) ≤ (1 + R') ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hy.le (by norm_num)
    rw [e1, e2] at hsq
    have : 0 ≤ y ^ (-(2 * M - 1)) := (Real.rpow_pos_of_pos hy0 _).le
    calc x n ^ 2 ≤ 2 * C2 ^ 2 * (y ^ (-(1 : ℝ)) * y ^ (-(2 * M - 1))) + 2 * C2 ^ 2 * h ^ (2 * M) := hsq
      _ ≤ _ := by gcongr
  have hfar : ∑ n ∈ Sf, x n ^ 2 ≤ η / 3 + η / 3 := by
    have hlat : ∑ n ∈ Sf, (1 + ‖lat L (n0 - n)‖) ^ (-(2 * M - 1)) ≤ Cs * aL ^ (-(2 * M - 1)) := by
      rw [← Finset.sum_image (f := fun m => (1 + ‖lat L m‖) ^ (-(2 * M - 1))) (hinj Sf)]
      have h0 : (0 : Fin d → ℤ) ∉ Sf.image (fun n => n0 - n) := by
        intro hm
        obtain ⟨n, hn, hn0⟩ := Finset.mem_image.mp hm
        have := (Finset.mem_filter.mp hn).2
        rw [hdiff, hn0] at this
        apply this
        have : lat L (0 : Fin d → ℤ) = 0 := by ext i; simp [lat]
        rw [this, norm_zero]; exact hR'
      have := hsep aL haL _ h0
      simpa only [lat_eq] using this
    have hcardS : (S.card : ℝ) ≤ (L / h + 1) ^ d :=
      card_lat_le_of_mem_Ch hL hh fun n hn => Chd_subset_Ch hh hδ.le (hS n hn)
    have hcardSf : (Sf.card : ℝ) ≤ (L / h + 1) ^ d :=
      le_trans (by exact_mod_cast Finset.card_filter_le S _) hcardS
    have hpart1 : 2 * C2 ^ 2 * ((1 + R') ^ (-(1 : ℝ)) * (Cs * aL ^ (-(2 * M - 1)))) ≤ η / 3 := by
      have hR1 : (1 + R') ^ (-(1 : ℝ)) ≤ 1 / R' ∨ R' = 0 := by
        rcases hR'.lt_or_eq with hp | hp
        · exact Or.inl (one_add_rpow_neg_one_le hp)
        · exact Or.inr hp.symm
      rcases hR1 with hR1 | hR1
      · calc 2 * C2 ^ 2 * ((1 + R') ^ (-(1 : ℝ)) * (Cs * aL ^ (-(2 * M - 1))))
            = (1 + R') ^ (-(1 : ℝ)) * Ctail := by simp only [Ctail]; ring
          _ ≤ 1 / R' * Ctail := by gcongr
          _ ≤ η / 3 := by
              rcases hCtail.lt_or_eq with hc | hc
              · simp only [R']; field_simp; rfl
              · rw [← hc]; simp; positivity
      · -- `R' = 0` forces `Ctail = 0`
        have hc : Ctail = 0 := by
          have : 3 * Ctail / η = 0 := hR1
          rcases div_eq_zero_iff.mp this with h' | h'
          · linarith
          · linarith
        calc 2 * C2 ^ 2 * ((1 + R') ^ (-(1 : ℝ)) * (Cs * aL ^ (-(2 * M - 1))))
            = (1 + R') ^ (-(1 : ℝ)) * Ctail := by simp only [Ctail]; ring
          _ = 0 := by rw [hc, mul_zero]
          _ ≤ η / 3 := by positivity
    have hpart2 : (Sf.card : ℝ) * (2 * C2 ^ 2 * h ^ (2 * M)) ≤ η / 3 := by
      have e : h ^ (2 * M) = h ^ (d + 2) * h ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hh]; congr 1; simp only [M]; push_cast; ring
      have hhd : 0 < h ^ d := by positivity
      have hc1 : (L / h + 1) ^ d * h ^ d = (L + h) ^ d := by
        rw [← mul_pow]; congr 1; field_simp
      have hLh : (L + h) ^ d ≤ (L + 1) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
      have hhd2 : h ^ (d + 2) ≤ h := by
        calc h ^ (d + 2) = h * h ^ (d + 1) := by ring
          _ ≤ h * 1 := by gcongr; exact pow_le_one₀ hh.le hle1
          _ = h := mul_one h
      calc (Sf.card : ℝ) * (2 * C2 ^ 2 * h ^ (2 * M))
          ≤ (L / h + 1) ^ d * (2 * C2 ^ 2 * (h ^ (d + 2) * h ^ d)) := by rw [e]; gcongr
        _ = 2 * C2 ^ 2 * h ^ (d + 2) * ((L / h + 1) ^ d * h ^ d) := by ring
        _ ≤ 2 * C2 ^ 2 * h * (L + 1) ^ d := by rw [hc1]; gcongr
        _ ≤ η / 3 := by
            have : h * (6 * C2 ^ 2 * (L + 1) ^ d + 1) ≤ η := by
              rw [le_div_iff₀ (by positivity)] at hleB; linarith
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ L + 1 by linarith) d]
    calc ∑ n ∈ Sf, x n ^ 2
        ≤ ∑ n ∈ Sf, (2 * C2 ^ 2 * ((1 + R') ^ (-(1 : ℝ)) * (1 + ‖lat L (n0 - n)‖) ^ (-(2 * M - 1))) +
            2 * C2 ^ 2 * h ^ (2 * M)) := Finset.sum_le_sum hfar_pt
      _ = 2 * C2 ^ 2 * ((1 + R') ^ (-(1 : ℝ)) * ∑ n ∈ Sf, (1 + ‖lat L (n0 - n)‖) ^ (-(2 * M - 1))) +
            Sf.card * (2 * C2 ^ 2 * h ^ (2 * M)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * C2 ^ 2 * ((1 + R') ^ (-(1 : ℝ)) * (Cs * aL ^ (-(2 * M - 1)))) +
            Sf.card * (2 * C2 ^ 2 * h ^ (2 * M)) := by
          have : 0 ≤ (1 + R') ^ (-(1 : ℝ)) := (Real.rpow_pos_of_pos (by linarith) _).le
          gcongr
      _ ≤ η / 3 + η / 3 := add_le_add hpart1 hpart2
  show ∑ n ∈ S, x n ^ 2 ≤ _
  rw [hsplit]
  have : L ^ d * I4 / I2 ^ 2 = L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 := rfl
  linarith

end GaussianLean.TaperGrid
