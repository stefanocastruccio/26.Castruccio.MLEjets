import MLEJets.GridTaper.TaperGrad
/-!
# `lem:taper`(2), second claim, from the local slow variation alone

`taper_two_second` (`TaperGrad`) assumes the gradient bound `GridGrad` and uses it only through the local slow
variation `LocSlow` (`locSlow_of_grad`). `taper_two_second_loc` is the same statement and proof with `LocSlow` as the
hypothesis, for folded densities that are not differentiable (e.g. the companion paper's Assumption `ass:B`, whose
direction functions are only continuous).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean.TaperGrid

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace

set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- **`lem:taper`(2), second claim, under `LocSlow`**: `⟨Φa^l,Φa^k⟩/(‖Φa^k‖‖Φa^l‖) = ĉ(k-l)/ĉ(0) + o(1)`
for `|k - l| ≤ R'`. -/
theorem taper_two_second_loc {F : ℝ → E → ℝ} {β Cf c0 CI δ : ℝ} (hF : GridHyp F β Cf c0 CI)
    (hii : LocSlow F δ) {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (R' : ℝ) (hR' : 0 ≤ R') :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h0 > 0, ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ, ∀ l ∈ Chd h δ, ρ ≤ ‖k‖ →
      ‖k - l‖ ≤ R' →
      ‖Pkl (F h) h χ k l / ((Real.sqrt (Nk (F h) h χ k * Nk (F h) h χ l) : ℝ) : ℂ) -
        chat χ (k - l) / chat χ 0‖ ≤ η := by
  intro η hη
  have hslow := hii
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
