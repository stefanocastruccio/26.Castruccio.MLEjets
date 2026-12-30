import GaussianLean.Tapers.SpectralCross

/-!
# `gd-lem:taperc`(2), second claim: normalized Gram entries of tapered exponentials

For `f` with Assumption `ass:tr-density`(i) (`DensityRatio`) and (ii) (`SlowVar`), a nonzero real taper `χ`,
`q_k = 𝓕χ(· - k)` and `ũ_k = q_k/‖q_k‖` in `L²(f)`:

* `SlowVar.local`: (ii) in the form used in the proofs: for every `R`, `ε > 0` there is `ρ` with
  `|f(k+ζ) - f(k)| ≤ ε f(k)` for `|k| ≥ ρ`, `|ζ| ≤ R`;
* `integral_conj_angFT_shift`: `∫ conj(q_0(ζ)) q_0(ζ + k - l) dζ = (2π)^d ĉ(l-k)`;
* `qinner_asymp`: **`gd-lem:taperc`(2), second claim**: `⟨ũ_l, ũ_k⟩ = ĉ(l-k)/ĉ(0) + o(1)` uniformly in `|k - l| ≤ R'`
  as `|k| → ∞` (`qinner f F k l = ∫ f conj(q_k) q_l = ⟨q_l, q_k⟩` in the paper's convention).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Assumption (ii) in local form: `|f(k+ζ) - f(k)| ≤ ε f(k)` for `|k| ≥ ρ`, `|ζ| ≤ R`. -/
theorem SlowVar.local {f : V → ℝ} (hpos : ∀ ω, 0 < f ω) (hii : SlowVar f) (R : ℝ) (hR : 0 ≤ R) (ε : ℝ)
    (hε : 0 < ε) : ∃ ρ : ℝ, ∀ k : V, ρ ≤ ‖k‖ → ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ ε * f k := by
  set η' := min 1 (ε / 2)
  have hη'0 : 0 < η' := lt_min one_pos (by positivity)
  have hη'1 : η' ≤ 1 := min_le_left _ _
  have hη'2 : η' ≤ ε / 2 := min_le_right _ _
  obtain ⟨ρ₀, hρ₀⟩ := hii R η' hη'0
  refine ⟨ρ₀ + R, fun k hk ζ hζ => ?_⟩
  have hfk := hpos k
  have h1 : f k ≤ (1 + η') * f (k + ζ) := hρ₀ k ζ (by linarith) hζ
  have h2 : f (k + ζ) ≤ (1 + η') * f (k + ζ + -ζ) := by
    refine hρ₀ (k + ζ) (-ζ) ?_ (by rwa [norm_neg])
    have : ‖k‖ ≤ ‖k + ζ‖ + ‖ζ‖ := by
      calc ‖k‖ = ‖(k + ζ) - ζ‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖k + ζ‖ + ‖ζ‖ := norm_sub_le _ _
    linarith
  rw [add_neg_cancel_right] at h2
  rw [add_comm ζ k]
  have hfz := (hpos (k + ζ)).le
  rw [abs_le]; constructor <;> nlinarith

/-- `∫ conj(𝓕χ(ζ)) 𝓕χ(ζ + (k - l)) dζ = (2π)^d ĉ(l - k)`. -/
theorem integral_conj_angFT_shift {χ : V → ℝ} (hχ : IsTaper χ) (k l : V) :
    ∫ ζ, (starRingEnd ℂ) (angFT (cplx χ) ζ) * angFT (cplx χ) (ζ + (k - l)) =
      ((2 * Real.pi) ^ Module.finrank ℝ V : ℝ) * chat χ (l - k) := by
  rw [← integral_conj_q_mul_q hχ k l,
    ← integral_sub_right_eq_self (fun ζ => (starRingEnd ℂ) (angFT (cplx χ) ζ) * angFT (cplx χ) (ζ + (k - l))) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [sub_add_sub_cancel]

lemma chat_zero' (χ : V → ℝ) : chat χ 0 = ((∫ x, χ x ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold chat; congr 1; ext x; simp

set_option maxHeartbeats 1000000 in
/-- **`gd-lem:taperc`(2), second claim**: under Assumption `ass:tr-density`(i)–(ii), for every `R' ≥ 0` and `η > 0` there
is `ρ` with `|⟨q_l,q_k⟩/(‖q_k‖‖q_l‖) - ĉ(l-k)/ĉ(0)| ≤ η` for `|k| ≥ ρ`, `|k - l| ≤ R'`. -/
theorem qinner_asymp {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) (hii : SlowVar f)
    {χ : V → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (R' : ℝ) (hR' : 0 ≤ R') :
    ∀ η > 0, ∃ ρ : ℝ, ∀ k l : V, ρ ≤ ‖k‖ → ‖k - l‖ ≤ R' →
      ‖qinner f (angFT (cplx χ)) k l /
          ((Real.sqrt (qnorm f (angFT (cplx χ)) k * qnorm f (angFT (cplx χ)) l) : ℝ) : ℂ) -
        chat χ (l - k) / chat χ 0‖ ≤ η := by
  intro η hη
  set G := angFT (cplx χ)
  have hG := hχ.cplx.rapidDecay
  have hc := hχ.cplx.continuous_angFT
  have hCf := hf.one_le_Cf
  have hMf := hf.Mf_nonneg
  set n := Module.finrank ℝ V
  set I2 := ∫ x, χ x ^ 2
  have hI2e : ∫ x, ‖cplx χ x‖ ^ 2 = I2 := by
    congr 1; ext x; simp [cplx, sq_abs]
  set N0 := ∫ ζ, ‖G ζ‖ ^ 2
  have hN0e : N0 = (2 * Real.pi) ^ n * I2 := by rw [← hI2e]; exact integral_norm_sq_angFT hχ.cplx
  have hne' : ∃ x, cplx χ x ≠ 0 := by
    obtain ⟨x, hx⟩ := hne; exact ⟨x, by simpa [cplx] using hx⟩
  have hI2 : 0 < I2 := by
    obtain ⟨x, hx⟩ := hne
    have hc2 : Continuous fun x => χ x ^ 2 := hχ.smooth.continuous.pow 2
    have hint : Integrable fun x => χ x ^ 2 :=
      hc2.integrable_of_hasCompactSupport (hχ.compact.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
    refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hint).2 ?_
    have hopen : IsOpen (Function.support fun x => χ x ^ 2) := hc2.isOpen_support
    have hmem : x ∈ Function.support fun x => χ x ^ 2 := by simpa using hx
    exact hopen.measure_pos volume ⟨x, hmem⟩
  have hN0 : 0 < N0 := by rw [hN0e]; positivity
  set η1 := min (1 / 2) (η / 4)
  have hη1 : 0 < η1 := lt_min (by norm_num) (by positivity)
  have hη1h : η1 ≤ 1 / 2 := min_le_left _ _
  have hη1q : η1 ≤ η / 4 := min_le_right _ _
  set η2 := η1 / 3
  have hη2 : 0 < η2 := by positivity
  obtain ⟨ρ1, hone⟩ := qnorm_asymp hf hii hχ.cplx hne' η2 hη2
  obtain ⟨CT, hCT, htau⟩ := hG.tail_le hc Mf 1 zero_le_one
  set a := (1 + R') ^ Mf
  have ha : 1 ≤ a := Real.one_le_rpow (by linarith) hMf
  set D := 8 * (Cf + 1) * (1 + a) * (CT + 1) / (η1 * N0)
  have hD : 0 < D := by positivity
  set R := R' + D
  have hR : 0 ≤ R := by positivity
  obtain ⟨ρs, hslow⟩ := SlowVar.local hf.pos hii R hR η2 hη2
  refine ⟨max (ρ1 + R') ρs, fun k l hkρ hkl => ?_⟩
  have hfk := hf.pos k
  have hkρs : ρs ≤ ‖k‖ := (le_max_right _ _).trans hkρ
  have hlρ1 : ρ1 ≤ ‖l‖ := by
    have : ‖k‖ ≤ ‖l‖ + ‖k - l‖ := by
      calc ‖k‖ = ‖l + (k - l)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have := (le_max_left _ _).trans hkρ
    linarith
  have e2pi : ∀ x, (2 * Real.pi) ^ n * (∫ x, ‖cplx χ x‖ ^ 2) * f x = N0 * f x := by
    intro x; rw [hI2e, hN0e]
  have hK : |qnorm f G k - N0 * f k| ≤ η1 * (N0 * f k) := by
    have := hone k (by have := (le_max_left _ _).trans hkρ; linarith)
    rw [e2pi] at this
    refine this.trans ?_
    gcongr; simp only [η2]; linarith
  have hslk : |f l - f k| ≤ η2 * f k := by
    have := hslow k hkρs (l - k) (by rw [norm_sub_rev]; simp only [R]; linarith)
    simpa using this
  have hL : |qnorm f G l - N0 * f k| ≤ η1 * (N0 * f k) := by
    have h1' := hone l hlρ1
    rw [e2pi] at h1'
    have hFl' : f l ≤ (1 + η2) * f k := by
      have := (abs_le.mp hslk).2; linarith
    have e : qnorm f G l - N0 * f k = (qnorm f G l - N0 * f l) + N0 * (f l - f k) := by ring
    rw [e]
    calc |(qnorm f G l - N0 * f l) + N0 * (f l - f k)|
        ≤ |qnorm f G l - N0 * f l| + |N0 * (f l - f k)| := abs_add_le _ _
      _ ≤ η2 * (N0 * f l) + N0 * (η2 * f k) := by
          rw [abs_mul, abs_of_pos hN0]; gcongr
      _ ≤ η2 * (N0 * ((1 + η2) * f k)) + N0 * (η2 * f k) := by gcongr
      _ ≤ η1 * (N0 * f k) := by
          have : η2 ≤ 1 := by simp only [η2]; linarith
          have hNF : 0 < N0 * f k := by positivity
          have e3 : η1 = 3 * η2 := by simp only [η2]; ring
          rw [e3]; nlinarith [mul_pos hη2 hNF]
  -- the cross term
  have hP2 := qinner_set_sub_le hf hG hc k l MeasurableSet.univ hR (fun ω _ => Set.mem_univ ω)
    (hslow k hkρs)
  rw [setIntegral_univ, integral_conj_angFT_shift hχ] at hP2
  have hkl' : ‖k - l‖ ≤ R := by simp only [R]; linarith
  set T : ℝ → ℝ := fun r => ∫ ζ in {ζ : V | r < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ ^ 2
  have hT0 : ∀ r, 0 ≤ T r := fun r => setIntegral_nonneg (measurableSet_lt measurable_const measurable_norm)
    fun ζ _ => by have := one_add_norm_pos ζ; positivity
  have htail : (Cf + 1) * ((T R + (1 + ‖k - l‖) ^ Mf * T (R - ‖k - l‖)) / 2) ≤ η1 * N0 / 8 := by
    have hRl : D ≤ R - ‖k - l‖ := by simp only [R]; linarith
    have tb : ∀ r, D ≤ r → T r ≤ (CT + 1) / D := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hD hr
      refine (htau r hr0.le).trans ?_
      have h1 : (1 + r) ^ (-(1 : ℝ)) ≤ 1 / r := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ hr0 (by linarith)
      calc CT * (1 + r) ^ (-(1 : ℝ)) ≤ CT * (1 / r) := mul_le_mul_of_nonneg_left h1 hCT
        _ ≤ (CT + 1) / D := by
            rw [mul_one_div]; exact div_le_div₀ (by positivity) (by linarith) hD hr
    have t1 := tb R (by simp only [R]; linarith)
    have t2 := tb _ hRl
    have hpa : (1 + ‖k - l‖) ^ Mf ≤ a := Real.rpow_le_rpow (by positivity) (by linarith) hMf
    have := hT0 (R - ‖k - l‖)
    calc (Cf + 1) * ((T R + (1 + ‖k - l‖) ^ Mf * T (R - ‖k - l‖)) / 2)
        ≤ (Cf + 1) * (((CT + 1) / D + a * ((CT + 1) / D)) / 2) := by gcongr
      _ ≤ (Cf + 1) * ((1 + a) * ((CT + 1) / D)) := by
          gcongr; have : 0 ≤ (CT + 1) / D := by positivity
          nlinarith
      _ = η1 * N0 / 8 := by simp only [D]; field_simp
  set b := chat χ (l - k) / chat χ 0
  have hc0' : chat χ 0 = ((I2 : ℝ) : ℂ) := chat_zero' χ
  have hbA : b * (((N0 * f k : ℝ)) : ℂ) = ((f k : ℝ) : ℂ) * (((2 * Real.pi) ^ n : ℝ) * chat χ (l - k)) := by
    simp only [b, hc0', hN0e]
    have : ((I2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hI2.ne'
    field_simp
    push_cast; ring
  have hP : ‖qinner f G k l - b * (((N0 * f k : ℝ)) : ℂ)‖ ≤ η1 * (N0 * f k) := by
    rw [hbA]
    refine (show qinner f G k l = ∫ ω, ((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (G (ω - k)) * G (ω - l)) from rfl) ▸ ?_
    refine hP2.trans ?_
    have hh2 : f k * ((Cf + 1) * ((T R + (1 + ‖k - l‖) ^ Mf * T (R - ‖k - l‖)) / 2)) ≤
        f k * (η1 * N0 / 8) := by gcongr
    have : f k * (η2 * N0 + (Cf + 1) * ((T R + (1 + ‖k - l‖) ^ Mf * T (R - ‖k - l‖)) / 2)) =
        f k * (η2 * N0) + f k * ((Cf + 1) * ((T R + (1 + ‖k - l‖) ^ Mf * T (R - ‖k - l‖)) / 2)) := by ring
    show f k * (η2 * N0 + (Cf + 1) * ((T R + (1 + ‖k - l‖) ^ Mf * T (R - ‖k - l‖)) / 2)) ≤ _
    rw [this]
    have hNF : 0 < N0 * f k := by positivity
    have : f k * (η2 * N0) = η1 / 3 * (N0 * f k) := by simp only [η2]; ring
    nlinarith
  have hb : ‖b‖ ≤ 1 := by
    simp only [b, norm_div, hc0', Complex.norm_real]
    rw [Real.norm_of_nonneg hI2.le, div_le_one hI2]; exact norm_chat_le χ _
  have hfin := norm_div_sqrt_sub_le (A0 := N0 * f k) (by positivity) hη1.le hη1h hK hL hP hb
  linarith

end GaussianLean.Taper
