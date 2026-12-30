import GaussianLean.Tapers.Spectral

/-!
# Fourier tapers: cross inner products of shifted transforms against a slowly varying density

For a density `f` with the ratio bound `DensityRatio f C_f M_f` and a continuous rapidly decaying `G` (e.g. `G = 𝓕χ`),
`q_k = G(· - k)`:

* `qinner_set_sub_le`: if `|f(k+ζ) - f(k)| ≤ ε f(k)` for `|ζ| ≤ R` and `S ⊇ B̄(k,R)` is measurable, then
  `|∫_S f conj(q_k) q_l - f(k) ∫ conj(G) G(· + k - l)| ≤ f(k){ε ∫|G|² + (C_f+1)(τ_R + (1+|k-l|)^{M_f} τ_{R-|k-l|})/2}`,
  `τ_r = ∫_{|ζ|>r} (1+|ζ|)^{M_f}|G|²`. This is the step "for `|ζ| ≤ R`, `f(k+ζ)/f(k) → 1`; the part `|ζ| > R` is at
  most `C τ_R`" of the proofs of `gd-lem:taperc`(1)–(2) and `lem:taper`(1)–(2), for the cross terms (the diagonal case is
  `qnorm_sub_le`); `S = univ` for `gd-lem:taperc`, `S = C_h` on grids.
* `norm_chat_le`: `|ĉ(m)| ≤ ĉ(0) = ∫χ²` (the shifted Parseval identity is `integral_conj_chiHat_shift` in
  `Tapers/GridCross` for the paper's `χ̂(ξ) = 𝓕χ(-ξ)` and `integral_conj_angFT_shift` in `Tapers/SpectralAsymp`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `1 + |ω - k| ≤ (1 + |k - l|)(1 + |ω - l|)`. -/
lemma one_add_norm_sub_le_mul (ω k l : V) : 1 + ‖ω - k‖ ≤ (1 + ‖k - l‖) * (1 + ‖ω - l‖) := by
  have h := peetre l ω k
  rw [norm_sub_rev l ω, norm_sub_rev l k] at h
  linarith

/-- **Cross terms against a slowly varying density** (see the module docstring). -/
theorem qinner_set_sub_le {f : V → ℝ} {Cf Mf : ℝ} (hf : DensityRatio f Cf Mf) {G : V → ℂ} (hG : RapidDecay G)
    (hc : Continuous G) (k l : V) {S : Set V} (hS : MeasurableSet S) {R ε : ℝ} (hR : 0 ≤ R)
    (hball : ∀ ω, ‖ω - k‖ ≤ R → ω ∈ S) (hε : ∀ ζ : V, ‖ζ‖ ≤ R → |f (ζ + k) - f k| ≤ ε * f k) :
    ‖(∫ ω in S, ((f ω : ℝ) : ℂ) * ((starRingEnd ℂ) (G (ω - k)) * G (ω - l))) -
        ((f k : ℝ) : ℂ) * ∫ ζ, (starRingEnd ℂ) (G ζ) * G (ζ + (k - l))‖ ≤
      f k * (ε * (∫ ζ, ‖G ζ‖ ^ 2) + (Cf + 1) *
        (((∫ ζ in {ζ : V | R < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ ^ 2) + (1 + ‖k - l‖) ^ Mf *
          ∫ ζ in {ζ : V | R - ‖k - l‖ < ‖ζ‖}, (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ ^ 2) / 2)) := by
  have hfk := hf.pos k
  have hCf := hf.one_le_Cf
  have hε0 : 0 ≤ ε := by
    have h0 := hε 0 (by rw [norm_zero]; exact hR)
    simp only [zero_add, sub_self, abs_zero] at h0
    exact nonneg_of_mul_nonneg_left h0 hfk
  set Φ : V → ℂ := fun ω => (starRingEnd ℂ) (G (ω - k)) * G (ω - l)
  have hcΦ : Continuous Φ :=
    ((Complex.continuous_conj.comp (hc.comp (continuous_id.sub continuous_const)))).mul
      (hc.comp (continuous_id.sub continuous_const))
  have hΦn : ∀ ω, ‖Φ ω‖ ≤ (‖G (ω - k)‖ ^ 2 + ‖G (ω - l)‖ ^ 2) / 2 := by
    intro ω
    simp only [Φ, norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖G (ω - k)‖ - ‖G (ω - l)‖)]
  have hsq : Integrable (fun ζ => ‖G ζ‖ ^ 2) := hG.integrable_sq hc
  have hsqk : Integrable (fun ω => ‖G (ω - k)‖ ^ 2) := hsq.comp_sub_right k
  have hsql : Integrable (fun ω => ‖G (ω - l)‖ ^ 2) := hsq.comp_sub_right l
  have hΦi : Integrable Φ :=
    ((hsqk.add hsql).div_const 2).mono' hcΦ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => hΦn ω)
  set w : V → ℝ := fun ζ => (1 + ‖ζ‖) ^ Mf * ‖G ζ‖ ^ 2
  have hw : Integrable w := hG.integrable_weight_sq hc Mf
  have hw0 : ∀ ζ, 0 ≤ w ζ := fun ζ => by have := one_add_norm_pos ζ; positivity
  set A1 : Set V := {ζ : V | R < ‖ζ‖}
  set A2 : Set V := {ζ : V | R - ‖k - l‖ < ‖ζ‖}
  have hA1 : MeasurableSet A1 := measurableSet_lt measurable_const measurable_norm
  have hA2 : MeasurableSet A2 := measurableSet_lt measurable_const measurable_norm
  set a := (1 + ‖k - l‖) ^ Mf
  have ha1 : 1 ≤ a := Real.one_le_rpow (one_le_one_add_norm _) hf.Mf_nonneg
  set Bd : V → ℝ := fun ω => ε * f k * ((‖G (ω - k)‖ ^ 2 + ‖G (ω - l)‖ ^ 2) / 2) +
    (Cf + 1) * f k * ((A1.indicator w (ω - k) + a * A2.indicator w (ω - l)) / 2)
  have hBd : Integrable Bd :=
    (((hsqk.add hsql).div_const 2).const_mul _).add
      (((((hw.indicator hA1).comp_sub_right k).add (((hw.indicator hA2).comp_sub_right l).const_mul a)).div_const
        2).const_mul _)
  -- the integral of the bound
  have hBdI : ∫ ω, Bd ω = f k * (ε * (∫ ζ, ‖G ζ‖ ^ 2) + (Cf + 1) *
      (((∫ ζ in A1, w ζ) + a * ∫ ζ in A2, w ζ) / 2)) := by
    have e1 : ∫ ω, ‖G (ω - k)‖ ^ 2 = ∫ ζ, ‖G ζ‖ ^ 2 := integral_sub_right_eq_self (fun ζ => ‖G ζ‖ ^ 2) k
    have e2 : ∫ ω, ‖G (ω - l)‖ ^ 2 = ∫ ζ, ‖G ζ‖ ^ 2 := integral_sub_right_eq_self (fun ζ => ‖G ζ‖ ^ 2) l
    have e3 : ∫ ω, A1.indicator w (ω - k) = ∫ ζ in A1, w ζ := by
      rw [integral_sub_right_eq_self (fun ζ => A1.indicator w ζ) k, integral_indicator hA1]
    have e4 : ∫ ω, A2.indicator w (ω - l) = ∫ ζ in A2, w ζ := by
      rw [integral_sub_right_eq_self (fun ζ => A2.indicator w ζ) l, integral_indicator hA2]
    have i1 : Integrable (fun ω => ε * f k * ((‖G (ω - k)‖ ^ 2 + ‖G (ω - l)‖ ^ 2) / 2)) :=
      ((hsqk.add hsql).div_const 2).const_mul _
    have i3 : Integrable (fun ω => A1.indicator w (ω - k)) := (hw.indicator hA1).comp_sub_right k
    have i4 : Integrable (fun ω => a * A2.indicator w (ω - l)) :=
      ((hw.indicator hA2).comp_sub_right l).const_mul a
    have i2 : Integrable (fun ω => (Cf + 1) * f k * ((A1.indicator w (ω - k) + a * A2.indicator w (ω - l)) / 2)) :=
      ((i3.add i4).div_const 2).const_mul _
    simp only [Bd]
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_div, integral_div,
      integral_add hsqk hsql, integral_add i3 i4, integral_const_mul, e1, e2, e3, e4]
    ring
  -- the integrand of the difference
  set g : V → ℂ := fun ω => ((S.indicator f ω - f k : ℝ) : ℂ) * Φ ω
  have hpt : ∀ ω, ‖g ω‖ ≤ Bd ω := by
    intro ω
    have hΦ0 : 0 ≤ ‖Φ ω‖ := norm_nonneg _
    have hI1 : 0 ≤ A1.indicator w (ω - k) := Set.indicator_nonneg (fun ζ _ => hw0 ζ) _
    have hI2 : 0 ≤ A2.indicator w (ω - l) := Set.indicator_nonneg (fun ζ _ => hw0 ζ) _
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hωk : ‖ω - k‖ ≤ R
    · have hωS := hball ω hωk
      rw [Set.indicator_of_mem hωS]
      have h1 := hε (ω - k) (by simpa using hωk)
      rw [sub_add_cancel] at h1
      calc |f ω - f k| * ‖Φ ω‖ ≤ ε * f k * ((‖G (ω - k)‖ ^ 2 + ‖G (ω - l)‖ ^ 2) / 2) := by
            have := hΦn ω
            calc |f ω - f k| * ‖Φ ω‖ ≤ ε * f k * ‖Φ ω‖ := by gcongr
              _ ≤ _ := by gcongr
        _ ≤ Bd ω := by
            simp only [Bd]
            have : 0 ≤ (Cf + 1) * f k * ((A1.indicator w (ω - k) + a * A2.indicator w (ω - l)) / 2) := by
              positivity
            linarith
    · push Not at hωk
      have hp := one_add_norm_pos (ω - k)
      set b := (1 + ‖ω - k‖) ^ Mf
      have hb1 : 1 ≤ b := Real.one_le_rpow (one_le_one_add_norm _) hf.Mf_nonneg
      have hdiff : |S.indicator f ω - f k| ≤ (Cf + 1) * b * f k := by
        have hr := hf.ratio ω k
        have hfω := (hf.pos ω).le
        by_cases hωS : ω ∈ S
        · rw [Set.indicator_of_mem hωS, abs_le]; constructor <;> nlinarith
        · rw [Set.indicator_of_notMem hωS, zero_sub, abs_neg, abs_of_pos hfk]; nlinarith
      -- `b ≤ a (1+|ω-l|)^{M_f}`
      have hbl : b ≤ a * (1 + ‖ω - l‖) ^ Mf := by
        simp only [b, a]
        rw [← Real.mul_rpow (one_add_norm_pos _).le (one_add_norm_pos _).le]
        exact Real.rpow_le_rpow hp.le (one_add_norm_sub_le_mul ω k l) hf.Mf_nonneg
      have hm1 : ω - k ∈ A1 := hωk
      have hm2 : ω - l ∈ A2 := by
        show R - ‖k - l‖ < ‖ω - l‖
        have : ‖ω - k‖ ≤ ‖ω - l‖ + ‖k - l‖ := by
          calc ‖ω - k‖ = ‖(ω - l) - (k - l)‖ := by congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hBdω : Bd ω = ε * f k * ((‖G (ω - k)‖ ^ 2 + ‖G (ω - l)‖ ^ 2) / 2) +
          (Cf + 1) * f k * ((w (ω - k) + a * w (ω - l)) / 2) := by
        simp only [Bd, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      rw [hBdω]
      have hΦn' := hΦn ω
      calc |S.indicator f ω - f k| * ‖Φ ω‖ ≤ (Cf + 1) * b * f k * ‖Φ ω‖ := by gcongr
        _ ≤ (Cf + 1) * f k * ((b * ‖G (ω - k)‖ ^ 2 + b * ‖G (ω - l)‖ ^ 2) / 2) := by
            have : (Cf + 1) * b * f k * ‖Φ ω‖ = (Cf + 1) * f k * (b * ‖Φ ω‖) := by ring
            rw [this]
            gcongr
            calc b * ‖Φ ω‖ ≤ b * ((‖G (ω - k)‖ ^ 2 + ‖G (ω - l)‖ ^ 2) / 2) := by gcongr
              _ = _ := by ring
        _ ≤ (Cf + 1) * f k * ((w (ω - k) + a * w (ω - l)) / 2) := by
            have h1 : b * ‖G (ω - k)‖ ^ 2 = w (ω - k) := rfl
            have h2 : b * ‖G (ω - l)‖ ^ 2 ≤ a * w (ω - l) := by
              simp only [w]
              calc b * ‖G (ω - l)‖ ^ 2 ≤ (a * (1 + ‖ω - l‖) ^ Mf) * ‖G (ω - l)‖ ^ 2 := by gcongr
                _ = _ := by ring
            have h3 : 0 ≤ (Cf + 1) * f k := by positivity
            apply mul_le_mul_of_nonneg_left _ h3
            linarith
        _ ≤ _ := by
            have : 0 ≤ ε * f k * ((‖G (ω - k)‖ ^ 2 + ‖G (ω - l)‖ ^ 2) / 2) := by positivity
            linarith
  have hgm : AEStronglyMeasurable g := by
    refine (Complex.continuous_ofReal.measurable.comp ((hf.meas.indicator hS).sub measurable_const)
      ).aestronglyMeasurable.mul hcΦ.aestronglyMeasurable
  have hgi : Integrable g := hBd.mono' hgm (Filter.Eventually.of_forall hpt)
  -- the identity
  have hshift : ∫ ζ, (starRingEnd ℂ) (G ζ) * G (ζ + (k - l)) = ∫ ω, Φ ω := by
    rw [← integral_sub_right_eq_self (fun ζ => (starRingEnd ℂ) (G ζ) * G (ζ + (k - l))) k]
    congr 1; ext ω; simp only [Φ, sub_add_sub_cancel]
  have hind : ∀ ω, S.indicator (fun ω => ((f ω : ℝ) : ℂ) * Φ ω) ω = g ω + ((f k : ℝ) : ℂ) * Φ ω := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [g, Set.indicator_of_mem hω]; push_cast; ring
    · simp only [g, Set.indicator_of_notMem hω]; push_cast; ring
  have hdiffeq : (∫ ω in S, ((f ω : ℝ) : ℂ) * Φ ω) - ((f k : ℝ) : ℂ) * ∫ ω, Φ ω = ∫ ω, g ω := by
    rw [← integral_indicator hS, ← integral_const_mul]
    simp_rw [hind]
    rw [integral_add hgi (hΦi.const_mul _)]; ring
  rw [hshift]
  show ‖(∫ ω in S, ((f ω : ℝ) : ℂ) * Φ ω) - ((f k : ℝ) : ℂ) * ∫ ω, Φ ω‖ ≤ _
  rw [hdiffeq]
  calc ‖∫ ω, g ω‖ ≤ ∫ ω, ‖g ω‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, Bd ω := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hBd
        (Filter.Eventually.of_forall hpt)
    _ = _ := hBdI

/-- `|ĉ(m)| ≤ ĉ(0) = ∫ χ²`. -/
theorem norm_chat_le (χ : V → ℝ) (m : V) : ‖chat χ m‖ ≤ ∫ x, χ x ^ 2 := by
  unfold chat
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.norm_exp]
  simp

/-- **Normalization step.** Let `A₀ > 0`, `0 ≤ η ≤ 1/2`, `|N_k - A₀|, |N_l - A₀| ≤ ηA₀`, `|a - bA₀| ≤ ηA₀`, `|b| ≤ 1`.
Then `|a/√(N_kN_l) - b| ≤ 4η`. -/
theorem norm_div_sqrt_sub_le {A0 η Nk Nl : ℝ} {a b : ℂ} (hA : 0 < A0) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hk : |Nk - A0| ≤ η * A0) (hl : |Nl - A0| ≤ η * A0) (ha : ‖a - b * (A0 : ℂ)‖ ≤ η * A0) (hb : ‖b‖ ≤ 1) :
    ‖a / ((Real.sqrt (Nk * Nl) : ℝ) : ℂ) - b‖ ≤ 4 * η := by
  have hk' := abs_le.mp hk
  have hl' := abs_le.mp hl
  set s := Real.sqrt (Nk * Nl)
  have hlo : (1 - η) * A0 ≤ s := by
    have h1 : 0 ≤ (1 - η) * A0 := by nlinarith
    rw [show (1 - η) * A0 = Real.sqrt (((1 - η) * A0) * ((1 - η) * A0)) from (Real.sqrt_mul_self h1).symm]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h1 (by linarith))
  have hhi : s ≤ (1 + η) * A0 := by
    have h1 : 0 ≤ (1 + η) * A0 := by positivity
    rw [show (1 + η) * A0 = Real.sqrt (((1 + η) * A0) * ((1 + η) * A0)) from (Real.sqrt_mul_self h1).symm]
    exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by nlinarith) h1)
  have hs : 0 < s := lt_of_lt_of_le (by nlinarith) hlo
  have hsc : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e : a / ((s : ℝ) : ℂ) - b = ((a - b * (A0 : ℂ)) + b * ((A0 - s : ℝ) : ℂ)) / ((s : ℝ) : ℂ) := by
    field_simp; push_cast; ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
  have hAs : |A0 - s| ≤ η * A0 := by rw [abs_le]; constructor <;> nlinarith
  calc ‖(a - b * (A0 : ℂ)) + b * ((A0 - s : ℝ) : ℂ)‖ ≤ η * A0 + 1 * (η * A0) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
    _ ≤ 4 * η * s := by nlinarith

end GaussianLean.Taper
