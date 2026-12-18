import GaussianLean.Tapers.Fourier

/-!
# Fourier tapers II: integrals of rapidly decaying transforms (route 3 library)

For a continuous `F : V → ℂ` with rapid decay (`RapidDecay F`: `|F(ξ)| ≤ C_N (1+|ξ|)^{-N}` for every `N`; e.g.
`F = 𝓕χ` for a taper, `IsCTaper.rapidDecay`):

* weighted square integrability `∫ (1+|ξ|)^A |F|² < ∞` (`RapidDecay.integrable_weight_sq`);
* fast decay of the tails `τ_R = ∫_{|ξ|>R} (1+|ξ|)^A |F|² ≤ C_M (1+R)^{-M}` (`RapidDecay.tail_le`), the paper's
  "`τ_R` decays faster than any power of `R`" (`sec:tv-taper`, `lem:taper`(4));
* the off-diagonal bound behind `gd-lem:taperc`(2):
  `∫ (1+|ω-k|)^a |F(ω-k)| (1+|ω-l|)^a |F(ω-l)| dω ≤ C_M (1+|k-l|)^{-M}` (`RapidDecay.offdiag_le`),
  through Peetre's inequality `1+|k-l| ≤ (1+|ω-k|)(1+|ω-l|)`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Rapid decay: `|F(ξ)| ≤ C_N (1+|ξ|)^{-N}` for every real `N`. -/
def RapidDecay (F : V → ℂ) : Prop :=
  ∀ N : ℝ, ∃ C, 0 ≤ C ∧ ∀ ξ, ‖F ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-N)

theorem IsCTaper.rapidDecay {g : V → ℂ} (hg : IsCTaper g) : RapidDecay (angFT g) := hg.decay

lemma one_add_norm_pos (ξ : V) : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]

lemma one_le_one_add_norm (ξ : V) : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]

/-- Peetre's inequality: `1 + |k-l| ≤ (1+|ω-k|)(1+|ω-l|)`. -/
lemma peetre (ω k l : V) : 1 + ‖k - l‖ ≤ (1 + ‖ω - k‖) * (1 + ‖ω - l‖) := by
  have h : ‖k - l‖ ≤ ‖ω - k‖ + ‖ω - l‖ := by
    calc ‖k - l‖ = ‖(ω - l) - (ω - k)‖ := by congr 1; abel
      _ ≤ ‖ω - l‖ + ‖ω - k‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  nlinarith [norm_nonneg (ω - k), norm_nonneg (ω - l)]

/-- The reference integrable weight `(1+|ξ|)^{-(d+1)}`. -/
lemma integrable_ref : Integrable (fun ξ : V => (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) :=
  integrable_one_add_norm (by linarith)

/-- Pointwise: `(1+|ξ|)^A |F ξ|² ≤ C² (1+|ξ|)^{-M} (1+|ξ|)^{-(d+1)}` for a suitable `C`. -/
lemma RapidDecay.weight_sq_le {F : V → ℂ} (hF : RapidDecay F) (A M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, (1 + ‖ξ‖) ^ A * ‖F ξ‖ ^ 2 ≤
      C * ((1 + ‖ξ‖) ^ (-M) * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) := by
  obtain ⟨C, hC0, hC⟩ := hF ((A + M + (Module.finrank ℝ V : ℝ) + 1) / 2)
  refine ⟨C ^ 2, by positivity, fun ξ => ?_⟩
  have hp := one_add_norm_pos ξ
  have h1 : ‖F ξ‖ ^ 2 ≤ (C * (1 + ‖ξ‖) ^ (-((A + M + (Module.finrank ℝ V : ℝ) + 1) / 2))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hC ξ) 2
  calc (1 + ‖ξ‖) ^ A * ‖F ξ‖ ^ 2
      ≤ (1 + ‖ξ‖) ^ A * (C * (1 + ‖ξ‖) ^ (-((A + M + (Module.finrank ℝ V : ℝ) + 1) / 2))) ^ 2 := by
        gcongr
    _ = C ^ 2 * ((1 + ‖ξ‖) ^ A * ((1 + ‖ξ‖) ^ (-((A + M + (Module.finrank ℝ V : ℝ) + 1) / 2))) ^ 2) := by
        ring
    _ = C ^ 2 * ((1 + ‖ξ‖) ^ (-M) * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp]
        congr 1; push_cast; ring

/-- **Weighted square integrability** of a continuous rapidly decaying function. -/
theorem RapidDecay.integrable_weight_sq {F : V → ℂ} (hF : RapidDecay F) (hc : Continuous F) (A : ℝ) :
    Integrable (fun ξ => (1 + ‖ξ‖) ^ A * ‖F ξ‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := hF.weight_sq_le A 0
  refine (integrable_ref.const_mul C).mono' ?_ ?_
  · exact (((continuous_const.add continuous_norm).rpow_const
      (fun ξ => Or.inl (one_add_norm_pos ξ).ne')).mul (hc.norm.pow 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ξ => ?_)
    rw [Real.norm_of_nonneg (by have := one_add_norm_pos ξ; positivity)]
    simpa using hC ξ

/-- **Tails decay faster than any power**: `∫_{|ξ|>R} (1+|ξ|)^A |F|² ≤ C_M (1+R)^{-M}`. -/
theorem RapidDecay.tail_le {F : V → ℂ} (hF : RapidDecay F) (hc : Continuous F) (A M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ∫ ξ in {ξ : V | R < ‖ξ‖}, (1 + ‖ξ‖) ^ A * ‖F ξ‖ ^ 2 ≤ C * (1 + R) ^ (-M) := by
  obtain ⟨C, hC0, hC⟩ := hF.weight_sq_le A M
  set I := ∫ ξ : V, (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))
  have hI : 0 ≤ I := integral_nonneg (fun ξ => by have := one_add_norm_pos ξ; positivity)
  refine ⟨C * I, by positivity, fun R hR => ?_⟩
  have hint := hF.integrable_weight_sq hc A
  have hmeas : MeasurableSet {ξ : V | R < ‖ξ‖} := measurableSet_lt measurable_const measurable_norm
  calc ∫ ξ in {ξ : V | R < ‖ξ‖}, (1 + ‖ξ‖) ^ A * ‖F ξ‖ ^ 2
      ≤ ∫ ξ in {ξ : V | R < ‖ξ‖}, C * (1 + R) ^ (-M) * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
        refine setIntegral_mono_on hint.integrableOn
          ((integrable_ref.const_mul _).integrableOn) hmeas (fun ξ hξ => ?_)
        have hξ' : R < ‖ξ‖ := hξ
        have h1 : (1 + ‖ξ‖) ^ (-M) ≤ (1 + R) ^ (-M) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
        have h2 : 0 ≤ (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
          have := one_add_norm_pos ξ; positivity
        calc (1 + ‖ξ‖) ^ A * ‖F ξ‖ ^ 2 ≤ C * ((1 + ‖ξ‖) ^ (-M) * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) :=
              hC ξ
          _ ≤ C * ((1 + R) ^ (-M) * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) := by gcongr
          _ = _ := by ring
    _ ≤ ∫ ξ, C * (1 + R) ^ (-M) * (1 + ‖ξ‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
        apply setIntegral_le_integral (integrable_ref.const_mul _)
        exact Filter.Eventually.of_forall (fun ξ => by
          have := one_add_norm_pos ξ; have : 0 < 1 + R := by linarith
          positivity)
    _ = C * I * (1 + R) ^ (-M) := by rw [integral_const_mul]; ring

/-- Pointwise form of the off-diagonal bound: the integrand is at most
`C (1+|k-l|)^{-M} (1+|ω-k|)^{-(d+1)}`. -/
theorem RapidDecay.offdiag_pt {F : V → ℂ} (hF : RapidDecay F) (a M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ k l ω : V,
      (1 + ‖ω - k‖) ^ a * ‖F (ω - k)‖ * ((1 + ‖ω - l‖) ^ a * ‖F (ω - l)‖) ≤
        C * (1 + ‖k - l‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-((Module.finrank ℝ V : ℝ) + 1)) := by
  set D : ℝ := (Module.finrank ℝ V : ℝ) + 1
  obtain ⟨C1, hC10, hC1⟩ := hF (a + M + D)
  obtain ⟨C2, hC20, hC2⟩ := hF (a + M)
  refine ⟨C1 * C2, by positivity, fun k l ω => ?_⟩
  have hk := one_add_norm_pos (ω - k)
  have hl := one_add_norm_pos (ω - l)
  have hkl := one_add_norm_pos (k - l)
  have e1 : (1 + ‖ω - k‖) ^ a * ‖F (ω - k)‖ ≤ C1 * ((1 + ‖ω - k‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-D)) := by
    calc (1 + ‖ω - k‖) ^ a * ‖F (ω - k)‖ ≤ (1 + ‖ω - k‖) ^ a * (C1 * (1 + ‖ω - k‖) ^ (-(a + M + D))) := by
          gcongr; exact hC1 _
      _ = C1 * ((1 + ‖ω - k‖) ^ a * (1 + ‖ω - k‖) ^ (-(a + M + D))) := by ring
      _ = _ := by rw [← Real.rpow_add hk, ← Real.rpow_add hk]; congr 2; ring
  have e2 : (1 + ‖ω - l‖) ^ a * ‖F (ω - l)‖ ≤ C2 * (1 + ‖ω - l‖) ^ (-M) := by
    calc (1 + ‖ω - l‖) ^ a * ‖F (ω - l)‖ ≤ (1 + ‖ω - l‖) ^ a * (C2 * (1 + ‖ω - l‖) ^ (-(a + M))) := by
          gcongr; exact hC2 _
      _ = C2 * ((1 + ‖ω - l‖) ^ a * (1 + ‖ω - l‖) ^ (-(a + M))) := by ring
      _ = _ := by rw [← Real.rpow_add hl]; congr 2; ring
  have e3 : (1 + ‖ω - k‖) ^ (-M) * (1 + ‖ω - l‖) ^ (-M) ≤ (1 + ‖k - l‖) ^ (-M) := by
    rw [← Real.mul_rpow hk.le hl.le]
    exact Real.rpow_le_rpow_of_nonpos hkl (peetre ω k l) (by linarith)
  have hx2 : 0 ≤ (1 + ‖ω - k‖) ^ (-D) := by positivity
  calc (1 + ‖ω - k‖) ^ a * ‖F (ω - k)‖ * ((1 + ‖ω - l‖) ^ a * ‖F (ω - l)‖)
      ≤ (C1 * ((1 + ‖ω - k‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-D))) * (C2 * (1 + ‖ω - l‖) ^ (-M)) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = C1 * C2 * ((1 + ‖ω - k‖) ^ (-M) * (1 + ‖ω - l‖) ^ (-M)) * (1 + ‖ω - k‖) ^ (-D) := by ring
    _ ≤ C1 * C2 * (1 + ‖k - l‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-D) := by gcongr

/-- The off-diagonal integrand is integrable (continuous `F`). -/
theorem RapidDecay.offdiag_integrable {F : V → ℂ} (hF : RapidDecay F) (hc : Continuous F) (a : ℝ)
    (k l : V) :
    Integrable (fun ω => (1 + ‖ω - k‖) ^ a * ‖F (ω - k)‖ * ((1 + ‖ω - l‖) ^ a * ‖F (ω - l)‖)) := by
  obtain ⟨C, hC0, hC⟩ := hF.offdiag_pt a 0 le_rfl
  refine ((integrable_ref.comp_sub_right k).const_mul (C * (1 + ‖k - l‖) ^ (-(0 : ℝ)))).mono' ?_ ?_
  · have h1 : Continuous (fun ω : V => (1 + ‖ω - k‖) ^ a) :=
      (continuous_const.add (continuous_id.sub continuous_const).norm).rpow_const
        (fun ω => Or.inl (one_add_norm_pos _).ne')
    have h2 : Continuous (fun ω : V => (1 + ‖ω - l‖) ^ a) :=
      (continuous_const.add (continuous_id.sub continuous_const).norm).rpow_const
        (fun ω => Or.inl (one_add_norm_pos _).ne')
    exact ((h1.mul (hc.comp (continuous_id.sub continuous_const)).norm).mul
      (h2.mul (hc.comp (continuous_id.sub continuous_const)).norm)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_of_nonneg (by have := one_add_norm_pos (ω - k); have := one_add_norm_pos (ω - l); positivity)]
    have := hC k l ω
    simpa [mul_assoc] using this

/-- **Off-diagonal decay** (`gd-lem:taperc`(2), proof): for every `M ≥ 0`,
`∫ (1+|ω-k|)^a |F(ω-k)| (1+|ω-l|)^a |F(ω-l)| dω ≤ C_M (1+|k-l|)^{-M}`. -/
theorem RapidDecay.offdiag_le {F : V → ℂ} (hF : RapidDecay F) (a M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ k l : V,
      ∫ ω, (1 + ‖ω - k‖) ^ a * ‖F (ω - k)‖ * ((1 + ‖ω - l‖) ^ a * ‖F (ω - l)‖) ≤
        C * (1 + ‖k - l‖) ^ (-M) := by
  set D : ℝ := (Module.finrank ℝ V : ℝ) + 1
  obtain ⟨C, hC0, hpt⟩ := hF.offdiag_pt a M hM
  set I := ∫ ξ : V, (1 + ‖ξ‖) ^ (-D)
  have hI : 0 ≤ I := integral_nonneg (fun ξ => by have := one_add_norm_pos ξ; positivity)
  refine ⟨C * I, by positivity, fun k l => ?_⟩
  have hint : Integrable (fun ω : V => C * (1 + ‖k - l‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-D)) :=
    ((integrable_ref (V := V)).comp_sub_right k).const_mul _
  calc ∫ ω, (1 + ‖ω - k‖) ^ a * ‖F (ω - k)‖ * ((1 + ‖ω - l‖) ^ a * ‖F (ω - l)‖)
      ≤ ∫ ω, C * (1 + ‖k - l‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-D) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω => by
          have := one_add_norm_pos (ω - k); have := one_add_norm_pos (ω - l); positivity))
          hint (Filter.Eventually.of_forall (hpt k l))
    _ = C * (1 + ‖k - l‖) ^ (-M) * I := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun ξ : V => (1 + ‖ξ‖) ^ (-D)) k
    _ = C * I * (1 + ‖k - l‖) ^ (-M) := by ring

end GaussianLean.Taper
