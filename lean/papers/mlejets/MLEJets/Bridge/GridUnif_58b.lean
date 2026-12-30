import MLEJets.GridTaper.GridSum
import MLEJets.GridTaper.TaperGrad

/-!
# `lem:taper`(3), (4) and `lem:tv-gridsum`(a) uniformly over the class of densities

* `taper_four_unif_58b`, `gridsum_a_unif_58b`: `taper_four`, `tv_gridsum_a_grid` with the constants chosen before the family `F` (they
  depend on `F` only through `β, C_f, c₀, C_I`); same proofs, from `taper_lower_unif`;
* `unif_of_family_58b`: conditions (i)-(iv) are conditions on each `F_h` separately, so an `o(1)` valid for every family is uniform over
  the class (glue the worst `F_h`, `h → 0`, into one family); **`taper_three_unif_58b`**.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace MLEJets.TV57b
open MeasureTheory Complex Set GaussianLean GaussianLean.TaperGrid GaussianLean.Taper GaussianLean.Poisson
open scoped Real RealInnerProductSpace
set_option autoImplicit false

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`lem:taper`(4)** with constants depending on `F` only through the constants of (i), (iii), (iv). -/
theorem taper_four_unif_58b {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {A Cs : ℝ} (hA : 0 ≤ A) (hCs : 1 ≤ Cs) :
    ∃ C, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∃ CM, 0 ≤ CM ∧ ∃ h0 > 0,
      ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI → ∀ h : ℝ, 0 < h → h ≤ h0 → ∀ k ∈ Chd h δ,
      ∀ (s mb : E → ℝ) (Sinf R O : ℝ), Measurable s → (∀ ω, |s ω| ≤ mb ω) →
        (∀ ω ξ, mb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * mb ω) → (∀ ω, |s ω| ≤ Sinf) → 0 ≤ R →
        (∀ ξ : E, ‖ξ‖ ≤ R → |s (k + ξ) - s k| ≤ O) →
        |sQ (F h) s h χ k / Nk (F h) h χ k - s k| ≤
          O + C * tauT χ (A + 2 * β) R * mb k + CM * Sinf * h ^ M := by
  obtain ⟨c, hc, h0L, hh0L, hlow⟩ := taper_lower_unif hβ hCf hc0 hCI hχ hne hδ hδ1
  refine ⟨4 * Cs * Cf / c, by positivity, fun M hM => ?_⟩
  obtain ⟨CE, hCE, halias⟩ := alias_bound hχ hδ hδ1 (M / 2 + β) (by positivity)
  refine ⟨4 * CE ^ 2 * CI / (c * c0), by positivity, min 1 h0L, by positivity,
    fun F hF h hh hh0 k hk s mb Sinf R O hs hsm hmb hsinf hR hO => ?_⟩
  have hle1 : h ≤ 1 := hh0.trans (min_le_left _ _)
  have hleL : h ≤ h0L := hh0.trans (min_le_right _ _)
  have hlow := hlow F hF
  have hFh := hF.ratio h hh hle1
  have hkC : k ∈ Ch h := Chd_subset_Ch hh hδ.le hk
  have hFk := hFh.pos k
  have hO0 : 0 ≤ O := by have := hO 0 (by simp [hR]); simpa using this
  have hmk : 0 ≤ mb k := (abs_nonneg _).trans (hsm k)
  have hS0 : 0 ≤ Sinf := (abs_nonneg _).trans (hsinf 0)
  set Eb := CE * h ^ (M / 2 + β)
  have hEk : ∀ ω ∈ Ch h, ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ≤ Eb :=
    fun ω hω => halias h hh hle1 ω k hω hk
  -- integrability
  have ha : Continuous fun ω : E => ‖gridFT h χ k ω‖ ^ 2 := (continuous_gridFT hχ hh k).norm.pow 2
  have iN := integrableOn_F_mul hFh ha h
  have iF := integrableOn_F hFh h
  have iS : IntegrableOn (fun ω => s ω * (F h ω * ‖gridFT h χ k ω‖ ^ 2)) (Ch h) := by
    refine (iN.const_mul Sinf).mono' (hs.aestronglyMeasurable.mul iN.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by have := (hFh.pos ω).le; positivity)]
    exact mul_le_mul_of_nonneg_right (hsinf ω) (by have := (hFh.pos ω).le; positivity)
  -- the tail function
  set T : E → ℝ := fun ω => (1 + ‖ω - k‖) ^ A * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)
  have hSk : MeasurableSet {ω : E | R < ‖ω - k‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_id.sub measurable_const))
  have hTi : Integrable T := by
    have hw := ((chiHat_rapid hχ).integrable_weight_sq (chiHat_continuous hχ) (A + 2 * β)).comp_sub_right k
    refine (hw.const_mul (Cf * F h k)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · have h1 : Continuous fun ω : E => (1 + ‖ω - k‖) ^ A :=
        (continuous_const.add (continuous_id.sub continuous_const).norm).rpow_const
          (fun ω => Or.inl (one_add_norm_pos' _).ne')
      have h2 : Continuous fun ω : E => ‖chiHat χ (ω - k)‖ ^ 2 :=
        ((chiHat_continuous hχ).comp (continuous_id.sub continuous_const)).norm.pow 2
      exact (h1.measurable.mul (hFh.meas.mul h2.measurable)).aestronglyMeasurable
    · have hp := one_add_norm_pos' (ω - k)
      have h1 := hFh.ratio ω k
      rw [Real.norm_of_nonneg (by have := (hFh.pos ω).le; positivity)]
      simp only [T]
      rw [Real.rpow_add hp]
      have : 0 ≤ (1 + ‖ω - k‖) ^ A * ‖chiHat χ (ω - k)‖ ^ 2 := by positivity
      calc (1 + ‖ω - k‖) ^ A * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)
          = F h ω * ((1 + ‖ω - k‖) ^ A * ‖chiHat χ (ω - k)‖ ^ 2) := by ring
        _ ≤ (Cf * (1 + ‖ω - k‖) ^ (2 * β) * F h k) * ((1 + ‖ω - k‖) ^ A * ‖chiHat χ (ω - k)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 this
        _ = _ := by ring
  have hT0 : ∀ ω, 0 ≤ T ω := fun ω => by
    have := one_add_norm_pos' (ω - k); have := (hFh.pos ω).le; positivity
  have hTint : ∫ ω in Ch h, {ω : E | R < ‖ω - k‖}.indicator T ω ≤ Cf * F h k * tauT χ (A + 2 * β) R := by
    calc ∫ ω in Ch h, {ω : E | R < ‖ω - k‖}.indicator T ω
        ≤ ∫ ω, {ω : E | R < ‖ω - k‖}.indicator T ω :=
          setIntegral_le_integral ((integrable_indicator_iff hSk).2 hTi.integrableOn)
            (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun ω _ => hT0 ω) ω)
      _ = ∫ ω in {ω : E | R < ‖ω - k‖}, T ω := integral_indicator hSk
      _ ≤ Cf * F h k * tauT χ (A + 2 * β) R :=
          tail_shift hFh (chiHat_rapid hχ) (chiHat_continuous hχ) A k R
  -- pointwise bound on `C_h`
  have hpt : ∀ ω ∈ Ch h, |s ω - s k| * (F h ω * ‖gridFT h χ k ω‖ ^ 2) ≤
      O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) + 4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω +
        4 * Sinf * Eb ^ 2 * F h ω := by
    intro ω hω
    have hFω := (hFh.pos ω).le
    have hA2 : 0 ≤ F h ω * ‖gridFT h χ k ω‖ ^ 2 := by positivity
    have hsplit := sq_add_le' (chiHat χ (ω - k)) (gridFT h χ k ω - chiHat χ (ω - k))
    simp only [add_sub_cancel] at hsplit
    have he2 : ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2 ≤ Eb ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hEk ω hω) 2
    have hind0 : 0 ≤ {ω : E | R < ‖ω - k‖}.indicator T ω := Set.indicator_nonneg (fun ω _ => hT0 ω) ω
    have hss : |s ω - s k| ≤ 2 * Sinf := by
      have := abs_sub (s ω) (s k); linarith [hsinf ω, hsinf k]
    by_cases hin : R < ‖ω - k‖
    · rw [Set.indicator_of_mem (show ω ∈ {ω : E | R < ‖ω - k‖} from hin)]
      have hp := one_add_norm_pos' (ω - k)
      have hpow1 : 1 ≤ (1 + ‖ω - k‖) ^ A := Real.one_le_rpow (by linarith) hA
      have hmω : mb ω ≤ Cs * (1 + ‖ω - k‖) ^ A * mb k := by
        have := hmb k (ω - k); simpa using this
      have hsd : |s ω - s k| ≤ 2 * Cs * (1 + ‖ω - k‖) ^ A * mb k := by
        have h1 := abs_sub (s ω) (s k)
        have h2 : mb k ≤ Cs * (1 + ‖ω - k‖) ^ A * mb k := by
          have : 1 ≤ Cs * (1 + ‖ω - k‖) ^ A := by nlinarith
          nlinarith
        linarith [hsm ω, hsm k]
      have hq0 : 0 ≤ ‖chiHat χ (ω - k)‖ ^ 2 := by positivity
      have hsd0 : 0 ≤ |s ω - s k| := abs_nonneg _
      calc |s ω - s k| * (F h ω * ‖gridFT h χ k ω‖ ^ 2)
          ≤ |s ω - s k| * (F h ω * (2 * ‖chiHat χ (ω - k)‖ ^ 2 +
              2 * ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2)) := by gcongr
        _ = 2 * (|s ω - s k| * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)) +
              2 * (|s ω - s k| * (F h ω * ‖gridFT h χ k ω - chiHat χ (ω - k)‖ ^ 2)) := by ring
        _ ≤ 2 * ((2 * Cs * (1 + ‖ω - k‖) ^ A * mb k) * (F h ω * ‖chiHat χ (ω - k)‖ ^ 2)) +
              2 * ((2 * Sinf) * (F h ω * Eb ^ 2)) := by gcongr
        _ = 4 * Cs * mb k * T ω + 4 * Sinf * Eb ^ 2 * F h ω := by simp only [T]; ring
        _ ≤ _ := by nlinarith [mul_nonneg hO0 hA2]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : E | R < ‖ω - k‖} from hin)]
      have hlt : ‖ω - k‖ ≤ R := not_lt.1 hin
      have hso : |s ω - s k| ≤ O := by
        have := hO (ω - k) hlt; simpa using this
      have : |s ω - s k| * (F h ω * ‖gridFT h χ k ω‖ ^ 2) ≤ O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hso hA2
      have : 0 ≤ 4 * Sinf * Eb ^ 2 * F h ω := by positivity
      linarith
  -- integrate
  have hdiff : sQ (F h) s h χ k - s k * Nk (F h) h χ k =
      ∫ ω in Ch h, (s ω - s k) * (F h ω * ‖gridFT h χ k ω‖ ^ 2) := by
    unfold sQ Nk
    rw [← integral_const_mul, ← integral_sub iS (iN.const_mul _)]
    congr 1; ext ω; ring
  have hrhsI : IntegrableOn (fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) +
      4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω + 4 * Sinf * Eb ^ 2 * F h ω) (Ch h) :=
    ((iN.const_mul O).add (((integrable_indicator_iff hSk).2 hTi.integrableOn).integrableOn.const_mul _)).add
      (iF.const_mul _)
  have hbound : |sQ (F h) s h χ k - s k * Nk (F h) h χ k| ≤
      O * Nk (F h) h χ k + 4 * Cs * mb k * (Cf * F h k * tauT χ (A + 2 * β) R) +
        4 * Sinf * Eb ^ 2 * CI := by
    rw [hdiff]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω in Ch h, |(s ω - s k) * (F h ω * ‖gridFT h χ k ω‖ ^ 2)|
        ≤ ∫ ω in Ch h, (O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) +
            4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω + 4 * Sinf * Eb ^ 2 * F h ω) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hrhsI
            ((ae_restrict_iff' (measurableSet_Ch h)).2 (Filter.Eventually.of_forall fun ω hω => ?_))
          simp only
          have hpos : 0 ≤ F h ω * ‖gridFT h χ k ω‖ ^ 2 := by have := (hFh.pos ω).le; positivity
          rw [abs_mul, abs_of_nonneg hpos]
          exact hpt ω hω
      _ = O * Nk (F h) h χ k + 4 * Cs * mb k * (∫ ω in Ch h, {ω : E | R < ‖ω - k‖}.indicator T ω) +
            4 * Sinf * Eb ^ 2 * ∫ ω in Ch h, F h ω := by
          have i1 : IntegrableOn (fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2)) (Ch h) := iN.const_mul O
          have i2 : IntegrableOn (fun ω => 4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω) (Ch h) :=
            ((integrable_indicator_iff hSk).2 hTi.integrableOn).integrableOn.const_mul _
          have i3 : IntegrableOn (fun ω => 4 * Sinf * Eb ^ 2 * F h ω) (Ch h) := iF.const_mul _
          have e1 := integral_add (μ := volume.restrict (Ch h))
            (f := fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2) +
              4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω)
            (g := fun ω => 4 * Sinf * Eb ^ 2 * F h ω) (by exact i1.add i2) i3
          have e2 := integral_add (μ := volume.restrict (Ch h))
            (f := fun ω => O * (F h ω * ‖gridFT h χ k ω‖ ^ 2))
            (g := fun ω => 4 * Cs * mb k * {ω : E | R < ‖ω - k‖}.indicator T ω) i1 i2
          rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul]
          rfl
      _ ≤ _ := by
          have hc4 : 0 ≤ 4 * Cs * mb k := by positivity
          have hc5 : 0 ≤ 4 * Sinf * Eb ^ 2 := by positivity
          gcongr
          exact hF.intC h hh hle1
  -- divide by `‖Φa^k‖² ≥ c F(k)`
  have hNk := hlow h hh hleL k hk
  have hNpos : 0 < Nk (F h) h χ k := lt_of_lt_of_le (by positivity) hNk
  have hFlow : c0 * h ^ (2 * β) ≤ F h k := hF.lower h hh hle1 k hkC
  have hhp : 0 < h ^ (2 * β) := Real.rpow_pos_of_pos hh _
  have hEb2 : Eb ^ 2 = CE ^ 2 * h ^ M * h ^ (2 * β) := by
    simp only [Eb]
    rw [mul_pow, ← Real.rpow_mul_natCast hh.le, mul_assoc, ← Real.rpow_add hh]
    congr 2; push_cast; ring
  rw [show sQ (F h) s h χ k / Nk (F h) h χ k - s k =
      (sQ (F h) s h χ k - s k * Nk (F h) h χ k) / Nk (F h) h χ k by field_simp,
    abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  have hτ0 := tauT_nonneg χ (A + 2 * β) R
  have hhM : 0 ≤ h ^ M := Real.rpow_nonneg hh.le M
  have t2 : 4 * Cs * mb k * (Cf * F h k * tauT χ (A + 2 * β) R) ≤
      4 * Cs * Cf / c * tauT χ (A + 2 * β) R * mb k * Nk (F h) h χ k := by
    have : 4 * Cs * mb k * (Cf * F h k * tauT χ (A + 2 * β) R) =
        4 * Cs * Cf / c * tauT χ (A + 2 * β) R * mb k * (c * F h k) := by field_simp
    rw [this]
    have : 0 ≤ 4 * Cs * Cf / c * tauT χ (A + 2 * β) R * mb k := by positivity
    exact mul_le_mul_of_nonneg_left hNk this
  have t3 : 4 * Sinf * Eb ^ 2 * CI ≤ 4 * CE ^ 2 * CI / (c * c0) * Sinf * h ^ M * Nk (F h) h χ k := by
    have : 4 * Sinf * Eb ^ 2 * CI = 4 * CE ^ 2 * CI / (c * c0) * Sinf * h ^ M * (c * (c0 * h ^ (2 * β))) := by
      rw [hEb2]; field_simp
    rw [this]
    have : 0 ≤ 4 * CE ^ 2 * CI / (c * c0) * Sinf * h ^ M := by positivity
    apply mul_le_mul_of_nonneg_left _ this
    calc c * (c0 * h ^ (2 * β)) ≤ c * F h k := by gcongr
      _ ≤ Nk (F h) h χ k := hNk
  nlinarith

/-- **`lem:tv-gridsum`(a)** for abstract cells, with constants depending on `F` only through (i), (iii), (iv). -/
theorem gridsum_a_unif_58b {β Cf c0 CI δ : ℝ} (hβ : 0 ≤ β) (hCf : 0 < Cf) (hc0 : 0 < c0) (hCI : 0 ≤ CI)
    {χ : E → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {A Cs : ℝ} (hA : 0 ≤ A) (hCs : 1 ≤ Cs) :
    ∃ C, 0 ≤ C ∧ ∀ M : ℝ, 0 ≤ M → ∃ CM, 0 ≤ CM ∧ ∃ h0 > 0,
      ∀ F : ℝ → E → ℝ, GridHyp F β Cf c0 CI → ∀ h : ℝ, 0 < h → h ≤ h0 →
      ∀ {ι : Type} (K : Finset ι) (Q : ι → Set E) (pt : ι → E) (ν : ℝ),
      (∀ k ∈ K, MeasurableSet (Q k)) → Set.PairwiseDisjoint (↑K) Q → (∀ k ∈ K, Q k ⊆ Ch h) → 0 ≤ ν →
      (∀ k ∈ K, volume.real (Q k) = ν) → (∀ k ∈ K, volume (Q k) < ⊤) → (∀ k ∈ K, pt k ∈ Chd h δ) →
      ∀ (s mb ob : E → ℝ) (Sinf R CR : ℝ), Measurable s → (∀ ω, |s ω| ≤ mb ω) →
        (∀ ω ξ, mb (ω + ξ) ≤ Cs * (1 + ‖ξ‖) ^ A * mb ω) → (∀ ω, |s ω| ≤ Sinf) → 0 ≤ R → 0 ≤ CR →
        (∀ ω, 0 ≤ ob ω) → IntegrableOn (fun ω => ob ω ^ 2) (Ch h) → IntegrableOn (fun ω => mb ω ^ 2) (Ch h) →
        (∀ k ∈ K, ∀ ξ : E, ‖ξ‖ ≤ R → |s (pt k + ξ) - s (pt k)| ≤ CR * ob (pt k)) →
        (∀ k ∈ K, ∀ ω ∈ Q k, ob (pt k) ≤ Cs * ob ω) → (∀ k ∈ K, ∀ ω ∈ Q k, mb (pt k) ≤ Cs * mb ω) →
        ν * ∑ k ∈ K, (sQ (F h) s h χ (pt k) / Nk (F h) h χ (pt k) - s (pt k)) ^ 2 ≤
          3 * (CR ^ 2 * Cs ^ 2 * (∫ ω in Ch h, ob ω ^ 2) +
            (C * tauT χ (A + 2 * β) R) ^ 2 * Cs ^ 2 * (∫ ω in Ch h, mb ω ^ 2) +
            ν * K.card * (CM * Sinf * h ^ M) ^ 2) := by
  obtain ⟨C, hC, h4⟩ := taper_four_unif_58b hβ hCf hc0 hCI hχ hne hδ hδ1 hA hCs
  refine ⟨C, hC, fun M hM => ?_⟩
  obtain ⟨CM, hCM, h0, hh0, h4'⟩ := h4 M hM
  refine ⟨CM, hCM, h0, hh0, fun F hF h hh hh0' ι K Q pt ν hm hdisj hsub hν0 hν hfin hpt s mb ob Sinf R CR
    hs hsm hmb hsinf hR hCR hob0 hobi hmbi hosc hobc hmbc => ?_⟩
  have hmb0 : ∀ ω, 0 ≤ mb ω := fun ω => (abs_nonneg _).trans (hsm ω)
  have hτ := tauT_nonneg χ (A + 2 * β) R
  refine tv_gridsum_a (CR := CR) (Cτ := C * tauT χ (A + 2 * β) R) (Cs := Cs) (CM := CM) (Sinf := Sinf)
    (hM := h ^ M) volume K Q hm hdisj hsub hν0 hν hfin pt
    (fun k => sQ (F h) s h χ (pt k) / Nk (F h) h χ (pt k)) s ob mb hob0 hmb0 hobi hmbi hCR
    (by positivity) (by linarith) (fun k hk => ?_) hobc hmbc
  have := h4' F hF h hh hh0' (pt k) (hpt k hk) s mb Sinf R (CR * ob (pt k)) hs hsm hmb hsinf hR (hosc k hk)
  calc _ ≤ CR * ob (pt k) + C * tauT χ (A + 2 * β) R * mb (pt k) + CM * Sinf * h ^ M := this
    _ = _ := by ring

/-- (i)-(iv) of `sec:taper` for one density `G` at the mesh `h`. -/
structure GridCls_58b (β Cf c0 CI Cg h : ℝ) (G : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  ratio : DensityRatio G Cf (2 * β)
  lower : ∀ ω ∈ Ch h, c0 * h ^ (2 * β) ≤ G ω
  intC : ∫ ω in Ch h, G ω ≤ CI
  diff : Differentiable ℝ G
  grad : ∀ ω, ‖fderiv ℝ (fun x => Real.log (G x)) ω‖ ≤ Cg * (1 + distH h ω)⁻¹

open Classical in
/-- **Gluing.** `P h` a class of functions for each `h ∈ (0,1]`, `Q h G ρ` stable under increasing `ρ`. If for every family `F_h ∈ P h` there
are `ρ₀, h₀` with `Q h F_h ρ` for `h ≤ h₀`, `ρ ≥ ρ₀`, then `ρ₀, h₀` can be chosen uniformly over the class. -/
theorem unif_of_family_58b {X : Type*} (P : ℝ → X → Prop) (Q : ℝ → X → ℝ → Prop)
    (hQ : ∀ h G ρ ρ', ρ ≤ ρ' → Q h G ρ → Q h G ρ')
    (H : ∀ F : ℝ → X, (∀ h, 0 < h → h ≤ 1 → P h (F h)) → ∃ ρ0 : ℝ, ∃ h0 > 0, ∀ h, 0 < h → h ≤ h0 → Q h (F h) ρ0) :
    ∃ ρ0 : ℝ, ∃ h0 > 0, ∀ F : ℝ → X, (∀ h, 0 < h → h ≤ 1 → P h (F h)) → ∀ h, 0 < h → h ≤ h0 → Q h (F h) ρ0 := by
  by_contra hcon
  have hbad : ∀ j : ℕ, ∃ F : ℝ → X, (∀ h, 0 < h → h ≤ 1 → P h (F h)) ∧ ∃ h, 0 < h ∧ h ≤ 1 / ((j : ℝ) + 1) ∧ ¬ Q h (F h) j := by
    intro j
    by_contra h1
    refine hcon ⟨j, 1 / ((j : ℝ) + 1), by positivity, fun F hF h hh hh' => ?_⟩
    by_contra h2
    exact h1 ⟨F, hF, h, hh, hh', h2⟩
  obtain ⟨F0, hF0, -⟩ := hbad 0
  -- the levels violated at `h`
  let B : ℝ → ℕ → Prop := fun h j => ∃ G, P h G ∧ ¬ Q h G j
  let J : ℝ → ℕ := fun h => Nat.findGreatest (B h) ⌈1 / h⌉₊
  let F : ℝ → X := fun h => if hB : B h (J h) then hB.choose else F0 h
  have hF : ∀ h, 0 < h → h ≤ 1 → P h (F h) := fun h hh hh1 => by
    by_cases hB : B h (J h)
    · simp only [F, hB, dite_true]; exact hB.choose_spec.1
    · simp only [F, hB, dite_false]; exact hF0 h hh hh1
  obtain ⟨ρ0, h0, hh0, hgood⟩ := H F hF
  obtain ⟨j, hj⟩ := exists_nat_ge (max ρ0 (1 / h0))
  obtain ⟨F1, hF1, h, hh, hhj, hv⟩ := hbad j
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hle1 : h ≤ 1 := hhj.trans (by rw [div_le_one hj1]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hle0 : h ≤ h0 := by
    refine hhj.trans ?_
    have h3 : 1 / h0 ≤ j := (le_max_right _ _).trans hj
    rw [div_le_iff₀ hh0] at h3
    rw [div_le_iff₀ hj1]; nlinarith
  have hBj : B h j := ⟨F1 h, hF1 h hh hle1, hv⟩
  have hjc : j ≤ ⌈1 / h⌉₊ := by
    have h3 : (j : ℝ) + 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; rwa [le_div_iff₀ hj1, mul_comm] at hhj
    have h4 := Nat.le_ceil (1 / h)
    have : (j : ℝ) ≤ (⌈1 / h⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  have hJB : B h (J h) := Nat.findGreatest_spec hjc hBj
  have hjJ : j ≤ J h := Nat.le_findGreatest hjc hBj
  have h5 : ¬ Q h (F h) (J h) := by simp only [F, hJB, dite_true]; exact hJB.choose_spec.2
  refine h5 (hQ h _ ρ0 _ ?_ (hgood h hh hle0))
  have : (j : ℝ) ≤ (J h : ℝ) := by exact_mod_cast hjJ
  exact ((le_max_left _ _).trans hj).trans this

open Classical in
/-- **`lem:taper`(3), uniformly over the class** (i)-(iv) with given constants. -/
theorem taper_three_unif_58b {β Cf c0 CI Cg δ : ℝ} (hβ : 0 ≤ β) (hc0 : 0 < c0) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ)
    (hne : ∃ x, χ x ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (a : Fin d → ℝ) {L : ℝ} (hL : 0 < L) (hsupp : Function.support χ ⊆ cube a L) :
    ∀ η > 0, ∃ ρ : ℝ, ∃ h0 > 0, ∀ F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ h, 0 < h → h ≤ 1 → GridCls_58b β Cf c0 CI Cg h (F h)) → ∀ h : ℝ, 0 < h → h ≤ h0 →
      ∀ n0 : Fin d → ℤ, lat L n0 ∈ Chd h δ → ρ ≤ ‖lat L n0‖ → ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, lat L n ∈ Chd h δ) →
      ∑ n ∈ S, (‖Pkl (F h) h χ (lat L n0) (lat L n)‖ / Real.sqrt (Nk (F h) h χ (lat L n0) * Nk (F h) h χ (lat L n))) ^ 2 ≤
        L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 + η := by
  intro η hη
  refine unif_of_family_58b (GridCls_58b β Cf c0 CI Cg) (fun h G ρ => ∀ n0 : Fin d → ℤ, lat L n0 ∈ Chd h δ → ρ ≤ ‖lat L n0‖ →
    ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, lat L n ∈ Chd h δ) →
      ∑ n ∈ S, (‖Pkl G h χ (lat L n0) (lat L n)‖ / Real.sqrt (Nk G h χ (lat L n0) * Nk G h χ (lat L n))) ^ 2 ≤
        L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2 + η) (fun h G ρ ρ' h1 h2 n0 h3 h4 => h2 n0 h3 (h1.trans h4)) fun F hF => ?_
  have hCg : 0 ≤ Cg := by
    have h3 := (norm_nonneg _).trans ((hF 1 one_pos le_rfl).grad 0)
    have h4 : 0 < (1 + distH 1 (0 : EuclideanSpace ℝ (Fin d)))⁻¹ :=
      inv_pos.2 (by linarith [distH_nonneg 1 (0 : EuclideanSpace ℝ (Fin d))])
    by_contra h5
    linarith [mul_neg_of_neg_of_pos (not_le.1 h5) h4]
  set F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun h => if h ≤ 1 then F h else fun _ => 1
  have hF'1 : ∀ h, h ≤ 1 → F' h = F h := fun h h3 => ite_eq_left h3
  have hF' : GridHyp F' β Cf c0 CI :=
    ⟨hβ, fun h h3 h4 => by rw [hF'1 h h4]; exact (hF h h3 h4).ratio, hc0,
      fun h h3 h4 => by rw [hF'1 h h4]; exact (hF h h3 h4).lower, fun h h3 h4 => by rw [hF'1 h h4]; exact (hF h h3 h4).intC⟩
  have hG' : GridGrad F' Cg := by
    refine ⟨fun h h3 => ?_, fun h h3 ω => ?_⟩
    · by_cases h4 : h ≤ 1
      · rw [hF'1 h h4]; exact (hF h h3 h4).diff
      · simp only [F', h4, ite_false]; exact differentiable_const _
    · by_cases h4 : h ≤ 1
      · rw [hF'1 h h4]; exact (hF h h3 h4).grad ω
      · have h5 : 0 ≤ Cg * (1 + distH h ω)⁻¹ := mul_nonneg hCg (inv_nonneg.2 (by linarith [distH_nonneg h ω]))
        simp only [F', h4, ite_false, Real.log_one]
        simpa using h5
  obtain ⟨ρ, h0, hh0, h⟩ := taper_three hF' hG' hχ hne hδ hδ1 a hL hsupp η hη
  refine ⟨ρ, min 1 h0, lt_min one_pos hh0, fun h' hh hhle => ?_⟩
  have := h h' hh (hhle.trans (min_le_right _ _))
  rwa [hF'1 h' (hhle.trans (min_le_left _ _))] at this

end MLEJets.TV57b
