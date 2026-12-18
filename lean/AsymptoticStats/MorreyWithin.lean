import AsymptoticStats.Morrey

/-!
# Morrey's inequality with derivatives within a convex set (local version)

The estimates of `AsymptoticStats.Morrey` assume `HasFDerivAt` on the whole space. The proof only uses the segments
`[x, y]` with `x, y ∈ K`, which lie in `K` when `K` is convex; here every hypothesis is local to `K`: `g` has
derivative `g'` **within `K`** at every point of `K` (`HasFDerivWithinAt g (g' x) K x`) and `g'` is continuous **on
`K`**. The FTC along a segment uses the within-derivative on `[0,1]` (`HasFDerivWithinAt.comp_hasDerivWithinAt`), the
measurability of `‖g'‖` is replaced by that of its extension by `0` off `K` (`ContinuousOn.measurable_piecewise`).

## Main results

* `enorm_sub_le_lintegral_segment_within`: `|g(y) - g(x)| ≤ ∫_{(0,1]} ‖g'(x + t(y-x))‖ ‖y - x‖ dt` for `x, y ∈ K`.
* `setLIntegral_enorm_sub_le_morrey_within`, `enorm_rpow_le_morrey_within`: the two deterministic Morrey estimates.
* Random fields: `lintegral_iSup_rpow_le_morrey_within`, `lintegral_iSup_rpow_le_morrey_iSup_within`,
  `measure_exists_le_morrey_within` (Markov).
* Sequences, hypotheses **eventually in `n`**: `tendsto_measure_exists_morrey_within_eventually`,
  `convP_sSup_morrey_within_eventually`; the all-`n` forms `tendsto_measure_exists_morrey_within`,
  `convP_sSup_morrey_within`.
* Gaussian chaos fields with matrix parameters in a general finite-dimensional space `E` (basis `bE`, directional
  derivative matrices `dirMat`): `MatC1On` (entrywise derivatives within `K`, continuous on `K`, symmetry),
  `enorm_le_basisConst_mul_sum` (`‖D‖ ≤ C_b ∑ᵢ |D bᵢ|`), `tendsto_measure_exists_whitenedQuad_within`.
* `unifQuadApproxOn_of_convex_gaussian_morrey`: `UnifQuadApproxOn` on `H₁ = H` for `K_T = [-T,T]^q × H`, `H` a
  convex compact subset with nonempty interior of a finite-dimensional normed space `N` with Haar measure `ν`; the
  nuisance `η ∈ H` enters directly (no parametrization), regularity and moment conditions eventually in `n` for
  every `T`.

All class 1 (no `sorry`, no `axiom`).
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology

namespace AsymptoticStats

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **FTC along a segment, within a convex set**: if `g` has derivative `g'` within the convex set `K` at every point
of `K`, `g'` continuous on `K`, then for `x, y ∈ K`,
`|g(y) - g(x)| ≤ ∫_{(0,1]} ‖g'(x + t(y - x))‖ ‖y - x‖ dt`. -/
lemma enorm_sub_le_lintegral_segment_within {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {K : Set E} (hK : Convex ℝ K)
    (hg : ∀ y ∈ K, HasFDerivWithinAt g (g' y) K y) (hg' : ContinuousOn g' K) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) :
    ‖g y - g x‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖g' (x + t • (y - x))‖ₑ * ‖y - x‖ₑ := by
  set ℓ : ℝ → E := fun t => x + t • (y - x)
  set h : ℝ → ℝ := fun t => g (ℓ t)
  set h' : ℝ → ℝ := fun t => g' (ℓ t) (y - x)
  have hmaps : MapsTo ℓ (Icc 0 1) K := fun t ht => hK.add_smul_sub_mem hx hy ht
  have hline : ∀ t : ℝ, HasDerivAt ℓ (y - x) t := fun t => by
    simpa [ℓ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h (h' t) (Icc 0 1) t := fun t ht =>
    (hg _ (hmaps ht)).comp_hasDerivWithinAt t (hline t).hasDerivWithinAt hmaps
  have hc : ContinuousOn h' (Icc 0 1) :=
    (hg'.comp (by fun_prop : Continuous ℓ).continuousOn hmaps).clm_apply continuousOn_const
  have hftc : ∫ t in (0:ℝ)..1, h' t = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hc.intervalIntegrable_of_Icc zero_le_one)
  have h1 : h 1 - h 0 = g y - g x := by simp [h, ℓ]
  rw [← h1, ← hftc, ← eNorm_norm, intervalIntegral.norm_integral_eq_norm_integral_uIoc, eNorm_norm,
    uIoc_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  exact ContinuousLinearMap.le_opENorm _ _

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The extension by `0` off `K` of `‖g'‖ₑ` is measurable when `g'` is continuous on the measurable set `K`. -/
lemma measurable_indicator_enorm_of_continuousOn {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {g' : E → F} {K : Set E} (hg' : ContinuousOn g' K) (hKm : MeasurableSet K) :
    Measurable (K.indicator fun z => ‖g' z‖ₑ) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact hg'.eNorm.measurable_piecewise continuousOn_const hKm

/-- **Morrey's potential estimate, integrated form, with derivatives within `K`**: as
`setLIntegral_enorm_sub_le_morrey`, assuming only `HasFDerivWithinAt g (g' y) K y` for `y ∈ K` and `g'` continuous on
`K`: `∫_K |g(y) - g(x)| dy ≤ d · s/(s - k) · |K|^{1-1/s} (∫_K ‖g'‖^s)^{1/s}`. -/
theorem setLIntegral_enorm_sub_le_morrey_within {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {K : Set E}
    (hK : Convex ℝ K) (hKm : MeasurableSet K) (hg : ∀ y ∈ K, HasFDerivWithinAt g (g' y) K y)
    (hg' : ContinuousOn g' K) {x : E} (hx : x ∈ K) {d : ℝ} (hd : ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ}
    (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ∫⁻ y in K, ‖g y - g x‖ₑ ∂μ ≤ ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) *
      μ K ^ (1 - 1 / s) * (∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ) ^ (1 / s) := by
  set k : ℕ := Module.finrank ℝ E
  set F : E → ℝ≥0∞ := K.indicator fun z => ‖g' z‖ₑ with hF
  have hFm : Measurable F := measurable_indicator_enorm_of_continuousOn hg' hKm
  have hFK : ∀ z ∈ K, F z = ‖g' z‖ₑ := fun z hz => by rw [hF, indicator_of_mem hz]
  set A : ℝ≥0∞ := ∫⁻ y in K, F y ^ s ∂μ
  have hA : A = ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ := setLIntegral_congr_fun hKm fun z hz => by rw [hFK z hz]
  have hfm : Measurable fun p : E × ℝ => F (x + p.2 • (p.1 - x)) := hFm.comp (by fun_prop)
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd x hx)
  have hs0 : 0 < s := by linarith
  have hr : -1 < -(k : ℝ) / s := by
    rw [neg_div, neg_lt_neg_iff, div_lt_one hs0]; exact hsk
  have hin : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ y in K, F (x + t • (y - x)) ∂μ ≤
      μ K ^ (1 - 1 / s) * A ^ (1 / s) * ENNReal.ofReal (t ^ (-(k : ℝ) / s)) := by
    intro t ht
    have hft : Measurable fun y => F (x + t • (y - x)) := hFm.comp (by fun_prop)
    calc ∫⁻ y in K, F (x + t • (y - x)) ∂μ ≤ (μ.restrict K) univ ^ (1 - 1 / s) *
          (∫⁻ y in K, F (x + t • (y - x)) ^ s ∂μ) ^ (1 / s) :=
          lintegral_le_measure_rpow_mul _ hft.aemeasurable hs1
      _ ≤ μ K ^ (1 - 1 / s) * (ENNReal.ofReal |(t ^ k)⁻¹| * A) ^ (1 / s) := by
          rw [Measure.restrict_apply_univ]
          gcongr
          exact setLIntegral_comp_homothety_le μ hK hKm hx (F := fun z => F z ^ s)
            (hFm.pow_const s) ht.1 ht.2
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), rpow_inv_pow_eq ht.1 k hs0]
          ring
  have hcd : ∀ y ∈ K, ‖g y - g x‖ₑ ≤ ENNReal.ofReal d * ∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x)) := by
    intro y hy
    refine (enorm_sub_le_lintegral_segment_within hK hg hg' hx hy).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    rw [mul_comm, hFK _ (hK.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2⟩)]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hd y hy)
  have hswap : ∫⁻ y in K, (∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x))) ∂μ =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in K, F (x + t • (y - x)) ∂μ :=
    lintegral_lintegral_swap hfm.aemeasurable
  rw [← hA]
  calc ∫⁻ y in K, ‖g y - g x‖ₑ ∂μ
      ≤ ∫⁻ y in K, ENNReal.ofReal d * (∫⁻ t in Ioc (0 : ℝ) 1, F (x + t • (y - x))) ∂μ :=
        setLIntegral_mono' hKm hcd
    _ = ENNReal.ofReal d * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in K, F (x + t • (y - x)) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal d * ∫⁻ t in Ioc (0 : ℝ) 1,
          μ K ^ (1 - 1 / s) * A ^ (1 / s) * ENNReal.ofReal (t ^ (-(k : ℝ) / s)) := by
        gcongr 1
        exact setLIntegral_mono' measurableSet_Ioc hin
    _ = _ := by
        have he : 1 / (-(k : ℝ) / s + 1) = s / (s - k) := by
          rw [show -(k : ℝ) / s + 1 = (s - k) / s by field_simp; ring, one_div_div]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow hr, he, ENNReal.ofReal_mul hd0]
        ring

/-- **Morrey's inequality, pointwise `s`-th power form, with derivatives within `K`**: as `enorm_rpow_le_morrey`,
assuming only `HasFDerivWithinAt g (g' y) K y` for `y ∈ K` and `g'` continuous on `K`:
`|g(x)|^s ≤ 2^{s-1} |K|⁻¹ (∫_K |g|^s + (d · s/(s-k))^s ∫_K ‖g'‖^s)` for `x ∈ K`. -/
theorem enorm_rpow_le_morrey_within {g : E → ℝ} {g' : E → E →L[ℝ] ℝ} {K : Set E} (hK : Convex ℝ K)
    (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) (hg : ∀ y ∈ K, HasFDerivWithinAt g (g' y) K y)
    (hg' : ContinuousOn g' K) {x : E} (hx : x ∈ K) {d : ℝ}
    (hd : ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ‖g x‖ₑ ^ s ≤ 2 ^ (s - 1) * (μ K)⁻¹ * (∫⁻ y in K, ‖g y‖ₑ ^ s ∂μ +
      ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ) := by
  set m := μ K
  set c := ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E)))
  set A := ∫⁻ y in K, ‖g' y‖ₑ ^ s ∂μ
  set B := ∫⁻ y in K, ‖g y‖ₑ ^ s ∂μ
  have hs0 : 0 < s := by linarith
  have hgc : ContinuousOn g K := fun y hy => (hg y hy).continuousWithinAt
  have hgm : AEMeasurable (fun y => ‖g y‖ₑ) (μ.restrict K) := (hgc.eNorm).aemeasurable hKm
  have h1 : m * ‖g x‖ₑ ≤ m ^ (1 - 1 / s) * (B ^ (1 / s) + c * A ^ (1 / s)) := by
    calc m * ‖g x‖ₑ = ∫⁻ y in K, ‖g x‖ₑ ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in K, (‖g y‖ₑ + ‖g y - g x‖ₑ) ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [eNorm_sub_rev]
          calc ‖g x‖ₑ = ‖g y + (g x - g y)‖ₑ := by rw [add_sub_cancel]
            _ ≤ _ := eNorm_add_le _ _
      _ = ∫⁻ y in K, ‖g y‖ₑ ∂μ + ∫⁻ y in K, ‖g y - g x‖ₑ ∂μ := lintegral_add_left' hgm _
      _ ≤ m ^ (1 - 1 / s) * B ^ (1 / s) + c * m ^ (1 - 1 / s) * A ^ (1 / s) := by
          gcongr
          · have := lintegral_le_measure_rpow_mul (μ.restrict K) hgm hs1
            rwa [Measure.restrict_apply_univ] at this
          · exact setLIntegral_enorm_sub_le_morrey_within μ hK hKm hg hg' hx hd hs1 hsk
      _ = _ := by ring
  have h2 : ‖g x‖ₑ ≤ m⁻¹ * (m ^ (1 - 1 / s) * (B ^ (1 / s) + c * A ^ (1 / s))) := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl hKt), mul_comm]
    exact h1
  calc ‖g x‖ₑ ^ s ≤ (m⁻¹ * (m ^ (1 - 1 / s) * (B ^ (1 / s) + c * A ^ (1 / s)))) ^ s :=
        ENNReal.rpow_le_rpow h2 hs0.le
    _ = m⁻¹ * (B ^ (1 / s) + c * A ^ (1 / s)) ^ s := rpow_inv_mul_rpow_mul hK0 hKt hs0
    _ ≤ m⁻¹ * (2 ^ (s - 1) * ((B ^ (1 / s)) ^ s + (c * A ^ (1 / s)) ^ s)) := by
        gcongr
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1.le
    _ = 2 ^ (s - 1) * m⁻¹ * (B + c ^ s * A) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hs0.ne', ENNReal.rpow_one, ENNReal.rpow_one]
        ring

end Deterministic

section Random

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- The pointwise Morrey bound within `K` for a random field, in terms of the random Morrey bound `morreyBound`. -/
lemma enorm_rpow_le_morreyBound_within {X : Ω → E → ℝ} {D : Ω → E → E →L[ℝ] ℝ} {Db : Ω → E → ℝ≥0∞}
    {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤)
    (hX : ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (X ω) (D ω y) K y) (hD : ∀ ω, ContinuousOn (D ω) K)
    (hDb : ∀ ω, ∀ y ∈ K, ‖D ω y‖ₑ ≤ Db ω y) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ}
    (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s) (ω : Ω) {x : E} (hx : x ∈ K) :
    ‖X ω x‖ₑ ^ s ≤ morreyBound μ K (d * (s / (s - Module.finrank ℝ E))) s X Db ω := by
  refine (enorm_rpow_le_morrey_within μ hK hKm hK0 hKt (hX ω) (hD ω) hx (hd x hx) hs1 hsk).trans ?_
  unfold morreyBound
  gcongr 2 ^ (s - 1) * (μ K)⁻¹ * (_ + _ * ?_)
  exact setLIntegral_mono' hKm fun y hy => by gcongr; exact hDb ω y hy

/-- **Morrey's inequality for a random field, derivatives within `K`**: as `lintegral_iSup_rpow_le_morrey`, assuming
only that every `X ω` has derivative `D ω y` within the convex set `K` at the points `y ∈ K`, `D ω` continuous on `K`,
`‖D ω y‖ ≤ Db ω y` on `K` (`X`, `Db` jointly measurable):
`E sup_{x ∈ K} |X(x)|^s ≤ 2^{s-1}|K|⁻¹ (∫_K E|X|^s + (d s/(s-k))^s ∫_K E Db^s)`. -/
theorem lintegral_iSup_rpow_le_morrey_within (P : Measure Ω) [SFinite P] {X : Ω → E → ℝ}
    {D : Ω → E → E →L[ℝ] ℝ} {Db : Ω → E → ℝ≥0∞} {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) (hX : ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (X ω) (D ω y) K y)
    (hD : ∀ ω, ContinuousOn (D ω) K) (hDb : ∀ ω, ∀ y ∈ K, ‖D ω y‖ₑ ≤ Db ω y) (hXm : Measurable (uncurry X))
    (hDbm : Measurable (uncurry Db)) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ∫⁻ ω, (⨆ x ∈ K, ‖X ω x‖ₑ ^ s) ∂P ≤ 2 ^ (s - 1) * (μ K)⁻¹ *
      (∫⁻ y in K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂P ∂μ +
        ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ∫⁻ y in K, ∫⁻ ω, Db ω y ^ s ∂P ∂μ) := by
  rw [← lintegral_morreyBound μ P K _ s hXm hDbm]
  exact lintegral_mono fun ω => iSup₂_le fun x hx =>
    enorm_rpow_le_morreyBound_within μ hK hKm hK0 hKt hX hD hDb hd hs1 hsk ω hx

/-- **Supremum form, derivatives within `K`** (as `lintegral_iSup_rpow_le_morrey_iSup`):
`E sup_K |X|^s ≤ 2^{s-1} (sup_K E|X|^s + (d s/(s-k))^s sup_K E Db^s)`. -/
theorem lintegral_iSup_rpow_le_morrey_iSup_within (P : Measure Ω) [SFinite P] {X : Ω → E → ℝ}
    {D : Ω → E → E →L[ℝ] ℝ} {Db : Ω → E → ℝ≥0∞} {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) (hX : ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (X ω) (D ω y) K y)
    (hD : ∀ ω, ContinuousOn (D ω) K) (hDb : ∀ ω, ∀ y ∈ K, ‖D ω y‖ₑ ≤ Db ω y) (hXm : Measurable (uncurry X))
    (hDbm : Measurable (uncurry Db)) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s) :
    ∫⁻ ω, (⨆ x ∈ K, ‖X ω x‖ₑ ^ s) ∂P ≤ 2 ^ (s - 1) *
      ((⨆ y ∈ K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂P) +
        ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ⨆ y ∈ K, ∫⁻ ω, Db ω y ^ s ∂P) := by
  refine (lintegral_iSup_rpow_le_morrey_within μ P hK hKm hK0 hKt hX hD hDb hXm hDbm hd hs1 hsk).trans ?_
  rw [mul_assoc, mul_add, ← mul_assoc (μ K)⁻¹, mul_comm (μ K)⁻¹ (ENNReal.ofReal _ ^ s), mul_assoc]
  gcongr
  · exact inv_mul_setLIntegral_le_iSup μ hKm hK0 hKt _
  · exact inv_mul_setLIntegral_le_iSup μ hKm hK0 hKt _

/-- **Markov form, derivatives within `K`**: `P(∃ x ∈ K, t ≤ |X(x)|) ≤ E(morreyBound)/t^s` (outer measure). -/
theorem measure_exists_le_morrey_within (P : Measure Ω) [SFinite P] {X : Ω → E → ℝ}
    {D : Ω → E → E →L[ℝ] ℝ} {Db : Ω → E → ℝ≥0∞} {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) (hX : ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (X ω) (D ω y) K y)
    (hD : ∀ ω, ContinuousOn (D ω) K) (hDb : ∀ ω, ∀ y ∈ K, ‖D ω y‖ₑ ≤ Db ω y) (hXm : Measurable (uncurry X))
    (hDbm : Measurable (uncurry Db)) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s) {t : ℝ} (ht : 0 < t) :
    P {ω | ∃ x ∈ K, t ≤ |X ω x|} ≤ 2 ^ (s - 1) * (μ K)⁻¹ *
      (∫⁻ y in K, ∫⁻ ω, ‖X ω y‖ₑ ^ s ∂P ∂μ +
        ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s * ∫⁻ y in K, ∫⁻ ω, Db ω y ^ s ∂P ∂μ) /
        ENNReal.ofReal t ^ s := by
  have hs0 : 0 < s := by linarith
  have ht' : ENNReal.ofReal t ^ s ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, ht, hs0, not_lt.2 hs0.le]
  have ht'' : ENNReal.ofReal t ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  rw [← lintegral_morreyBound μ P K _ s hXm hDbm]
  calc P {ω | ∃ x ∈ K, t ≤ |X ω x|}
      ≤ P {ω | ENNReal.ofReal t ^ s ≤ morreyBound μ K (d * (s / (s - Module.finrank ℝ E))) s X Db ω} := by
        refine measure_mono fun ω ⟨x, hx, htx⟩ => ?_
        refine le_trans ?_ (enorm_rpow_le_morreyBound_within μ hK hKm hK0 hKt hX hD hDb hd hs1 hsk ω hx)
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htx) hs0.le
    _ ≤ _ := meas_ge_le_lintegral_div (measurable_morreyBound μ K _ s hXm hDbm).aemeasurable ht' ht''

end Random

section Seq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- **`o_P(1)` for suprema via Morrey, derivatives within `K`, hypotheses eventually in `n`.** For random fields `Xₙ`
with derivatives `Dₙ` within the fixed convex `K` (`0 < |K| < ∞`, diameter `≤ d`), `Dₙ(ω)` continuous on `K`,
`‖Dₙ‖ ≤ Dbₙ` on `K`, `Xₙ`, `Dbₙ` jointly measurable, all for `n` large, and `s > max 1 (dim E)`: if
`∫_K E|Xₙ|^s → 0` and `∫_K E Dbₙ^s → 0`, then `Pₙ(∃ x ∈ K, ε ≤ |Xₙ(x)|) → 0` for every `ε > 0`. -/
theorem tendsto_measure_exists_morrey_within_eventually {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {X : ∀ n, Ω n → E → ℝ} {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {Db : ∀ n, Ω n → E → ℝ≥0∞} {K : Set E}
    (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤)
    (hX : ∀ᶠ n in atTop, ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (X n ω) (D n ω y) K y)
    (hD : ∀ᶠ n in atTop, ∀ ω, ContinuousOn (D n ω) K)
    (hDb : ∀ᶠ n in atTop, ∀ ω, ∀ y ∈ K, ‖D n ω y‖ₑ ≤ Db n ω y)
    (hXm : ∀ᶠ n in atTop, Measurable (uncurry (X n))) (hDbm : ∀ᶠ n in atTop, Measurable (uncurry (Db n)))
    {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, ‖X n ω y‖ₑ ^ s ∂P n ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, Db n ω y ^ s ∂P n ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ∃ x ∈ K, ε ≤ |X n ω x|}) atTop (𝓝 0) := by
  have hs0 : 0 < s := by linarith
  set c := ENNReal.ofReal (d * (s / (s - Module.finrank ℝ E))) ^ s
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hA : (2 : ℝ≥0∞) ^ (s - 1) * (μ K)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)) (ENNReal.inv_ne_top.2 hK0)
  have hε' : ENNReal.ofReal ε ^ s ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hε, hs0, not_lt.2 hs0.le]
  have hlim := ENNReal.Tendsto.div_const
    (ENNReal.Tendsto.const_mul (h0.add (ENNReal.Tendsto.const_mul h1 (Or.inr hc))) (Or.inr hA)) (Or.inr hε')
  simp only [mul_zero, add_zero, ENNReal.zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hX, hD, hDb, hXm, hDbm] with n h1 h2 h3 h4 h5
  exact measure_exists_le_morrey_within μ (P n) hK hKm hK0 hKt h1 h2 h3 h4 h5 hd hs1 hsk hε

/-- All-`n` form of `tendsto_measure_exists_morrey_within_eventually`. -/
theorem tendsto_measure_exists_morrey_within {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {X : ∀ n, Ω n → E → ℝ} {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {Db : ∀ n, Ω n → E → ℝ≥0∞} {K : Set E}
    (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤)
    (hX : ∀ n ω, ∀ y ∈ K, HasFDerivWithinAt (X n ω) (D n ω y) K y) (hD : ∀ n ω, ContinuousOn (D n ω) K)
    (hDb : ∀ n ω, ∀ y ∈ K, ‖D n ω y‖ₑ ≤ Db n ω y) (hXm : ∀ n, Measurable (uncurry (X n)))
    (hDbm : ∀ n, Measurable (uncurry (Db n))) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ}
    (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, ‖X n ω y‖ₑ ^ s ∂P n ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, Db n ω y ^ s ∂P n ∂μ) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ∃ x ∈ K, ε ≤ |X n ω x|}) atTop (𝓝 0) :=
  tendsto_measure_exists_morrey_within_eventually μ hK hKm hK0 hKt (Eventually.of_forall hX)
    (Eventually.of_forall hD) (Eventually.of_forall hDb) (Eventually.of_forall hXm)
    (Eventually.of_forall hDbm) hd hs1 hsk h0 h1 hε

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `ConvP` of the supremum over `K` from the events `∃ x ∈ K, ε ≤ |Xₙ(x)|` (any `ε > 0`). -/
lemma convP_sSup_of_tendsto_measure_exists {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → E → ℝ} {K : Set E}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ∃ x ∈ K, ε ≤ |X n ω x|}) atTop (𝓝 0)) :
    ConvP P (fun n ω => sSup ((fun x => |X n ω x|) '' K)) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ (half_pos hε))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set S := (fun x => |X n ω x|) '' K
  have hs0 : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  rw [abs_of_nonneg hs0] at hω
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, Real.sSup_empty] at hω; linarith
  have hbdd : BddAbove S := by
    by_contra h
    rw [Real.sSup_of_not_bddAbove h] at hω; linarith
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show ε / 2 < sSup S by linarith)
  exact ⟨x, hx, hlt.le⟩

/-- Under the hypotheses of `tendsto_measure_exists_morrey_within_eventually`, `sup_K |Xₙ| = o_P(1)` (`ConvP`). -/
theorem convP_sSup_morrey_within_eventually {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {X : ∀ n, Ω n → E → ℝ} {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {Db : ∀ n, Ω n → E → ℝ≥0∞} {K : Set E}
    (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤)
    (hX : ∀ᶠ n in atTop, ∀ ω, ∀ y ∈ K, HasFDerivWithinAt (X n ω) (D n ω y) K y)
    (hD : ∀ᶠ n in atTop, ∀ ω, ContinuousOn (D n ω) K)
    (hDb : ∀ᶠ n in atTop, ∀ ω, ∀ y ∈ K, ‖D n ω y‖ₑ ≤ Db n ω y)
    (hXm : ∀ᶠ n in atTop, Measurable (uncurry (X n))) (hDbm : ∀ᶠ n in atTop, Measurable (uncurry (Db n)))
    {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ} (hs1 : 1 < s)
    (hsk : (Module.finrank ℝ E : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, ‖X n ω y‖ₑ ^ s ∂P n ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, Db n ω y ^ s ∂P n ∂μ) atTop (𝓝 0)) :
    ConvP P (fun n ω => sSup ((fun x => |X n ω x|) '' K)) :=
  convP_sSup_of_tendsto_measure_exists fun _ hε =>
    tendsto_measure_exists_morrey_within_eventually μ hK hKm hK0 hKt hX hD hDb hXm hDbm hd hs1 hsk h0 h1 hε

/-- All-`n` form of `convP_sSup_morrey_within_eventually` (the local version of `convP_sSup_morrey`). -/
theorem convP_sSup_morrey_within {P : ∀ n, Measure (Ω n)} [∀ n, SFinite (P n)]
    {X : ∀ n, Ω n → E → ℝ} {D : ∀ n, Ω n → E → E →L[ℝ] ℝ} {Db : ∀ n, Ω n → E → ℝ≥0∞} {K : Set E}
    (hK : Convex ℝ K) (hKm : MeasurableSet K) (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤)
    (hX : ∀ n ω, ∀ y ∈ K, HasFDerivWithinAt (X n ω) (D n ω y) K y) (hD : ∀ n ω, ContinuousOn (D n ω) K)
    (hDb : ∀ n ω, ∀ y ∈ K, ‖D n ω y‖ₑ ≤ Db n ω y) (hXm : ∀ n, Measurable (uncurry (X n)))
    (hDbm : ∀ n, Measurable (uncurry (Db n))) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d) {s : ℝ}
    (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, ‖X n ω y‖ₑ ^ s ∂P n ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ y in K, ∫⁻ ω, Db n ω y ^ s ∂P n ∂μ) atTop (𝓝 0)) :
    ConvP P (fun n ω => sSup ((fun x => |X n ω x|) '' K)) :=
  convP_sSup_of_tendsto_measure_exists fun _ hε =>
    tendsto_measure_exists_morrey_within μ hK hKm hK0 hKt hX hD hDb hXm hDbm hd hs1 hsk h0 h1 hε

end Seq

section GaussianWithin

open GaussianLean ProbabilityTheory Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **directional matrix** `(A_{ab}(v))_{ab}` of a matrix of linear forms `A` (e.g. the entrywise derivative of a
matrix field) in the direction `v`. -/
def dirMat {k : ℕ} (A : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => A a b v

/-- **`C¹` matrix and scalar fields on `K`, derivatives within `K`.** The entries of `M` and `c` have derivatives
`M' w a b`, `c' w` within `K` at every point of `K`, these are continuous on `K`, and `M w`, `M' w` are symmetric on `K`
(`M' w a b = M' w b a`). -/
structure MatC1On (K : Set E) {k : ℕ} (M : E → Matrix (Fin k) (Fin k) ℝ) (M' : E → Fin k → Fin k → E →L[ℝ] ℝ)
    (c : E → ℝ) (c' : E → E →L[ℝ] ℝ) : Prop where
  /-- entrywise derivative within `K`. -/
  deriv_mat : ∀ a b, ∀ w ∈ K, HasFDerivWithinAt (fun w => M w a b) (M' w a b) K w
  /-- derivative of the scalar part within `K`. -/
  deriv_const : ∀ w ∈ K, HasFDerivWithinAt c (c' w) K w
  /-- the entrywise derivatives are continuous on `K`. -/
  cont_mat : ∀ a b, ContinuousOn (fun w => M' w a b) K
  /-- the derivative of the scalar part is continuous on `K`. -/
  cont_const : ContinuousOn c' K
  /-- `M w` is symmetric on `K`. -/
  symm : ∀ w ∈ K, (M w)ᵀ = M w
  /-- `M' w` is symmetric on `K`. -/
  symm' : ∀ w ∈ K, ∀ a b, M' w a b = M' w b a

/-- `MatC1On` restricts to subsets. -/
lemma MatC1On.mono {K K' : Set E} {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℝ}
    {M' : E → Fin k → Fin k → E →L[ℝ] ℝ} {c : E → ℝ} {c' : E → E →L[ℝ] ℝ} (h : MatC1On K M M' c c')
    (hK : K' ⊆ K) : MatC1On K' M M' c c' where
  deriv_mat a b w hw := (h.deriv_mat a b w (hK hw)).mono hK
  deriv_const w hw := (h.deriv_const w (hK hw)).mono hK
  cont_mat a b := (h.cont_mat a b).mono hK
  cont_const := h.cont_const.mono hK
  symm w hw := h.symm w (hK hw)
  symm' w hw := h.symm' w (hK hw)

/-- The directional matrices of a `MatC1On` field are symmetric on `K`. -/
lemma MatC1On.dirMat_symm {K : Set E} {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℝ}
    {M' : E → Fin k → Fin k → E →L[ℝ] ℝ} {c : E → ℝ} {c' : E → E →L[ℝ] ℝ} (h : MatC1On K M M' c c')
    {w : E} (hw : w ∈ K) (v : E) : (dirMat (M' w) v)ᵀ = dirMat (M' w) v := by
  ext a b
  simp [dirMat, h.symm' w hw b a]

section Basis

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- `C_b = ∑ᵢ ‖bᵢ*‖`, the sum of the norms of the coordinate functionals of a basis `b`. -/
noncomputable def basisConst (b : Module.Basis ι ℝ E) : ℝ :=
  ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖

/-- `C_b ≥ 0`. -/
lemma basisConst_nonneg (b : Module.Basis ι ℝ E) : 0 ≤ basisConst b :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **A linear form is controlled by its values on a basis**: `‖D‖ ≤ C_b ∑ᵢ |D bᵢ|`. -/
lemma norm_le_basisConst_mul_sum (b : Module.Basis ι ℝ E) (D : E →L[ℝ] ℝ) :
    ‖D‖ ≤ basisConst b * ∑ i, |D (b i)| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (basisConst_nonneg b) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) fun v => ?_
  have hv : D v = ∑ i, b.repr v i * D (b i) := by
    have := congrArg D (b.sum_repr v)
    rw [map_sum] at this
    simpa [smul_eq_mul] using this.symm
  have hc : ∀ i, |b.repr v i| ≤ basisConst b * ‖v‖ := fun i => by
    have h1 : |b.repr v i| = ‖LinearMap.toContinuousLinearMap (b.coord i) v‖ := by
      simp [Real.norm_eq_abs]
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun i => ‖LinearMap.toContinuousLinearMap (b.coord i)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [hv, Real.norm_eq_abs]
  calc |∑ i, b.repr v i * D (b i)| ≤ ∑ i, |b.repr v i| * |D (b i)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ ≤ ∑ i, basisConst b * ‖v‖ * |D (b i)| := by gcongr with i; exact hc i
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- `‖D‖ₑ ≤ C_b ∑ᵢ ‖D bᵢ‖ₑ`. -/
lemma enorm_le_basisConst_mul_sum (b : Module.Basis ι ℝ E) (D : E →L[ℝ] ℝ) :
    ‖D‖ₑ ≤ ENNReal.ofReal (basisConst b) * ∑ i, ‖D (b i)‖ₑ := by
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (norm_le_basisConst_mul_sum b D)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (basisConst_nonneg b), ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  simp [Real.eNorm_eq_ofReal_abs]

end Basis

variable {m : ℕ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Joint measurability of `(y, w) ↦ ½((By)ᵀM(w)(By) - tr M(w)) + c(w)` for measurable entries. -/
lemma measurable_whitenedQuad_param [MeasurableSpace E] {M : E → Matrix (Fin m) (Fin m) ℝ} {c : E → ℝ}
    (hM : ∀ a b, Measurable fun w => M w a b) (hc : Measurable c) (B : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × E =>
      (1 / 2) * (quadForm (Bᵀ * M p.2 * B) p.1 - (M p.2).trace) + c p.2) := by
  have he : (fun p : EuclideanSpace ℝ (Fin m) × E =>
      (1 / 2) * (quadForm (Bᵀ * M p.2 * B) p.1 - (M p.2).trace) + c p.2) =
      fun p => (∑ a, ∑ b, (1 / 2) * ((B *ᵥ p.1.ofLp) a * (B *ᵥ p.1.ofLp) b - if a = b then 1 else 0) *
        M p.2 a b) + c p.2 :=
    funext fun p => by rw [half_quadForm_sub_trace_eq]
  rw [he]
  have hy : ∀ a, Continuous fun y : EuclideanSpace ℝ (Fin m) => (B *ᵥ y.ofLp) a := fun a => by
    simp only [mulVec, dotProduct]
    exact continuous_finsetSum _ fun b _ => continuous_const.mul ((PiLp.continuous_apply 2 _ b))
  apply Measurable.add _ (hc.comp measurable_snd)
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_sum
  intro b _
  refine Measurable.mul ?_ ((hM a b).comp measurable_snd)
  have hcoef : Continuous fun y : EuclideanSpace ℝ (Fin m) =>
      (1 / 2 : ℝ) * ((B *ᵥ y.ofLp) a * (B *ᵥ y.ofLp) b - if a = b then 1 else 0) :=
    continuous_const.mul (((hy a).mul (hy b)).sub continuous_const)
  exact hcoef.measurable.comp measurable_fst

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The extension by `0` off a measurable `K` of a function continuous on `K` is measurable. -/
lemma measurable_ite_of_continuousOn [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [Zero F] {f : E → F} {K : Set E}
    [DecidablePred (· ∈ K)] (hf : ContinuousOn f K) (hKm : MeasurableSet K) :
    Measurable fun w => if w ∈ K then f w else 0 :=
  hf.measurable_piecewise continuousOn_const hKm

/-- **`s`-th moment of a sum of whitened chaoses**: under `y ~ N(0,Σ)`, `BΣBᵀ = I`, `Aᵢ` symmetric, `s ≥ 1`,
`E(∑ᵢ |½((By)ᵀAᵢ(By) - tr Aᵢ) + cᵢ|)^s ≤ |ι|^{s-1} C_s ∑ᵢ ((2 tr Aᵢ²)^{s/2} + |cᵢ|^s)`. -/
lemma lintegral_sum_enorm_whitenedQuad_rpow_le {ι : Type*} [Fintype ι] {Sg B : Matrix (Fin m) (Fin m) ℝ}
    (hSg : Sg.PosSemidef) (hB : B * Sg * Bᵀ = 1) {A : ι → Matrix (Fin m) (Fin m) ℝ} (hA : ∀ i, (A i)ᵀ = A i)
    (c : ι → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    ∫⁻ y, (∑ i, ‖(1 / 2) * (quadForm (Bᵀ * A i * B) y - (A i).trace) + c i‖ₑ) ^ s
        ∂multivariateGaussian 0 Sg ≤
      (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s * ∑ i, chaosMom s (A i) (c i) := by
  have hkc : (Fintype.card ι : ℝ≥0∞) ^ (s - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _)
  have hm : ∀ i, Measurable fun y : EuclideanSpace ℝ (Fin m) =>
      ‖(1 / 2) * (quadForm (Bᵀ * A i * B) y - (A i).trace) + c i‖ₑ ^ s := fun i =>
    ((continuous_whitenedQuad (M := fun _ : Fin 1 → ℝ => A i) (c := fun _ => c i) (fun a b => continuous_const)
      continuous_const B).comp (continuous_id.prodMk (continuous_const (y := (0 : Fin 1 → ℝ))))).measurable.eNorm.pow_const s
  calc ∫⁻ y, (∑ i, ‖(1 / 2) * (quadForm (Bᵀ * A i * B) y - (A i).trace) + c i‖ₑ) ^ s
        ∂multivariateGaussian 0 Sg
      ≤ ∫⁻ y, (Fintype.card ι : ℝ≥0∞) ^ (s - 1) *
          ∑ i, ‖(1 / 2) * (quadForm (Bᵀ * A i * B) y - (A i).trace) + c i‖ₑ ^ s ∂multivariateGaussian 0 Sg :=
        lintegral_mono fun y => by
          have := ENNReal.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ)
            (f := fun i => ‖(1 / 2) * (quadForm (Bᵀ * A i * B) y - (A i).trace) + c i‖ₑ) hs
          rwa [Finset.card_univ] at this
    _ = (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * ∑ i, ∫⁻ y,
          ‖(1 / 2) * (quadForm (Bᵀ * A i * B) y - (A i).trace) + c i‖ₑ ^ s ∂multivariateGaussian 0 Sg := by
        rw [lintegral_const_mul' _ _ hkc]
        congr 1
        exact lintegral_finsetSum _ fun i _ => hm i
    _ ≤ (Fintype.card ι : ℝ≥0∞) ^ (s - 1) * ∑ i, whMomConst s * chaosMom s (A i) (c i) := by
        gcongr with i
        exact lintegral_enorm_whitenedQuad_rpow_le hSg hB (hA i) _ hs
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

section Seq

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {ι : Type*} [Fintype ι]

/-- **`o_P(1)` for a whitened Gaussian chaos field on a convex set, derivatives within the set.** Let `E` be
finite-dimensional with Haar measure `μ` and a basis `bE`, `K ⊆ E` convex and measurable with `0 < |K| < ∞` and
diameter `≤ d`, `y ~ N(0,Σₙ)`, `BₙΣₙBₙᵀ = I`, and `Fₙ(y,w) = ½((Bₙy)ᵀMₙ(w)(Bₙy) - tr Mₙ(w)) + cₙ(w)` with, for `n`
large, `Mₙ`, `cₙ` `C¹` on `K` with derivatives `M'ₙ`, `c'ₙ` within `K` and symmetric matrices (`MatC1On`). If, for
some `s > max 1 (dim E)`, `∫_K ((2 tr Mₙ²)^{s/2} + |cₙ|^s) → 0` and
`∫_K ∑ᵢ ((2 tr (∂_{bᵢ}Mₙ)²)^{s/2} + |∂_{bᵢ}cₙ|^s) → 0` (directional matrices `dirMat (M'ₙ w) bᵢ`), then
`Pₙ(∃ w ∈ K, ε ≤ |Fₙ(y,w)|) → 0` for every `ε > 0`. No regularity or measurability off `K` is needed. -/
theorem tendsto_measure_exists_whitenedQuad_within (bE : Module.Basis ι ℝ E) {m : ℕ → ℕ}
    {Sg B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hSg : ∀ n, (Sg n).PosSemidef)
    (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1)
    {M : ∀ n, E → Matrix (Fin (m n)) (Fin (m n)) ℝ} {M' : ∀ n, E → Fin (m n) → Fin (m n) → E →L[ℝ] ℝ}
    {c : ℕ → E → ℝ} {c' : ℕ → E → E →L[ℝ] ℝ} {K : Set E} (hK : Convex ℝ K) (hKm : MeasurableSet K)
    (hK0 : μ K ≠ 0) (hKt : μ K ≠ ⊤) {d : ℝ} (hd : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ d)
    (hreg : ∀ᶠ n in atTop, MatC1On K (M n) (M' n) (c n) (c' n))
    {s : ℝ} (hs1 : 1 < s) (hsk : (Module.finrank ℝ E : ℝ) < s)
    (h0 : Tendsto (fun n => ∫⁻ w in K, chaosMom s (M n w) (c n w) ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ w in K, ∑ i, chaosMom s (dirMat (M' n w) (bE i)) (c' n w (bE i)) ∂μ)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => multivariateGaussian 0 (Sg n) {y | ∃ w ∈ K,
      ε ≤ |(1 / 2) * (quadForm ((B n)ᵀ * M n w * B n) y - (M n w).trace) + c n w|}) atTop (𝓝 0) := by
  classical
  have hs1' : 1 ≤ s := hs1.le
  set Mt : ∀ n, E → Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n w => if w ∈ K then M n w else 0 with hMt
  set ct : ℕ → E → ℝ := fun n w => if w ∈ K then c n w else 0 with hct
  set Mdt : ∀ n, ι → E → Matrix (Fin (m n)) (Fin (m n)) ℝ :=
    fun n i w => if w ∈ K then dirMat (M' n w) (bE i) else 0 with hMdt
  set cdt : ℕ → ι → E → ℝ := fun n i w => if w ∈ K then c' n w (bE i) else 0 with hcdt
  set X : ∀ n, EuclideanSpace ℝ (Fin (m n)) → E → ℝ := fun n y w =>
    (1 / 2) * (quadForm ((B n)ᵀ * Mt n w * B n) y - (Mt n w).trace) + ct n w with hXdef
  set coef : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin (m n) → Fin (m n) → ℝ := fun n y a b =>
    (1 / 2) * ((B n *ᵥ y.ofLp) a * (B n *ᵥ y.ofLp) b - if a = b then 1 else 0) with hcoef
  set D : ∀ n, EuclideanSpace ℝ (Fin (m n)) → E → E →L[ℝ] ℝ := fun n y w =>
    (∑ a, ∑ b, coef n y a b • M' n w a b) + c' n w with hDdef
  set Db : ∀ n, EuclideanSpace ℝ (Fin (m n)) → E → ℝ≥0∞ := fun n y w => ENNReal.ofReal (basisConst bE) *
    ∑ i, ‖(1 / 2) * (quadForm ((B n)ᵀ * Mdt n i w * B n) y - (Mdt n i w).trace) + cdt n i w‖ₑ with hDbdef
  have hXK : ∀ n y, ∀ w ∈ K,
      X n y w = (1 / 2) * (quadForm ((B n)ᵀ * M n w * B n) y - (M n w).trace) + c n w := by
    intro n y w hw; simp only [X, Mt, ct, hw, ↓reduceIte]
  have hXsum : ∀ n y, ∀ w ∈ K, X n y w = (∑ a, ∑ b, coef n y a b * M n w a b) + c n w := by
    intro n y w hw; rw [hXK n y w hw, half_quadForm_sub_trace_eq]
  have hDdir : ∀ n y w i, w ∈ K → D n y w (bE i) =
      (1 / 2) * (quadForm ((B n)ᵀ * Mdt n i w * B n) y - (Mdt n i w).trace) + cdt n i w := by
    intro n y w i hw
    simp only [Mdt, cdt, hw, ↓reduceIte]
    rw [half_quadForm_sub_trace_eq]
    simp [D, coef, dirMat]
  have hX : ∀ᶠ n in atTop, ∀ y, ∀ w ∈ K, HasFDerivWithinAt (X n y) (D n y w) K w := by
    filter_upwards [hreg] with n hn y w hw
    have hf : HasFDerivWithinAt (fun w => (∑ a, ∑ b, coef n y a b * M n w a b) + c n w) (D n y w) K w :=
      (HasFDerivWithinAt.fun_sum fun a _ => HasFDerivWithinAt.fun_sum fun b _ =>
        (hn.deriv_mat a b w hw).const_mul (coef n y a b)).add (hn.deriv_const w hw)
    exact hf.congr (fun w' hw' => hXsum n y w' hw') (hXsum n y w hw)
  have hD : ∀ᶠ n in atTop, ∀ y, ContinuousOn (D n y) K := by
    filter_upwards [hreg] with n hn y
    exact (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      (hn.cont_mat a b).const_smul (coef n y a b)).add hn.cont_const
  have hDb : ∀ᶠ n in atTop, ∀ y, ∀ w ∈ K, ‖D n y w‖ₑ ≤ Db n y w := by
    filter_upwards with n y w hw
    refine (enorm_le_basisConst_mul_sum bE _).trans (le_of_eq ?_)
    simp only [Db]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hDdir n y w i hw]
  have hXm : ∀ᶠ n in atTop, Measurable (uncurry (X n)) := by
    filter_upwards [hreg] with n hn
    refine measurable_whitenedQuad_param (M := Mt n) (c := ct n) (fun a b => ?_) ?_ (B n)
    · have : (fun w => Mt n w a b) = fun w => if w ∈ K then M n w a b else 0 := by
        funext w; by_cases hw : w ∈ K <;> simp [Mt, hw]
      rw [this]
      exact measurable_ite_of_continuousOn (fun w hw => (hn.deriv_mat a b w hw).continuousWithinAt) hKm
    · exact measurable_ite_of_continuousOn (fun w hw => (hn.deriv_const w hw).continuousWithinAt) hKm
  have hDbm : ∀ᶠ n in atTop, Measurable (uncurry (Db n)) := by
    filter_upwards [hreg] with n hn
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
    refine (measurable_whitenedQuad_param (M := Mdt n i) (c := cdt n i) (fun a b => ?_) ?_ (B n)).eNorm
    · have : (fun w => Mdt n i w a b) = fun w => if w ∈ K then M' n w a b (bE i) else 0 := by
        funext w; by_cases hw : w ∈ K <;> simp [Mdt, dirMat, hw]
      rw [this]
      exact measurable_ite_of_continuousOn ((hn.cont_mat a b).clm_apply continuousOn_const) hKm
    · exact measurable_ite_of_continuousOn (hn.cont_const.clm_apply continuousOn_const) hKm
  have h0' : Tendsto (fun n => ∫⁻ w in K, ∫⁻ y, ‖X n y w‖ₑ ^ s ∂multivariateGaussian 0 (Sg n) ∂μ)
      atTop (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul h0 (Or.inr (whMomConst_ne_top hs1'))
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hreg] with n hn
    rw [← lintegral_const_mul' _ _ (whMomConst_ne_top hs1')]
    refine setLIntegral_mono' hKm fun w hw => ?_
    have hrw : ∀ y, X n y w = (1 / 2) * (quadForm ((B n)ᵀ * M n w * B n) y - (M n w).trace) + c n w :=
      fun y => hXK n y w hw
    simp only [hrw]
    exact lintegral_enorm_whitenedQuad_rpow_le (hSg n) (hB n) (hn.symm w hw) _ hs1'
  set Cst : ℝ≥0∞ := ENNReal.ofReal (basisConst bE) ^ s * ((Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s)
  have hCst : Cst ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top _))
        (whMomConst_ne_top hs1'))
  have h1' : Tendsto (fun n => ∫⁻ w in K, ∫⁻ y, Db n y w ^ s ∂multivariateGaussian 0 (Sg n) ∂μ)
      atTop (𝓝 0) := by
    have hl := ENNReal.Tendsto.const_mul h1 (Or.inr hCst)
    rw [mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hreg] with n hn
    rw [← lintegral_const_mul' _ _ hCst]
    refine setLIntegral_mono' hKm fun w hw => ?_
    have hrw : ∀ y, Db n y w ^ s = ENNReal.ofReal (basisConst bE) ^ s * (∑ i,
        ‖(1 / 2) * (quadForm ((B n)ᵀ * dirMat (M' n w) (bE i) * B n) y - (dirMat (M' n w) (bE i)).trace) +
          c' n w (bE i)‖ₑ) ^ s := fun y => by
      simp only [Db, Mdt, cdt, hw, ↓reduceIte]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    simp only [hrw]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
    calc _ ≤ ENNReal.ofReal (basisConst bE) ^ s * ((Fintype.card ι : ℝ≥0∞) ^ (s - 1) * whMomConst s *
          ∑ i, chaosMom s (dirMat (M' n w) (bE i)) (c' n w (bE i))) := by
          gcongr
          exact lintegral_sum_enorm_whitenedQuad_rpow_le (hSg n) (hB n) (fun i => hn.dirMat_symm hw (bE i)) _
            hs1'
      _ = _ := by simp only [Cst]; ring
  have hmain := tendsto_measure_exists_morrey_within_eventually μ
    (P := fun n => multivariateGaussian 0 (Sg n)) hK hKm hK0 hKt hX hD hDb hXm hDbm hd hs1 hsk h0' h1' hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain (fun _ => zero_le) fun n =>
    measure_mono fun y ⟨w, hw, h⟩ => ⟨w, hw, ?_⟩
  rw [hXK n y w hw]; exact h

end Seq

end GaussianWithin

section ConvexNuisance

open GaussianLean ProbabilityTheory Matrix

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] (ν : Measure N) [ν.IsAddHaarMeasure]

omit [MeasurableSpace N] [BorelSpace N] in
/-- `dim ((Fin q → ℝ) × N) = q + dim N`. -/
lemma finrank_fun_prod : Module.finrank ℝ ((Fin q → ℝ) × N) = q + Module.finrank ℝ N := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]

/-- **Geometry of `K_T = [-T,T]^q × H`** for `T > 0` and `H` convex compact with nonempty interior: `K_T` is convex
and measurable, has positive finite measure for `volume ⊗ ν`, and finite diameter. -/
lemma cubeProd_props {H : Set N} (hHc : Convex ℝ H) (hHk : IsCompact H) (hHi : (interior H).Nonempty)
    {T : ℝ} (hT : 0 < T) :
    Convex ℝ ((Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H) ∧
      MeasurableSet ((Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H) ∧
      ((volume : Measure (Fin q → ℝ)).prod ν) ((Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H) ≠ 0 ∧
      ((volume : Measure (Fin q → ℝ)).prod ν) ((Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H) ≠ ⊤ ∧
      ∃ d : ℝ, ∀ x ∈ (Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H,
        ∀ y ∈ (Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H, ‖y - x‖ ≤ d := by
  have hKb := cube_eq_box (ι := Fin q) T
  have hνH0 : ν H ≠ 0 := (Measure.measure_pos_of_nonempty_interior ν hHi).ne'
  have hνHt : ν H ≠ ⊤ := hHk.measure_lt_top.ne
  refine ⟨(convex_pi fun _ _ => convex_Icc _ _).prod hHc,
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod hHk.isClosed.measurableSet, ?_, ?_, ?_⟩
  · rw [Measure.prod_prod, hKb]
    exact mul_ne_zero (volume_box_ne_zero _ (by positivity)) hνH0
  · rw [Measure.prod_prod, hKb]
    exact ENNReal.mul_ne_top (volume_box_ne_top _ _) hνHt
  · obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hHk.isBounded
    refine ⟨max (2 * T) C, fun x hx y hy => ?_⟩
    rw [Prod.norm_def]
    refine max_le_max ?_ ?_
    · rw [hKb] at hx hy
      exact norm_sub_le_of_mem_box (by positivity) hx.1 hy.1
    · rw [Prod.snd_sub, ← dist_eq_norm]; exact hC hy.2 hx.2

/-- **Gaussian uniform LAN, uniformly over a convex compact nuisance set, derivatives within (Morrey route).**
Under `Pₙ = N(0,Σₙ)` with a whitening `BₙΣₙBₙᵀ = I`, let the remainder at `(u,η)`, `η ∈ H`, be the whitened chaos
`Gₙ(u,η)(y) - (uᵀZₙ(y) - ½uᵀΓₙu) = ½((Bₙy)ᵀMₙ(u,η)(Bₙy) - tr Mₙ(u,η)) + cₙ(u,η)`, where the nuisance `η` ranges
directly over `H ⊆ N`, a convex compact set with nonempty interior in a finite-dimensional normed space with Haar
measure `ν` (no parametrization). Let `K_T = [-T,T]^q × H`, `bE` a basis of `(Fin q → ℝ) × N`. If for every `T`,
eventually in `n`, `Mₙ`, `cₙ` are `C¹` on `K_T` with derivatives `M'ₙ`, `c'ₙ` within `K_T` and symmetric matrices
(`MatC1On`), and for one `s > max 1 (q + dim N)` and every `T`:
`∫_{K_T} ((2 tr Mₙ²)^{s/2} + |cₙ|^s) d(u,η) → 0` and
`∫_{K_T} ∑ᵢ ((2 tr (∂_{bᵢ}Mₙ)²)^{s/2} + |∂_{bᵢ}cₙ|^s) d(u,η) → 0` (`d(u,η) = volume ⊗ ν`),
then `UnifQuadApproxOn` on `H₁ = H`. -/
theorem unifQuadApproxOn_of_convex_gaussian_morrey {ι : Type*} [Fintype ι]
    (bE : Module.Basis ι ℝ ((Fin q → ℝ) × N)) {m : ℕ → ℕ}
    {Sg B : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hSg : ∀ n, (Sg n).PosSemidef)
    (hB : ∀ n, B n * Sg n * (B n)ᵀ = 1)
    {G : ∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ}
    {Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    {H : Set N} (hHc : Convex ℝ H) (hHk : IsCompact H) (hHi : (interior H).Nonempty)
    {M : ∀ n, (Fin q → ℝ) × N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {M' : ∀ n, (Fin q → ℝ) × N → Fin (m n) → Fin (m n) → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    {c : ℕ → (Fin q → ℝ) × N → ℝ} {c' : ℕ → (Fin q → ℝ) × N → ((Fin q → ℝ) × N) →L[ℝ] ℝ}
    (hrem : ∀ n y u, ∀ η ∈ H, G n u η y - quadCrit (Γ n) (Z n y) u =
      (1 / 2) * (quadForm ((B n)ᵀ * M n (u, η) * B n) y - (M n (u, η)).trace) + c n (u, η))
    (hreg : ∀ T : ℝ, ∀ᶠ n in atTop,
      MatC1On ((Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H) (M n) (M' n) (c n) (c' n))
    {s : ℝ} (hs1 : 1 < s) (hsk : ((q + Module.finrank ℝ N : ℕ) : ℝ) < s)
    (hlim0 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in (Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H,
      chaosMom s (M n w) (c n w) ∂(volume.prod ν)) atTop (𝓝 0))
    (hlim1 : ∀ T : ℝ, Tendsto (fun n => ∫⁻ w in (Set.univ.pi fun _ : Fin q => Icc (-T) T) ×ˢ H,
      ∑ i, chaosMom s (dirMat (M' n w) (bE i)) (c' n w (bE i)) ∂(volume.prod ν)) atTop (𝓝 0)) :
    UnifQuadApproxOn (fun n => multivariateGaussian 0 (Sg n)) G Z Γ H := by
  intro T ε hε
  set T' : ℝ := max T 1
  have hT'0 : 0 < T' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨hK, hKm, hK0, hKt, d, hd⟩ := cubeProd_props ν hHc hHk hHi (q := q) hT'0
  have hsk' : (Module.finrank ℝ ((Fin q → ℝ) × N) : ℝ) < s := by rwa [finrank_fun_prod]
  have hmain := tendsto_measure_exists_whitenedQuad_within (volume.prod ν) bE hSg hB hK hKm hK0 hKt hd
    (hreg T') hs1 hsk' (hlim0 T') (hlim1 T') hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain (fun _ => zero_le) fun n => ?_
  refine measure_mono fun y ⟨u, hu, η, hη, hεu⟩ => ⟨(u, η), ⟨fun i hi => ?_, hη⟩, ?_⟩
  · exact Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _) (mem_cube_of_norm_le hu i hi)
  · rw [hrem n y u η hη] at hεu; exact hεu

end ConvexNuisance

end AsymptoticStats
