import Mathlib

/-!
# Brunn–Minkowski and Prékopa–Leindler in dimension one

First layer towards **Anderson's lemma** (`P(X + a ∈ C) ≤ P(X ∈ C)` for a centred Gaussian `X` and
a symmetric convex set `C`), via Prékopa–Leindler and log-concavity. Mathlib has neither
Brunn–Minkowski nor Prékopa–Leindler.

## Main results

* `volume_add_le_volume_add_of_isCompact`: `|A| + |B| ≤ |A + B|` for nonempty compact `A, B ⊆ ℝ`.
* `volume_add_le_volume_add`: the same for nonempty measurable `A, B` (via inner regularity).
* `smul_volume_add_le`, `volume_convexCombo_ge`: `(1-λ)|A| + λ|B| ≤ |(1-λ)•A + λ•B|`.
* `prekopaLeindler_additive_of_normalized`, `prekopaLeindler_of_normalized`: the additive and
  multiplicative Prékopa–Leindler inequality for `f, g ≤ 1` with `sup f = sup g = 1`
  (layer-cake formula + Brunn–Minkowski on superlevel sets + weighted AM–GM).
* `prekopaLeindler_of_bddAbove`: for bounded `f, g` (normalisation by the suprema).
* `prekopaLeindler_lintegral`: **one-dimensional Prékopa–Leindler**, lower-integral form, for
  arbitrary nonnegative measurable `f, g` and measurable `h` (truncation + monotone convergence):
  `h((1-λ)x+λy) ≥ f(x)^(1-λ) g(y)^λ ∀ x y → (∫⁻ f)^(1-λ) (∫⁻ g)^λ ≤ ∫⁻ h`.
* `prekopaLeindler`: Bochner-integral form (`h` integrable).
* `IsLogConcave` (definition), `IsLogConcave.le_apply_smul_of_even`,
  `IsLogConcave.le_apply_zero_of_even`, `IsLogConcave.antitoneOn_Ici_of_even`: symmetric
  log-concave functions are maximal at `0` and decrease along rays.
* `IsLogConcave.marginal`: marginals `x ↦ ∫⁻ y, F (x, y)` of measurable log-concave
  `F : ℝ × ℝ → ℝ` are log-concave (the induction step of the `d`-dimensional theorem).

## What remains for the `d`-dimensional theorem and Anderson's lemma

1. `d`-dimensional Prékopa–Leindler on `ℝ × ℝ^(d-1)` (or `EuclideanSpace ℝ (Fin d)`): induction
   on `d` using `IsLogConcave.marginal`'s argument with `F(x, ·)` on `ℝ^(d-1)` (needs the
   inductive hypothesis in lower-integral form, Tonelli `lintegral_prod`, and a measurable
   equivalence `ℝ^d ≃ ℝ × ℝ^(d-1)` preserving Lebesgue measure).
2. Consequence: a measure with log-concave density (e.g. a centred Gaussian) is log-concave:
   `μ((1-λ)A + λB) ≥ μ(A)^(1-λ) μ(B)^λ` (apply PL to `f = ρ·1_A`, `g = ρ·1_B`, `h = ρ·1_{(1-λ)A+λB}`;
   measurability of `(1-λ)A + λB` must be handled, e.g. for convex `A, B` or via outer measure).
3. Anderson: for symmetric convex `C` and log-concave symmetric density, `a ↦ μ(C - a)` is
   log-concave (since `C - ((1-λ)a + λb) ⊇ (1-λ)(C - a) + λ(C - b)` by convexity) and even, hence
   maximal at `0` by `IsLogConcave.le_apply_zero_of_even`; degenerate Gaussians
   (`multivariateGaussian` with singular covariance) need a separate reduction to the support.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal NNReal

namespace AsymptoticStats

/-- **One-dimensional Brunn–Minkowski inequality for compact sets**: for nonempty compact
`A, B ⊆ ℝ`, `volume A + volume B ≤ volume (A + B)`. -/
theorem volume_add_le_volume_add_of_isCompact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  set a := sSup A
  set b := sInf B
  have ha : a ∈ A := hA.sSup_mem hA0
  have hb : b ∈ B := hB.sInf_mem hB0
  set T₁ := (b +ᵥ A) ∩ Iio (a + b)
  set T₂ := a +ᵥ B
  have h1 : volume A ≤ volume T₁ := by
    calc volume A = volume (b +ᵥ A) := (measure_vadd _ _ _).symm
    _ ≤ volume (T₁ ∪ {a + b}) := by
        refine measure_mono ?_
        rintro x ⟨y, hy, rfl⟩
        have : y ≤ a := le_csSup hA.bddAbove hy
        rcases this.lt_or_eq with h | h
        · left
          exact ⟨⟨y, hy, rfl⟩, by simp only [vadd_eq_add, mem_Iio]; linarith⟩
        · right
          simp [h, add_comm]
    _ ≤ volume T₁ + volume ({a + b} : Set ℝ) := measure_union_le _ _
    _ = volume T₁ := by simp
  have h2 : volume B = volume T₂ := (measure_vadd _ _ _).symm
  have hdisj : Disjoint T₁ T₂ := by
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    obtain ⟨y, hy, rfl⟩ := hx2
    have : b ≤ y := csInf_le hB.bddBelow hy
    have := hx1.2
    simp only [vadd_eq_add, mem_Iio] at this
    linarith
  have hsub : T₁ ∪ T₂ ⊆ A + B := by
    refine union_subset ?_ ?_
    · rintro x ⟨⟨y, hy, rfl⟩, -⟩
      exact ⟨y, hy, b, hb, by simp [add_comm]⟩
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨a, ha, y, hy, by simp⟩
  calc volume A + volume B ≤ volume T₁ + volume T₂ := by rw [h2]; gcongr
    _ = volume (T₁ ∪ T₂) :=
        (measure_union hdisj (hB.isClosed.measurableSet.const_vadd a)).symm
    _ ≤ volume (A + B) := measure_mono hsub

/-- **One-dimensional Brunn–Minkowski inequality**: for nonempty measurable `A, B ⊆ ℝ`,
`volume A + volume B ≤ volume (A + B)` (the sumset `A + B` need not be measurable; `volume` is
the outer measure on it). -/
theorem volume_add_le_volume_add {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  obtain ⟨a0, ha0⟩ := hA0
  obtain ⟨b0, hb0⟩ := hB0
  have key : ∀ K ⊆ A, ∀ L ⊆ B, IsCompact K → IsCompact L →
      volume K + volume L ≤ volume (A + B) := by
    intro K hK L hL hKc hLc
    calc volume K + volume L ≤ volume (insert a0 K) + volume (insert b0 L) := by
          gcongr <;> exact subset_insert _ _
    _ ≤ volume (insert a0 K + insert b0 L) :=
          volume_add_le_volume_add_of_isCompact (hKc.insert a0) (hLc.insert b0)
            (insert_nonempty _ _) (insert_nonempty _ _)
    _ ≤ volume (A + B) :=
          measure_mono (add_subset_add (insert_subset ha0 hK) (insert_subset hb0 hL))
  rw [hA.measure_eq_iSup_isCompact, hB.measure_eq_iSup_isCompact]
  refine ENNReal.biSup_add_biSup_le' (p := fun K => K ⊆ A) (q := fun L => L ⊆ B)
    ⟨∅, empty_subset _⟩ ⟨∅, empty_subset _⟩ fun K hK L hL => ?_
  by_cases hKc : IsCompact K <;> by_cases hLc : IsCompact L
  · simpa [hKc, hLc] using key K hK L hL hKc hLc
  · simpa [hKc, hLc] using key K hK ∅ (empty_subset _) hKc isCompact_empty
  · simpa [hKc, hLc] using key ∅ (empty_subset _) L hL isCompact_empty hLc
  · simp [hKc, hLc]

/-- **Brunn–Minkowski with weights**: for nonempty measurable `A, B ⊆ ℝ` and `s, t > 0`,
`s · volume A + t · volume B ≤ volume (s • A + t • B)`. -/
theorem smul_volume_add_le {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ENNReal.ofReal s * volume A + ENNReal.ofReal t * volume B ≤ volume (s • A + t • B) := by
  have := volume_add_le_volume_add (hA.const_smul₀ s) (hB.const_smul₀ t) (hA0.smul_set)
    (hB0.smul_set)
  simpa [Measure.addHaar_smul, abs_of_pos hs, abs_of_pos ht] using this

/-- **Brunn–Minkowski, convex-combination form**: for `0 < λ < 1` and nonempty measurable
`A, B ⊆ ℝ`, `(1 - λ) · volume A + λ · volume B ≤ volume ((1 - λ) • A + λ • B)`. -/
theorem volume_convexCombo_ge {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ENNReal.ofReal (1 - l) * volume A + ENNReal.ofReal l * volume B ≤
      volume ((1 - l) • A + l • B) :=
  smul_volume_add_le hA hB hA0 hB0 (by linarith) hl0

/-- Superlevel sets under the Prékopa–Leindler hypothesis: for `t > 0`,
`(1 - λ) • {f > t} + λ • {g > t} ⊆ {h > t}`. -/
theorem convexCombo_superlevel_subset {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g h : ℝ → ℝ}
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) {t : ℝ} (ht : 0 < t) :
    (1 - l) • {x | t < f x} + l • {y | t < g y} ⊆ {z | t < h z} := by
  rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  simp only [mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
  calc t = t ^ (1 - l) * t ^ l := by rw [← Real.rpow_add ht]; simp
    _ < f x ^ (1 - l) * g y ^ l :=
        mul_lt_mul'' (Real.rpow_lt_rpow ht.le hx (by linarith)) (Real.rpow_lt_rpow ht.le hy hl0)
          (by positivity) (by positivity)
    _ ≤ _ := hfgh x y

/-- The pointwise layer inequality behind Prékopa–Leindler, for functions normalised by
`f, g ≤ 1` and `sup f = sup g = 1`: for every `t > 0`,
`(1 - λ) · |{f > t}| + λ · |{g > t}| ≤ |{h > t}|`. -/
theorem layer_ineq_of_normalized {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) {f g h : ℝ → ℝ}
    (hfm : Measurable f) (hgm : Measurable g)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfsup : ∀ t < 1, ∃ x, t < f x) (hgsup : ∀ t < 1, ∃ x, t < g x)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (1 - l) * volume {x | t < f x} + ENNReal.ofReal l * volume {y | t < g y} ≤
      volume {z | t < h z} := by
  rcases lt_or_ge t 1 with ht1 | ht1
  · obtain ⟨x0, hx0⟩ := hfsup t ht1
    obtain ⟨y0, hy0⟩ := hgsup t ht1
    calc _ ≤ volume ((1 - l) • {x | t < f x} + l • {y | t < g y}) :=
          volume_convexCombo_ge (measurableSet_lt measurable_const hfm)
            (measurableSet_lt measurable_const hgm) ⟨x0, hx0⟩ ⟨y0, hy0⟩ hl0 hl1
      _ ≤ _ := measure_mono (convexCombo_superlevel_subset hl0 hl1 hfgh ht)
  · have hF : {x | t < f x} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; linarith [hf1 x]
    have hG : {y | t < g y} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; linarith [hg1 x]
    simp [hF, hG]

/-- A function satisfying the Prékopa–Leindler hypothesis with nonnegative `f, g` is itself
nonnegative (take `x = y = z`). -/
theorem nonneg_of_pl_hyp {l : ℝ} {f g h : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) (z : ℝ) : 0 ≤ h z := by
  have := hfgh z z
  rw [show (1 - l) * z + l * z = z by ring] at this
  exact le_trans (by have := hf z; have := hg z; positivity) this

/-- **Prékopa–Leindler, additive form, normalised case.** Let `0 < λ < 1`, and let `f, g, h`
be nonnegative measurable functions on `ℝ` with `f, g ≤ 1`, `sup f = sup g = 1` and
`h((1-λ)x + λy) ≥ f(x)^(1-λ) g(y)^λ`. Then `(1-λ) ∫ f + λ ∫ g ≤ ∫ h` (lower Lebesgue integrals
of `ENNReal.ofReal ∘ ·`). -/
theorem prekopaLeindler_additive_of_normalized {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfsup : ∀ t < 1, ∃ x, t < f x) (hgsup : ∀ t < 1, ∃ x, t < g x)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    ENNReal.ofReal (1 - l) * (∫⁻ x, ENNReal.ofReal (f x)) +
        ENNReal.ofReal l * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  have hh0 := nonneg_of_pl_hyp hf0 hg0 hfgh
  have ef := lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf0) hfm.aemeasurable
  have eg := lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hg0) hgm.aemeasurable
  have eh := lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hh0) hhm.aemeasurable
  rw [ef, eg, eh]
  calc _ ≤ (∫⁻ t in Ioi 0, ENNReal.ofReal (1 - l) * volume {x | t < f x}) +
        ∫⁻ t in Ioi 0, ENNReal.ofReal l * volume {x | t < g x} :=
        add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _)
    _ ≤ ∫⁻ t in Ioi 0, (ENNReal.ofReal (1 - l) * volume {x | t < f x} +
        ENNReal.ofReal l * volume {x | t < g x}) := le_lintegral_add _ _
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun t ht =>
        layer_ineq_of_normalized hl0 hl1 hfm hgm hf1 hg1 hfsup hgsup hfgh ht

/-- **Prékopa–Leindler, multiplicative form, normalised case** (`f, g ≤ 1`,
`sup f = sup g = 1`): `(∫ f)^(1-λ) (∫ g)^λ ≤ ∫ h`. Follows from the additive form by weighted
AM–GM. -/
theorem prekopaLeindler_of_normalized {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfsup : ∀ t < 1, ∃ x, t < f x) (hgsup : ∀ t < 1, ∃ x, t < g x)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ^ l ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  have := ENNReal.geom_mean_le_arith_mean2_weighted (Real.toNNReal (1 - l)) (Real.toNNReal l)
    (∫⁻ x, ENNReal.ofReal (f x)) (∫⁻ x, ENNReal.ofReal (g x))
    (by rw [← Real.toNNReal_add (by linarith) hl0.le]; simp)
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hl0.le] at this
  refine this.trans ?_
  simpa only [ENNReal.ofReal] using prekopaLeindler_additive_of_normalized hl0 hl1 hf0 hg0 hfm
    hgm hhm hf1 hg1 hfsup hgsup hfgh

/-- Scaling inside a lower integral: `∫⁻ ofReal (φ / c) = ofReal c⁻¹ * ∫⁻ ofReal φ` for `c > 0`. -/
theorem lintegral_ofReal_div_const {φ : ℝ → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal (φ x / c) = ENNReal.ofReal c⁻¹ * ∫⁻ x, ENNReal.ofReal (φ x) := by
  rw [← lintegral_const_mul _ hφ.ennreal_ofReal]
  congr 1
  ext x
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]

/-- **Prékopa–Leindler for bounded functions.** Let `0 < λ < 1` and let `f, g, h : ℝ → ℝ` be
measurable, `f, g ≥ 0` bounded above, with `h((1-λ)x + λy) ≥ f(x)^(1-λ) g(y)^λ` for all `x, y`.
Then `(∫ f)^(1-λ) (∫ g)^λ ≤ ∫ h` (lower Lebesgue integrals). Proof: normalise by `sup f`, `sup g`. -/
theorem prekopaLeindler_of_bddAbove {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g))
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ^ l ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  set F := ⨆ x, f x
  set G := ⨆ x, g x
  have hfF : ∀ x, f x ≤ F := fun x => le_ciSup hfb x
  have hgG : ∀ x, g x ≤ G := fun x => le_ciSup hgb x
  have hF0 : 0 ≤ F := (hf0 0).trans (hfF 0)
  have hG0 : 0 ≤ G := (hg0 0).trans (hgG 0)
  rcases hF0.eq_or_lt with hF | hF
  · have : ∫⁻ x, ENNReal.ofReal (f x) = 0 := by
      simp [show ∀ x, f x = 0 from fun x => le_antisymm (hF ▸ hfF x) (hf0 x)]
    rw [this, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
    exact bot_le
  rcases hG0.eq_or_lt with hG | hG
  · have : ∫⁻ x, ENNReal.ofReal (g x) = 0 := by
      simp [show ∀ x, g x = 0 from fun x => le_antisymm (hG ▸ hgG x) (hg0 x)]
    rw [this, ENNReal.zero_rpow_of_pos hl0, mul_zero]
    exact bot_le
  set c := F ^ (1 - l) * G ^ l with hc_def
  have hc : 0 < c := by positivity
  have key := prekopaLeindler_of_normalized hl0 hl1 (f := fun x => f x / F)
    (g := fun y => g y / G) (h := fun z => h z / c)
    (fun x => div_nonneg (hf0 x) hF.le) (fun x => div_nonneg (hg0 x) hG.le)
    (hfm.div_const F) (hgm.div_const G) (hhm.div_const c)
    (fun x => (div_le_one hF).2 (hfF x)) (fun x => (div_le_one hG).2 (hgG x))
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * F < F by nlinarith)
      exact ⟨x, (lt_div_iff₀ hF).2 hx⟩)
    (fun t ht => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show t * G < G by nlinarith)
      exact ⟨x, (lt_div_iff₀ hG).2 hx⟩)
    (fun x y => by
      rw [Real.div_rpow (hf0 x) hF.le, Real.div_rpow (hg0 y) hG.le, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hfgh x y) hc.le)
  beta_reduce at key
  rw [lintegral_ofReal_div_const hfm hF, lintegral_ofReal_div_const hgm hG,
    lintegral_ofReal_div_const hhm hc, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1 - l),
    ENNReal.mul_rpow_of_nonneg _ _ hl0.le] at key
  have hcc : ENNReal.ofReal F⁻¹ ^ (1 - l) * ENNReal.ofReal G⁻¹ ^ l = ENNReal.ofReal c⁻¹ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hl0.le, ← ENNReal.ofReal_mul (by positivity),
      Real.inv_rpow hF.le, Real.inv_rpow hG.le, ← mul_inv]
  have hc' : ENNReal.ofReal c⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_le_mul_iff_right hc' ENNReal.ofReal_ne_top).1 ?_
  calc _ = ENNReal.ofReal F⁻¹ ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) *
        (ENNReal.ofReal G⁻¹ ^ l * (∫⁻ x, ENNReal.ofReal (g x)) ^ l) := by rw [← hcc]; ring
    _ ≤ _ := key

/-- Monotone truncation: `∫⁻ ofReal φ = ⨆ n, ∫⁻ ofReal (min φ n)`. -/
theorem lintegral_ofReal_eq_iSup_min {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫⁻ x, ENNReal.ofReal (φ x) = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (min (φ x) n) := by
  rw [← lintegral_iSup (fun n => (hφ.min measurable_const).ennreal_ofReal)
    (fun m n hmn x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn)))]
  congr 1
  ext x
  apply le_antisymm
  · obtain ⟨n, hn⟩ := exists_nat_ge (φ x)
    exact le_iSup_of_le n (by rw [min_eq_left hn])
  · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- **Prékopa–Leindler inequality in dimension one** (lower-integral form). Let `0 < λ < 1` and
let `f, g, h : ℝ → ℝ` be measurable with `f, g ≥ 0` and
`h((1-λ)x + λy) ≥ f(x)^(1-λ) g(y)^λ` for all `x, y`. Then
`(∫⁻ f)^(1-λ) (∫⁻ g)^λ ≤ ∫⁻ h`. No integrability or boundedness is assumed (unbounded `f, g`
are handled by truncation and monotone convergence; infinite integrals are allowed). -/
theorem prekopaLeindler_lintegral {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ^ l ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  have hn : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (min (f x) n)) ^ (1 - l) *
      (∫⁻ x, ENNReal.ofReal (min (g x) n)) ^ l ≤ ∫⁻ x, ENNReal.ofReal (h x) := fun n =>
    prekopaLeindler_of_bddAbove hl0 hl1 (fun x => le_min (hf0 x) n.cast_nonneg)
      (fun x => le_min (hg0 x) n.cast_nonneg) (hfm.min measurable_const)
      (hgm.min measurable_const) hhm ⟨n, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩
      ⟨n, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩ fun x y =>
      (hfgh x y).trans' (mul_le_mul
        (Real.rpow_le_rpow (le_min (hf0 x) n.cast_nonneg) (min_le_left _ _) (by linarith))
        (Real.rpow_le_rpow (le_min (hg0 y) n.cast_nonneg) (min_le_left _ _) hl0.le)
        (by have := le_min (hg0 y) n.cast_nonneg; positivity) (by have := hf0 x; positivity))
  have mono : ∀ (φ : ℝ → ℝ) {m n : ℕ}, m ≤ n →
      ∫⁻ x, ENNReal.ofReal (min (φ x) m) ≤ ∫⁻ x, ENNReal.ofReal (min (φ x) n) :=
    fun φ m n hmn => lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn))
  rw [lintegral_ofReal_eq_iSup_min hfm, lintegral_ofReal_eq_iSup_min hgm,
    ENNReal.iSup_rpow_of_pos (by linarith), ENNReal.iSup_rpow_of_pos hl0, ENNReal.iSup_mul]
  refine iSup_le fun m => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  calc _ ≤ (∫⁻ x, ENNReal.ofReal (min (f x) (max m n : ℕ))) ^ (1 - l) *
        (∫⁻ x, ENNReal.ofReal (min (g x) (max m n : ℕ))) ^ l :=
        mul_le_mul' (ENNReal.rpow_le_rpow (mono f (le_max_left m n)) (by linarith))
          (ENNReal.rpow_le_rpow (mono g (le_max_right m n)) hl0.le)
    _ ≤ _ := hn _

/-- **Prékopa–Leindler inequality in dimension one** (Bochner-integral form). Let `0 < λ < 1`,
let `f, g, h : ℝ → ℝ` be measurable, `f, g ≥ 0`, `h` integrable, with
`h((1-λ)x + λy) ≥ f(x)^(1-λ) g(y)^λ` for all `x, y`. Then `(∫ f)^(1-λ) (∫ g)^λ ≤ ∫ h`.
(Integrability of `f, g` is not needed: a non-integrable one has Bochner integral `0`.) -/
theorem prekopaLeindler {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h) (hhi : Integrable h)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫ x, f x) ^ (1 - l) * (∫ x, g x) ^ l ≤ ∫ x, h x := by
  have hh0 := nonneg_of_pl_hyp hf0 hg0 hfgh
  have key := prekopaLeindler_lintegral hl0 hl1 hf0 hg0 hfm hgm hhm hfgh
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hgm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hhm.aestronglyMeasurable,
    ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (hhi.lintegral_lt_top).ne key

/-! ### Log-concave functions -/

/-- A function `F : E → ℝ` on a real vector space is **log-concave** if it is nonnegative and
`F((1-λ)x + λy) ≥ F(x)^(1-λ) F(y)^λ` for all `x, y` and `0 < λ < 1`. -/
def IsLogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → ℝ) : Prop :=
  (∀ x, 0 ≤ F x) ∧
    ∀ x y : E, ∀ l : ℝ, 0 < l → l < 1 → F x ^ (1 - l) * F y ^ l ≤ F ((1 - l) • x + l • y)

/-- A symmetric (`F (-x) = F x`) log-concave function is nondecreasing towards the origin along
rays: `F x ≤ F (c • x)` for `0 ≤ c ≤ 1`. -/
theorem IsLogConcave.le_apply_smul_of_even {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → ℝ} (hF : IsLogConcave F) (heven : ∀ x, F (-x) = F x) (x : E) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : F x ≤ F (c • x) := by
  rcases hc1.lt_or_eq with hc1 | rfl
  · set μ := (1 + c) / 2
    have hμ0 : 0 < μ := by positivity
    have hμ1 : μ < 1 := by simp only [μ]; linarith
    have hpt : (1 - μ) • (-x) + μ • x = c • x := by
      rw [smul_neg, neg_add_eq_sub, ← sub_smul]
      congr 1
      simp only [μ]
      ring
    have := hF.2 (-x) x μ hμ0 hμ1
    rw [heven, hpt, ← Real.rpow_add' (hF.1 x) (by ring_nf; norm_num), sub_add_cancel,
      Real.rpow_one] at this
    exact this
  · rw [one_smul]

/-- A symmetric log-concave function attains its maximum at the origin: `F x ≤ F 0`. -/
theorem IsLogConcave.le_apply_zero_of_even {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : E → ℝ} (hF : IsLogConcave F) (heven : ∀ x, F (-x) = F x) (x : E) : F x ≤ F 0 := by
  simpa using hF.le_apply_smul_of_even heven x le_rfl zero_le_one

/-- A symmetric log-concave function on `ℝ` is antitone on `[0, ∞)` (unimodality). -/
theorem IsLogConcave.antitoneOn_Ici_of_even {F : ℝ → ℝ} (hF : IsLogConcave F)
    (heven : ∀ x, F (-x) = F x) : AntitoneOn F (Ici 0) := by
  intro s hs t ht hst
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | htpos
  · rw [le_antisymm hst hs]
  · have := hF.le_apply_smul_of_even heven t (c := s / t) (div_nonneg hs htpos.le)
      ((div_le_one htpos).2 hst)
    rwa [smul_eq_mul, div_mul_cancel₀ _ htpos.ne'] at this

/-- **Marginals of log-concave functions are log-concave** (the induction step of the
`d`-dimensional Prékopa–Leindler theorem, in dimension `1 + 1`): if `F : ℝ × ℝ → ℝ` is
measurable and log-concave, then `M x = ∫⁻ y, F (x, y)` satisfies
`M((1-λ)x₀ + λx₁) ≥ M(x₀)^(1-λ) M(x₁)^λ`. -/
theorem IsLogConcave.marginal {F : ℝ × ℝ → ℝ} (hF : IsLogConcave F) (hFm : Measurable F)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (x₀ x₁ : ℝ) :
    (∫⁻ y, ENNReal.ofReal (F (x₀, y))) ^ (1 - l) * (∫⁻ y, ENNReal.ofReal (F (x₁, y))) ^ l ≤
      ∫⁻ y, ENNReal.ofReal (F ((1 - l) * x₀ + l * x₁, y)) :=
  prekopaLeindler_lintegral hl0 hl1 (fun _ => hF.1 _) (fun _ => hF.1 _)
    (hFm.comp measurable_prodMk_left) (hFm.comp measurable_prodMk_left)
    (hFm.comp measurable_prodMk_left) fun y₀ y₁ => hF.2 (x₀, y₀) (x₁, y₁) l hl0 hl1

end AsymptoticStats

