import AsymptoticStats.PrekopaLeindler

/-!
# Prékopa–Leindler in `ℝ^d` and Anderson's lemma

Continuation of `AsymptoticStats.PrekopaLeindler` (one-dimensional Brunn–Minkowski and
Prékopa–Leindler). The ambient space is `Fin d → ℝ` with Lebesgue measure
`volume = Measure.pi (fun _ => volume)` (the product structure makes the induction on `d` direct
via `MeasurableEquiv.piFinSuccAbove`); results for `EuclideanSpace ℝ (Fin d)` (the space of
`multivariateGaussian`) are obtained by pushing forward along linear maps.

## Main results

* `prekopaLeindler_lintegral_ennreal`: 1-D Prékopa–Leindler for `ℝ≥0∞`-valued functions.
* `prekopaLeindler_pi_ennreal`, `prekopaLeindler_pi`: **Prékopa–Leindler in `Fin d → ℝ`**:
  `f(x)^(1-λ) g(y)^λ ≤ h((1-λ)•x + λ•y) ⟹ (∫⁻ f)^(1-λ) (∫⁻ g)^λ ≤ ∫⁻ h` (measurable functions,
  no integrability).
* `measure_convexCombo_ge_of_isLogConcave`: a measure with measurable log-concave density is
  log-concave: `μ(A)^(1-λ) μ(B)^λ ≤ μ((1-λ)•A + λ•B)` for measurable `A, B` (outer measure on the
  right, no measurability of the Minkowski combination needed).
* `isLogConcave_gaussianPDFReal_zero_one`, `isLogConcave_stdGaussianDensity`,
  `isLogConcave_exp_neg_sum_sq_div_two`: the standard Gaussian density is log-concave;
  `pi_gaussianReal_eq_withDensity`: `Measure.pi (fun _ => gaussianReal 0 1)` has density
  `∏ᵢ gaussianPDFReal 0 1 (xᵢ)`.
* `anderson_withDensity`: **Anderson's lemma** for even log-concave densities, through any
  measurable linear map `T`: `μ(T⁻¹(a + C)) ≤ μ(T⁻¹ C)` for convex symmetric measurable `C`.
* `anderson_pi_gaussianReal`: `γ_d(a + C) ≤ γ_d(C)` for the standard Gaussian on `Fin d → ℝ`.
* `anderson_multivariateGaussian`: `N(0,S)(a + C) ≤ N(0,S)(C)` on `EuclideanSpace ℝ (Fin d)`, for
  every matrix `S` (degenerate covariances included).
* `isLogConcave_measure_preimage_vadd`, `isLogConcave_pi_gaussianReal_vadd`,
  `measure_preimage_neg_vadd`: `a ↦ μ(a + C)` is log-concave (convex `C`) and even (symmetric `C`).
-/

open MeasureTheory Set ProbabilityTheory
open scoped Pointwise ENNReal NNReal MatrixOrder

namespace AsymptoticStats

/-- **One-dimensional Prékopa–Leindler for `ℝ≥0∞`-valued functions**: for `0 < λ < 1` and
measurable `f, g, h : ℝ → ℝ≥0∞` with `f(x)^(1-λ) g(y)^λ ≤ h((1-λ)x + λy)`,
`(∫⁻ f)^(1-λ) (∫⁻ g)^λ ≤ ∫⁻ h`. (Truncation at level `n` reduces to
`prekopaLeindler_lintegral`; monotone convergence.) -/
theorem prekopaLeindler_lintegral_ennreal {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : ℝ → ℝ≥0∞} (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) * x + l * y)) :
    (∫⁻ x, f x) ^ (1 - l) * (∫⁻ x, g x) ^ l ≤ ∫⁻ x, h x := by
  have hfin : ∀ (a : ℝ≥0∞) (n : ℕ), min a n ≠ ∞ := fun a n =>
    ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
  have hn : ∀ n : ℕ, (∫⁻ x, min (f x) n) ^ (1 - l) * (∫⁻ x, min (g x) n) ^ l ≤
      ∫⁻ x, h x := by
    intro n
    have key := prekopaLeindler_lintegral hl0 hl1 (f := fun x => (min (f x) n).toReal)
      (g := fun x => (min (g x) n).toReal) (h := fun x => (min (h x) n).toReal)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      (hfm.min measurable_const).ennreal_toReal (hgm.min measurable_const).ennreal_toReal
      (hhm.min measurable_const).ennreal_toReal (fun x y => by
        rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
        refine ENNReal.toReal_mono (hfin _ _) (le_min ?_ ?_)
        · exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith))
            (ENNReal.rpow_le_rpow (min_le_left _ _) hl0.le)).trans (hfgh x y)
        · calc _ ≤ (n : ℝ≥0∞) ^ (1 - l) * (n : ℝ≥0∞) ^ l :=
                mul_le_mul' (ENNReal.rpow_le_rpow (min_le_right _ _) (by linarith))
                  (ENNReal.rpow_le_rpow (min_le_right _ _) hl0.le)
            _ = n := by
                rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hl0.le]; simp)
    simp only [ENNReal.ofReal_toReal (hfin _ _)] at key
    exact key.trans (lintegral_mono fun x => min_le_left _ _)
  have hsup : ∀ φ : ℝ → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x = ⨆ n : ℕ, ∫⁻ x, min (φ x) n := by
    intro φ hφ
    rw [← lintegral_iSup (fun n => hφ.min measurable_const)
      (fun m n hmn x => min_le_min_left _ (Nat.cast_le.2 hmn))]
    congr 1
    ext x
    apply le_antisymm
    · rcases eq_or_ne (φ x) ∞ with h | h
      · rw [h]
        refine le_of_forall_lt fun c hc => ?_
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne
        exact lt_of_lt_of_le (by simpa using hn) (le_iSup (fun n : ℕ => min ∞ (n : ℝ≥0∞)) n)
      · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
        exact le_iSup_of_le n (by rw [min_eq_left hn.le])
    · exact iSup_le fun n => min_le_left _ _
  have mono : ∀ (φ : ℝ → ℝ≥0∞) {m n : ℕ}, m ≤ n →
      ∫⁻ x, min (φ x) m ≤ ∫⁻ x, min (φ x) n :=
    fun φ m n hmn => lintegral_mono fun x => min_le_min_left _ (Nat.cast_le.2 hmn)
  rw [hsup f hfm, hsup g hgm, ENNReal.iSup_rpow_of_pos (by linarith),
    ENNReal.iSup_rpow_of_pos hl0, ENNReal.iSup_mul]
  refine iSup_le fun m => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  calc _ ≤ (∫⁻ x, min (f x) (max m n : ℕ)) ^ (1 - l) *
        (∫⁻ x, min (g x) (max m n : ℕ)) ^ l :=
        mul_le_mul' (ENNReal.rpow_le_rpow (mono f (le_max_left m n)) (by linarith))
          (ENNReal.rpow_le_rpow (mono g (le_max_right m n)) hl0.le)
    _ ≤ _ := hn _

/-- `Fin.cons` (the inverse of `MeasurableEquiv.piFinSuccAbove _ 0`) is linear: convex
combinations commute with it. -/
theorem piFinSuccAbove_symm_convexCombo {d : ℕ} (l t₀ t₁ : ℝ) (y₀ y₁ : Fin d → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
        ((1 - l) * t₀ + l * t₁, (1 - l) • y₀ + l • y₁) =
      (1 - l) • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm (t₀, y₀) +
        l • (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm (t₁, y₁) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- **Prékopa–Leindler inequality in `ℝ^d = Fin d → ℝ`** (Lebesgue measure `volume =
Measure.pi (fun _ => volume)`), `ℝ≥0∞`-valued lower-integral form: for `0 < λ < 1` and measurable
`f, g, h : (Fin d → ℝ) → ℝ≥0∞` with `f(x)^(1-λ) g(y)^λ ≤ h((1-λ)•x + λ•y)` for all `x, y`,
`(∫⁻ f)^(1-λ) (∫⁻ g)^λ ≤ ∫⁻ h`. Proof: induction on `d`, splitting off the first coordinate
(`MeasurableEquiv.piFinSuccAbove`, Tonelli) and applying the one-dimensional theorem to the
marginals. -/
theorem prekopaLeindler_pi_ennreal : ∀ (d : ℕ) {l : ℝ} (_ : 0 < l) (_ : l < 1)
    {f g h : (Fin d → ℝ) → ℝ≥0∞}, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) • x + l • y)) →
    (∫⁻ x, f x) ^ (1 - l) * (∫⁻ x, g x) ^ l ≤ ∫⁻ x, h x
  | 0, l, hl0, hl1, f, g, h, hfm, hgm, hhm, hfgh => by
    have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default := by
      rw [volume_pi]; exact Measure.pi_of_empty _ _
    simp only [hv, lintegral_dirac]
    exact le_of_le_of_eq (hfgh _ _) (congrArg h (Subsingleton.elim _ _))
  | d + 1, l, hl0, hl1, f, g, h, hfm, hgm, hhm, hfgh => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have hint : ∀ φ : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable φ →
        ∫⁻ x, φ x = ∫⁻ t : ℝ, ∫⁻ y : Fin d → ℝ, φ (e.symm (t, y)) := by
      intro φ hφ
      rw [← hp.lintegral_comp_emb e.symm.measurableEmbedding,
        lintegral_prod (fun p => φ (e.symm p)) (hφ.comp e.symm.measurable).aemeasurable]
    have hmarg : ∀ φ : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable φ →
        Measurable fun t : ℝ => ∫⁻ y : Fin d → ℝ, φ (e.symm (t, y)) := fun φ hφ =>
      (hφ.comp e.symm.measurable).lintegral_prod_right'
    rw [hint f hfm, hint g hgm, hint h hhm]
    refine prekopaLeindler_lintegral_ennreal hl0 hl1 (hmarg f hfm) (hmarg g hgm) (hmarg h hhm)
      fun t₀ t₁ => ?_
    refine prekopaLeindler_pi_ennreal d hl0 hl1
      (hfm.comp (e.symm.measurable.comp measurable_prodMk_left))
      (hgm.comp (e.symm.measurable.comp measurable_prodMk_left))
      (hhm.comp (e.symm.measurable.comp measurable_prodMk_left)) fun y₀ y₁ => ?_
    rw [piFinSuccAbove_symm_convexCombo]
    exact hfgh _ _

/-- `ofReal (a^(1-λ) b^λ) = ofReal(a)^(1-λ) ofReal(b)^λ` for `a, b ≥ 0`, `0 ≤ λ ≤ 1`. -/
theorem ofReal_rpow_mul_rpow {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ENNReal.ofReal a ^ (1 - l) * ENNReal.ofReal b ^ l = ENNReal.ofReal (a ^ (1 - l) * b ^ l) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by linarith), ENNReal.ofReal_rpow_of_nonneg hb hl0,
    ENNReal.ofReal_mul (by positivity)]

/-- **Prékopa–Leindler inequality in `ℝ^d = Fin d → ℝ`**, real-valued lower-integral form: for
`0 < λ < 1` and measurable `f, g, h : (Fin d → ℝ) → ℝ` with `f, g ≥ 0` and
`f(x)^(1-λ) g(y)^λ ≤ h((1-λ)•x + λ•y)` for all `x, y`,
`(∫⁻ ofReal f)^(1-λ) (∫⁻ ofReal g)^λ ≤ ∫⁻ ofReal h`. No integrability is assumed. -/
theorem prekopaLeindler_pi {d : ℕ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {f g h : (Fin d → ℝ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) • x + l • y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ^ l ≤
      ∫⁻ x, ENNReal.ofReal (h x) :=
  prekopaLeindler_pi_ennreal d hl0 hl1 hfm.ennreal_ofReal hgm.ennreal_ofReal hhm.ennreal_ofReal
    fun x y => by
      rw [ofReal_rpow_mul_rpow (hf0 x) (hg0 y) hl0.le hl1.le]
      exact ENNReal.ofReal_le_ofReal (hfgh x y)

/-! ### Measures with log-concave densities -/

/-- **Measures with a log-concave density are log-concave** (Prékopa): if `F : ℝ^d → ℝ` is
measurable and log-concave and `μ = volume.withDensity (ofReal ∘ F)`, then for measurable
`A, B` and `0 < λ < 1`, `μ(A)^(1-λ) μ(B)^λ ≤ μ((1-λ)•A + λ•B)`. The set `(1-λ)•A + λ•B` need
not be measurable: the right-hand side is the outer measure (it is null-measurable when `A, B`
are convex, cf. `Convex.nullMeasurableSet`). -/
theorem measure_convexCombo_ge_of_isLogConcave {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : IsLogConcave F) (hFm : Measurable F) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    {A B : Set (Fin d → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)) A ^ (1 - l) *
        (volume.withDensity fun x => ENNReal.ofReal (F x)) B ^ l ≤
      (volume.withDensity fun x => ENNReal.ofReal (F x)) ((1 - l) • A + l • B) := by
  set μ := volume.withDensity fun x => ENNReal.ofReal (F x)
  set S := toMeasurable μ ((1 - l) • A + l • B)
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have e : ∀ T, MeasurableSet T → μ T = ∫⁻ x, T.indicator (fun x => ENNReal.ofReal (F x)) x :=
    fun T hT => by rw [withDensity_apply _ hT, lintegral_indicator hT]
  rw [← measure_toMeasurable ((1 - l) • A + l • B), e A hA, e B hB, e S hS]
  have hρ : Measurable fun x => ENNReal.ofReal (F x) := hFm.ennreal_ofReal
  refine prekopaLeindler_pi_ennreal d hl0 hl1 (hρ.indicator hA) (hρ.indicator hB)
    (hρ.indicator hS) fun x y => ?_
  by_cases hx : x ∈ A
  · by_cases hy : y ∈ B
    · have hz : (1 - l) • x + l • y ∈ S :=
        subset_toMeasurable _ _ ⟨_, smul_mem_smul_set hx, _, smul_mem_smul_set hy, rfl⟩
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz,
        ofReal_rpow_mul_rpow (hF.1 x) (hF.1 y) hl0.le hl1.le]
      exact ENNReal.ofReal_le_ofReal (hF.2 x y l hl0 hl1)
    · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hl0, mul_zero]
      exact zero_le
  · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
    exact zero_le

/-- A measure with an even density is symmetric: if `F (-x) = F x`, then
`μ(-A) = μ(A)` for `μ = volume.withDensity (ofReal ∘ F)` and measurable `A`. -/
theorem withDensity_neg_eq {d : ℕ} {F : (Fin d → ℝ) → ℝ} (heven : ∀ x, F (-x) = F x)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)) (-A) =
      (volume.withDensity fun x => ENNReal.ofReal (F x)) A := by
  rw [withDensity_apply _ hA, withDensity_apply _ hA.neg, ← lintegral_indicator hA,
    ← lintegral_indicator hA.neg, ← lintegral_neg_eq_self]
  congr 1
  ext x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem (by simpa using hx), heven]
  · rw [indicator_of_notMem hx, indicator_of_notMem (by simpa using hx)]

/-! ### The standard Gaussian density -/

/-- Lower-integral Fubini for products on `Fin n → ℝ`: for measurable `fᵢ : ℝ → ℝ≥0∞`,
`∫⁻ x, ∏ᵢ fᵢ(xᵢ) = ∏ᵢ ∫⁻ fᵢ`. -/
theorem lintegral_fin_prod_eq_prod : ∀ (n : ℕ) (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ t, f i t
  | 0, f, _ => by simp [volume_pi]
  | n + 1, f, hf => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    rw [← hp.lintegral_comp_emb e.symm.measurableEmbedding]
    have : ∀ p : ℝ × (Fin n → ℝ), ∏ i, f i (e.symm p i) = f 0 p.1 * ∏ j, f j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp_rw [this]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin n → ℝ => ∏ j, f j.succ (y j))
      (hf 0).aemeasurable
      (Finset.measurable_prod Finset.univ fun j _ => (hf j.succ).comp (measurable_pi_apply j)).aemeasurable,
      lintegral_fin_prod_eq_prod n _ (fun j => hf j.succ), Fin.prod_univ_succ]

/-- Products of log-concave functions of the coordinates are log-concave:
`x ↦ ∏ᵢ φ(xᵢ)` on `ι → ℝ`. -/
theorem IsLogConcave.pi_prod {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} (hφ : IsLogConcave φ) :
    IsLogConcave fun x : ι → ℝ => ∏ i, φ (x i) := by
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hφ.1 _, fun x y l hl0 hl1 => ?_⟩
  rw [← Real.finsetProd_rpow _ _ (fun i _ => hφ.1 _), ← Real.finsetProd_rpow _ _
    (fun i _ => hφ.1 _), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by have := hφ.1 (x i); have := hφ.1 (y i); positivity)
    fun i _ => ?_
  simpa using hφ.2 (x i) (y i) l hl0 hl1

/-- `x ↦ c · exp(-ψ x)` is log-concave for `c ≥ 0` and convex `ψ`. -/
theorem isLogConcave_mul_exp_neg {E : Type*} [AddCommGroup E] [Module ℝ E] {c : ℝ} (hc : 0 ≤ c)
    {ψ : E → ℝ} (hψ : ConvexOn ℝ univ ψ) : IsLogConcave fun x => c * Real.exp (-ψ x) := by
  refine ⟨fun x => by positivity, fun x y l hl0 hl1 => ?_⟩
  rw [Real.mul_rpow hc (Real.exp_pos _).le, Real.mul_rpow hc (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.exp_add,
    ← Real.rpow_add_of_nonneg hc (by linarith) hl0.le, sub_add_cancel, Real.rpow_one]
  have := hψ.2 (mem_univ x) (mem_univ y) (by linarith : (0 : ℝ) ≤ 1 - l) hl0.le (by ring)
  simp only [smul_eq_mul] at this
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc

/-- The standard normal density `gaussianPDFReal 0 1` is log-concave. -/
theorem isLogConcave_gaussianPDFReal_zero_one : IsLogConcave (gaussianPDFReal 0 1) := by
  have : gaussianPDFReal 0 1 =
      fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-((1 / 2 : ℝ) • x ^ 2)) := by
    ext x
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    ring_nf
  rw [this]
  exact isLogConcave_mul_exp_neg (by positivity) ((even_two.convexOn_pow).smul (by norm_num))

/-- The unnormalised standard Gaussian density `x ↦ exp(-(∑ᵢ xᵢ²)/2)` on `Fin d → ℝ` is
log-concave (convexity of the squared Euclidean norm). -/
theorem isLogConcave_exp_neg_sum_sq_div_two (d : ℕ) :
    IsLogConcave fun x : Fin d → ℝ => Real.exp (-(∑ i, x i ^ 2) / 2) := by
  have h := (isLogConcave_mul_exp_neg (c := 1) zero_le_one
    ((even_two.convexOn_pow (𝕜 := ℝ)).smul (c := (1 / 2 : ℝ)) (by norm_num))).pi_prod (ι := Fin d)
  convert h using 2 with x
  simp only [one_mul, smul_eq_mul, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring_nf

/-- The standard Gaussian density on `Fin d → ℝ`, `x ↦ ∏ᵢ φ(xᵢ) = (2π)^(-d/2) exp(-‖x‖₂²/2)`
(with `φ = gaussianPDFReal 0 1`), is log-concave. -/
theorem isLogConcave_stdGaussianDensity (d : ℕ) :
    IsLogConcave fun x : Fin d → ℝ => ∏ i, gaussianPDFReal 0 1 (x i) :=
  isLogConcave_gaussianPDFReal_zero_one.pi_prod

/-- The standard Gaussian measure on `Fin d → ℝ` (product of `d` standard normals) has density
`x ↦ ∏ᵢ gaussianPDFReal 0 1 (xᵢ)` with respect to Lebesgue measure. -/
theorem pi_gaussianReal_eq_withDensity (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
      volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have : (univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) =
      fun x => ∏ i, (s i).indicator (gaussianPDF 0 1) (x i) := by
    ext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg
        (fun i _ => gaussianPDFReal_nonneg _ _ _)]
      exact Finset.prod_congr rfl fun i _ => by
        rw [indicator_of_mem (hx i (mem_univ i)), gaussianPDF_def]
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [this, lintegral_fin_prod_eq_prod d _ fun i => (measurable_gaussianPDF 0 1).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply 0 one_ne_zero, lintegral_indicator (hs i)]

/-! ### Anderson's lemma -/

/-- For `C` symmetric (`-C ⊆ C`) and `T` additive, `-(T⁻¹(a + C)) = T⁻¹(-a + C)`. -/
theorem neg_preimage_vadd_eq {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] (T : V →ₗ[ℝ] E)
    {C : Set E} (hCs : ∀ x ∈ C, -x ∈ C) (a : E) : -(T ⁻¹' (a +ᵥ C)) = T ⁻¹' (-a +ᵥ C) := by
  ext x
  simp only [mem_neg, mem_preimage, map_neg, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
  constructor
  · intro h; simpa [add_comm] using hCs _ h
  · intro h; simpa [add_comm] using hCs _ h

/-- Translates of a convex set under a linear map: if `x ∈ T⁻¹(a + C)`, `y ∈ T⁻¹(b + C)` and `C`
is convex, then `(1-λ)x + λy ∈ T⁻¹((1-λ)a + λb + C)`. -/
theorem convexCombo_preimage_vadd_subset {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (T : V →ₗ[ℝ] E) {C : Set E} (hC : Convex ℝ C) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (a b : E) :
    (1 - l) • (T ⁻¹' (a +ᵥ C)) + l • (T ⁻¹' (b +ᵥ C)) ⊆ T ⁻¹' (((1 - l) • a + l • b) +ᵥ C) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  simp only [mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx hy ⊢
  have := hC hx hy (by linarith : (0 : ℝ) ≤ 1 - l) hl0 (by ring)
  convert this using 1
  simp only [map_add, map_smul, smul_add, smul_neg]
  abel

/-- **Anderson's lemma for log-concave symmetric densities, through a linear map.** Let
`F : ℝ^d → ℝ` be measurable, log-concave and even, `μ = volume.withDensity (ofReal ∘ F)`, and
`T : ℝ^d → E` a measurable linear map. For every convex, symmetric (`x ∈ C → -x ∈ C`),
measurable `C ⊆ E` and every `a : E`, `μ(T⁻¹(a + C)) ≤ μ(T⁻¹ C)`, i.e. the image measure `T_*μ`
gives at most as much mass to `a + C` as to `C`. (Proof: with `A = T⁻¹(a + C)`, `-A = T⁻¹(-a + C)`
has the same measure, and `½A + ½(-A) ⊆ T⁻¹ C`; apply `measure_convexCombo_ge_of_isLogConcave`
with `λ = ½`.) No finiteness of `μ` is needed. -/
theorem anderson_withDensity {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : IsLogConcave F)
    (hFm : Measurable F) (heven : ∀ x, F (-x) = F x)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (hT : Measurable T)
    {C : Set E} (hC : Convex ℝ C) (hCs : ∀ x ∈ C, -x ∈ C) (hCm : MeasurableSet C) (a : E) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)) (T ⁻¹' (a +ᵥ C)) ≤
      (volume.withDensity fun x => ENNReal.ofReal (F x)) (T ⁻¹' C) := by
  set μ := volume.withDensity fun x => ENNReal.ofReal (F x)
  set A := T ⁻¹' (a +ᵥ C)
  have hA : MeasurableSet A := hT (hCm.const_vadd a)
  have key := measure_convexCombo_ge_of_isLogConcave hF hFm (l := 1 / 2) (by norm_num)
    (by norm_num) hA hA.neg
  rw [withDensity_neg_eq heven hA] at key
  have hsub : (1 - 1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A) ⊆ T ⁻¹' C := by
    have h := convexCombo_preimage_vadd_subset T hC (l := 1 / 2) (by norm_num) (by norm_num) a (-a)
    rw [show (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • -a = 0 by module, zero_vadd] at h
    rwa [neg_preimage_vadd_eq T hCs a]
  calc μ A = μ A ^ (1 - 1 / 2 : ℝ) * μ A ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    _ ≤ _ := key
    _ ≤ μ (T ⁻¹' C) := measure_mono hsub

/-- **Anderson's lemma for the standard Gaussian measure on `Fin d → ℝ`**: for a convex,
symmetric, measurable `C` and any `a`, `γ(a + C) ≤ γ(C)` where
`γ = Measure.pi (fun _ => gaussianReal 0 1)`. -/
theorem anderson_pi_gaussianReal {d : ℕ} {C : Set (Fin d → ℝ)} (hC : Convex ℝ C)
    (hCs : ∀ x ∈ C, -x ∈ C) (hCm : MeasurableSet C) (a : Fin d → ℝ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) (a +ᵥ C) ≤
      Measure.pi (fun _ : Fin d => gaussianReal 0 1) C := by
  rw [pi_gaussianReal_eq_withDensity]
  exact anderson_withDensity (isLogConcave_stdGaussianDensity d)
    (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
    (fun x => by simp [gaussianPDFReal_def]) LinearMap.id measurable_id hC hCs hCm a

/-- `multivariateGaussian 0 S` is the image of the product standard Gaussian on `Fin d → ℝ`
under the linear map `x ↦ √S (toLp 2 x)` (for any square matrix `S`; when `S` is not positive
semidefinite, `CFC.sqrt S = 0`). -/
theorem multivariateGaussian_zero_eq_map_pi {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    multivariateGaussian 0 S = (Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp

/-- **Anderson's lemma for centred multivariate Gaussians**: for any covariance matrix `S`
(positive semidefinite or not; degenerate covariances are allowed), every convex, symmetric,
measurable `C ⊆ EuclideanSpace ℝ (Fin d)` and every `a`,
`N(0, S)(a + C) ≤ N(0, S)(C)`. -/
theorem anderson_multivariateGaussian {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C) (hCs : ∀ x ∈ C, -x ∈ C)
    (hCm : MeasurableSet C) (a : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussian 0 S (a +ᵥ C) ≤ multivariateGaussian 0 S C := by
  set T : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  have hT : Measurable T := by
    change Measurable fun x => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 x)
    fun_prop
  rw [multivariateGaussian_zero_eq_map_pi, Measure.map_apply hT (hCm.const_vadd a),
    Measure.map_apply hT hCm, pi_gaussianReal_eq_withDensity]
  exact anderson_withDensity (isLogConcave_stdGaussianDensity d)
    (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
    (fun x => by simp [gaussianPDFReal_def]) T hT hC hCs hCm a

/-! ### Log-concavity and symmetry of `a ↦ μ(a + C)` -/

/-- For `μ = volume.withDensity (ofReal ∘ F)` with `F` measurable, log-concave and of finite
integral, a measurable linear `T : ℝ^d → E` and a convex measurable `C ⊆ E`, the function
`a ↦ μ(T⁻¹(a + C))` (as a real number) is log-concave on `E`. -/
theorem isLogConcave_measure_preimage_vadd {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : IsLogConcave F)
    (hFm : Measurable F) (hFi : ∫⁻ x, ENNReal.ofReal (F x) ≠ ∞)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (hT : Measurable T)
    {C : Set E} (hC : Convex ℝ C) (hCm : MeasurableSet C) :
    IsLogConcave fun a : E =>
      ((volume.withDensity fun x => ENNReal.ofReal (F x)) (T ⁻¹' (a +ᵥ C))).toReal := by
  set μ := volume.withDensity fun x => ENNReal.ofReal (F x)
  have hfin : ∀ s, μ s ≠ ∞ := fun s => ne_top_of_le_ne_top
    (by rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]) (measure_mono
      (subset_univ s))
  refine ⟨fun _ => ENNReal.toReal_nonneg, fun a b l hl0 hl1 => ?_⟩
  rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (hfin _) ?_
  exact (measure_convexCombo_ge_of_isLogConcave hF hFm hl0 hl1 (hT (hCm.const_vadd a))
    (hT (hCm.const_vadd b))).trans
      (measure_mono (convexCombo_preimage_vadd_subset T hC hl0.le hl1.le a b))

/-- For `μ` with an even density and a symmetric `C`, `a ↦ μ(T⁻¹(a + C))` is even. -/
theorem measure_preimage_neg_vadd {d : ℕ} {F : (Fin d → ℝ) → ℝ} (heven : ∀ x, F (-x) = F x)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (hT : Measurable T)
    {C : Set E} (hCs : ∀ x ∈ C, -x ∈ C) (hCm : MeasurableSet C) (a : E) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)) (T ⁻¹' (-a +ᵥ C)) =
      (volume.withDensity fun x => ENNReal.ofReal (F x)) (T ⁻¹' (a +ᵥ C)) := by
  rw [← neg_preimage_vadd_eq T hCs a, withDensity_neg_eq heven (hT (hCm.const_vadd a))]

/-- For the standard Gaussian `γ` on `Fin d → ℝ` and a convex measurable `C`,
`a ↦ γ(a + C)` is log-concave; if moreover `C` is symmetric, it is even and maximal at `0`
(`anderson_pi_gaussianReal`). -/
theorem isLogConcave_pi_gaussianReal_vadd {d : ℕ} {C : Set (Fin d → ℝ)} (hC : Convex ℝ C)
    (hCm : MeasurableSet C) :
    IsLogConcave fun a : Fin d → ℝ =>
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1) (a +ᵥ C)).toReal := by
  have h := isLogConcave_measure_preimage_vadd (isLogConcave_stdGaussianDensity d)
    (Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
    (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← pi_gaussianReal_eq_withDensity]; simp)
    LinearMap.id measurable_id hC hCm
  rw [pi_gaussianReal_eq_withDensity]
  exact h

end AsymptoticStats
