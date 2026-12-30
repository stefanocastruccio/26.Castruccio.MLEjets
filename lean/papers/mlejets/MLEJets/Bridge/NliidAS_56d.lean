import AsymptoticStats.RandomDesign

/-!
# `lem:nliid` (random designs), almost surely

Paper: `supp/tool_test.tex`, `lem:nliid`: "Let `T_n` be `n` independent points with a density `ρ` on `D`, `c ≤ ρ ≤ C`. For every
`m` there is `L` such that, with `r_n = (L log n/n)^{1/d}`, `ass:nlregular` holds almost surely, that is, (i)–(ii) hold for all
large `n` with probability one".

`AsymptoticStats.RandomDesign.nliid` proves only the last clause of the lemma (probability tending to one, bound `M/n`). Here:

* `nliid_bound_of_features_56d`: the failure probability is at most `M/n²` for `L ≥ L₀` (same proof, larger `L`; one
  sequence of points for each `n`, so nested designs and independent rows are both covered);
* **`nliid_ae_56d`**: (i)–(ii) for all large `n`, almost surely (Borel–Cantelli).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Real Set Metric Module Filter
open scoped InnerProductSpace Topology ENNReal

namespace AsymptoticStats.RandomDesign

open AsymptoticStats

section Asymptotic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **`lem:nliid`, failure probability `≤ M/n²`**, for a general feature map (`nliid_of_features` with a larger `L`). -/
theorem nliid_bound_of_features_56d [Nontrivial V] (hd : d ≠ 0)
    {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : ∀ n, iIndepFun (X n) P) (hm : ∀ n i, Measurable (X n i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ n i, P.map (X n i) = ν)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν) (hup : ν ≤ ENNReal.ofReal C • volume)
    {p : EuclideanSpace ℝ (Fin d) → V} (hp : Continuous p) {Bp a₀ ℓ₀ : ℝ} (hBp : 0 < Bp) (ha₀ : 0 < a₀)
    (hℓ₀ : 0 < ℓ₀) (hpB : ∀ u, ‖u‖ ≤ 1 / 2 → ‖p u‖ ^ 2 ≤ Bp)
    (hshift : ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ 1 / 4 → ∀ q : V,
      ∃ w : V, a₀ * ‖q‖ ≤ ‖w‖ ∧ ∀ u, ⟪p (u + s), q⟫_ℝ = ⟪p u, w⟫_ℝ)
    (hℓ : ∀ v : V, ‖v‖ = 1 → ℓ₀ ≤ ∫ u in closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ⟪p u, v⟫_ℝ ^ 2)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₁D : K₁ ⊆ interior D) :
    ∃ L₀ M : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ᶠ n : ℕ in atTop,
      P.real {ω | ¬ (CountBound (X n) n (radius d L n) (constC₁ d C) K₁ ω ∧
        GramBound (X n) n (radius d L n) (constc₁ d c C ℓ₀ Bp a₀) K₁ p ω)} ≤ M * (1 / (n : ℝ) ^ 2) := by
  classical
  have hvb := vb_pos d
  obtain ⟨δ, hδ, hδD⟩ := hK₁.exists_cthickening_subset_open isOpen_interior hK₁D
  obtain ⟨R₀, hR₀⟩ := hK₁.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0 + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [le_max_right R₀ 0]
  set α : ℝ := C * vb d / 3 with hαdef
  set β : ℝ := c * ℓ₀ / Bp / 8 with hβdef
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  set ρ₀ : ℝ := 48 * Bp * C * vb d / (2 ^ d * c * ℓ₀)
  set M : ℝ := (9 * R) ^ d * (2 + (ρ₀ ^ finrank ℝ V + 1))
  refine ⟨max (4 / α) (4 / β), M, lt_max_of_lt_left (by positivity), fun L hL => ?_⟩
  have hLα : 4 ≤ α * L := by
    have := (le_max_left _ _).trans hL; rwa [div_le_iff₀' hα] at this
  have hLβ : 4 ≤ β * L := by
    have := (le_max_right _ _).trans hL; rwa [div_le_iff₀' hβ] at this
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hL)
  -- eventual properties of `n`
  have hev_log : ∀ᶠ n : ℕ in atTop, 1 ≤ L * log n := by
    have := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / L)
    filter_upwards [this] with n hn
    simp only [Function.comp_apply] at hn
    rwa [div_le_iff₀' hL0] at hn
  have hev_r : ∀ᶠ n : ℕ in atTop, radius d L n < min 1 (δ / 2) :=
    (tendsto_order.1 (tendsto_radius hd L)).2 _ (by positivity)
  filter_upwards [hev_log, hev_r, Filter.eventually_ge_atTop 2] with n hlog hrn hn2
  have hn1 : 1 ≤ n := by omega
  have hnr : (0 : ℝ) < n := by positivity
  have hlogn : 0 < log n := by
    have : (1 : ℝ) < n := by exact_mod_cast hn2
    exact log_pos this
  set r := radius d L n with hrdef
  have hrd : r ^ d = L * log n / n := radius_pow hd hL0.le n
  have hr : 0 < r := by
    unfold r radius; positivity
  have hr1 : r ≤ 1 := (hrn.trans_le (min_le_left _ _)).le
  have hrδ : r ≤ δ / 2 := (hrn.trans_le (min_le_right _ _)).le
  -- `2^n r ≥ 1`
  have hK : 1 ≤ 2 ^ n * r := by
    by_contra hlt
    push Not at hlt
    have h1 : (2 ^ n * r) ^ d < 1 := pow_lt_one₀ (by positivity) hlt hd
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ n ≤ (2 ^ n) ^ d := le_self_pow₀ (one_le_pow₀ (by norm_num)) hd
    have h4 : 1 / (n : ℝ) ≤ r ^ d := by
      rw [hrd]; gcongr
    have : (1 : ℝ) ≤ (2 ^ n * r) ^ d := by
      rw [mul_pow]
      calc (1 : ℝ) = n * (1 / n) := by field_simp
        _ ≤ (2 ^ n) ^ d * r ^ d := by gcongr; exact h2.trans h3
    linarith
  -- the net
  set A : Set (EuclideanSpace ℝ (Fin d)) := {y | infDist y K₁ ≤ r}
  have hAR : A ⊆ closedBall 0 R := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hK₁.exists_infDist_eq_dist hK₁ne y
    have hy' : dist y x ≤ r := hxy ▸ hy
    have hx' := mem_closedBall.1 (hR₀ hx)
    rw [mem_closedBall]
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle _ _ _
      _ ≤ r + R₀ := add_le_add hy' hx'
      _ ≤ R := by rw [hR]; linarith [le_max_left R₀ 0]
  obtain ⟨Z, hZA, hZcov, hZcard⟩ := exists_finite_net (by linarith : (0 : ℝ) ≤ R)
    (by positivity : 0 < r / 4) hAR
  have hZ : ∀ y, infDist y K₁ ≤ r → ∃ z ∈ Z, dist y z ≤ r / 4 := fun y hy => hZcov y hy
  have hZD : ∀ z ∈ Z, closedBall z (r / 2) ⊆ D := by
    intro z hz t ht
    have hzA : infDist z K₁ ≤ r := hZA hz
    obtain ⟨x, hx, hxz⟩ := hK₁.exists_infDist_eq_dist hK₁ne t
    apply interior_subset
    apply hδD
    refine mem_cthickening_of_dist_le t x δ K₁ hx ?_
    rw [← hxz]
    calc infDist t K₁ ≤ infDist z K₁ + dist t z := infDist_le_infDist_add_dist
      _ ≤ r + r / 2 := add_le_add hzA (mem_closedBall.1 ht)
      _ ≤ δ := by linarith
  have hmain := prob_not_regular_le (P := P) (hind n) (hm n) (hlaw n) hc hC hlow hup hp hBp ha₀ hℓ₀ hpB hshift hℓ
    (K₁ := K₁) (by omega : 0 < n) hr hK hZ hZD
  refine hmain.trans ?_
  -- estimate the bound
  rw [finrank_euclideanSpace_fin] at hZcard
  have hcard : (Z.card : ℝ) ≤ (9 * R) ^ d * n := by
    refine hZcard.trans ?_
    have hRr : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    calc (1 + 2 * R / (r / 4)) ^ d ≤ (9 * R / r) ^ d := by
          gcongr
          have : 2 * R / (r / 4) = 8 * (R / r) := by field_simp; ring
          rw [this]; field_simp; linarith [hRr]
      _ = (9 * R) ^ d / r ^ d := div_pow _ _ _
      _ = (9 * R) ^ d * (n / (L * log n)) := by rw [hrd]; field_simp
      _ ≤ (9 * R) ^ d * n := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  have hexp3 : exp (-(4 * log n)) = 1 / (n : ℝ) ^ 4 := by
    rw [exp_neg, show (4 : ℝ) * log n = log ((n : ℝ) ^ 4) by rw [log_pow]; norm_num,
      exp_log (by positivity), one_div]
  have he1 : exp (-(n * (C * vb d) * r ^ d) / 3) ≤ 1 / (n : ℝ) ^ 4 := by
    rw [← hexp3, exp_le_exp, hrd]
    have : n * (C * vb d) * (L * log n / n) / 3 = (α * L) * log n := by
      rw [hαdef]; field_simp
    rw [neg_div, this]
    nlinarith
  have he2 : exp (-(n * (c * ℓ₀) * r ^ d / Bp) / 8) ≤ 1 / (n : ℝ) ^ 4 := by
    rw [← hexp3, exp_le_exp, hrd]
    have : n * (c * ℓ₀) * (L * log n / n) / Bp / 8 = (β * L) * log n := by
      rw [hβdef]; field_simp
    rw [neg_div, this]
    nlinarith
  have hρ0 : 0 ≤ ρ₀ ^ finrank ℝ V + 1 := by positivity
  calc (Z.card : ℝ) * (n + 1) * exp (-(n * (C * vb d) * r ^ d) / 3) +
        Z.card * (ρ₀ ^ finrank ℝ V + 1) * exp (-(n * (c * ℓ₀) * r ^ d / Bp) / 8)
      ≤ ((9 * R) ^ d * n) * (n + 1) * (1 / (n : ℝ) ^ 4) +
        ((9 * R) ^ d * n) * (ρ₀ ^ finrank ℝ V + 1) * (1 / (n : ℝ) ^ 4) := by
        gcongr
    _ = (9 * R) ^ d * (((n + 1) / n) + (ρ₀ ^ finrank ℝ V + 1) / n) * (1 / (n : ℝ) ^ 2) := by
        field_simp
    _ ≤ M * (1 / (n : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)) (by positivity)
        · rw [div_le_iff₀ hnr]; linarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]
        · exact div_le_self hρ0 (by exact_mod_cast hn1)

end Asymptotic

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- **Lemma `lem:nliid` (random designs), almost surely.** For each `n` let `X n 0, X n 1, …` be independent points of
`ℝ^d` (`d ≥ 1`) with law `ν`, `c vol|_D ≤ ν ≤ C vol`, and `K₁ ⊆ D°` compact and nonempty. For every degree `m` there are
`C₁, c₁ > 0` and `L₀` such that for every `L ≥ L₀`, with `r_n = (L log n/n)^{1/d}`, almost surely (i)–(ii) of
`ass:nlregular` hold for the points `X n 0, …, X n (n−1)` for all large `n`. -/
theorem nliid_ae_56d (hd : d ≠ 0) (m : ℕ)
    {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : ∀ n, iIndepFun (X n) P) (hm : ∀ n i, Measurable (X n i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ n i, P.map (X n i) = ν)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν) (hup : ν ≤ ENNReal.ofReal C • volume)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₁D : K₁ ⊆ interior D) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      CountBound (X n) n (radius d L n) C₁ K₁ ω ∧ GramBound (X n) n (radius d L n) c₁ K₁ (monoVec d m) ω := by
  have : Nonempty (Mono d m) := ⟨⟨fun _ => 0, by simp⟩⟩
  have hp : Continuous (monoVec d m) := by unfold monoVec; fun_prop
  obtain ⟨B₁, hB₁, hB₁b⟩ := exists_sq_norm_bound hp 1
  obtain ⟨ℓ₀, hℓ₀, hℓ⟩ := exists_gram_lower hp (ρ := 1 / 2)
    (fun v hv => monoVec_indep (by norm_num) v hv)
  set Vh : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hVh : 0 < Vh := ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num)).ne'
    measure_closedBall_lt_top.ne
  set a₀ : ℝ := sqrt (ℓ₀ / (Vh * B₁))
  have ha₀ : 0 < a₀ := sqrt_pos.2 (by positivity)
  have hpB : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 / 2 → ‖monoVec d m u‖ ^ 2 ≤ B₁ :=
    fun u hu => hB₁b u (by linarith)
  have hshift : ∀ s : EuclideanSpace ℝ (Fin d), ‖s‖ ≤ 1 / 4 → ∀ q : EuclideanSpace ℝ (Mono d m),
      ∃ w, a₀ * ‖q‖ ≤ ‖w‖ ∧ ∀ u, ⟪monoVec d m (u + s), q⟫_ℝ = ⟪monoVec d m u, w⟫_ℝ := by
    intro s hs q
    obtain ⟨w, hw⟩ := monoVec_shift s q
    refine ⟨w, ?_, hw⟩
    have h := shift_coeff_lower hp hB₁b hℓ hs hw
    have h' : (ℓ₀ / (Vh * B₁)) * ‖q‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    calc a₀ * ‖q‖ = sqrt ((ℓ₀ / (Vh * B₁)) * ‖q‖ ^ 2) := by
          rw [sqrt_mul (by positivity), sqrt_sq (norm_nonneg _)]
      _ ≤ sqrt (‖w‖ ^ 2) := sqrt_le_sqrt h'
      _ = ‖w‖ := sqrt_sq (norm_nonneg _)
  refine ⟨constC₁ d C, constc₁ d c C ℓ₀ B₁ a₀, lt_max_of_lt_left one_pos, ?_, ?_⟩
  · have : 0 < constC₁ d C := lt_max_of_lt_left one_pos
    unfold constc₁; exact lt_min (by positivity) (by positivity)
  obtain ⟨L₀, M, hL₀, hM⟩ :=
    nliid_bound_of_features_56d hd hind hm hlaw hc hC hlow hup hp hB₁ ha₀ hℓ₀ hpB hshift hℓ hK₁ hK₁ne hK₁D
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hM L hL)
  set A : ℕ → Set Ω := fun n => {ω | ¬ (CountBound (X n) n (radius d L n) (constC₁ d C) K₁ ω ∧
        GramBound (X n) n (radius d L n) (constc₁ d c C ℓ₀ B₁ a₀) K₁ (monoVec d m) ω)}
  have hsum : Summable fun n => P.real (A n) := by
    refine (summable_nat_add_iff N).1 ?_
    refine Summable.of_nonneg_of_le (fun n => measureReal_nonneg) (fun n => hN (n + N) (Nat.le_add_left _ _)) ?_
    exact (summable_nat_add_iff (f := fun n : ℕ => M * (1 / (n : ℝ) ^ 2)) N).2
      ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left M)
  have hfin : (∑' n, P (A n)) ≠ ⊤ := by
    have : ∀ n, P (A n) = ENNReal.ofReal (P.real (A n)) := fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
    simp_rw [this]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  exact hω.mono fun n hn => not_not.1 hn

end Main

end AsymptoticStats.RandomDesign
