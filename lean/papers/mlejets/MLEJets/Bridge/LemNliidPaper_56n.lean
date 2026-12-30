import MLEJets.Bridge.NlRegularAS_56d
noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Module Filter
open scoped InnerProductSpace Topology ENNReal
namespace AsymptoticStats.RandomDesign
open AsymptoticStats
section Main
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
theorem nliid_both (hd : d ≠ 0) (m : ℕ)
    {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : ∀ n, iIndepFun (X n) P) (hm : ∀ n i, Measurable (X n i))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (hlaw : ∀ n i, P.map (X n i) = ν)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hlow : ENNReal.ofReal c • volume.restrict D ≤ ν) (hup : ν ≤ ENNReal.ofReal C • volume)
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₁D : K₁ ⊆ interior D) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      CountBound (X n) n (radius d L n) C₁ K₁ ω ∧ GramBound (X n) n (radius d L n) c₁ K₁ (monoVec d m) ω) ∧
      Tendsto (fun n : ℕ => P.real {ω | ¬ (CountBound (X n) n (radius d L n) C₁ K₁ ω ∧
        GramBound (X n) n (radius d L n) c₁ K₁ (monoVec d m) ω)}) atTop (𝓝 0) := by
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
  refine ⟨?_, hsum.tendsto_atTop_zero⟩
  have hfin : (∑' n, P (A n)) ≠ ⊤ := by
    have : ∀ n, P (A n) = ENNReal.ofReal (P.real (A n)) := fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
    simp_rw [this]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  exact hω.mono fun n hn => not_not.1 hn


/-- **lem:nliid**, whole statement: density ρ, c ≤ ρ ≤ C on D; for every m (and compact K₁ ⊆ D°) one L and one pair of constants;
radii → 0 at the rate of ass:nlregular; (i)-(ii) (`NlRegularAt`) almost surely for all large n, and at n with probability → 1. -/
theorem lem_nliid_paper (hd : 1 ≤ d) {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {c C : ℝ} (hc : 0 < c) (hρ : ∀ x ∈ D, c ≤ ρ x ∧ ρ x ≤ C)
    {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : ∀ n, iIndepFun (X n) P) (hm : ∀ n i, Measurable (X n i))
    (hlaw : ∀ n i, P.map (X n i) = (volume.restrict D).withDensity fun x => ENNReal.ofReal (ρ x))
    {K₁ : Set (EuclideanSpace ℝ (Fin d))} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₁D : K₁ ⊆ interior D) (m : ℕ) :
    ∃ L > (0 : ℝ), ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ Tendsto (radius d L) atTop (𝓝 0) ∧
      (∀ δ > 0, ∀ᶠ n : ℕ in atTop, radius d L n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + δ)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        MLEJets.Part1Lower.NlRegularAt m (fun j : Fin n => X n j ω) (n : ℝ) (radius d L n) c₁ C₁ K₁) ∧
      Tendsto (fun n : ℕ => P.real {ω | ¬ MLEJets.Part1Lower.NlRegularAt m (fun j : Fin n => X n j ω) (n : ℝ) (radius d L n) c₁ C₁ K₁})
        atTop (𝓝 0) := by
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume.restrict D).withDensity fun x => ENNReal.ofReal (ρ x)
  have hνp : IsProbabilityMeasure ν := by
    rw [← hlaw 0 0]; exact (Measure.isProbabilityMeasure_map_iff (hm 0 0).aemeasurable).2 inferInstance
  obtain ⟨x0, hx0⟩ := hK₁ne
  have hx := hρ x0 (interior_subset (hK₁D hx0))
  have hC : 0 < C := hc.trans_le (hx.1.trans hx.2)
  have hlow : ENNReal.ofReal c • volume.restrict D ≤ ν := by
    rw [← withDensity_const]
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem hDm] with x hx
    exact ENNReal.ofReal_le_ofReal (hρ x hx).1
  have hup : ν ≤ ENNReal.ofReal C • volume := by
    calc ν ≤ ENNReal.ofReal C • volume.restrict D := by
          rw [← withDensity_const]
          refine withDensity_mono ?_
          filter_upwards [ae_restrict_mem hDm] with x hx
          exact ENNReal.ofReal_le_ofReal (hρ x hx).2
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  obtain ⟨C₁, c₁, hC₁, hc₁, L, hL, h⟩ := nliid_both (by omega : d ≠ 0) m hind hm hlaw hc hC hlow hup hK₁ ⟨x0, hx0⟩ hK₁D
  obtain ⟨h1, h2⟩ := h L le_rfl
  have key : ∀ n : ℕ, 2 ≤ n → ∀ ω, CountBound (X n) n (radius d L n) C₁ K₁ ω →
      GramBound (X n) n (radius d L n) c₁ K₁ (monoVec d m) ω →
      MLEJets.Part1Lower.NlRegularAt m (fun j : Fin n => X n j ω) (n : ℝ) (radius d L n) (min c₁ C₁) C₁ K₁ := by
    intro n hn2 ω hA hB
    have hr : 0 < radius d L n := by
      have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      have : (0 : ℝ) < n := by positivity
      unfold radius; positivity
    obtain ⟨a1, a2, a3, a4, a5⟩ := MLEJets.Bridge.nlRegularAt_of_bounds_56d (by omega : 0 < n) hr hc₁ hA hB
    refine ⟨a1, a2, fun x hx => le_trans ?_ (a3 x hx), fun x hx w => le_trans ?_ (a4 x hx w), a5⟩
    · gcongr; exact min_le_left _ _
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  refine ⟨L, hL, min c₁ C₁, C₁, lt_min hc₁ hC₁, min_le_right _ _, tendsto_radius (by omega) L,
    fun δ hδ => MLEJets.Bridge.radius_rate_56d hd hL hδ, ?_, ?_⟩
  · filter_upwards [h1] with ω hω
    filter_upwards [hω, eventually_ge_atTop 2] with n hn hn2
    exact key n hn2 ω hn.1 hn.2
  · refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ h2
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact measureReal_mono (fun ω hω h' => hω (key n hn2 ω h'.1 h'.2)) (measure_ne_top _ _)
end Main
end AsymptoticStats.RandomDesign
