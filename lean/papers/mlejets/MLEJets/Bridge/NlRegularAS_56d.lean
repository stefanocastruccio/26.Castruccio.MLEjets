import MLEJets.Bridge.NliidAS_56d
import MLEJets.Bridge.NlKLEmbed_56d

/-!
# independent points satisfy `ass:nlregular` almost surely, in the form of the predicate `AssNlRegularK_55i`

* `cnt_eq_card_56d`, `gram_sum_56d`: the counts and Gram sums of `lem:nliid` are those of `NlRegularAt`;
* `nlRegularAt_of_bounds_56d`: `CountBound ∧ GramBound → NlRegularAt`;
* `exists_nlregular_degree_56d`: a degree `m` with `m ≥ max(d,1)`, `2m+2+d > s`, `2d/(m+1+d) < 1−d/s`;
* **`assNlRegularK_ae_56d`**: for `n` independent points with a density `ρ`, `c ≤ ρ ≤ C` on `D`, almost every realisation of
  the whole sequence of designs satisfies `ass:nlregular`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean ProbabilityTheory MLEJets.Part1Lower
open scoped RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

variable {Ω : Type*}

lemma cnt_eq_card_56d (X : ℕ → Ω → E) (n : ℕ) (y : E) (r : ℝ) (ω : Ω) :
    AsymptoticStats.RandomDesign.cnt X n (closedBall y r) ω = ((ballIdx (fun j : Fin n => X j ω) r y).card : ℝ) := by
  classical
  unfold AsymptoticStats.RandomDesign.cnt
  rw [Finset.sum_range fun i => (closedBall y r).indicator (1 : E → ℝ) (X i ω)]
  have e : ballIdx (fun j : Fin n => X j ω) r y = Finset.univ.filter fun j : Fin n => dist (X j ω) y ≤ r := by
    ext j; simp [mem_ballIdx]
  rw [e, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : dist (X j ω) y ≤ r
  · rw [indicator_of_mem (mem_closedBall.2 h)]; simp [h]
  · rw [indicator_of_notMem (fun h' => h (mem_closedBall.1 h'))]; simp [h]

lemma gram_quad_56d {J ι : Type*} [Fintype ι] (φ : J → ι → ℝ) (S : Finset J) (w : ι → ℝ) :
    w ⬝ᵥ (gramMat φ S *ᵥ w) = ∑ j ∈ S, (φ j ⬝ᵥ w) ^ 2 := by
  simp only [dotProduct, mulVec, gramMat, sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma gram_sum_56d (m : ℕ) (X : ℕ → Ω → E) (n : ℕ) (y : E) (r : ℝ) (ω : Ω) (w : MultiIdx d m → ℝ) :
    ∑ i ∈ Finset.range n, (closedBall y r).indicator (fun t => ⟪AsymptoticStats.RandomDesign.monoVec d m (r⁻¹ • (t - y)),
        (WithLp.toLp 2 w : EuclideanSpace ℝ (AsymptoticStats.RandomDesign.Mono d m))⟫ ^ 2) (X i ω) =
      w ⬝ᵥ (gramMat (scaledFeat d m (fun j : Fin n => X j ω) r y) (ballIdx (fun j : Fin n => X j ω) r y) *ᵥ w) := by
  classical
  rw [gram_quad_56d]
  have e : ballIdx (fun j : Fin n => X j ω) r y = Finset.univ.filter fun j : Fin n => dist (X j ω) y ≤ r := by
    ext j; simp [mem_ballIdx]
  rw [e, Finset.sum_filter, Finset.sum_range fun i => (closedBall y r).indicator (fun t =>
    ⟪AsymptoticStats.RandomDesign.monoVec d m (r⁻¹ • (t - y)),
        (WithLp.toLp 2 w : EuclideanSpace ℝ (AsymptoticStats.RandomDesign.Mono d m))⟫ ^ 2) (X i ω)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : dist (X j ω) y ≤ r
  · rw [indicator_of_mem (mem_closedBall.2 h), if_pos h, AsymptoticStats.RandomDesign.inner_monoVec]
    congr 1
    simp only [dotProduct, scaledFeat, GaussianLean.monoVec, mono, monoN]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · rw [indicator_of_notMem (fun h' => h (mem_closedBall.1 h')), if_neg h]

/-- (i)–(ii) of `lem:nliid` give `NlRegularAt`. -/
theorem nlRegularAt_of_bounds_56d {m : ℕ} {X : ℕ → Ω → E} {n : ℕ} (hn : 0 < n) {r c₁ C₁ : ℝ} (hr : 0 < r) (hc₁ : 0 < c₁)
    {K₁ : Set E} {ω : Ω} (h1 : AsymptoticStats.RandomDesign.CountBound X n r C₁ K₁ ω)
    (h2 : AsymptoticStats.RandomDesign.GramBound X n r c₁ K₁ (AsymptoticStats.RandomDesign.monoVec d m) ω) :
    NlRegularAt m (fun j : Fin n => X j ω) (n : ℝ) r c₁ C₁ K₁ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hn', hr, fun x hx => ?_, fun x hx w => ?_, fun y ⟨x, hx, hxy⟩ ϱ hϱ => ?_⟩
  · rw [← cnt_eq_card_56d]; exact (h2 x hx).1
  · have h3 := (h2 x hx).2 (WithLp.toLp 2 w)
    rw [gram_sum_56d, cnt_eq_card_56d] at h3
    have h4 := (h2 x hx).1
    rw [cnt_eq_card_56d] at h4
    have h5 : (0 : ℝ) < ((ballIdx (fun j : Fin n => X j ω) r x).card : ℝ) := lt_of_lt_of_le (by positivity) h4
    rw [← div_eq_inv_mul, le_div_iff₀ h5]
    refine le_trans (le_of_eq ?_) h3
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Real.norm_eq_abs, sq_abs, ← sq]
    ring
  · rw [← cnt_eq_card_56d]
    exact h1 y ((infDist_le_dist_of_mem hx).trans hxy) ϱ hϱ

/-- A degree admissible in `ass:nlregular`. -/
theorem exists_nlregular_degree_56d {s : ℝ} (hd : 1 ≤ d) (hs : (d : ℝ) < s) :
    ∃ m : ℕ, max d 1 ≤ m ∧ s < 2 * (m : ℝ) + 2 + d ∧ 2 * (d : ℝ) / ((m : ℝ) + 1 + d) < 1 - d / s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < s := hd0.trans hs
  have h1 : 0 < 1 - d / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  obtain ⟨m0, hm0⟩ := exists_nat_gt (max s (2 * d / (1 - d / s)))
  have h2 := (le_max_left _ _).trans_lt hm0
  have h3 := (le_max_right _ _).trans_lt hm0
  refine ⟨max m0 (max d 1), le_max_right _ _, ?_, ?_⟩
  · have : (m0 : ℝ) ≤ (max m0 (max d 1) : ℕ) := by exact_mod_cast le_max_left _ _
    linarith
  · have h4 : (m0 : ℝ) ≤ (max m0 (max d 1) : ℕ) := by exact_mod_cast le_max_left _ _
    rw [div_lt_iff₀ h1] at h3
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- `r_n = (L log n/n)^{1/d} ≤ n^{−1/d+δ}` for all large `n`. -/
theorem radius_rate_56d (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, AsymptoticStats.RandomDesign.radius d L n ≤ (n : ℝ) ^ (-(1 / (d : ℝ)) + δ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := ((isLittleO_log_rpow_atTop (by positivity : 0 < δ * d)).bound (by positivity : (0 : ℝ) < 1 / L))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hn
  have h2 : L * Real.log n / n ≤ (n : ℝ) ^ (δ * d - 1) := by
    rw [Real.rpow_sub_one hn0.ne', div_le_div_iff_of_pos_right hn0]
    calc L * Real.log n ≤ L * (1 / L * (n : ℝ) ^ (δ * d)) := mul_le_mul_of_nonneg_left hn hL.le
      _ = _ := by field_simp
  unfold AsymptoticStats.RandomDesign.radius
  refine (Real.rpow_le_rpow (by positivity) h2 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hn0.le]; congr 1; field_simp; ring

variable [MeasurableSpace Ω] {ℙr : Measure Ω} [IsProbabilityMeasure ℙr]

/-- **Independent points satisfy `ass:nlregular` almost surely** (`lem:nliid` in the form used by `prop:nlregular`). For each
`n` the design consists of `n` independent points with a density `ρ` on the bounded set `D`, `0 < c ≤ ρ ≤ C` on `D` (the law is
`ρ·vol|_D`); `D` has nonempty interior. `X n i = Y i` gives the first `n` points of one sequence. For almost every realisation
the sequence of designs satisfies `ass:nlregular` with `s = 2β₀`. -/
theorem assNlRegularK_ae_56d (hd : 1 ≤ d) {s : ℝ} (hs : (d : ℝ) < s) {D : Set E} (hDm : MeasurableSet D)
    (hDi : (interior D).Nonempty) {ρ : E → ℝ} (hρm : Measurable ρ) {c C : ℝ} (hc : 0 < c)
    (hρ : ∀ x ∈ D, c ≤ ρ x ∧ ρ x ≤ C) {X : ℕ → ℕ → Ω → E} (hind : ∀ n, iIndepFun (X n) ℙr)
    (hm : ∀ n i, Measurable (X n i))
    (hlaw : ∀ n i, ℙr.map (X n i) = (volume.restrict D).withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∀ᵐ ω ∂ℙr, P1ScoreFamily.AssNlRegularK_55i s D (fun n => n) (fun n (j : Fin n) => X n j ω) := by
  set ν : Measure E := (volume.restrict D).withDensity fun x => ENNReal.ofReal (ρ x) with hν
  have hνp : IsProbabilityMeasure ν := by
    rw [← hlaw 0 0]; exact (Measure.isProbabilityMeasure_map_iff (hm 0 0).aemeasurable).2 inferInstance
  obtain ⟨x0, hx0⟩ := hDi
  have hC : 0 < C := hc.trans_le ((hρ x0 (interior_subset hx0)).1.trans (hρ x0 (interior_subset hx0)).2)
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
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_nlregular_degree_56d hd hs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x0 hx0
  set K₁ : Set E := closedBall x0 (ε / 2)
  have hK₁D : K₁ ⊆ interior D := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C₁, c₁, hC₁, hc₁, L₀, hL₀, hreg⟩ := AsymptoticStats.RandomDesign.nliid_ae_56d (by omega : d ≠ 0) m hind hm hlaw
    hc hC hlow hup (isCompact_closedBall x0 (ε / 2)) ⟨x0, mem_closedBall_self (by positivity)⟩ hK₁D
  have hin : ∀ᵐ ω ∂ℙr, ∀ n i, X n i ω ∈ D := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    have h1 : ∀ᵐ y ∂ν, y ∈ D := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hDm)
    rw [← hlaw n i] at h1
    exact ae_of_ae_map (hm n i).aemeasurable h1
  filter_upwards [hreg L₀ le_rfl, hin] with ω h1 h2
  refine ⟨fun n j => h2 n j, m, hm1, hm2, hm3, K₁, isCompact_closedBall _ _, hK₁D,
    ⟨x0, ball_subset_interior_closedBall (mem_ball_self (by positivity))⟩,
    fun n => AsymptoticStats.RandomDesign.radius d L₀ n, AsymptoticStats.RandomDesign.tendsto_radius (by omega) L₀,
    fun δ hδ => radius_rate_56d hd hL₀ hδ, min c₁ C₁, C₁, lt_min hc₁ hC₁, min_le_right _ _, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
  have hr : 0 < AsymptoticStats.RandomDesign.radius d L₀ n := by
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have : (0 : ℝ) < n := by positivity
    unfold AsymptoticStats.RandomDesign.radius; positivity
  obtain ⟨a1, a2, a3, a4, a5⟩ := nlRegularAt_of_bounds_56d (by omega : 0 < n) hr hc₁ hn.1 hn.2
  refine ⟨a1, a2, fun x hx => le_trans ?_ (a3 x hx), fun x hx w => le_trans ?_ (a4 x hx w), a5⟩
  · gcongr; exact min_le_left _ _
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

end MLEJets.Bridge
end
