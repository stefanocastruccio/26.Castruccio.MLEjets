import GaussianLean.Fourier.Tiling
import GaussianLean.Lattice.CellSumsLower

/-!
# Lattice cells over an annulus

Concrete cells for lattice sums over `𝒦 = aℤ^d ∩ {ρ ≤ |k| ≤ K}` (the frequency sets of the tapered test vectors):
* `annIdx d a ρ K`: the finite index set `{m ∈ ℤ^d : ρ ≤ |am| ≤ K}`, `mem_annIdx`;
* `cell_near_annIdx`: with half-diagonal `r = a√d/2 ≤ ρ/2`, every point of the cell `Q_m` of `m ∈ annIdx` is within
  `|am|/2` of `am`, and lies in `{ρ/2 ≤ |ω| ≤ 2K}`;
* `closedAnnulus_subset_cells`: `{ρ ≤ |ω| ≤ K} ⊆ ⋃_{m∈annIdx} Q_m ∪ N_r`, `N_r = {||ω|-ρ| ≤ r} ∪ {||ω|-K| ≤ r}`, `r ≥ a√d/2`;
* `card_annIdx_le`: `a^d #annIdx ≤ (2K)^d |B_1|` once `a√d/2 ≤ K`;
* `bdd_on_compact_of_comp`: a function comparable on the balls `B(k,|k|/2)` is bounded on compact sets avoiding `0`;
  `integrableOn_sq_of_comp`, `integrableOn_mul_of_comp`: hence squares and products are integrable on such sets, e.g. the closed annuli `closedAnnulus r₁ r₂ = {r₁ ≤ |ω| ≤ r₂}`, `r₁ > 0`;
* `cell_sum_ge_loc`: `cell_sum_ge'` with the domination `|s| ≤ m̄` needed only on the exceptional set `N`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Set Metric
open scoped Classical

/-! ### Boundedness from comparability on balls -/

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `m(ω) ≤ C m(k)` whenever `|ω - k| ≤ |k|/2`, then `m` is bounded above on every compact set not containing `0`. -/
theorem bdd_on_compact_of_comp {m : E → ℝ} {C : ℝ} (hcomp : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → m ω ≤ C * m k)
    {S : Set E} (hS : IsCompact S) (h0 : (0 : E) ∉ S) : ∃ M, ∀ ω ∈ S, m ω ≤ M := by
  obtain ⟨t, hts, hcov⟩ := hS.elim_nhds_subcover (fun k => ball k (‖k‖ / 2)) fun k hk => by
    have : 0 < ‖k‖ := norm_pos_iff.2 fun h => h0 (h ▸ hk)
    exact isOpen_ball.mem_nhds (mem_ball_self (by positivity))
  refine ⟨∑ k ∈ t, |C * m k|, fun ω hω => ?_⟩
  obtain ⟨k, hk, hωk⟩ := mem_iUnion₂.1 (hcov hω)
  rw [mem_ball, dist_eq_norm] at hωk
  calc m ω ≤ C * m k := hcomp ω k hωk.le
    _ ≤ |C * m k| := le_abs_self _
    _ ≤ ∑ k ∈ t, |C * m k| := Finset.single_le_sum (f := fun k => |C * m k|) (fun _ _ => abs_nonneg _) hk

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The closed annulus `{r₁ ≤ |ω| ≤ r₂}`. -/
def closedAnnulus (r₁ r₂ : ℝ) : Set E := {ω | r₁ ≤ ‖ω‖ ∧ ‖ω‖ ≤ r₂}

lemma closedAnnulus_measurableSet (r₁ r₂ : ℝ) : MeasurableSet (closedAnnulus r₁ r₂ : Set E) :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

lemma closedAnnulus_isCompact (r₁ r₂ : ℝ) : IsCompact (closedAnnulus r₁ r₂ : Set E) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · exact (isBounded_closedBall (x := (0 : E)) (r := r₂)).subset fun ω hω => by
      rw [mem_closedBall, dist_zero_right]; exact hω.2

/-- A nonnegative measurable function comparable on the balls `B(k,|k|/2)` is bounded on compact sets avoiding `0`,
hence its square is integrable there (for any locally finite measure). -/
theorem integrableOn_sq_of_comp (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {m : E → ℝ} {C : ℝ}
    (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω) (hcomp : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → m ω ≤ C * m k)
    {S : Set E} (hS : IsCompact S) (h0 : (0 : E) ∉ S) : IntegrableOn (fun ω => m ω ^ 2) S μ := by
  obtain ⟨M, hM⟩ := bdd_on_compact_of_comp hcomp hS h0
  refine IntegrableOn.of_bound hS.measure_lt_top (hm.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
  refine (ae_restrict_iff' hS.measurableSet).2 (Filter.Eventually.of_forall fun ω hω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hm0 ω) (hM ω hω) 2

/-- Products: `m₁ m₂` integrable on compact sets avoiding `0` under the same hypotheses. -/
theorem integrableOn_mul_of_comp (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {m₁ m₂ : E → ℝ} {C₁ C₂ : ℝ}
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂) (h1 : ∀ ω, 0 ≤ m₁ ω) (h2 : ∀ ω, 0 ≤ m₂ ω)
    (hc₁ : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → m₁ ω ≤ C₁ * m₁ k)
    (hc₂ : ∀ ω k : E, ‖ω - k‖ ≤ ‖k‖ / 2 → m₂ ω ≤ C₂ * m₂ k)
    {S : Set E} (hS : IsCompact S) (h0 : (0 : E) ∉ S) : IntegrableOn (fun ω => m₁ ω * m₂ ω) S μ := by
  obtain ⟨M₁, hM₁⟩ := bdd_on_compact_of_comp hc₁ hS h0
  obtain ⟨M₂, hM₂⟩ := bdd_on_compact_of_comp hc₂ hS h0
  refine IntegrableOn.of_bound hS.measure_lt_top (hm₁.mul hm₂).aestronglyMeasurable (M₁ * M₂) ?_
  refine (ae_restrict_iff' hS.measurableSet).2 (Filter.Eventually.of_forall fun ω hω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h1 ω) (h2 ω))]
  exact mul_le_mul (hM₁ ω hω) (hM₂ ω hω) (h2 ω) ((h1 ω).trans (hM₁ ω hω))

lemma zero_not_mem_closedAnnulus {r₁ r₂ : ℝ} (h : 0 < r₁) : (0 : E) ∉ (closedAnnulus r₁ r₂ : Set E) := fun h0 => by
  have := h0.1; rw [norm_zero] at this; linarith

end Comp

/-! ### The cells of `aℤ^d` over an annulus -/

section Cells

variable {d : ℕ}

/-- The index set `{m ∈ ℤ^d : ρ ≤ |am| ≤ K}`. -/
def annIdx (d : ℕ) (a ρ K : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈K / a⌉) ⌈K / a⌉).filter
    fun m => ρ ≤ ‖lcPt d a m‖ ∧ ‖lcPt d a m‖ ≤ K

lemma mem_annIdx {a ρ K : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    m ∈ annIdx d a ρ K ↔ ρ ≤ ‖lcPt d a m‖ ∧ ‖lcPt d a m‖ ≤ K := by
  unfold annIdx
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  have hi : |a * (m i : ℝ)| ≤ K := by
    have := PiLp.norm_apply_le (lcPt d a m) i
    have e : lcPt d a m i = a * (m i : ℝ) := rfl
    rw [e, Real.norm_eq_abs] at this
    linarith [h.2]
  have hi' : |(m i : ℝ)| ≤ K / a := by
    rw [le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul, mul_comm]; exact hi
  rw [abs_le] at hi'
  have hc := Int.le_ceil (K / a)
  rw [Finset.mem_Icc]
  constructor
  · have : (-(⌈K / a⌉ : ℝ)) ≤ (m i : ℝ) := by linarith
    exact_mod_cast this
  · have : (m i : ℝ) ≤ (⌈K / a⌉ : ℝ) := by linarith
    exact_mod_cast this

lemma norm_sub_lcPt_le {a : ℝ} (ha : 0 < a) {m : Fin d → ℤ} {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ latticeCell d a m) : ‖ω - lcPt d a m‖ ≤ a * √d / 2 := by
  have := latticeCell_subset_closedBall ha m hω
  rwa [mem_closedBall, dist_eq_norm] at this

/-- With half-diagonal `a√d/2 ≤ ρ/2`, the cells of `m ∈ annIdx` lie within `|am|/2` of `am` and in
`{ρ/2 ≤ |ω| ≤ 2K}`. -/
theorem cell_near_annIdx {a ρ K : ℝ} (ha : 0 < a) (hr : a * √d / 2 ≤ ρ / 2) {m : Fin d → ℤ}
    (hm : m ∈ annIdx d a ρ K) {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ latticeCell d a m) :
    ‖ω - lcPt d a m‖ ≤ ‖lcPt d a m‖ / 2 ∧ ω ∈ (closedAnnulus (ρ / 2) (2 * K) : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [mem_annIdx ha] at hm
  have h1 := norm_sub_lcPt_le ha hω
  have h2 : ‖ω - lcPt d a m‖ ≤ ‖lcPt d a m‖ / 2 := by linarith
  refine ⟨h2, ?_, ?_⟩
  · have := norm_sub_norm_le (lcPt d a m) ω
    rw [norm_sub_rev] at this; linarith
  · have := norm_le_insert' ω (lcPt d a m)
    have h0 : 0 ≤ ρ := by have := Real.sqrt_nonneg (d : ℝ); nlinarith
    linarith

/-- The cells of `annIdx` cover `{ρ ≤ |ω| ≤ K}` up to `N_r = {||ω|-ρ| ≤ r ∨ ||ω|-K| ≤ r}`, `r ≥ a√d/2`. -/
theorem closedAnnulus_subset_cells {a ρ K r : ℝ} (ha : 0 < a) (hr : a * √d / 2 ≤ r) :
    (closedAnnulus ρ K : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (⋃ m ∈ annIdx d a ρ K, latticeCell d a m) ∪ {ω | |‖ω‖ - ρ| ≤ r ∨ |‖ω‖ - K| ≤ r} := by
  intro ω hω
  obtain ⟨m, hm⟩ := latticeCell_cover (d := d) ha ω
  by_cases hk : m ∈ annIdx d a ρ K
  · exact Or.inl (mem_iUnion₂.2 ⟨m, hk, hm⟩)
  · right
    rw [mem_annIdx ha, not_and_or, not_le, not_le] at hk
    have h1 := norm_sub_lcPt_le ha hm
    have h2 := abs_norm_sub_norm_le ω (lcPt d a m)
    have h12 : |‖ω‖ - ‖lcPt d a m‖| ≤ r := h2.trans (h1.trans hr)
    rw [abs_le] at h12
    obtain ⟨hω1, hω2⟩ := hω
    rcases hk with hk | hk
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith

/-- Counting: `a^d #annIdx ≤ (2K)^d |B_1|` when `a√d/2 ≤ K`. -/
theorem card_annIdx_le {a ρ K : ℝ} (ha : 0 < a) (hrK : a * √d / 2 ≤ K) :
    a ^ d * (annIdx d a ρ K).card ≤
      (2 * K) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hK : 0 ≤ K := le_trans (by positivity) hrK
  set S := annIdx d a ρ K
  have hsub : (⋃ m ∈ S, latticeCell d a m) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * K) := by
    intro ω hω
    obtain ⟨m, hm, hωm⟩ := mem_iUnion₂.1 hω
    rw [mem_annIdx ha] at hm
    rw [mem_closedBall, dist_zero_right]
    have := norm_le_insert' ω (lcPt d a m)
    linarith [norm_sub_lcPt_le ha hωm]
  have hU : volume (⋃ m ∈ S, latticeCell d a m) = ∑ m ∈ S, volume (latticeCell d a m) :=
    measure_biUnion_finset (fun m _ m' _ h => latticeCell_disjoint ha h) fun m _ => latticeCell_measurableSet a m
  have hfin : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * K)) < ⊤ := measure_closedBall_lt_top
  have h1 : volume.real (⋃ m ∈ S, latticeCell d a m) ≤ volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * K)) :=
    measureReal_mono hsub hfin.ne
  have h2 : volume.real (⋃ m ∈ S, latticeCell d a m) = a ^ d * S.card := by
    rw [measureReal_def, hU, ENNReal.toReal_sum (fun m _ => (latticeCell_volume_lt_top ha m).ne)]
    simp only [← measureReal_def, latticeCell_real_volume ha, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h2, Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin] at h1
  exact h1

end Cells

/-! ### `cell_sum_ge'` with local domination -/

namespace TaperGrid

/-- **`lem:tv-sum`(c), abstract form with local domination**: as `cell_sum_ge'`, but `|s| ≤ m̄` is only needed on the
exceptional set `N` (on the cells, `s²` is bounded by the oscillation hypothesis). -/
theorem cell_sum_ge_loc {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι) (Q : ι → Set α)
    (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {A B N : Set α}
    (hN : MeasurableSet N)
    (hsub : ∀ k ∈ K, Q k ⊆ B) (hcover : A ⊆ (⋃ k ∈ K, Q k) ∪ N) {ν : ℝ}
    (hν : ∀ k ∈ K, μ.real (Q k) = ν) (hfin : ∀ k ∈ K, μ (Q k) < ⊤) (pt : ι → α) (s ob mb : α → ℝ)
    (hs : Measurable s) (hob0 : ∀ ω, 0 ≤ ob ω) (hmb0 : ∀ ω, 0 ≤ mb ω) (hsm : ∀ ω ∈ N, |s ω| ≤ mb ω)
    (hobi : IntegrableOn (fun ω => ob ω * mb ω) B μ)
    (hmbN : IntegrableOn (fun ω => mb ω ^ 2) N μ) {Cr Cs : ℝ} (hCr : 0 ≤ Cr)
    (hosc : ∀ k ∈ K, ∀ ω ∈ Q k, |s ω ^ 2 - s (pt k) ^ 2| ≤ Cr * ob (pt k) * mb (pt k))
    (hobc : ∀ k ∈ K, ∀ ω ∈ Q k, ob (pt k) ≤ Cs * ob ω) (hmbc : ∀ k ∈ K, ∀ ω ∈ Q k, mb (pt k) ≤ Cs * mb ω) :
    ∫ ω in A, s ω ^ 2 ∂μ ≤ ν * ∑ k ∈ K, s (pt k) ^ 2 + Cr * Cs ^ 2 * ∫ ω in B, ob ω * mb ω ∂μ +
      ∫ ω in N, mb ω ^ 2 ∂μ := by
  have hs2m : AEStronglyMeasurable (fun ω => s ω ^ 2) μ := (hs.pow_const 2).aestronglyMeasurable
  have hsQ : ∀ k ∈ K, IntegrableOn (fun ω => s ω ^ 2) (Q k) μ := by
    intro k hk
    refine IntegrableOn.of_bound (hfin k hk) hs2m.restrict (s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k)) ?_
    refine (ae_restrict_iff' (hm k hk)).2 (Filter.Eventually.of_forall fun ω hω => ?_)
    have := hosc k hk ω hω
    rw [abs_le] at this
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith
  have hsN : IntegrableOn (fun ω => s ω ^ 2) N μ := by
    refine hmbN.mono' hs2m.restrict ((ae_restrict_iff' hN).2 (Filter.Eventually.of_forall fun ω hω => ?_))
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsm ω hω) 2
  set U := ⋃ k ∈ K, Q k
  have hU : MeasurableSet U := Finset.measurableSet_biUnion K hm
  have hsU : IntegrableOn (fun ω => s ω ^ 2) U μ := integrableOn_finset_iUnion.2 hsQ
  have h1 : ∫ ω in A, s ω ^ 2 ∂μ ≤ ∫ ω in U, s ω ^ 2 ∂μ + ∫ ω in N, s ω ^ 2 ∂μ := by
    have hUN : IntegrableOn (fun ω => s ω ^ 2) (U ∪ N) μ := hsU.union hsN
    calc ∫ ω in A, s ω ^ 2 ∂μ ≤ ∫ ω in U ∪ N, s ω ^ 2 ∂μ :=
          setIntegral_mono_set hUN (Filter.Eventually.of_forall fun ω => sq_nonneg _)
            (Filter.Eventually.of_forall hcover)
      _ = ∫ ω in U, s ω ^ 2 ∂μ + ∫ ω in N \ U, s ω ^ 2 ∂μ := by
          rw [← union_sdiff_self]
          exact setIntegral_union disjoint_sdiff_self_right (hN.diff hU) hsU (hsN.mono_set sdiff_subset)
      _ ≤ _ := by
          have := setIntegral_mono_set (s := N \ U) hsN (Filter.Eventually.of_forall fun ω => sq_nonneg (s ω))
            (Filter.Eventually.of_forall sdiff_subset)
          linarith
  have h2 : ∫ ω in U, s ω ^ 2 ∂μ ≤ ∑ k ∈ K, ν * (s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k)) := by
    rw [integral_biUnion_finset K hm hdisj hsQ]
    refine Finset.sum_le_sum fun k hk => ?_
    have := setIntegral_mono_on (hsQ k hk) (integrableOn_const (hfin k hk).ne) (hm k hk)
      (fun ω hω => by have := hosc k hk ω hω; rw [abs_le] at this; linarith : ∀ ω ∈ Q k,
        s ω ^ 2 ≤ s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k))
    rw [setIntegral_const, smul_eq_mul, hν k hk] at this
    exact this
  have h3 : ν * ∑ k ∈ K, ob (pt k) * mb (pt k) ≤ Cs ^ 2 * ∫ ω in B, ob ω * mb ω ∂μ :=
    cell_sum_le μ K Q hm hdisj hsub hν hfin (fun ω => mul_nonneg (hob0 ω) (hmb0 ω)) hobi _ (sq_nonneg _)
      fun k hk ω hω => by
        have h1 := hobc k hk ω hω
        have h2 := hmbc k hk ω hω
        calc ob (pt k) * mb (pt k) ≤ (Cs * ob ω) * (Cs * mb ω) :=
              mul_le_mul h1 h2 (hmb0 _) ((hob0 _).trans h1)
          _ = Cs ^ 2 * (ob ω * mb ω) := by ring
  have h7 : ∫ ω in N, s ω ^ 2 ∂μ ≤ ∫ ω in N, mb ω ^ 2 ∂μ :=
    setIntegral_mono_on hsN hmbN hN fun ω hω => pow_le_pow_left₀ (abs_nonneg _) (hsm ω hω) 2 |>.trans_eq' (sq_abs _)
  have e : ∑ k ∈ K, ν * (s (pt k) ^ 2 + Cr * ob (pt k) * mb (pt k)) =
      ν * ∑ k ∈ K, s (pt k) ^ 2 + Cr * (ν * ∑ k ∈ K, ob (pt k) * mb (pt k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h8 := mul_le_mul_of_nonneg_left h3 hCr
  nlinarith

end TaperGrid

end GaussianLean
