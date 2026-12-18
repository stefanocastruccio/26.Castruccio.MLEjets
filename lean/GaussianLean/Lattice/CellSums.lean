import Mathlib

/-!
# Sums over disjoint cells

Moved from `MLEJets.GridTaper.GridSum` (general part):
* `cell_sum_le_vol`: the variable-volume form `∑_k val_k μ(Q_k) ≤ C ∫_A g` (general; `cell_sum_le` and
  `CellVolumes.sum_cell_le_setIntegral` are its corollaries);
* `cell_sum_le`: for pairwise disjoint measurable cells `Q_k ⊂ A` of measure `ν` and values with `val_k ≤ C g(ω)` on `Q_k`
  (`g ≥ 0` integrable on `A`), `ν ∑_k val_k ≤ C ∫_A g`;
* `tv_gridsum_a`: the squared version used for test-vector sums (`lem:tv-gridsum`(a) of the MLE-jets paper, abstract form).
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace GaussianLean.TaperGrid
open MeasureTheory Set
open scoped Real RealInnerProductSpace
set_option autoImplicit false

/-- **Cells, variable volumes** (the one general copy; round-28 merge, from `CellVolumes.sum_cell_le_setIntegral`):
`∑_k val_k μ(Q_k) ≤ C ∫_A g` for disjoint measurable cells `Q_k ⊂ A` of finite measure with `val_k ≤ C g` on `Q_k`. -/
theorem cell_sum_le_vol {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι) (Q : ι → Set α)
    (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {A : Set α}
    (hsub : ∀ k ∈ K, Q k ⊆ A) (hfin : ∀ k ∈ K, μ (Q k) < ⊤)
    {g : α → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hgi : IntegrableOn g A μ) (val : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcell : ∀ k ∈ K, ∀ ω ∈ Q k, val k ≤ C * g ω) :
    ∑ k ∈ K, val k * μ.real (Q k) ≤ C * ∫ ω in A, g ω ∂μ := by
  have hint : ∀ k ∈ K, IntegrableOn (fun ω => C * g ω) (Q k) μ :=
    fun k hk => (hgi.mono_set (hsub k hk)).const_mul C
  have h1 : ∀ k ∈ K, val k * μ.real (Q k) ≤ ∫ ω in Q k, C * g ω ∂μ := by
    intro k hk
    have := setIntegral_mono_on (integrableOn_const (hfin k hk).ne) (hint k hk) (hm k hk)
      (hcell k hk)
    rw [setIntegral_const, smul_eq_mul] at this
    linarith
  calc ∑ k ∈ K, val k * μ.real (Q k)
      ≤ ∑ k ∈ K, ∫ ω in Q k, C * g ω ∂μ := Finset.sum_le_sum h1
    _ = ∫ ω in ⋃ k ∈ K, Q k, C * g ω ∂μ := (integral_biUnion_finset K hm hdisj hint).symm
    _ ≤ ∫ ω in A, C * g ω ∂μ := by
        refine setIntegral_mono_set (hgi.const_mul C) (Filter.Eventually.of_forall fun ω => ?_) ?_
        · exact mul_nonneg hC (hg0 ω)
        · exact Filter.Eventually.of_forall (Set.iUnion₂_subset hsub)
    _ = C * ∫ ω in A, g ω ∂μ := integral_const_mul _ _

/-- **Cells**: `ν ∑_k val_k ≤ C ∫_A g` for disjoint cells `Q_k ⊂ A` of measure `ν` with `val_k ≤ C g` on `Q_k`
(the constant-volume case of `cell_sum_le_vol`). -/
theorem cell_sum_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι) (Q : ι → Set α)
    (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {A : Set α}
    (hsub : ∀ k ∈ K, Q k ⊆ A) {ν : ℝ} (hν : ∀ k ∈ K, μ.real (Q k) = ν) (hfin : ∀ k ∈ K, μ (Q k) < ⊤)
    {g : α → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hgi : IntegrableOn g A μ) (val : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcell : ∀ k ∈ K, ∀ ω ∈ Q k, val k ≤ C * g ω) :
    ν * ∑ k ∈ K, val k ≤ C * ∫ ω in A, g ω ∂μ := by
  have := cell_sum_le_vol μ K Q hm hdisj hsub hfin hg0 hgi val hC hcell
  rw [Finset.sum_congr rfl fun k hk => by rw [hν k hk]] at this
  rw [Finset.mul_sum]
  simpa only [mul_comm ν] using this

lemma sq_add3_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- **`lem:tv-gridsum`(a), abstract form**: if `|σ_k - s(k)| ≤ C_R ō(k) + C_τ m̄(k) + C_M ‖s‖_∞ h^M` (`lem:taper`(4) with
`osc_R(s)(k) ≤ C_R ō(k)`), and `ō(k) ≤ C_* ō(ω)`, `m̄(k) ≤ C_* m̄(ω)` on disjoint cells `Q_k ⊂ A` of measure `ν`, then
`ν ∑_k (σ_k - s(k))² ≤ 3 (C_R² C_*² ∫_A ō² + C_τ² C_*² ∫_A m̄² + ν #K C_M² ‖s‖_∞² h^{2M})`. -/
theorem tv_gridsum_a {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (K : Finset ι) (Q : ι → Set α)
    (hm : ∀ k ∈ K, MeasurableSet (Q k)) (hdisj : Set.PairwiseDisjoint (↑K) Q) {A : Set α}
    (hsub : ∀ k ∈ K, Q k ⊆ A) {ν : ℝ} (hν0 : 0 ≤ ν) (hν : ∀ k ∈ K, μ.real (Q k) = ν)
    (hfin : ∀ k ∈ K, μ (Q k) < ⊤) (pt : ι → α) (σ : ι → ℝ) (s ob mb : α → ℝ)
    (hob0 : ∀ ω, 0 ≤ ob ω) (hmb0 : ∀ ω, 0 ≤ mb ω)
    (hobi : IntegrableOn (fun ω => ob ω ^ 2) A μ) (hmbi : IntegrableOn (fun ω => mb ω ^ 2) A μ)
    {CR Cτ Cs CM Sinf hM : ℝ} (_hCR : 0 ≤ CR) (_hCτ : 0 ≤ Cτ) (_hCs : 0 ≤ Cs)
    (hbound : ∀ k ∈ K, |σ k - s (pt k)| ≤ CR * ob (pt k) + Cτ * mb (pt k) + CM * Sinf * hM)
    (hobc : ∀ k ∈ K, ∀ ω ∈ Q k, ob (pt k) ≤ Cs * ob ω) (hmbc : ∀ k ∈ K, ∀ ω ∈ Q k, mb (pt k) ≤ Cs * mb ω) :
    ν * ∑ k ∈ K, (σ k - s (pt k)) ^ 2 ≤
      3 * (CR ^ 2 * Cs ^ 2 * ∫ ω in A, ob ω ^ 2 ∂μ + Cτ ^ 2 * Cs ^ 2 * ∫ ω in A, mb ω ^ 2 ∂μ +
        ν * K.card * (CM * Sinf * hM) ^ 2) := by
  have h1 : ∀ k ∈ K, (σ k - s (pt k)) ^ 2 ≤
      3 * (CR ^ 2 * ob (pt k) ^ 2 + Cτ ^ 2 * mb (pt k) ^ 2 + (CM * Sinf * hM) ^ 2) := by
    intro k hk
    have hb := hbound k hk
    have hnn : 0 ≤ CR * ob (pt k) + Cτ * mb (pt k) + CM * Sinf * hM :=
      le_trans (abs_nonneg _) hb
    calc (σ k - s (pt k)) ^ 2 = |σ k - s (pt k)| ^ 2 := (sq_abs _).symm
      _ ≤ (CR * ob (pt k) + Cτ * mb (pt k) + CM * Sinf * hM) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ ≤ 3 * ((CR * ob (pt k)) ^ 2 + (Cτ * mb (pt k)) ^ 2 + (CM * Sinf * hM) ^ 2) := sq_add3_le _ _ _
      _ = _ := by ring
  have hob := cell_sum_le μ K Q hm hdisj hsub hν hfin (g := fun ω => ob ω ^ 2) (fun ω => sq_nonneg _)
    hobi (fun k => ob (pt k) ^ 2) (sq_nonneg Cs) (fun k hk ω hω => by
      have := hobc k hk ω hω
      have h0 := hob0 (pt k)
      calc ob (pt k) ^ 2 ≤ (Cs * ob ω) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = Cs ^ 2 * ob ω ^ 2 := by ring)
  have hmb := cell_sum_le μ K Q hm hdisj hsub hν hfin (g := fun ω => mb ω ^ 2) (fun ω => sq_nonneg _)
    hmbi (fun k => mb (pt k) ^ 2) (sq_nonneg Cs) (fun k hk ω hω => by
      have := hmbc k hk ω hω
      have h0 := hmb0 (pt k)
      calc mb (pt k) ^ 2 ≤ (Cs * mb ω) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = Cs ^ 2 * mb ω ^ 2 := by ring)
  calc ν * ∑ k ∈ K, (σ k - s (pt k)) ^ 2
      ≤ ν * ∑ k ∈ K, 3 * (CR ^ 2 * ob (pt k) ^ 2 + Cτ ^ 2 * mb (pt k) ^ 2 + (CM * Sinf * hM) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hν0
    _ = 3 * (CR ^ 2 * (ν * ∑ k ∈ K, ob (pt k) ^ 2) + Cτ ^ 2 * (ν * ∑ k ∈ K, mb (pt k) ^ 2) +
          ν * K.card * (CM * Sinf * hM) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 3 * (CR ^ 2 * (Cs ^ 2 * ∫ ω in A, ob ω ^ 2 ∂μ) + Cτ ^ 2 * (Cs ^ 2 * ∫ ω in A, mb ω ^ 2 ∂μ) +
          ν * K.card * (CM * Sinf * hM) ^ 2) := by
        gcongr
    _ = _ := by ring

end GaussianLean.TaperGrid
