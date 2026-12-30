import GaussianLean.Traces.GramFolding
import GaussianLean.Lattice.FoldingEuclid

/-!
# The folding identity for periodic integrands

For `g ≥ 0` integrable with convergent folded series `g_h = ∑_q g(· + (2π/h)q)` and `F` bounded and
`(2π/h)ℤ^d`-periodic, `∫_{ℝ^d} gF = ∫_{C_h} g_hF`, `C_h = [-π/h, π/h]^d` (the identity `eq:form` of the MLE-jets paper
in integrated form). In particular the covariance of grid values of a stationary field is the folded spectral
covariance on `C_h`:

* `hcell_mem_iff`: every `ω` has exactly one translate `ω + (2π/h)q` in the half-open cell `[-π/h, π/h)^d`;
* `foldSum_indicator_hcell`: the folding of `1_{[-π/h,π/h)^d} g_h` is `g_h`;
* `integral_mul_periodic_eq_foldSum`: `∫ gF = ∫_{C_h} g_hF` for `0 ≤ F` bounded periodic;
* `integral_cos_mul_eq_foldSum`: `∫ cos(B ω z) g(ω) dω = ∫_{C_h} cos(B ω z) g_h(ω) dω` when `B((2π/h)q, z) ∈ 2πℤ`.

No `sorry`, no `axiom`.
-/

open MeasureTheory Real Set

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The half-open cell `[-π/h, π/h)^d`. -/
def hcell (h : ℝ) : Set (Fin d → ℝ) := {ω | ∀ i, -(π / h) ≤ ω i ∧ ω i < π / h}

/-- The closed cell `C_h = [-π/h, π/h]^d`. -/
def ccell (h : ℝ) : Set (Fin d → ℝ) := {ω | ∀ i, |ω i| ≤ π / h}

lemma measurableSet_hcell (h : ℝ) : MeasurableSet (hcell (d := d) h) := by
  have : hcell (d := d) h = ⋂ i, ((fun ω : Fin d → ℝ => ω i) ⁻¹' Ico (-(π / h)) (π / h)) := by
    ext ω; simp [hcell]
  rw [this]; exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i)

lemma measurableSet_ccell (h : ℝ) : MeasurableSet (ccell (d := d) h) := by
  have : ccell (d := d) h = ⋂ i, ((fun ω : Fin d → ℝ => ω i) ⁻¹' Icc (-(π / h)) (π / h)) := by
    ext ω; simp [ccell, abs_le]
  rw [this]; exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)

/-- The integer translate bringing `ω` into the half-open cell. -/
noncomputable def qrep (h : ℝ) (ω : Fin d → ℝ) : Fin d → ℤ := fun i => ⌈(-(π / h) - ω i) / (2 * π / h)⌉

/-- **Unique representative in the half-open cell.** -/
lemma hcell_mem_iff {h : ℝ} (hh : 0 < h) (ω : Fin d → ℝ) (q : Fin d → ℤ) :
    ω + (2 * π / h) • intVec q ∈ hcell h ↔ q = qrep h ω := by
  have ha : 0 < 2 * π / h := by positivity
  have hb : π / h = (2 * π / h) / 2 := by ring
  have key : ∀ i, (-(π / h) ≤ ω i + (2 * π / h) * q i ∧ ω i + (2 * π / h) * q i < π / h) ↔
      ((-(π / h) - ω i) / (2 * π / h) ≤ q i ∧ (q i : ℝ) < (-(π / h) - ω i) / (2 * π / h) + 1) := by
    intro i
    rw [div_le_iff₀ ha, ← sub_lt_iff_lt_add, lt_div_iff₀ ha]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  simp only [hcell, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, intVec, smul_eq_mul, key]
  constructor
  · intro hq
    funext i
    obtain ⟨h1, h2⟩ := hq i
    have e1 : (q i : ℝ) < ⌈(-(π / h) - ω i) / (2 * π / h)⌉ + 1 := by
      have := Int.le_ceil ((-(π / h) - ω i) / (2 * π / h)); linarith
    have e2 : (⌈(-(π / h) - ω i) / (2 * π / h)⌉ : ℝ) < q i + 1 := by
      have := Int.ceil_lt_add_one ((-(π / h) - ω i) / (2 * π / h)); linarith
    have : q i < ⌈(-(π / h) - ω i) / (2 * π / h)⌉ + 1 := by exact_mod_cast e1
    have : ⌈(-(π / h) - ω i) / (2 * π / h)⌉ < q i + 1 := by exact_mod_cast e2
    simp only [qrep]; omega
  · rintro rfl i
    exact ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

/-- **The folding of `1_{[-π/h,π/h)^d}g_h` is `g_h`.** -/
lemma foldSum_indicator_hcell {h : ℝ} (hh : 0 < h) (g : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    foldSum h ((hcell h).indicator (foldSum h g)) ω = foldSum h g ω := by
  unfold foldSum
  rw [tsum_eq_single (qrep h ω)]
  · rw [indicator_of_mem ((hcell_mem_iff hh ω _).2 rfl)]
    exact foldSum_periodic h g ω _
  · intro q hq
    exact indicator_of_notMem (fun hm => hq ((hcell_mem_iff hh ω q).1 hm)) _

lemma summable_fold_indicator_hcell {h : ℝ} (hh : 0 < h) (G : (Fin d → ℝ) → ℝ) (ω : Fin d → ℝ) :
    Summable fun q : Fin d → ℤ => (hcell h).indicator G (ω + (2 * π / h) • intVec q) := by
  refine summable_of_ne_finset_zero (s := {qrep h ω}) fun q hq => ?_
  exact indicator_of_notMem (fun hm => hq (Finset.mem_singleton.2 ((hcell_mem_iff hh ω q).1 hm))) _

/-- The closed and half-open cells differ by a null set. -/
lemma hcell_ae_eq_ccell (h : ℝ) : (hcell (d := d) h : Set (Fin d → ℝ)) =ᵐ[volume] ccell h := by
  have hsub : hcell (d := d) h ⊆ ccell h := fun ω hω i => abs_le.2 ⟨(hω i).1, (hω i).2.le⟩
  have hdiff : ccell (d := d) h \ hcell h ⊆ ⋃ i, {ω : Fin d → ℝ | ω i = π / h} := by
    intro ω ⟨h1, h2⟩
    simp only [hcell, mem_ofPred_eq, not_forall] at h2
    obtain ⟨i, hi⟩ := h2
    have := abs_le.1 (h1 i)
    refine mem_iUnion.2 ⟨i, ?_⟩
    show ω i = π / h
    by_contra hne
    exact hi ⟨this.1, lt_of_le_of_ne this.2 hne⟩
  have hnull : volume (ccell (d := d) h \ hcell h) = 0 :=
    measure_mono_null hdiff (measure_iUnion_null fun i => by
      rw [volume_pi]; exact Measure.pi_hyperplane _ i _)
  rw [ae_eq_set, sdiff_eq_empty.2 hsub]
  exact ⟨measure_empty, hnull⟩

lemma foldSum_nonneg' {h : ℝ} {g : (Fin d → ℝ) → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (ω : Fin d → ℝ) : 0 ≤ foldSum h g ω :=
  tsum_nonneg fun _ => hg0 _

/-- **Folding identity**: `∫_{ℝ^d} gF = ∫_{C_h} g_hF` for `g ≥ 0` integrable with convergent folded series (`g_h`
integrable on `C_h`) and `0 ≤ F` bounded, measurable and `(2π/h)ℤ^d`-periodic. -/
theorem integral_mul_periodic_eq_foldSum {h : ℝ} (hh : 0 < h) {g F : (Fin d → ℝ) → ℝ} (hg : Integrable g)
    (hm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω) (hF : Measurable F) {K : ℝ} (hFK : ∀ ω, |F ω| ≤ K)
    (hF0 : ∀ ω, 0 ≤ F ω) (hper : ∀ ω (q : Fin d → ℤ), F (ω + (2 * π / h) • intVec q) = F ω)
    (hsum : ∀ ω, Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q))
    (hint : IntegrableOn (foldSum h g) (ccell h)) :
    ∫ ω, g ω * F ω = ∫ ω in ccell h, foldSum h g ω * F ω := by
  set g₃ := (hcell h).indicator (foldSum h g) with hg₃
  have hsub : hcell (d := d) h ⊆ ccell h := fun ω hω i => abs_le.2 ⟨(hω i).1, (hω i).2.le⟩
  have hi3 : Integrable g₃ := (integrable_indicator_iff (measurableSet_hcell h)).2 (hint.mono_set hsub)
  have hm3 : Measurable g₃ := (measurable_foldSum hm h).indicator (measurableSet_hcell h)
  have h03 : ∀ ω, 0 ≤ g₃ ω := fun ω => indicator_nonneg (fun ω _ => foldSum_nonneg' hg0 ω) ω
  have hs3 := summable_fold_indicator_hcell hh (foldSum h g)
  have hf3 : ∀ ω, foldSum h g₃ ω = foldSum h g ω := foldSum_indicator_hcell hh g
  have e1 := integral_mul_periodic_le_of_foldSum_le hh zero_le_one hg hi3 hm hm3 hg0 h03 hF hFK hF0 hper hsum
    hs3 (fun ω => by rw [one_mul, hf3])
  have e2 := integral_mul_periodic_le_of_foldSum_le hh zero_le_one hi3 hg hm3 hm h03 hg0 hF hFK hF0 hper hs3
    hsum (fun ω => by rw [one_mul, hf3])
  rw [one_mul] at e1 e2
  rw [le_antisymm e1 e2, ← setIntegral_congr_set (hcell_ae_eq_ccell h), ← integral_indicator (measurableSet_hcell h)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [hg₃]
  by_cases hω : ω ∈ hcell h <;> simp [hω]

/-- **Folded spectral covariance on a grid**: for `z ∈ hℤ^d`,
`∫_{ℝ^d} cos(∑ⱼωⱼzⱼ) g(ω) dω = ∫_{C_h} cos(∑ⱼωⱼzⱼ) g_h(ω) dω`. -/
theorem integral_cos_mul_eq_foldSum {h : ℝ} (hh : 0 < h) {g : (Fin d → ℝ) → ℝ} (hg : Integrable g)
    (hm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hsum : ∀ ω, Summable fun q : Fin d → ℤ => g (ω + (2 * π / h) • intVec q))
    (hint : IntegrableOn (foldSum h g) (ccell h)) {z : Fin d → ℝ} (hz : ∀ j, ∃ m : ℤ, z j = h * m) :
    ∫ ω, cos (∑ j, ω j * z j) * g ω = ∫ ω in ccell h, cos (∑ j, ω j * z j) * foldSum h g ω := by
  have hc : Continuous fun ω : Fin d → ℝ => cos (∑ j, ω j * z j) := by fun_prop
  have hper : ∀ ω (q : Fin d → ℤ), cos (∑ j, (ω + (2 * π / h) • intVec q) j * z j) = cos (∑ j, ω j * z j) := by
    intro ω q
    choose m hm using hz
    have : ∑ j, (ω + (2 * π / h) • intVec q) j * z j = ∑ j, ω j * z j + (∑ j, q j * m j : ℤ) * (2 * π) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec, add_mul, Finset.sum_add_distrib, hm]
      push_cast
      rw [Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [this, Real.cos_add_int_mul_two_pi]
  have h1 := integral_mul_periodic_eq_foldSum hh hg hm hg0 (F := fun ω => 1 + cos (∑ j, ω j * z j))
    (continuous_const.add hc).measurable (K := 2) (fun ω => by
      rw [abs_le]; constructor <;> linarith [neg_one_le_cos (∑ j, ω j * z j), cos_le_one (∑ j, ω j * z j)])
    (fun ω => by linarith [neg_one_le_cos (∑ j, ω j * z j)]) (fun ω q => by simp only [hper]) hsum hint
  have h0 := integral_mul_periodic_eq_foldSum hh hg hm hg0 (F := fun _ => 1) measurable_const (K := 1)
    (fun _ => by simp) (fun _ => zero_le_one) (fun _ _ => rfl) hsum hint
  have hgc : Integrable fun ω => g ω * cos (∑ j, ω j * z j) :=
    hg.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hfc : IntegrableOn (fun ω => foldSum h g ω * cos (∑ j, ω j * z j)) (ccell h) :=
    hint.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  simp only [mul_add, mul_one] at h1 h0
  rw [integral_add hg hgc, integral_add hint hfc, h0] at h1
  have h2 := add_left_cancel h1
  simp_rw [mul_comm (cos _)]
  exact h2

end GaussianLean
