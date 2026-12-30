import Mathlib
import GaussianLean.Lattice.Folding

/-!
# The Voronoi cell of a lattice tiles `ℝ^d` up to a null set; periodisation of integrals

For an invertible `A`, the lattice `AZ^d` (points `lv A k = A k`) and its Voronoi cell
`Vor A = {ω : |ω| ≤ |ω + Ak| ∀ k}` (the closed cell of the origin):

* `finite_lv_le`: only finitely many lattice points lie in a ball;
* `exists_shift_mem`: every `ω` has a nearest lattice point, `ω - Ak ∈ Vor A`;
* `volume_hyperplane`: affine hyperplanes `{ω·a = c}`, `a ≠ 0`, are Lebesgue-null;
* **`ae_existsUnique_shift`**: for a.e. `ω` the nearest lattice point is unique (overlaps of translated cells lie in
  countably many hyperplanes);
* **`lintegral_eq_vor`**: `∫⁻ F = ∫⁻_{Vor A} ∑_k F(ω + Ak)` (`F ≥ 0` a.e.-measurable);
* **`integral_eq_vor`**: `∫ F = ∫_{Vor A} ∑_k F(ω + Ak)` for integrable `F` with values in a Banach space
  (periodisation, `‖φ‖² = ∫_{C}c^*G c` in `thm:gdperiodic`).
-/

noncomputable section

namespace GaussianLean.Voronoi

open Matrix MeasureTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

/-- The lattice point `Ak`, `k ∈ ℤ^d`. -/
def lv (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin d → ℤ) : Fin d → ℝ := A *ᵥ intVec k

/-- The (closed) Voronoi cell of the origin for the lattice `AZ^d`. -/
def Vor (A : Matrix (Fin d) (Fin d) ℝ) : Set (Fin d → ℝ) :=
  {ω | ∀ k, ω ⬝ᵥ ω ≤ (ω + lv A k) ⬝ᵥ (ω + lv A k)}

variable (A : Matrix (Fin d) (Fin d) ℝ)

lemma intVec_sub' (k k' : Fin d → ℤ) : intVec (k - k') = intVec k - intVec k' := by
  funext i; simp [intVec]

lemma lv_sub (k k' : Fin d → ℤ) : lv A (k - k') = lv A k - lv A k' := by
  simp [lv, intVec_sub', mulVec_sub]

@[simp] lemma lv_zero : lv A 0 = 0 := by simp [lv]

lemma vor_closed : IsClosed (Vor A) := by
  have : Vor A = ⋂ k : Fin d → ℤ, {ω | ω ⬝ᵥ ω ≤ (ω + lv A k) ⬝ᵥ (ω + lv A k)} := by
    ext ω; simp [Vor]
  rw [this]
  refine isClosed_iInter fun k => isClosed_le ?_ ?_
  · exact Continuous.dotProduct continuous_id continuous_id
  · have : Continuous fun ω : Fin d → ℝ => ω + lv A k := by fun_prop
    exact this.dotProduct this

lemma measurableSet_vor : MeasurableSet (Vor A) := (vor_closed A).measurableSet

/-- `|Mv|² ≤ (Σ M_ij² + 1)|v|²`. -/
lemma dot_mulVec_le (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ (∑ i, ∑ j, M i j ^ 2 + 1) * (v ⬝ᵥ v) := by
  have hv : 0 ≤ v ⬝ᵥ v := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hrow : ∀ i, (M *ᵥ v) i * (M *ᵥ v) i ≤ (∑ j, M i j ^ 2) * (v ⬝ᵥ v) := by
    intro i
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
    have e : ∑ j, v j * v j = ∑ j, v j ^ 2 := Finset.sum_congr rfl fun j _ => (sq (v j)).symm
    simp only [mulVec, dotProduct] at this ⊢
    rw [← sq, e]; exact this
  calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ∑ i, (M *ᵥ v) i * (M *ᵥ v) i := rfl
    _ ≤ ∑ i, (∑ j, M i j ^ 2) * (v ⬝ᵥ v) := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i, ∑ j, M i j ^ 2) * (v ⬝ᵥ v) := by rw [Finset.sum_mul]
    _ ≤ _ := by nlinarith

/-- **Finitely many lattice points in a ball.** -/
theorem finite_lv_le (hA : A.det ≠ 0) (R : ℝ) : {k : Fin d → ℤ | lv A k ⬝ᵥ lv A k ≤ R}.Finite := by
  set c := ∑ i, ∑ j, A⁻¹ i j ^ 2 + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  set N : ℤ := ⌈c * R⌉
  refine (Set.Finite.pi (t := fun _ : Fin d => Set.Icc (-N) N) fun _ => Set.finite_Icc _ _).subset ?_
  intro k hk
  simp only [mem_ofPred_eq] at hk
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i
  have hinv : A⁻¹ *ᵥ lv A k = intVec k := by
    rw [lv, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), one_mulVec]
  have h1 := dot_mulVec_le A⁻¹ (lv A k)
  rw [hinv] at h1
  have h2 : (k i : ℝ) * k i ≤ intVec k ⬝ᵥ intVec k :=
    Finset.single_le_sum (f := fun j => intVec k j * intVec k j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h3 : (k i : ℝ) * k i ≤ c * R := h2.trans (h1.trans (mul_le_mul_of_nonneg_left hk hc0))
  have h4 : (|k i| : ℤ) ≤ k i * k i := by
    rcases eq_or_ne (k i) 0 with h | h
    · simp [h]
    · have : 1 ≤ |k i| := Int.one_le_abs h
      calc |k i| ≤ |k i| * |k i| := le_mul_of_one_le_left (abs_nonneg _) this
        _ = k i * k i := abs_mul_abs_self _
  have h5 : (k i * k i : ℤ) ≤ N := by
    have : ((k i * k i : ℤ) : ℝ) ≤ c * R := by push_cast; exact h3
    exact Int.cast_le.1 (this.trans (Int.le_ceil _)) |>.trans le_rfl
  have h6 := h4.trans h5
  constructor <;> linarith [abs_le.1 h6 |>.1, abs_le.1 h6 |>.2]

lemma dot_sub_le_two (u w : Fin d → ℝ) : (u - w) ⬝ᵥ (u - w) ≤ 2 * (u ⬝ᵥ u) + 2 * (w ⬝ᵥ w) := by
  simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i + w i)]

/-- **Every point has a nearest lattice point**: `ω - Ak ∈ Vor A` for some `k`. -/
theorem exists_shift_mem (hA : A.det ≠ 0) (ω : Fin d → ℝ) : ∃ k, ω - lv A k ∈ Vor A := by
  set S := {k : Fin d → ℤ | (ω - lv A k) ⬝ᵥ (ω - lv A k) ≤ ω ⬝ᵥ ω}
  have hS : S.Finite := by
    refine (finite_lv_le A hA (4 * (ω ⬝ᵥ ω))).subset fun k hk => ?_
    simp only [S, mem_ofPred_eq] at hk ⊢
    have := dot_sub_le_two ω (ω - lv A k)
    rw [sub_sub_cancel] at this
    linarith
  obtain ⟨k, hkS, hmin⟩ := Set.exists_min_image S (fun k => (ω - lv A k) ⬝ᵥ (ω - lv A k)) hS ⟨0, by simp [S]⟩
  refine ⟨k, fun k' => ?_⟩
  have e : ω - lv A k + lv A k' = ω - lv A (k - k') := by rw [lv_sub]; abel
  rw [e]
  by_cases h : k - k' ∈ S
  · exact hmin _ h
  · simp only [S, mem_ofPred_eq, not_le] at h hkS
    exact hkS.trans h.le

lemma dot_eq_of_mem_mem {ω : Fin d → ℝ} {k k' : Fin d → ℤ} (hk : ω - lv A k ∈ Vor A)
    (hk' : ω - lv A k' ∈ Vor A) : (ω - lv A k) ⬝ᵥ (ω - lv A k) = (ω - lv A k') ⬝ᵥ (ω - lv A k') := by
  have h1 := hk (k - k')
  have h2 := hk' (k' - k)
  have e1 : ω - lv A k + lv A (k - k') = ω - lv A k' := by rw [lv_sub]; abel
  have e2 : ω - lv A k' + lv A (k' - k) = ω - lv A k := by rw [lv_sub]; abel
  rw [e1] at h1; rw [e2] at h2
  exact le_antisymm h1 h2

/-- **Affine hyperplanes are null.** -/
theorem volume_hyperplane {a : Fin d → ℝ} (ha : a ≠ 0) (c : ℝ) :
    volume {ω : Fin d → ℝ | ω ⬝ᵥ a = c} = 0 := by
  let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ω ⬝ᵥ a, map_add' := fun x y => add_dotProduct x y a,
      map_smul' := fun r x => by simp [smul_dotProduct] }
  have haa : a ⬝ᵥ a ≠ 0 := fun h => ha (dotProduct_self_eq_zero.1 h)
  have hne : LinearMap.ker ℓ ≠ ⊤ := by
    intro h
    have : a ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
    exact haa (LinearMap.mem_ker.1 this)
  have h0 := Measure.addHaar_submodule volume (LinearMap.ker ℓ) hne
  set w₀ : Fin d → ℝ := (c / (a ⬝ᵥ a)) • a
  have hw : w₀ ⬝ᵥ a = c := by simp only [w₀, smul_dotProduct, smul_eq_mul]; field_simp
  have e : {ω : Fin d → ℝ | ω ⬝ᵥ a = c} = (fun ω => ω + -w₀) ⁻¹' (LinearMap.ker ℓ : Set (Fin d → ℝ)) := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker]
    change _ ↔ (ω + -w₀) ⬝ᵥ a = 0
    rw [add_dotProduct, neg_dotProduct, hw]
    constructor <;> intro h <;> linarith
  rw [e, measure_preimage_add_right]
  exact h0

/-- **The translated Voronoi cells overlap in a null set**: for a.e. `ω` there is exactly one `k` with
`ω - Ak ∈ Vor A`. -/
theorem ae_existsUnique_shift (hA : A.det ≠ 0) :
    ∀ᵐ ω : Fin d → ℝ, ∃ k, ∀ k', ω - lv A k' ∈ Vor A ↔ k' = k := by
  set N := ⋃ k : Fin d → ℤ, ⋃ k' : Fin d → ℤ, ⋃ (_ : k ≠ k'),
    {ω : Fin d → ℝ | ω ⬝ᵥ (lv A k' - lv A k) = (lv A k' ⬝ᵥ lv A k' - lv A k ⬝ᵥ lv A k) / 2}
  have hN : volume N = 0 := by
    refine measure_iUnion_null fun k => measure_iUnion_null fun k' => measure_iUnion_null fun hkk => ?_
    refine volume_hyperplane ?_ _
    intro h0
    rw [← lv_sub] at h0
    have h1 : lv A (k' - k) = 0 := h0
    have h2 : intVec (k' - k) = 0 := by
      have := congrArg (fun v => A⁻¹ *ᵥ v) h1
      simpa [lv, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA)] using this
    apply hkk
    funext i
    have := congrFun h2 i
    simp [intVec, sub_eq_zero] at this
    exact this.symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ω hω
  obtain ⟨k, hk⟩ := exists_shift_mem A hA ω
  refine ⟨k, fun k' => ⟨fun hk' => ?_, fun h => h ▸ hk⟩⟩
  by_contra hne
  apply hω
  simp only [N, Set.mem_iUnion, mem_ofPred_eq]
  refine ⟨k, k', Ne.symm hne, ?_⟩
  have := dot_eq_of_mem_mem A hk hk'
  simp only [dotProduct_sub, sub_dotProduct] at this ⊢
  rw [dotProduct_comm (lv A k) ω, dotProduct_comm (lv A k') ω] at this
  linarith

/-- **Periodisation of `∫⁻`**: `∫⁻ F = ∫⁻_{Vor A} ∑_k F(ω + Ak)`. -/
theorem lintegral_eq_vor (hA : A.det ≠ 0) {F : (Fin d → ℝ) → ℝ≥0∞} (hF : AEMeasurable F) :
    ∫⁻ ω, F ω = ∫⁻ ω in Vor A, ∑' k, F (ω + lv A k) := by
  have hT : ∀ k, AEMeasurable (fun ω => F (ω + lv A k)) :=
    fun k => hF.comp_quasiMeasurePreserving (measurePreserving_add_right volume (lv A k)).quasiMeasurePreserving
  have hind : ∀ k, Measurable fun ω => (Vor A).indicator (fun _ => (1 : ℝ≥0∞)) (ω - lv A k) :=
    fun k => (measurable_const.indicator (measurableSet_vor A)).comp (measurable_id.sub_const _)
  calc ∫⁻ ω, F ω = ∫⁻ ω, ∑' k, (Vor A).indicator (fun _ => (1 : ℝ≥0∞)) (ω - lv A k) * F ω := by
        refine lintegral_congr_ae ((ae_existsUnique_shift A hA).mono fun ω ⟨k₀, hk₀⟩ => ?_)
        dsimp only
        rw [tsum_eq_single k₀ fun k hk => by
          rw [Set.indicator_of_notMem (fun h => hk ((hk₀ k).1 h)), zero_mul]]
        rw [Set.indicator_of_mem ((hk₀ k₀).2 rfl), one_mul]
    _ = ∑' k, ∫⁻ ω, (Vor A).indicator (fun _ => (1 : ℝ≥0∞)) (ω - lv A k) * F ω :=
        lintegral_tsum fun k => (hind k).aemeasurable.mul hF
    _ = ∑' k, ∫⁻ ω in Vor A, F (ω + lv A k) := by
        refine tsum_congr fun k => ?_
        rw [← lintegral_add_right_eq_self _ (lv A k), ← lintegral_indicator (measurableSet_vor A)]
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ Vor A <;> simp [Set.indicator, h]
    _ = ∫⁻ ω in Vor A, ∑' k, F (ω + lv A k) := (lintegral_tsum fun k => (hT k).restrict).symm

/-- **Periodisation of `∫`**: for integrable `F`, `∫ F = ∫_{Vor A} ∑_k F(ω + Ak)`. -/
theorem integral_eq_vor (hA : A.det ≠ 0) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : (Fin d → ℝ) → E'} (hF : Integrable F) :
    ∫ ω, F ω = ∫ ω in Vor A, ∑' k, F (ω + lv A k) := by
  have hT : ∀ k, AEStronglyMeasurable (fun ω => F (ω + lv A k)) :=
    fun k => hF.1.comp_quasiMeasurePreserving (measurePreserving_add_right volume (lv A k)).quasiMeasurePreserving
  have hnorm := lintegral_eq_vor A hA hF.1.eNorm
  have hfin : ∫⁻ ω, ‖F ω‖ₑ ≠ ∞ := hF.2.ne
  set g : (Fin d → ℝ) → (Fin d → ℤ) → E' := fun ω k => ((fun ω => ω - lv A k) ⁻¹' Vor A).indicator F ω
  have hpre : ∀ k, MeasurableSet ((fun ω : Fin d → ℝ => ω - lv A k) ⁻¹' Vor A) :=
    fun k => (measurable_id.sub_const _) (measurableSet_vor A)
  have hg : ∀ k ω, g ω k = (Vor A).indicator (fun ω => F (ω + lv A k)) (ω - lv A k) := by
    intro k ω
    by_cases h : ω - lv A k ∈ Vor A <;> simp [g, Set.indicator, h]
  calc ∫ ω, F ω = ∫ ω, ∑' k, g ω k := by
        refine integral_congr_ae ((ae_existsUnique_shift A hA).mono fun ω ⟨k₀, hk₀⟩ => ?_)
        dsimp only
        rw [tsum_eq_single (f := fun k => g ω k) k₀ fun k hk =>
          Set.indicator_of_notMem (show ω ∉ (fun ω => ω - lv A k) ⁻¹' Vor A from fun h => hk ((hk₀ k).1 h)) _]
        exact (Set.indicator_of_mem (show ω ∈ (fun ω => ω - lv A k₀) ⁻¹' Vor A from (hk₀ k₀).2 rfl) _).symm
    _ = ∑' k, ∫ ω, g ω k := by
        refine integral_tsum (fun k => hF.1.indicator (hpre k)) ?_
        have e : ∀ k, ∫⁻ ω, ‖g ω k‖ₑ = ∫⁻ ω in Vor A, ‖F (ω + lv A k)‖ₑ := by
          intro k
          simp only [hg k]
          rw [← lintegral_indicator (measurableSet_vor A)]
          rw [← lintegral_add_right_eq_self _ (lv A k)]
          refine lintegral_congr fun ω => ?_
          by_cases h : ω ∈ Vor A <;> simp [Set.indicator, h]
        simp only [e]
        rw [← lintegral_tsum fun k => (hT k).eNorm.restrict, ← hnorm]
        exact hfin
    _ = ∑' k, ∫ ω in Vor A, F (ω + lv A k) := by
        refine tsum_congr fun k => ?_
        simp only [hg k]
        rw [← integral_indicator (measurableSet_vor A), ← integral_add_right_eq_self _ (lv A k)]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [add_sub_cancel_right]
    _ = ∫ ω in Vor A, ∑' k, F (ω + lv A k) := by
        refine (integral_tsum (fun k => (hT k).restrict) ?_).symm
        rw [← lintegral_tsum fun k => (hT k).eNorm.restrict, ← hnorm]
        exact hfin

end GaussianLean.Voronoi
