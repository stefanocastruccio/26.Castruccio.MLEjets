import MLEJets.Bridge.ShiftedLattice_56f
import Mathlib.Data.Int.CardIntervalMod

/-!
# the design of `prop:densitycounter`

Paper: `supp/part2.tex`, `prop:densitycounter`. `D = (0,1)^d` (`unitBox_56f`), `D₁ = (0,θ)×(0,1)^{d-1}` (`boxL_56f`),
`D₂ = (θ,1)×(0,1)^{d-1}` (`boxR_56f`); the first coordinate is the index `i0`.

* **`IsCounterDesign_56f i0 θ β n x`**: the `n` observations `x` consist of the points of `n^{-1/d}(ℤ^d+½)` in `D₁`
  (`n₁` in number, one observation each) and of `n - n₁` observations on the `m_n` points of `s_n(ℤ^d+½)` in `D₂`,
  `s_n = n^{-1/(4β)}`, each point carrying `⌊(n-n₁)/m_n⌋` or `⌈(n-n₁)/m_n⌉` of them.
* `n1_div_tendsto_56f`: `n₁/n → θ`; `mn_scaled_tendsto_56f`: `m_n s_n^d → 1-θ`; `mn_le_56f`: `m_n ≤ 2n^{d/(4β)}`;
  `mn_div_tendsto_56f`: `m_n/n → 0` (`2β > d`).
* **`exists_counterDesign_56f`**: the design exists for all large `n`.
* **`counter_weak_56f`**: the empirical measure converges weakly to the uniform law on `D`.
* `counter_fill_56f`: for `θ > 0` the fill distance is at most `√d n^{-1/d}` on a compact subset of `D₁` with
  nonempty interior.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace MLEJets.DensCounterR56f

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The boxes -/

/-- The open box `∏ᵢ (loᵢ, hiᵢ)`. -/
def oBox_56f (lo hi : Fin d → ℝ) : Set E := {x | ∀ i, x i ∈ Ioo (lo i) (hi i)}

/-- `D = (0,1)^d`. -/
def unitBox_56f (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

/-- `D₁ = (0,θ) × (0,1)^{d-1}`. -/
def boxL_56f (i0 : Fin d) (θ : ℝ) : Set E := {x | x ∈ unitBox_56f d ∧ x i0 < θ}

/-- `D₂ = (θ,1) × (0,1)^{d-1}`. -/
def boxR_56f (i0 : Fin d) (θ : ℝ) : Set E := {x | x ∈ unitBox_56f d ∧ θ < x i0}

lemma oBox_eq_56f (lo hi : Fin d → ℝ) :
    oBox_56f lo hi = (WithLp.ofLp : E → (Fin d → ℝ)) ⁻¹' Set.pi univ fun i => Ioo (lo i) (hi i) := by
  ext x; simp [oBox_56f, Set.mem_pi]

lemma isOpen_oBox_56f (lo hi : Fin d → ℝ) : IsOpen (oBox_56f lo hi : Set E) := by
  rw [oBox_eq_56f]
  exact (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)

lemma convex_oBox_56f (lo hi : Fin d → ℝ) : Convex ℝ (oBox_56f lo hi : Set E) := by
  intro x hx y hy a b ha hb hab i
  have := (convex_Ioo (lo i) (hi i)) (hx i) (hy i) ha hb hab
  simpa using this

lemma volume_oBox_56f {lo hi : Fin d → ℝ} (h : ∀ i, lo i ≤ hi i) :
    (volume (oBox_56f lo hi : Set E)).toReal = ∏ i, (hi i - lo i) := by
  rw [oBox_eq_56f, (PiLp.volume_preserving_ofLp _).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo_toReal h]

lemma bounded_oBox_56f (lo hi : Fin d → ℝ) : Bornology.IsBounded (oBox_56f lo hi : Set E) := by
  have h1 : Bornology.IsBounded (Set.pi univ fun i => Ioo (lo i) (hi i)) :=
    Bornology.IsBounded.pi fun i => isBounded_Ioo _ _
  rw [oBox_eq_56f]
  exact (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).isBounded_preimage h1

lemma unitBox_eq_56f : unitBox_56f d = oBox_56f (fun _ => 0) (fun _ => 1) := rfl

lemma boxL_eq_56f (i0 : Fin d) {θ : ℝ} (hθ : θ ≤ 1) :
    boxL_56f i0 θ = (oBox_56f (fun _ => 0) (Function.update (fun _ => 1) i0 θ) : Set E) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases h : i = i0
    · subst h; rw [Function.update_self]; exact ⟨(h1 i).1, h2⟩
    · rw [Function.update_of_ne h]; exact h1 i
  · intro h
    have h0 := h i0
    rw [Function.update_self] at h0
    refine ⟨fun i => ?_, h0.2⟩
    by_cases hi : i = i0
    · subst hi; exact ⟨h0.1, h0.2.trans_le hθ⟩
    · have := h i; rwa [Function.update_of_ne hi] at this

lemma boxR_eq_56f (i0 : Fin d) {θ : ℝ} (hθ : 0 ≤ θ) :
    boxR_56f i0 θ = (oBox_56f (Function.update (fun _ => 0) i0 θ) (fun _ => 1) : Set E) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases h : i = i0
    · subst h; rw [Function.update_self]; exact ⟨h2, (h1 i).2⟩
    · rw [Function.update_of_ne h]; exact h1 i
  · intro h
    have h0 := h i0
    rw [Function.update_self] at h0
    refine ⟨fun i => ?_, h0.1⟩
    by_cases hi : i = i0
    · subst hi; exact ⟨hθ.trans_lt h0.1, h0.2⟩
    · have := h i; rwa [Function.update_of_ne hi] at this

lemma isOpen_unitBox_56f : IsOpen (unitBox_56f d) := isOpen_oBox_56f _ _
lemma bounded_unitBox_56f : Bornology.IsBounded (unitBox_56f d) := bounded_oBox_56f _ _

lemma volume_unitBox_56f : (volume (unitBox_56f d)).toReal = 1 := by
  rw [unitBox_eq_56f, volume_oBox_56f (fun _ => zero_le_one)]; simp

lemma boxL_subset_56f (i0 : Fin d) (θ : ℝ) : boxL_56f i0 θ ⊆ unitBox_56f d := fun _ h => h.1
lemma boxR_subset_56f (i0 : Fin d) (θ : ℝ) : boxR_56f i0 θ ⊆ unitBox_56f d := fun _ h => h.1

lemma boxL_disjoint_56f (i0 : Fin d) (θ : ℝ) : Disjoint (boxL_56f i0 θ) (boxR_56f i0 θ) :=
  Set.disjoint_left.2 fun _ h1 h2 => absurd h1.2 (not_lt.2 h2.2.le)

lemma isOpen_boxL_56f (i0 : Fin d) (θ : ℝ) : IsOpen (boxL_56f i0 θ) :=
  isOpen_unitBox_56f.inter (isOpen_lt (f := fun x : E => x i0) (g := fun _ => θ) (by fun_prop) continuous_const)
lemma isOpen_boxR_56f (i0 : Fin d) (θ : ℝ) : IsOpen (boxR_56f i0 θ) :=
  isOpen_unitBox_56f.inter (isOpen_lt (f := fun _ : E => θ) (g := fun x : E => x i0) continuous_const (by fun_prop))

lemma bounded_boxL_56f (i0 : Fin d) (θ : ℝ) : Bornology.IsBounded (boxL_56f i0 θ) :=
  bounded_unitBox_56f.subset (boxL_subset_56f i0 θ)
lemma bounded_boxR_56f (i0 : Fin d) (θ : ℝ) : Bornology.IsBounded (boxR_56f i0 θ) :=
  bounded_unitBox_56f.subset (boxR_subset_56f i0 θ)

lemma volume_boxL_56f (i0 : Fin d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : (volume (boxL_56f i0 θ)).toReal = θ := by
  classical
  rw [boxL_eq_56f i0 h1, volume_oBox_56f]
  · simp only [sub_zero]
    rw [Finset.prod_update_of_mem (Finset.mem_univ i0)]; simp
  · intro i
    by_cases h : i = i0
    · subst h; simpa using h0
    · simp [Function.update_of_ne h]

lemma volume_boxR_56f (i0 : Fin d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : (volume (boxR_56f i0 θ)).toReal = 1 - θ := by
  classical
  rw [boxR_eq_56f i0 h0, volume_oBox_56f]
  · rw [Finset.prod_eq_single i0]
    · simp
    · intro i _ h; simp [Function.update_of_ne h]
    · simp
  · intro i
    by_cases h : i = i0
    · subst h; simpa using h1
    · simp [Function.update_of_ne h]

lemma frontier_boxL_56f (i0 : Fin d) {θ : ℝ} (h1 : θ ≤ 1) : volume (frontier (boxL_56f i0 θ)) = 0 := by
  rw [boxL_eq_56f i0 h1]; exact (convex_oBox_56f _ _).addHaar_frontier _

lemma frontier_boxR_56f (i0 : Fin d) {θ : ℝ} (h0 : 0 ≤ θ) : volume (frontier (boxR_56f i0 θ)) = 0 := by
  rw [boxR_eq_56f i0 h0]; exact (convex_oBox_56f _ _).addHaar_frontier _

/-- `D₁ ∪ D₂` has full measure in `D`. -/
lemma setIntegral_split_56f (i0 : Fin d) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {g : E → ℝ} (hg : Continuous g) :
    ∫ x in unitBox_56f d, g x = (∫ x in boxL_56f i0 θ, g x) + ∫ x in boxR_56f i0 θ, g x := by
  have hint : IntegrableOn g (unitBox_56f d) :=
    (hg.continuousOn.integrableOn_compact bounded_unitBox_56f.isCompact_closure).mono_set subset_closure
  rw [← setIntegral_union (boxL_disjoint_56f i0 θ) (isOpen_boxR_56f i0 θ).measurableSet
    (hint.mono_set (boxL_subset_56f i0 θ)) (hint.mono_set (boxR_subset_56f i0 θ))]
  have hsub : boxL_56f i0 θ ∪ boxR_56f i0 θ ⊆ unitBox_56f d :=
    union_subset (boxL_subset_56f i0 θ) (boxR_subset_56f i0 θ)
  have hfL : volume (boxL_56f i0 θ) ≠ ⊤ := (bounded_boxL_56f i0 θ).measure_lt_top.ne
  have hfR : volume (boxR_56f i0 θ) ≠ ⊤ := (bounded_boxR_56f i0 θ).measure_lt_top.ne
  have hv : volume (boxL_56f i0 θ ∪ boxR_56f i0 θ) = volume (unitBox_56f d) := by
    rw [measure_union (boxL_disjoint_56f i0 θ) (isOpen_boxR_56f i0 θ).measurableSet]
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hfL, hfR⟩)
      bounded_unitBox_56f.measure_lt_top.ne).1 ?_
    rw [ENNReal.toReal_add hfL hfR, volume_boxL_56f i0 h0 h1, volume_boxR_56f i0 h0 h1, volume_unitBox_56f]; ring
  refine setIntegral_congr_set ?_
  refine (ae_eq_of_subset_of_measure_ge hsub hv.ge
    ((isOpen_boxL_56f i0 θ).union (isOpen_boxR_56f i0 θ)).measurableSet.nullMeasurableSet
    bounded_unitBox_56f.measure_lt_top.ne).symm

/-! ### The design -/

/-- The points of `n^{-1/d}(ℤ^d+½)` in `D₁`. -/
def gridL_56f (i0 : Fin d) (θ : ℝ) (n : ℕ) : Set E := latSet_56f ((n : ℝ) ^ (-(1 / (d : ℝ)))) (boxL_56f i0 θ)

/-- The points of `s_n(ℤ^d+½)` in `D₂`, `s_n = n^{-1/(4β)}`. -/
def gridR_56f (i0 : Fin d) (θ β : ℝ) (n : ℕ) : Set E := latSet_56f ((n : ℝ) ^ (-(1 / (4 * β)))) (boxR_56f i0 θ)

/-- **The design of `prop:densitycounter`** with `n` observations: each point of `n^{-1/d}(ℤ^d+½)` in `D₁` carries one
observation (`n₁` in number), and the other `n - n₁` observations are on the `m_n` points of `s_n(ℤ^d+½)` in `D₂`,
`s_n = n^{-1/(4β)}`, each carrying `⌊(n-n₁)/m_n⌋` or `⌈(n-n₁)/m_n⌉` of them. -/
structure IsCounterDesign_56f (i0 : Fin d) (θ β : ℝ) (n : ℕ) (x : Fin n → E) : Prop where
  mem : ∀ j, x j ∈ gridL_56f i0 θ n ∪ gridR_56f i0 θ β n
  one : ∀ t ∈ gridL_56f i0 θ n, {j | x j = t}.ncard = 1
  stack : ∀ t ∈ gridR_56f i0 θ β n,
    {j | x j = t}.ncard = ⌊((n : ℝ) - (gridL_56f i0 θ n).ncard) / (gridR_56f i0 θ β n).ncard⌋₊ ∨
    {j | x j = t}.ncard = ⌈((n : ℝ) - (gridL_56f i0 θ n).ncard) / (gridR_56f i0 θ β n).ncard⌉₊

section Asymp

variable (i0 : Fin d) {θ β : ℝ}

lemma hn_pos_56f (a : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ a :=
  (eventually_gt_atTop 0).mono fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) _

lemma hn_tendsto_56f {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

lemma gridL_finite_56f {n : ℕ} (hn : 0 < n) : (gridL_56f i0 θ n).Finite :=
  latSet_finite_56f (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) (bounded_boxL_56f i0 θ)

lemma gridR_finite_56f {n : ℕ} (hn : 0 < n) : (gridR_56f i0 θ β n).Finite :=
  latSet_finite_56f (Real.rpow_pos_of_pos (by exact_mod_cast hn) _) (bounded_boxR_56f i0 θ)

include i0 in
lemma hd_pos_56f : (0 : ℝ) < d := Nat.cast_pos.2 (Fin.pos i0)

include i0 in
lemma pow_h_56f {n : ℕ} (hn : 0 < n) : ((n : ℝ) ^ (-(1 / (d : ℝ)))) ^ d = (n : ℝ)⁻¹ := by
  have := hd_pos_56f i0
  have _ := hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg_one]
  congr 1; field_simp

lemma pow_s_56f (n : ℕ) : ((n : ℝ) ^ (-(1 / (4 * β)))) ^ d = (n : ℝ) ^ (-((d : ℝ) / (4 * β))) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; ring

/-- `n^{-1} ∑_{D₁ grid} g → ∫_{D₁} g`. -/
lemma gridL_sum_56f (h1 : θ ≤ 1) {g : E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ t ∈ gridL_56f i0 θ n, g t) atTop (𝓝 (∫ x in boxL_56f i0 θ, g x)) := by
  have h := lat_sum_tendsto_56f (bounded_boxL_56f i0 θ) (isOpen_boxL_56f i0 θ).measurableSet
    (frontier_boxL_56f i0 h1) hg hM (hn_pos_56f (-(1 / (d : ℝ)))) (hn_tendsto_56f (by have := hd_pos_56f i0; positivity))
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  show _ = (n : ℝ)⁻¹ * _
  rw [← pow_h_56f i0 hn]; rfl

/-- `n₁/n → θ`. -/
lemma n1_div_tendsto_56f (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Tendsto (fun n : ℕ => ((gridL_56f i0 θ n).ncard : ℝ) / n) atTop (𝓝 θ) := by
  have h := lat_card_tendsto_56f (bounded_boxL_56f i0 θ) (isOpen_boxL_56f i0 θ).measurableSet
    (frontier_boxL_56f i0 h1) (hn_pos_56f (-(1 / (d : ℝ)))) (hn_tendsto_56f (by have := hd_pos_56f i0; positivity))
  rw [volume_boxL_56f i0 h0 h1] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  show _ * ((gridL_56f i0 θ n).ncard : ℝ) = _
  rw [pow_h_56f i0 hn]; exact (div_eq_inv_mul _ _).symm

/-- `m_n s_n^d → 1-θ`. -/
lemma mn_scaled_tendsto_56f (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-((d : ℝ) / (4 * β))) * ((gridR_56f i0 θ β n).ncard : ℝ)) atTop (𝓝 (1 - θ)) := by
  have h := lat_card_tendsto_56f (bounded_boxR_56f i0 θ) (isOpen_boxR_56f i0 θ).measurableSet
    (frontier_boxR_56f i0 h0) (hn_pos_56f (-(1 / (4 * β)))) (hn_tendsto_56f (by positivity))
  rw [volume_boxR_56f i0 h0 h1] at h
  refine h.congr fun n => ?_
  rw [pow_s_56f]; rfl

/-- `m_n ≤ 2n^{d/(4β)}` for large `n`. -/
lemma mn_le_56f (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ((gridR_56f i0 θ β n).ncard : ℝ) ≤ 2 * (n : ℝ) ^ ((d : ℝ) / (4 * β)) := by
  filter_upwards [(mn_scaled_tendsto_56f i0 h0 h1 hβ).eventually_lt_const (by linarith : 1 - θ < 2),
    eventually_gt_atTop 0] with n hn hn0
  have hp : 0 < (n : ℝ) ^ ((d : ℝ) / (4 * β)) := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
  rw [Real.rpow_neg (Nat.cast_nonneg n), inv_mul_lt_iff₀ hp] at hn
  linarith

/-- `m_n > 0` for large `n`. -/
lemma mn_pos_56f (h0 : 0 ≤ θ) (h1 : θ < 1) (hβ : 0 < β) : ∀ᶠ n : ℕ in atTop, 0 < (gridR_56f i0 θ β n).ncard := by
  filter_upwards [(mn_scaled_tendsto_56f i0 h0 h1.le hβ).eventually_const_lt (by linarith : 0 < 1 - θ)] with n hn
  rcases Nat.eq_zero_or_pos (gridR_56f i0 θ β n).ncard with h | h
  · rw [h] at hn; simp at hn
  · exact h

/-- `m_n/n → 0` (`2β > d`). -/
lemma mn_div_tendsto_56f (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hβ : 0 < β) (hβd : (d : ℝ) < 2 * β) :
    Tendsto (fun n : ℕ => ((gridR_56f i0 θ β n).ncard : ℝ) / n) atTop (𝓝 0) := by
  have he : 0 < 1 - (d : ℝ) / (4 * β) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have h := (hn_tendsto_56f he).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [mn_le_56f i0 h0 h1 hβ, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_le_iff₀ hn']
  refine hn.trans (le_of_eq ?_)
  rw [mul_assoc]; congr 1
  nth_rw 3 [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn']; congr 1; ring

end Asymp

/-! ### Sums over the design -/

section Sums

variable {i0 : Fin d} {θ β : ℝ} {n : ℕ}

lemma ncard_eq_card_56f {x : Fin n → E} (t : E) [DecidablePred fun j => x j = t] :
    {j | x j = t}.ncard = (Finset.univ.filter fun j => x j = t).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext j; simp

lemma gridL_disjoint_56f (i0 : Fin d) (θ β : ℝ) (n : ℕ) : Disjoint (gridL_56f i0 θ n) (gridR_56f i0 θ β n) :=
  (boxL_disjoint_56f i0 θ).mono (fun _ h => h.1) (fun _ h => h.1)

lemma IsCounterDesign_56f.sum_eq {x : Fin n → E} (hx : IsCounterDesign_56f i0 θ β n x) (hn : 0 < n) (g : E → ℝ) :
    ∑ j, g (x j) = (∑ᶠ t ∈ gridL_56f i0 θ n, g t) + ∑ᶠ t ∈ gridR_56f i0 θ β n, ({j | x j = t}.ncard : ℝ) * g t := by
  classical
  have hA := gridL_finite_56f i0 (θ := θ) hn
  have hB := gridR_finite_56f i0 (θ := θ) (β := β) hn
  have hdisj : Disjoint hA.toFinset hB.toFinset := by
    rw [Set.Finite.disjoint_toFinset]; exact gridL_disjoint_56f i0 θ β n
  have hmap : ∀ j ∈ (Finset.univ : Finset (Fin n)), x j ∈ hA.toFinset ∪ hB.toFinset := fun j _ => by
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; exact hx.mem j
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_union hdisj,
    finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hB]
  have hfib : ∀ t, ∑ j ∈ Finset.univ.filter (fun j => x j = t), g (x j) = ({j | x j = t}.ncard : ℝ) * g t := by
    intro t
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const, nsmul_eq_mul,
      ncard_eq_card_56f]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [hfib, hx.one t (hA.mem_toFinset.1 ht), Nat.cast_one, one_mul]
  · exact Finset.sum_congr rfl fun t _ => hfib t

/-- The multiplicities on `D₂` differ from `(n-n₁)/m_n` by at most `1`. -/
lemma IsCounterDesign_56f.mult_close {x : Fin n → E} (hx : IsCounterDesign_56f i0 θ β n x)
    (hn1 : ((gridL_56f i0 θ n).ncard : ℝ) ≤ n) {t : E} (ht : t ∈ gridR_56f i0 θ β n) :
    |({j | x j = t}.ncard : ℝ) - ((n : ℝ) - (gridL_56f i0 θ n).ncard) / (gridR_56f i0 θ β n).ncard| ≤ 1 := by
  set c := ((n : ℝ) - (gridL_56f i0 θ n).ncard) / (gridR_56f i0 θ β n).ncard
  have hc : 0 ≤ c := div_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [abs_le]
  rcases hx.stack t ht with h | h
  · rw [h]
    have h1 := Nat.floor_le hc
    have h2 := Nat.lt_floor_add_one c
    constructor <;> linarith
  · rw [h]
    have h1 := Nat.le_ceil c
    have h2 := Nat.ceil_lt_add_one hc
    constructor <;> linarith

/-- The observations in `D₁` are at distinct points. -/
lemma IsCounterDesign_56f.injOn_boxL {x : Fin n → E} (hx : IsCounterDesign_56f i0 θ β n x) :
    Set.InjOn x {j | x j ∈ boxL_56f i0 θ} := by
  intro j hj k hk hjk
  have hg : x j ∈ gridL_56f i0 θ n := by
    rcases hx.mem j with h | h
    · exact h
    · exact absurd hj (Set.disjoint_right.1 (boxL_disjoint_56f i0 θ) h.1)
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (hx.one _ hg)
  have e1 : j ∈ ({a} : Set (Fin n)) := ha ▸ (rfl : x j = x j)
  have e2 : k ∈ ({a} : Set (Fin n)) := ha ▸ hjk.symm
  rw [Set.mem_singleton_iff] at e1 e2
  rw [e1, e2]

/-- The number of observations in `D₁` is `n₁`. -/
lemma IsCounterDesign_56f.card_boxL {x : Fin n → E} (hx : IsCounterDesign_56f i0 θ β n x) :
    {j | x j ∈ boxL_56f i0 θ}.ncard = (gridL_56f i0 θ n).ncard := by
  have himg : x '' {j | x j ∈ boxL_56f i0 θ} = gridL_56f i0 θ n := by
    ext t
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases hx.mem j with h | h
      · exact h
      · exact absurd hj (Set.disjoint_right.1 (boxL_disjoint_56f i0 θ) h.1)
    · intro ht
      have := hx.one t ht
      obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero (by rw [this]; exact one_ne_zero)
      have hj' : x j = t := hj
      exact ⟨j, by show x j ∈ boxL_56f i0 θ; rw [hj']; exact ht.1, hj'⟩
  rw [← himg, hx.injOn_boxL.ncard_image]

lemma IsCounterDesign_56f.mem_or {x : Fin n → E} (hx : IsCounterDesign_56f i0 θ β n x) (j : Fin n) :
    x j ∈ boxL_56f i0 θ ∨ x j ∈ boxR_56f i0 θ := (hx.mem j).imp (fun h => h.1) fun h => h.1

lemma IsCounterDesign_56f.mem_box {x : Fin n → E} (hx : IsCounterDesign_56f i0 θ β n x) (j : Fin n) : x j ∈ unitBox_56f d :=
  (hx.mem_or j).elim (fun h => h.1) fun h => h.1

end Sums

/-! ### Weak convergence -/

/-- **The empirical measure converges weakly to the uniform law on `D`** (bounded continuous test functions). -/
theorem counter_weak_56f (i0 : Fin d) {θ β : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hβ : 0 < β) (hβd : (d : ℝ) < 2 * β)
    {x : ∀ n : ℕ, Fin n → E} (hx : ∀ᶠ n in atTop, IsCounterDesign_56f i0 θ β n (x n)) {g : E → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, g (x n j)) atTop (𝓝 (∫ y in unitBox_56f d, g y)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [setIntegral_split_56f i0 h0 h1.le hg]
  set S : ℕ → ℝ := fun n => ∑ᶠ t ∈ gridR_56f i0 θ β n, g t with hS
  set c : ℕ → ℝ := fun n => ((n : ℝ) - (gridL_56f i0 θ n).ncard) / (gridR_56f i0 θ β n).ncard with hc
  have hR := lat_sum_tendsto_56f (bounded_boxR_56f i0 θ) (isOpen_boxR_56f i0 θ).measurableSet
    (frontier_boxR_56f i0 h0) hg hM (hn_pos_56f (-(1 / (4 * β)))) (hn_tendsto_56f (by positivity))
  have hm := mn_scaled_tendsto_56f i0 h0 h1.le hβ
  have hn1 := n1_div_tendsto_56f i0 h0 h1.le
  have hquot : Tendsto (fun n : ℕ => (1 - ((gridL_56f i0 θ n).ncard : ℝ) / n) /
      ((n : ℝ) ^ (-((d : ℝ) / (4 * β))) * ((gridR_56f i0 θ β n).ncard : ℝ)) *
      (((n : ℝ) ^ (-(1 / (4 * β)))) ^ d * S n)) atTop (𝓝 (∫ x in boxR_56f i0 θ, g x)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hn1).div hm (by linarith : (1 - θ) ≠ 0)
    rw [div_self (by linarith : (1 - θ) ≠ 0)] at this
    have h2 := this.mul hR
    rw [one_mul] at h2
    exact h2
  have hmain : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (c n * S n)) atTop (𝓝 (∫ x in boxR_56f i0 θ, g x)) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop 0, mn_pos_56f i0 h0 h1 hβ] with n hn hmp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : (0 : ℝ) < (n : ℝ) ^ (-((d : ℝ) / (4 * β))) := Real.rpow_pos_of_pos hn' _
    have hm' : (0 : ℝ) < (gridR_56f i0 θ β n).ncard := by exact_mod_cast hmp
    rw [pow_s_56f]
    simp only [hc]
    field_simp
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ᶠ t ∈ gridR_56f i0 θ β n, ({j | x n j = t}.ncard : ℝ) * g t) -
      (n : ℝ)⁻¹ * (c n * S n)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => M * (((gridR_56f i0 θ β n).ncard : ℝ) / n)) atTop (𝓝 0) := by
      simpa using (mn_div_tendsto_56f i0 h0 h1.le hβ hβd).const_mul M
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hx, eventually_gt_atTop 0, hn1.eventually_lt_const h1] with n hxn hn hnn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : ((gridL_56f i0 θ n).ncard : ℝ) ≤ n := by rw [div_lt_one hn'] at hnn; exact hnn.le
    have hfin := gridR_finite_56f i0 (θ := θ) (β := β) hn
    rw [← mul_sub]
    simp only [hS]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hn')]
    have hb : |∑ t ∈ hfin.toFinset, (({j | x n j = t}.ncard : ℝ) * g t - c n * g t)| ≤
        (gridR_56f i0 θ β n).ncard * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
      rw [← sub_mul, abs_mul]
      calc _ ≤ 1 * M := mul_le_mul (hxn.mult_close hle (hfin.mem_toFinset.1 ht)) (hM t) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * ((gridR_56f i0 θ β n).ncard * M) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M * (((gridR_56f i0 θ β n).ncard : ℝ) / n) := by ring
  have hsum := (gridL_sum_56f i0 h1.le hg hM).add (hdiff.add hmain)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hx, eventually_gt_atTop 0] with n hxn hn
  rw [hxn.sum_eq hn]; ring

/-! ### Fill distance on a compact subset of `D₁` -/

/-- The cube `∏ᵢ [θ/4, 3θ/4]`, a compact subset of `D₁` for `0 < θ ≤ 1`. -/
def coreL_56f (d : ℕ) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Icc (θ / 4) (3 * θ / 4)}

lemma coreL_subset_56f (i0 : Fin d) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : coreL_56f d θ ⊆ boxL_56f i0 θ :=
  fun x hx => ⟨fun i => ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, by linarith [(hx i0).2]⟩

lemma isCompact_coreL_56f (i0 : Fin d) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : IsCompact (coreL_56f d θ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((bounded_boxL_56f i0 θ).subset (coreL_subset_56f i0 h0 h1))
  have : coreL_56f d θ = ⋂ i, (fun x : E => x i) ⁻¹' Icc (θ / 4) (3 * θ / 4) := by ext x; simp [coreL_56f]
  rw [this]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)

lemma interior_coreL_56f {θ : ℝ} (h0 : 0 < θ) : (interior (coreL_56f d θ)).Nonempty := by
  refine ⟨WithLp.toLp 2 fun _ => θ / 2, ?_⟩
  refine interior_maximal (s := coreL_56f d θ) (t := oBox_56f (fun _ => θ / 4) fun _ => 3 * θ / 4)
    (fun x hx i => ⟨(hx i).1.le, (hx i).2.le⟩) (isOpen_oBox_56f _ _) ?_
  intro i
  show θ / 2 ∈ _
  constructor <;> linarith

/-- **Fill distance `≤ √d n^{-1/d}` on `∏[θ/4,3θ/4] ⊂ D₁`** for large `n`. -/
theorem counter_fill_56f (i0 : Fin d) {θ β : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {x : ∀ n : ℕ, Fin n → E}
    (hx : ∀ᶠ n in atTop, IsCounterDesign_56f i0 θ β n (x n)) :
    ∀ᶠ n in atTop, ∀ y ∈ coreL_56f d θ, ∃ j, x n j ∈ boxL_56f i0 θ ∧
      dist (x n j) y ≤ Real.sqrt d * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  have hd := hd_pos_56f i0
  filter_upwards [hx, hn_pos_56f (-(1 / (d : ℝ))), (hn_tendsto_56f (by positivity : 0 < 1 / (d : ℝ))).eventually_lt_const
    (by linarith : 0 < θ / 4)] with n hxn hpos hsm y hy
  set h := (n : ℝ) ^ (-(1 / (d : ℝ)))
  have hc : cellPt_56f h y ∈ boxL_56f i0 θ := by
    have hi : ∀ i, 0 < cellPt_56f h y i ∧ cellPt_56f h y i < θ := fun i => by
      have h2 := abs_le.1 (abs_cellPt_sub_le_56f hpos y i)
      have h3 := hy i
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    exact ⟨fun i => ⟨(hi i).1, (hi i).2.trans h1⟩, (hi i0).2⟩
  have hg : cellPt_56f h y ∈ gridL_56f i0 θ n := ⟨hc, _, rfl⟩
  obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hxn.one _ hg]; exact one_ne_zero)
  have hj' : x n j = cellPt_56f h y := hj
  exact ⟨j, by rw [hj']; exact hc, by rw [hj']; exact dist_cellPt_le_56f hpos y⟩

/-! ### Existence -/

/-- **The design exists for all large `n`** (`0 ≤ θ < 1`). -/
theorem exists_counterDesign_56f (i0 : Fin d) {θ β : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∃ x : Fin n → E, IsCounterDesign_56f i0 θ β n x := by
  classical
  filter_upwards [eventually_gt_atTop 0, mn_pos_56f i0 h0 h1 hβ,
    (n1_div_tendsto_56f i0 h0 h1.le).eventually_lt_const h1] with n hn hm hnn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := gridL_finite_56f i0 (θ := θ) hn
  have hB := gridR_finite_56f i0 (θ := θ) (β := β) hn
  set n1 := (gridL_56f i0 θ n).ncard with hn1
  set m := (gridR_56f i0 θ β n).ncard with hmdef
  have hle : n1 ≤ n := by
    rw [div_lt_one hn'] at hnn; exact_mod_cast hnn.le
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le hle
  have : Finite (gridL_56f i0 θ n) := hA
  have : Finite (gridR_56f i0 θ β n) := hB
  let eA : Fin n1 ≃ gridL_56f i0 θ n := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
  let eB : Fin m ≃ gridR_56f i0 θ β n := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
  let e : Fin n ≃ Fin n1 ⊕ Fin N := (finCongr hN).trans finSumFinEquiv.symm
  let y : Fin n1 ⊕ Fin N → E := Sum.elim (fun i => (eA i : E)) fun i => (eB ⟨(i : ℕ) % m, Nat.mod_lt _ hm⟩ : E)
  have hcard : ∀ t, {j | y (e j) = t}.ncard = {k | y k = t}.ncard := fun t => by
    have : {j | y (e j) = t} = e.symm '' {k | y k = t} := by
      ext j; simp [Set.mem_image_equiv]
    rw [this, Set.ncard_image_of_injective _ e.symm.injective]
  refine ⟨fun j => y (e j), ?_, ?_, ?_⟩
  · intro j
    rcases e j with i | i
    · exact Or.inl (eA i).2
    · exact Or.inr (eB _).2
  · intro t ht
    rw [hcard, Set.ncard_eq_one]
    refine ⟨Sum.inl (eA.symm ⟨t, ht⟩), ?_⟩
    ext k
    rcases k with i | i
    · simp only [Set.mem_ofPred_eq, y, Sum.elim_inl, Set.mem_singleton_iff, Sum.inl.injEq]
      rw [Equiv.eq_symm_apply]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · simp only [Set.mem_ofPred_eq, y, Sum.elim_inr, Set.mem_singleton_iff, reduceCtorEq, iff_false]
      intro h
      exact Set.disjoint_left.1 (gridL_disjoint_56f i0 θ β n) ht (h ▸ (eB _).2)
  · intro t ht
    set r := eB.symm ⟨t, ht⟩ with hr
    have hk : {k | y k = t}.ncard = N.count (· ≡ (r : ℕ) [MOD m]) := by
      have hset : {k | y k = t} = Sum.inr '' {i : Fin N | (i : ℕ) ≡ (r : ℕ) [MOD m]} := by
        ext k
        rcases k with i | i
        · simp only [Set.mem_ofPred_eq, y, Sum.elim_inl, Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
          intro h
          exact Set.disjoint_left.1 (gridL_disjoint_56f i0 θ β n) (h ▸ (eA i).2) ht
        · simp only [Set.mem_ofPred_eq, y, Sum.elim_inr, Set.mem_image, Sum.inr.injEq, exists_eq_right]
          have hrm : (r : ℕ) % m = r := Nat.mod_eq_of_lt r.2
          unfold Nat.ModEq
          rw [hrm]
          constructor
          · intro h
            have : eB ⟨(i : ℕ) % m, Nat.mod_lt _ hm⟩ = ⟨t, ht⟩ := Subtype.ext h
            rw [← Equiv.eq_symm_apply] at this
            exact congrArg Fin.val this
          · intro h
            have : (⟨(i : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m) = r := Fin.ext h
            rw [this, hr, Equiv.apply_symm_apply]
      rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, Nat.count_eq_card_filter_range,
        ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Fin.val_injective]
      congr 1
      ext i
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      exact ⟨fun ⟨a, h, e⟩ => ⟨e ▸ a.2, e ▸ h⟩, fun ⟨h, h'⟩ => ⟨⟨i, h⟩, h', rfl⟩⟩
    have hNR : (n : ℝ) - n1 = N := by rw [hN]; push_cast; ring
    rw [hcard, hk, Nat.count_modEq_card N hm, hNR, Nat.floor_div_natCast, Nat.floor_natCast]
    split_ifs with h
    · right
      have hmod : 0 < N % m := (Nat.zero_le _).trans_lt h
      symm
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hdm := Nat.div_add_mod N m
      have hlt := Nat.mod_lt N hm
      constructor
      · rw [lt_div_iff₀ hmR]
        have : (N / m + 1 - 1) * m < N := by
          rw [Nat.add_sub_cancel, mul_comm]; omega
        exact_mod_cast this
      · rw [div_le_iff₀ hmR]
        have : N ≤ (N / m + 1) * m := by rw [add_mul, one_mul, mul_comm (N / m)]; omega
        exact_mod_cast this
    · left; rfl

end MLEJets.DensCounterR56f
