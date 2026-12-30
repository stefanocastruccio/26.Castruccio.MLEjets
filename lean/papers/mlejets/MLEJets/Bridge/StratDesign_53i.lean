import Mathlib
import MLEJets.Bridge.StratCells_53i
import MLEJets.Bridge.StratInfoReindex_53i
import MLEJets.QuadProp

/-!
# Design (II): the stratified designs satisfy `ass:design` along `h → 0`, for every realization

Paper: proof of `prop:quad`, "Designs" step, design (II): with one point in each cube `Q_j ⊆ D` the fill distance on
a compact `K ⊂ D°` is at most `√d h` for small `h` (`strat_fill_distance`), and `n ∼ |D|h^{-d}`, so `ass:design`
holds for every realization.

* `cellEnum_53i`: an enumeration `Fin n → {j : Q_j ⊆ D}`, `n = #cells`; `stratDesign_53i D h T`: the design
  `(T j)_{Q_j ⊆ D}` as `Fin n → ℝ^d`;
* `stratDesign_injective_53i`, `stratDesign_mem_53i`, `fillDist_strat_le_53i`;
* **`tendsto_n_strat_53i`**: `n → ∞` and `h^{-d}/(n/|D̄|) → 1` (from `tendsto_card_mul_53i`);
* **`assDesignAlong_strat_53i`**: `ass:design` along `h → 0` for every realization `T` (`T j ∈ Q_j`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Set
open scoped Topology

namespace MLEJets.StratInfoR53i

open AsymptoticStats.RandomDesign MLEJets.QuadCoupR53e

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- An enumeration of the cubes contained in `D` (junk if there are infinitely many). -/
noncomputable def cellEnum_53i (D : Set E) (h : ℝ) : Fin (stratCells_53i D h).ncard → (Fin d → ℤ) := by
  classical
  exact if hf : (stratCells_53i D h).Finite then
    have := hf.to_subtype
    fun k => ((Finite.equivFin (stratCells_53i D h)).symm (Fin.cast (Nat.card_coe_set_eq _).symm k)).1
  else fun _ => 0

lemma cellEnum_spec_53i {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ} (hf : (stratCells_53i D h).Finite) :
    Function.Injective (cellEnum_53i D h) ∧ (∀ k, cellEnum_53i D h k ∈ stratCells_53i D h) ∧
      ∀ j ∈ stratCells_53i D h, ∃ k, cellEnum_53i D h k = j := by
  have := hf.to_subtype
  have e : cellEnum_53i D h = fun k =>
      ((Finite.equivFin (stratCells_53i D h)).symm (Fin.cast (Nat.card_coe_set_eq _).symm k)).1 := by
    simp only [cellEnum_53i, dite_eq_left hf]
  rw [e]
  refine ⟨fun k k' hkk => ?_, fun k => Subtype.property _, fun j hj => ?_⟩
  · have := Subtype.ext hkk
    have := (Finite.equivFin (stratCells_53i D h)).symm.injective this
    exact Fin.cast_injective _ this
  · refine ⟨Fin.cast (Nat.card_coe_set_eq _) (Finite.equivFin (stratCells_53i D h) ⟨j, hj⟩), ?_⟩
    simp only [Fin.cast_cast, Fin.cast_eq_self]
    exact congrArg Subtype.val ((Finite.equivFin _).symm_apply_apply _)

/-- The stratified design: one point `T j` for each cube `Q_j ⊆ D`. -/
noncomputable def stratDesign_53i (D : Set E) (h : ℝ) (T : (Fin d → ℤ) → E) :
    Fin (stratCells_53i D h).ncard → E :=
  fun k => T (cellEnum_53i D h k)


lemma stratDesign_mem_53i {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ} {T : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hf : (stratCells_53i D h).Finite)
    (hT : ∀ j, cube h j ⊆ D → T j ∈ cube h j) (k : Fin (stratCells_53i D h).ncard) :
    stratDesign_53i D h T k ∈ D :=
  (cellEnum_spec_53i hf).2.1 k (hT _ ((cellEnum_spec_53i hf).2.1 k))

lemma stratDesign_injective_53i {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ} {T : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hf : (stratCells_53i D h).Finite) (hh : 0 < h)
    (hT : ∀ j, cube h j ⊆ D → T j ∈ cube h j) : Function.Injective (stratDesign_53i D h T) := by
  intro k k' hkk
  obtain ⟨hinj, hmem, -⟩ := cellEnum_spec_53i hf
  by_contra hne
  have hne' : cellEnum_53i D h k ≠ cellEnum_53i D h k' := fun e => hne (hinj e)
  exact Set.disjoint_left.1 (cube_disjoint_53i hh hne') (hT _ (hmem k))
    (by rw [show T (cellEnum_53i D h k) = T (cellEnum_53i D h k') from hkk]; exact hT _ (hmem k'))

lemma fillDist_strat_le_53i {D : Set (EuclideanSpace ℝ (Fin d))} {h : ℝ} {T : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hf : (stratCells_53i D h).Finite) (hh : 0 < h)
    {K : Set E}
    (hK : ∀ y ∈ K, ∃ j, cube h j ⊆ D ∧ dist y (T j) ≤ Real.sqrt d * h) :
    Part1Lower.fillDist K (stratDesign_53i D h T) ≤ Real.sqrt d * h := by
  refine fillDist_le_53e (by positivity) fun z hz => ?_
  obtain ⟨j, hj, hd⟩ := hK z hz
  obtain ⟨k, rfl⟩ := (cellEnum_spec_53i hf).2.2 j hj
  exact ⟨k, hd⟩

/-- **`n ∼ |D̄|h^{-d}` along `h → 0+`**: `n → ∞` and `h^{-d}/(n/|D̄|) → 1`. -/
theorem tendsto_n_strat_53i {D : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) {ι : Type*} {l : Filter ι} {hs : ι → ℝ}
    (hh : Tendsto hs l (𝓝[>] 0)) :
    Tendsto (fun i => (stratCells_53i D (hs i)).ncard) l atTop ∧
    Tendsto (fun i => hs i ^ (-(d : ℝ)) / ((stratCells_53i D (hs i)).ncard / (volume (closure D)).toReal)) l
      (𝓝 1) := by
  set V := (volume (closure D)).toReal
  have hc := (tendsto_card_mul_53i hDb hfr).comp hh
  have hpos : ∀ᶠ i in l, 0 < hs i := hh self_mem_nhdsWithin
  have hhd : Tendsto (fun i => hs i ^ d) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos.mono fun i hi => pow_pos hi d⟩
    have := ((continuous_pow d).tendsto 0).comp (tendsto_nhdsWithin_iff.1 hh).1
    simpa [zero_pow hd.ne', Function.comp_def] using this
  refine ⟨?_, ?_⟩
  · have hev : ∀ᶠ i in l, V / 2 * (hs i ^ d)⁻¹ ≤ (stratCells_53i D (hs i)).ncard := by
      filter_upwards [hc.eventually (lt_mem_nhds (by linarith : V / 2 < V)), hpos] with i hi hpi
      have hp : 0 < hs i ^ d := pow_pos hpi d
      simp only [Function.comp_apply] at hi
      rw [← div_eq_mul_inv, div_le_iff₀ hp]; linarith
    have ht : Tendsto (fun i => V / 2 * (hs i ^ d)⁻¹) l atTop :=
      (tendsto_inv_nhdsGT_zero.comp hhd).const_mul_atTop (by linarith)
    exact tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' l hev ht)
  · have h1 : Tendsto (fun i => V / (((stratCells_53i D (hs i)).ncard : ℝ) * hs i ^ d)) l (𝓝 (V / V)) :=
      tendsto_const_nhds.div hc hvol.ne'
    rw [div_self hvol.ne'] at h1
    refine h1.congr' (hpos.mono fun i hi => ?_)
    have hp : 0 < hs i ^ d := pow_pos hi d
    dsimp only
    rw [rpow_neg hi.le, rpow_natCast]
    by_cases hn : ((stratCells_53i D (hs i)).ncard : ℝ) = 0
    · rw [hn]; simp
    · field_simp

/-- **`ass:design` for the stratified designs, every realization**: along `h → 0+`, for every choice `T j ∈ Q_j`
of the points, on every compact `K ⊂ D°`, `fillDist ≤ n^{-1/d + o(1)}`. -/
theorem assDesignAlong_strat_53i {D : Set (EuclideanSpace ℝ (Fin d))} (hd : 0 < d) (hDb : Bornology.IsBounded D) (hfr : volume (frontier D) = 0)
    (hvol : 0 < (volume (closure D)).toReal) {ι : Type*} {l : Filter ι} {hs : ι → ℝ}
    (hh : Tendsto hs l (𝓝[>] 0)) (T : ι → (Fin d → ℤ) → E)
    (hT : ∀ i j, cube (hs i) j ⊆ D → T i j ∈ cube (hs i) j) :
    AssDesignAlong_53i l D (fun i => (stratCells_53i D (hs i)).ncard)
      (fun i => stratDesign_53i D (hs i) (T i)) := by
  intro K hK hKD
  obtain ⟨hn, hnh⟩ := tendsto_n_strat_53i hd hDb hfr hvol hh
  set n : ι → ℕ := fun i => (stratCells_53i D (hs i)).ncard
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : ∀ᶠ i in l, 0 < hs i := hh self_mem_nhdsWithin
  have hnR : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlog := MLEJets.Quad.log_inv_h_div_log_n hdR hvol hpos hnR hnh
  have hlogn : Tendsto (fun i => Real.log (n i)) l atTop := Real.tendsto_log_atTop.comp hnR
  set oh : ι → ℝ := fun i => Real.log (Real.sqrt d * hs i) / Real.log (n i) + 1 / d
  refine ⟨oh, ?_, ?_⟩
  · have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdR
    have h1 : Tendsto (fun i => Real.log (Real.sqrt d) / Real.log (n i)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogn
    have h2 := (h1.sub hlog).add_const (1 / (d : ℝ))
    rw [zero_sub, neg_add_cancel] at h2
    refine h2.congr' ?_
    filter_upwards [hpos] with i hi
    simp only [oh]
    rw [Real.log_mul hsd.ne' hi.ne', one_div, Real.log_inv, add_div, sub_eq_add_neg, neg_div, neg_neg]
  · obtain ⟨h₀, hh₀, hfill⟩ := strat_fill_distance hK hKD
    have hsmall : ∀ᶠ i in l, hs i < h₀ :=
      (tendsto_nhdsWithin_iff.1 hh).1.eventually (gt_mem_nhds hh₀)
    filter_upwards [hpos, hsmall, hlogn.eventually_gt_atTop 0] with i hi hi₀ hl
    have hf := stratCells_finite_53i hDb hi
    have hn0 : (0 : ℝ) < n i := by
      by_contra h0
      have : (n i : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
      rw [this, Real.log_zero] at hl; exact lt_irrefl 0 hl
    have hr : 0 < Real.sqrt d * hs i := by positivity
    have heq : (n i : ℝ) ^ (-(1 / (d : ℝ)) + oh i) = Real.sqrt d * hs i := by
      rw [show -(1 / (d : ℝ)) + oh i = Real.log (Real.sqrt d * hs i) / Real.log (n i) by simp only [oh]; ring,
        rpow_def_of_pos hn0, mul_div_cancel₀ _ hl.ne', exp_log hr]
    rw [heq]
    exact fillDist_strat_le_53i hf hi (hfill (hs i) hi hi₀ (T i) (hT i))

end MLEJets.StratInfoR53i
