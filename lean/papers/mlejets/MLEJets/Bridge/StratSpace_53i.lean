import Mathlib
import MLEJets.Bridge.DesignIICubes_53i

/-!
# Design (II): one probability space for all cell sizes

The stratified design at the cell size `h_i` has one uniform point in each cube `Q_j ⊆ D`. All of them live on the
fixed design space `∏_i ∏_{Q_j ⊆ D} ℝ^d` with the product law (`Measure.infinitePi` of `Measure.pi`), so that
`field × design` carries the quadrature estimators of every `i`, as in `cor_quad_a_*`.

* `cellsF_53i` (the cells as a `Finset`), `mem_cellsF_53i`, `card_cellsF_mul_le_53i` (`#cells·h^d ≤ |D̄|`);
* `cubeU_53i` (uniform law on `Q_j`, a probability measure for every `h`), `StratSpace_53i`, `stratLaw_53i`;
* **`designII_cellsF_53i`**: the library's `DesignII` for the cells `Q_j ⊆ D` and the laws `cubeU_53i`, small `h`;
* `ae_mem_strat_53i`: almost surely every point lies in its cube (countable index set).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Set
open scoped Topology ENNReal

namespace MLEJets.StratInfoR53i

open AsymptoticStats.RandomDesign GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The cells `Q_j ⊆ D` as a `Finset` (empty if infinite). -/
noncomputable def cellsF_53i (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact if hf : (stratCells_53i D h).Finite then hf.toFinset else ∅

lemma mem_cellsF_53i {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) {h : ℝ} (hh : 0 < h)
    {j : Fin d → ℤ} : j ∈ cellsF_53i D h ↔ cube h j ⊆ D := by
  have hf := stratCells_finite_53i hDb hh
  simp only [cellsF_53i, dite_eq_left hf, Set.Finite.mem_toFinset]
  rfl

lemma card_cellsF_53i {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) {h : ℝ}
    (hh : 0 < h) : (cellsF_53i D h).card = (stratCells_53i D h).ncard := by
  have hf := stratCells_finite_53i hDb hh
  simp only [cellsF_53i, dite_eq_left hf]
  exact (Set.ncard_eq_toFinset_card _ hf).symm

/-- `#cells · h^d ≤ |D̄|`. -/
lemma card_cellsF_mul_le_53i {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) {h : ℝ}
    (hh : 0 < h) : ((cellsF_53i D h).card : ℝ) * h ^ d ≤ (volume (closure D)).toReal := by
  rw [card_cellsF_53i hDb hh]
  have e := volume_iUnion_cells_53i hDb hh
  have hle : volume (⋃ j ∈ stratCells_53i D h, cube h j) ≤ volume (closure D) :=
    measure_mono ((iUnion₂_subset fun j (hj : cube h j ⊆ D) => hj).trans subset_closure)
  rw [e] at hle
  have := ENNReal.toReal_mono hDb.closure.measure_lt_top.ne hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this

/-- The uniform law on `Q_j` (a Dirac mass if `h ≤ 0`). -/
noncomputable def cubeU_53i (h : ℝ) (j : Fin d → ℤ) : Measure (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if 0 < h then cubeUnif_53i h j else Measure.dirac 0

instance isProbabilityMeasure_cubeU_53i (h : ℝ) (j : Fin d → ℤ) : IsProbabilityMeasure (cubeU_53i h j) := by
  unfold cubeU_53i
  split_ifs with hh
  · exact isProbabilityMeasure_cubeUnif_53i hh j
  · infer_instance

lemma cubeU_eq_53i {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) : cubeU_53i h j = cubeUnif_53i h j := by
  simp only [cubeU_53i, ite_eq_left hh]

/-- The design space of design (II), all cell sizes `h_i` at once. -/
abbrev StratSpace_53i (D : Set (EuclideanSpace ℝ (Fin d))) {ι : Type*} (hs : ι → ℝ) : Type _ :=
  ∀ i, ↥(cellsF_53i D (hs i)) → EuclideanSpace ℝ (Fin d)

/-- The law of the stratified points: independent, uniform in their cubes. -/
noncomputable def stratLaw_53i (D : Set (EuclideanSpace ℝ (Fin d))) {ι : Type*} (hs : ι → ℝ) :
    Measure (StratSpace_53i D hs) :=
  Measure.infinitePi fun i => Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1

instance isProbabilityMeasure_stratLaw_53i (D : Set (EuclideanSpace ℝ (Fin d))) {ι : Type*} (hs : ι → ℝ) :
    IsProbabilityMeasure (stratLaw_53i D hs) := by
  unfold stratLaw_53i; infer_instance

/-- **Design (II) is a `DesignII`** (cells `Q_j ⊆ D` as a `Finset`, laws `cubeU_53i`), for all small `h`. -/
theorem designII_cellsF_53i {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : Taper.IsTaper χ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) (hsupp : tsupport χ ⊆ interior D) :
    ∃ L M h₀ : ℝ, 0 ≤ L ∧ 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ →
      DesignII volume χ (fun j : ↥(cellsF_53i D h) => cube h j.1) (fun j => cubeU_53i h j.1)
        (h ^ d) (Real.sqrt d * h) L M := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχ.compact hχ.smooth (by simp)
  obtain ⟨Mb, hMb⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχ.compact
  obtain ⟨δ, hδ, hsub⟩ := (hχ.compact : IsCompact (tsupport χ)).exists_cthickening_subset_open
    isOpen_interior hsupp
  refine ⟨C, Mb, δ / (Real.sqrt d + 1), NNReal.coe_nonneg _, by positivity, fun h hh hh0 => ?_⟩
  have hsd : Real.sqrt d * h ≤ δ := by
    rw [lt_div_iff₀ (by positivity)] at hh0
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  exact
    { cont := hχ.smooth.continuous
      supp := hχ.compact
      lip := fun x y => by
        have := hC.dist_le_mul x y
        rwa [Real.dist_eq] at this
      bdd := fun x => by simpa [Real.norm_eq_abs] using hMb x
      meas := fun j => measurableSet_cube_53i h j.1
      vol_pos := pow_pos hh d
      vol_eq := fun j => volume_cube_53i hh j.1
      disj := fun j j' hne => cube_disjoint_53i hh fun e => hne (Subtype.ext e)
      cover := fun t ht => by
        have htK : t ∈ tsupport χ := subset_tsupport χ (Function.mem_support.2 ht)
        refine ⟨⟨fun i => ⌊t i / h⌋, (mem_cellsF_53i hDb hh).2 fun x hx => ?_⟩, mem_cube_floor hh t⟩
        have hxt : dist x t ≤ δ := (dist_le_of_mem_cube hh hx (mem_cube_floor hh t)).trans hsd
        exact interior_subset (hsub (mem_cthickening_of_dist_le x t δ _ htK hxt))
      diam := fun j x y hx hy => dist_le_of_mem_cube hh hx hy
      unif := fun j => by rw [cubeU_eq_53i hh]; rfl }

lemma ae_cubeU_mem_53i {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) : ∀ᵐ x ∂cubeU_53i h j, x ∈ cube h j := by
  rw [cubeU_eq_53i hh, cubeUnif_53i]
  exact Measure.ae_smul_measure_le _ (ae_restrict_mem (measurableSet_cube_53i h j))

/-- **Almost surely every stratified point lies in its cube** (countably many cell sizes). -/
theorem ae_mem_strat_53i (D : Set (EuclideanSpace ℝ (Fin d))) {ι : Type*} [Countable ι] {hs : ι → ℝ}
    (hhpos : ∀ i, 0 < hs i) :
    ∀ᵐ Θ ∂(stratLaw_53i D hs), ∀ i (j : ↥(cellsF_53i D (hs i))), Θ i j ∈ cube (hs i) j.1 := by
  rw [ae_all_iff]; intro i
  have hpi : ∀ᵐ θ ∂(Measure.pi fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1),
      ∀ j : ↥(cellsF_53i D (hs i)), θ j ∈ cube (hs i) j.1 :=
    Filter.eventually_all.2 fun j =>
      (measurePreserving_eval (fun j : ↥(cellsF_53i D (hs i)) => cubeU_53i (hs i) j.1) j).quasiMeasurePreserving.ae
        (ae_cubeU_mem_53i (hhpos i) j.1)
  exact (measurePreserving_eval_infinitePi (fun i => Measure.pi fun j : ↥(cellsF_53i D (hs i)) =>
    cubeU_53i (hs i) j.1) i).quasiMeasurePreserving.ae hpi

/-- The realization `T i j` (`= Θ i j` on the cells `Q_j ⊆ D`, the corner `hj` elsewhere). -/
noncomputable def realize_53i {D : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*} {hs : ι → ℝ}
    (Θ : StratSpace_53i D hs) : ι → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := by
  classical
  exact fun i j => if hj : j ∈ cellsF_53i D (hs i) then Θ i ⟨j, hj⟩ else corner_53i (hs i) j

lemma realize_mem_53i {D : Set (EuclideanSpace ℝ (Fin d))} (hDb : Bornology.IsBounded D) {ι : Type*}
    {hs : ι → ℝ} (hhpos : ∀ i, 0 < hs i) {Θ : StratSpace_53i D hs}
    (hΘ : ∀ i (j : ↥(cellsF_53i D (hs i))), Θ i j ∈ cube (hs i) j.1) :
    ∀ i j, cube (hs i) j ⊆ D → realize_53i Θ i j ∈ cube (hs i) j := by
  intro i j hj
  have hj' : j ∈ cellsF_53i D (hs i) := (mem_cellsF_53i hDb (hhpos i)).2 hj
  simp only [realize_53i, dite_eq_left hj']
  exact hΘ i ⟨j, hj'⟩

end MLEJets.StratInfoR53i
