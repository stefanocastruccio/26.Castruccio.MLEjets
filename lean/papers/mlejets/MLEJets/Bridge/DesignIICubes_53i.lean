import Mathlib
import MLEJets.Bridge.StratCells_53i
import GaussianLean.Quadrature.QuadratureError
import GaussianLean.Tapers.Fourier

/-!
# Design (II): the cubes `Q_j ⊆ D` with uniform points form a `DesignII`

The library's `lem:quadleak` (II) (`GaussianLean.quadleakII_ek2_order`, `quadleakII_cross_order`) is stated for an
abstract `DesignII`. Here the paper's design (II) is an instance of it, for every small `h`: the cells are the cubes
`Q_j = h(j + [0,1)^d)` contained in `D` (index type `↥(stratCells_53i D h)`, finite), of volume `h^d` and diameter
`≤ √d h`, disjoint, covering `{χ ≠ 0}` once `√d h ≤ dist(supp χ, ∂D)`, with the uniform law on each cube; `χ` is
Lipschitz and bounded (a taper).

* `cubeUnif_53i`, `isProbabilityMeasure_cubeUnif_53i`;
* **`designII_cubes_53i`**; `exists_realization_53i` (non-vacuity: a realization `T j ∈ Q_j`).

No `sorry`, no new axiom.
-/

set_option autoImplicit false

open MeasureTheory Filter Real Metric Set
open scoped Topology ENNReal

namespace MLEJets.StratInfoR53i

open AsymptoticStats.RandomDesign GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The uniform law on the cube `Q_j`. -/
noncomputable def cubeUnif_53i (h : ℝ) (j : Fin d → ℤ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal (h ^ d))⁻¹ • volume.restrict (cube h j)

lemma isProbabilityMeasure_cubeUnif_53i {h : ℝ} (hh : 0 < h) (j : Fin d → ℤ) :
    IsProbabilityMeasure (cubeUnif_53i h j) := by
  constructor
  rw [cubeUnif_53i, smul_apply, Measure.restrict_apply_univ, volume_cube_53i hh, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hh d)).ne' ENNReal.ofReal_ne_top]

/-- **Design (II) is a `DesignII`** for all small `h`, when `supp χ ⊂ D°`. -/
theorem designII_cubes_53i {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : Taper.IsTaper χ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hsupp : tsupport χ ⊆ interior D) :
    ∃ L M h₀ : ℝ, 0 ≤ L ∧ 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ →
      DesignII volume χ (fun j : stratCells_53i D h => cube h j.1) (fun j => cubeUnif_53i h j.1)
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
        refine ⟨⟨fun i => ⌊t i / h⌋, fun x hx => ?_⟩, mem_cube_floor hh t⟩
        have hxt : dist x t ≤ δ := (dist_le_of_mem_cube hh hx (mem_cube_floor hh t)).trans hsd
        exact interior_subset (hsub (mem_cthickening_of_dist_le x t δ _ htK hxt))
      diam := fun j x y hx hy => dist_le_of_mem_cube hh hx hy
      unif := fun j => rfl }

/-- Non-vacuity of the realization hypothesis: the corners `hj ∈ Q_j` are one realization. -/
lemma exists_realization_53i {D : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*} {hs : ι → ℝ}
    (hhpos : ∀ i, 0 < hs i) :
    ∃ T : ι → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d), ∀ i j, cube (hs i) j ⊆ D → T i j ∈ cube (hs i) j :=
  ⟨fun i j => corner_53i (hs i) j, fun i j _ => corner_mem_cube_53i (hhpos i) j⟩

end MLEJets.StratInfoR53i
