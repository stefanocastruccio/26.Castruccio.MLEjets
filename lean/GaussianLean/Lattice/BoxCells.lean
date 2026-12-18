import GaussianLean.Lattice.AnnulusCells

/-!
# Lattice cells over a cube minus a ball

Concrete cells for lattice sums over `𝒦 = aℤ^d ∩ [-T,T]^d ∩ {|k| ≥ ρ}` (the frequency set
`Λ ∩ C_h^δ \ B(0,ρ)` of the grid test vectors of `lem:pc-lower`, `T = (1-δ)π/h`):
* `sbox T = {ω : |ω_i| ≤ T ∀ i}` (sup-norm cube), `boxIdx d a ρ T` (finite index set), `mem_boxIdx`;
* `cell_subset_sbox`: the cells `Q_m`, `m ∈ boxIdx`, lie in `sbox (T + a/2)`;
* `sbox_subset_cells`: `sbox T \ B(0,ρ) ⊆ ⋃_{m∈boxIdx} Q_m ∪ B(0,ρ+r) ∪ (sbox T \ sbox (T - a/2))`, `r ≥ a√d/2`;
* `volume_sbox`, `volume_sbox_diff_le`: `vol(sbox T) = (2T)^d` and the slab bound
  `vol(sbox T \ sbox (T-b)) ≤ 2db(2T)^{d-1}` (`0 ≤ b ≤ T`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open MeasureTheory Set Metric
open scoped Classical

variable {d : ℕ}

/-- The sup-norm cube `{ω : |ω_i| ≤ T ∀ i}`. -/
def sbox (d : ℕ) (T : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {ω | ∀ i, |ω i| ≤ T}

lemma sbox_eq_preimage (T : ℝ) :
    sbox d T = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹' Icc (fun _ => -T) (fun _ => T) := by
  ext ω
  simp only [sbox, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩

lemma sbox_measurableSet (T : ℝ) : MeasurableSet (sbox d T) := by
  rw [sbox_eq_preimage]; exact measurableSet_Icc.preimage (WithLp.measurable_ofLp _ _)

lemma sbox_mono {T T' : ℝ} (h : T ≤ T') : sbox d T ⊆ sbox d T' := fun _ hω i => (hω i).trans h

lemma volume_sbox {T : ℝ} (hT : 0 ≤ T) : volume.real (sbox d T) = (2 * T) ^ d := by
  rw [measureReal_def, sbox_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [Finset.prod_const, two_mul, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ T + T)]

lemma volume_sbox_lt_top (T : ℝ) : volume (sbox d T) < ⊤ := by
  rw [sbox_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet]
  exact isCompact_Icc.measure_lt_top

/-- **Slab volume**: `vol(sbox T \ sbox (T - b)) ≤ 2db(2T)^{d-1}` for `0 ≤ b ≤ T`. -/
theorem volume_sbox_diff_le {T b : ℝ} (hb : 0 ≤ b) (hbT : b ≤ T) :
    volume.real (sbox d T \ sbox d (T - b)) ≤ 2 * d * b * (2 * T) ^ (d - 1) := by
  have hT : 0 ≤ T := hb.trans hbT
  rw [measureReal_sdiff (sbox_mono (by linarith)) (sbox_measurableSet _) (volume_sbox_lt_top _).ne,
    volume_sbox hT, volume_sbox (by linarith)]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  rcases eq_or_lt_of_le hT with hT0 | hT0
  · have : b = 0 := by linarith
    subst this; rw [← hT0]; simp
  -- Bernoulli: `(1 - t)^d ≥ 1 - dt`, `t = b/T`
  have hBer : 1 + (d : ℝ) * (-(b / T)) ≤ (1 + -(b / T)) ^ d :=
    one_add_mul_le_pow (by have : b / T ≤ 1 := (div_le_one hT0).2 hbT; linarith) d
  have e1 : (2 * (T - b)) ^ d = (2 * T) ^ d * (1 + -(b / T)) ^ d := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have e2 : (2 * T) ^ d = (2 * T) ^ (d - 1) * (2 * T) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hp : 0 ≤ (2 * T) ^ d := by positivity
  rw [e1]
  have : (2 * T) ^ d - (2 * T) ^ d * (1 + -(b / T)) ^ d ≤ (2 * T) ^ d * ((d : ℝ) * (b / T)) := by
    nlinarith
  refine this.trans (le_of_eq ?_)
  rw [e2]; field_simp

/-- The index set `{m ∈ ℤ^d : |am_i| ≤ T ∀ i, |am| ≥ ρ}`. -/
def boxIdx (d : ℕ) (a ρ T : ℝ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-⌈T / a⌉) ⌈T / a⌉).filter
    fun m => lcPt d a m ∈ sbox d T ∧ ρ ≤ ‖lcPt d a m‖

lemma mem_boxIdx {a ρ T : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    m ∈ boxIdx d a ρ T ↔ lcPt d a m ∈ sbox d T ∧ ρ ≤ ‖lcPt d a m‖ := by
  unfold boxIdx
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  have hi : |a * (m i : ℝ)| ≤ T := h.1 i
  have hi' : |(m i : ℝ)| ≤ T / a := by
    rw [le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul, mul_comm]; exact hi
  rw [abs_le] at hi'
  have hc := Int.le_ceil (T / a)
  rw [Finset.mem_Icc]
  constructor
  · have : (-(⌈T / a⌉ : ℝ)) ≤ (m i : ℝ) := by linarith
    exact_mod_cast this
  · have : (m i : ℝ) ≤ (⌈T / a⌉ : ℝ) := by linarith
    exact_mod_cast this

/-- Coordinatewise, a point of `Q_m` is within `a/2` of `am`. -/
lemma abs_sub_lcPt_le {a : ℝ} {m : Fin d → ℤ} {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ latticeCell d a m)
    (i : Fin d) : |ω i - lcPt d a m i| ≤ a / 2 := by
  obtain ⟨h1, h2⟩ := hω i
  have e : lcPt d a m i = a * (m i : ℝ) := rfl
  rw [e, abs_le]
  constructor <;> nlinarith

/-- The cells of `boxIdx` lie in `sbox (T + a/2)`. -/
lemma cell_subset_sbox {a ρ T : ℝ} (ha : 0 < a) {m : Fin d → ℤ} (hm : m ∈ boxIdx d a ρ T) :
    latticeCell d a m ⊆ sbox d (T + a / 2) := by
  intro ω hω i
  have h1 := ((mem_boxIdx ha m).1 hm).1 i
  have h2 := abs_sub_lcPt_le hω i
  calc |ω i| = |(ω i - lcPt d a m i) + lcPt d a m i| := by ring_nf
    _ ≤ |ω i - lcPt d a m i| + |lcPt d a m i| := abs_add_le _ _
    _ ≤ T + a / 2 := by linarith

/-- **Cover**: `sbox T \ B(0,ρ) ⊆ ⋃_{m∈boxIdx} Q_m ∪ B(0,ρ+r) ∪ (sbox T \ sbox (T - a/2))` for `r ≥ a√d/2`. -/
theorem sbox_subset_cells {a ρ T r : ℝ} (ha : 0 < a) (hr : a * √d / 2 ≤ r) :
    sbox d T \ ball (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆
      (⋃ m ∈ boxIdx d a ρ T, latticeCell d a m) ∪
        (ball (0 : EuclideanSpace ℝ (Fin d)) (ρ + r) ∪ (sbox d T \ sbox d (T - a / 2))) := by
  intro ω ⟨hωT, _⟩
  obtain ⟨m, hm⟩ := latticeCell_cover (d := d) ha ω
  by_cases hk : m ∈ boxIdx d a ρ T
  · exact Or.inl (mem_iUnion₂.2 ⟨m, hk, hm⟩)
  · right
    rw [mem_boxIdx ha, not_and_or, not_le] at hk
    rcases hk with hk | hk
    · right
      refine ⟨hωT, fun hω' => hk fun i => ?_⟩
      have h1 := hω' i
      have h2 := abs_sub_lcPt_le hm i
      calc |lcPt d a m i| = |(lcPt d a m i - ω i) + ω i| := by ring_nf
        _ ≤ |lcPt d a m i - ω i| + |ω i| := abs_add_le _ _
        _ ≤ T := by rw [abs_sub_comm]; linarith
    · left
      rw [mem_ball, dist_zero_right]
      have h1 := norm_sub_lcPt_le ha hm
      have := norm_le_insert' ω (lcPt d a m)
      linarith

end GaussianLean
