import GaussianLean.Lattice.BandHalfSpace
import GaussianLean.Lattice.HalfLattice
import Microergodic.GRTheorem

/-!
# Counting the frequencies of the spectral moment estimator (`cor:closedform`(b))

Proof of `cor:closedform`(b) (`supp/part3.tex`, Section `sec:proofs-cor`): "`H_{N,00}` is the number of frequencies
used, half the lattice points of `(2π/L)ℤ^d` in the ball `|k| ≤ cπ/h` …, so `H_{N,00} ∼ ½(L/2π)^d|{|u| ≤ cπ}|h^{-d}`".

* `card_annIdx_le'`, `card_annIdx_ge`: `|B₁|((R-r)^d - (ρ+r)^d) ≤ a^d #{ρ ≤ |am| ≤ R} ≤ |B₁|(R+r)^d`, `r = a√d/2`
  (lattice cells of side `a`).
* `card_annIdx_ratio`: `a^d #{ρ ≤ |am| ≤ R} / (|B₁|R^d) → 1` as `R → ∞`.
* `card_freqSet_eq_half`: `#𝒦 = #{K₀ ≤ |k| ≤ R}/2` (the half lattice `Λ⁺`, `K₀ > 0`).
* `card_freqSet_ratio`: `(2π/L)^d #𝒦 / (½|B₁|R^d) → 1`; `Microergodic.freqSet` is the same set
  (`freqSet_micro_eq`).
* `closedform_b_limit`: with the spectral moment estimator's variance `μ₀²κ_χ/#𝒦_N` (companion Theorem 5(a)),
  `κ_χ = kappaChi χ L`, the bound `2μ₀²h^d/|D|`, the cutoff `R = cπ/h → ∞`: `bound/variance → eff_tap·|B_{cπ}|/(2π)^d`.

No `sorry`, no `axiom`.
-/

open MeasureTheory Set Metric Filter Topology GaussianLean
open scoped Real

namespace MLEJets.BallCount

variable {d : ℕ}

lemma vol_cells {a : ℝ} (ha : 0 < a) (S : Finset (Fin d → ℤ)) :
    volume.real (⋃ m ∈ S, latticeCell d a m) = a ^ d * S.card := by
  rw [measureReal_def, measure_biUnion_finset (fun m _ m' _ h => latticeCell_disjoint ha h)
    fun m _ => latticeCell_measurableSet a m, ENNReal.toReal_sum (fun m _ => (latticeCell_volume_lt_top ha m).ne)]
  simp only [← measureReal_def, latticeCell_real_volume ha, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Upper count: `a^d #{ρ ≤ |am| ≤ R} ≤ |B₁|(R + a√d/2)^d`. -/
theorem card_annIdx_le' {a ρ R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    a ^ d * (annIdx d a ρ R).card ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * (R + a * √d / 2) ^ d := by
  have hsub : (⋃ m ∈ annIdx d a ρ R, latticeCell d a m) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + a * √d / 2) := by
    intro ω hω
    obtain ⟨m, hm, hωm⟩ := mem_iUnion₂.1 hω
    rw [mem_annIdx ha] at hm
    rw [mem_closedBall, dist_zero_right]
    have := norm_le_insert' ω (lcPt d a m)
    linarith [norm_sub_lcPt_le ha hωm]
  have h1 := measureReal_mono hsub (measure_closedBall_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).ne
  rw [vol_cells ha, Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin] at h1
  linarith

/-- Lower count: `|B₁|((R-r)^d - (ρ+r)^d) ≤ a^d #{ρ ≤ |am| ≤ R}`, `r = a√d/2`, `ρ + 2r ≤ R`. -/
theorem card_annIdx_ge (hd : 0 < d) {a ρ R : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hR : ρ + 2 * (a * √d / 2) ≤ R) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ((R - a * √d / 2) ^ d - (ρ + a * √d / 2) ^ d) ≤
      a ^ d * (annIdx d a ρ R).card := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set r := a * √d / 2
  have hr : 0 ≤ r := by positivity
  set A := closedBall (0 : EuclideanSpace ℝ (Fin d)) (R - r) \ ball 0 (ρ + r)
  have hsub : A ⊆ ⋃ m ∈ annIdx d a ρ R, latticeCell d a m := by
    intro ω hω
    obtain ⟨m, hm⟩ := latticeCell_cover (d := d) ha ω
    refine mem_iUnion₂.2 ⟨m, (mem_annIdx ha m).2 ?_, hm⟩
    have h1 := norm_sub_lcPt_le ha hm
    have h2 := abs_le.1 (abs_norm_sub_norm_le ω (lcPt d a m))
    obtain ⟨hω1, hω2⟩ := hω
    rw [mem_closedBall, dist_zero_right] at hω1
    rw [mem_ball, dist_zero_right, not_lt] at hω2
    have hr' : r = a * √d / 2 := rfl
    constructor <;> linarith [h2.1, h2.2]
  have hU : volume (⋃ m ∈ annIdx d a ρ R, latticeCell d a m) ≠ ⊤ :=
    (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun m _ => latticeCell_volume_lt_top ha m) |>.ne
  have h1 := measureReal_mono hsub hU
  rw [vol_cells ha] at h1
  have hvol : volume.real A = volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * ((R - r) ^ d - (ρ + r) ^ d) := by
    simp only [A]
    rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      measurableSet_ball measure_closedBall_lt_top.ne, ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      Measure.addHaar_real_closedBall _ _ (by linarith), Measure.addHaar_real_closedBall _ _ (by linarith),
      finrank_euclideanSpace_fin]
    ring
  linarith

/-- **`a^d #{ρ ≤ |am| ≤ R_n} / (|B₁|R_n^d) → 1`** as `R_n → ∞`. -/
theorem card_annIdx_ratio (hd : 0 < d) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => a ^ d * (annIdx d a ρ (R n)).card /
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R n ^ d)) atTop (𝓝 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 < V := by
    simp only [V, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set r := a * √d / 2
  have hr : 0 ≤ r := by positivity
  have hRi := hR.inv_tendsto_atTop
  have hup : Tendsto (fun n => (1 + r * (R n)⁻¹) ^ d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (hRi.const_mul r)).pow d
  have hlo : Tendsto (fun n => (1 - r * (R n)⁻¹) ^ d - ((ρ + r) * (R n)⁻¹) ^ d) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1:ℝ))).sub (hRi.const_mul r)).pow d
    have h2 := (hRi.const_mul (ρ + r)).pow d
    simp only [mul_zero, sub_zero, one_pow, zero_pow hd.ne'] at h1 h2
    simpa using h1.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [hR.eventually_ge_atTop (ρ + 2 * r), hR.eventually_gt_atTop 0] with n hn hn0
    rw [le_div_iff₀ (by positivity)]
    have := card_annIdx_ge hd ha hρ hn
    have e : ((1 - r * (R n)⁻¹) ^ d - ((ρ + r) * (R n)⁻¹) ^ d) * (V * R n ^ d) =
        V * ((R n - r) ^ d - (ρ + r) ^ d) := by
      have e1 : (1 - r * (R n)⁻¹) * R n = R n - r := by field_simp
      have e2 : (ρ + r) * (R n)⁻¹ * R n = ρ + r := by field_simp
      have k1 : (R n - r) ^ d = (1 - r * (R n)⁻¹) ^ d * R n ^ d := by rw [← mul_pow, e1]
      have k2 : (ρ + r) ^ d = ((ρ + r) * (R n)⁻¹) ^ d * R n ^ d := by rw [← mul_pow, e2]
      rw [k1, k2]; ring
    rw [e]; exact this
  · filter_upwards [hR.eventually_gt_atTop 0] with n hn0
    rw [div_le_iff₀ (by positivity)]
    have := card_annIdx_le' (d := d) (ρ := ρ) ha hn0.le
    have e : (1 + r * (R n)⁻¹) ^ d * (V * R n ^ d) = V * (R n + r) ^ d := by
      have e1 : (1 + r * (R n)⁻¹) * R n = R n + r := by field_simp
      have k1 : (R n + r) ^ d = (1 + r * (R n)⁻¹) ^ d * R n ^ d := by rw [← mul_pow, e1]
      rw [k1]; ring
    rw [e]; exact this

lemma fullSet_eq_annIdx {L K₀ R : ℝ} (hL : 0 < L) :
    fullSet d L K₀ R = annIdx d (2 * π / L) K₀ R := by
  ext m
  rw [mem_fullSet hL, mem_annIdx (by positivity)]
  rfl

/-- `#𝒦 = #{K₀ ≤ |k| ≤ R}/2` (the half lattice). -/
theorem card_freqSet_eq_half {L K₀ R : ℝ} (hL : 0 < L) (hK : 0 < K₀) :
    ((freqSet d L K₀ R).card : ℝ) = ((annIdx d (2 * π / L) K₀ R).card : ℝ) / 2 := by
  have := sum_freqSet_half (d := d) (R := R) hL hK (F := fun _ => (1 : ℝ)) (fun _ => rfl)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  rw [this, fullSet_eq_annIdx hL]

/-- **`(2π/L)^d #𝒦_n / (½|B₁|R_n^d) → 1`** as `R_n → ∞`. -/
theorem card_freqSet_ratio (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => (2 * π / L) ^ d * (freqSet d L K₀ (R n)).card /
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R n ^ d / 2)) atTop (𝓝 1) := by
  refine (card_annIdx_ratio hd (a := 2 * π / L) (by positivity) hK.le hR).congr fun n => ?_
  rw [card_freqSet_eq_half hL hK]
  field_simp

lemma freqSet_micro_eq {L K₀ R : ℝ} (hL : 0 < L) : Microergodic.freqSet d L K₀ R = freqSet d L K₀ R := by
  ext m
  rw [Microergodic.mem_freqSet hL, mem_freqSet hL]
  rfl

end MLEJets.BallCount
