import MLEJets.GridTaper.TaperEff
import Microergodic.GRLimit

/-!
# Small lemmas for `cor:closedform`

* `volume_closedBall_lt_cube`: `|B(0, cπ)| < (2π)^d` in `ℝ^d` for `0 < c < 1`, `d ≥ 1` (so `eff_freq < 1`),
  via `B(0, cπ) ⊆ [-cπ, cπ]^d`.
* `effTap_lt_one`: strict `eff_tap < 1` for a non-flat taper (contrapositive of `effTap_eq_one`).
* `gridGc_inv_apply_self`: if `γ_j = d/2` then column `j` of `G_c` is `e_j`, so `(G_c⁻¹)_jj = 1` (`G_c` invertible).

No `sorry`, no `axiom`.
-/

open MeasureTheory

namespace MLEJets.ClosedformSmall

/-- `|B(0, cπ)| < (2π)^d` for `0 < c < 1`, `d ≥ 1`. -/
theorem volume_closedBall_lt_cube {d : ℕ} (hd : 0 < d) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume (Metric.closedBall (0 : GaussianLean.Freq d) (c * Real.pi)) < ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  set r := c * Real.pi
  have hr : 0 < r := mul_pos hc0 Real.pi_pos
  have hpres := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hsub : Metric.closedBall (0 : GaussianLean.Freq d) r ⊆
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.Icc (fun _ => -r) (fun _ => r) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    have hi : ∀ i, |x i| ≤ r := fun i => (by
      have := PiLp.norm_apply_le x i
      simpa [Real.norm_eq_abs] using this.trans hx)
    exact ⟨fun i => (abs_le.1 (hi i)).1, fun i => (abs_le.1 (hi i)).2⟩
  calc volume (Metric.closedBall (0 : GaussianLean.Freq d) r)
      ≤ volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' Set.Icc (fun _ => -r) (fun _ => r)) :=
        measure_mono hsub
    _ = volume (Set.Icc (fun _ : Fin d => -r) (fun _ => r)) := hpres.measure_preimage_equiv _
    _ = ENNReal.ofReal ((2 * r) ^ d) := by
        rw [Real.volume_Icc_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [ENNReal.ofReal_pow (by linarith)]
        congr 2; ring
    _ < ENNReal.ofReal ((2 * Real.pi) ^ d) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        apply pow_lt_pow_left₀ _ (by linarith) hd.ne'
        have : r < Real.pi := by
          have := Real.pi_pos; simp only [r]; nlinarith
        linarith

open MLEJets.TaperEff in
/-- **Strict `eff_tap < 1` for a non-flat taper**: if `χ²` is not a.e. equal to its mean on `D`. -/
theorem effTap_lt_one {α : Type*} [MeasurableSpace α] {μ : Measure α} {χ : α → ℝ} {D : Set α}
    (hD : MeasurableSet D) (hDf : μ D ≠ ⊤) (hD0 : 0 < μ.real D)
    (h2 : Integrable (fun x => χ x ^ 2) μ) (h4 : Integrable (fun x => χ x ^ 4) μ) (hχ : ∀ x ∉ D, χ x = 0)
    (hflat : ¬ ∀ᵐ x ∂(μ.restrict D), χ x ^ 2 = (∫ y, χ y ^ 2 ∂μ) / μ.real D) :
    effTap μ χ D < 1 :=
  lt_of_le_of_ne (effTap_le_one hD hDf hD0 h2 h4 hχ)
    fun h => hflat (effTap_eq_one hD hDf hD0 h2 h4 hχ h)

/-- Column `j` of `G_c` is the unit vector `e_j` when `γ_j = d/2`. -/
lemma gridGc_col {d J : ℕ} (e : Fin (J + 1) → GaussianLean.Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ)
    {j : Fin (J + 1)} (hj : γ j = d / 2) (i : Fin (J + 1)) :
    Microergodic.gridGc e β γ c i j = if i = j then 1 else 0 := by
  unfold Microergodic.gridGc
  rw [ite_eq_left (Or.inr hj)]

/-- **`(G_c⁻¹)_jj = 1`** when `γ_j = d/2` (block structure of `G_c`), for invertible `G_c`. -/
theorem gridGc_inv_apply_self {d J : ℕ} (e : Fin (J + 1) → GaussianLean.Freq d → ℝ) (β : ℝ)
    (γ : Fin (J + 1) → ℝ) (c : ℝ) {j : Fin (J + 1)} (hj : γ j = d / 2)
    (hinv : IsUnit (Microergodic.gridGc e β γ c).det) :
    (Microergodic.gridGc e β γ c)⁻¹ j j = 1 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hinv) j) j
  rw [Matrix.mul_apply] at h
  simp only [gridGc_col e β γ c hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.one_apply_eq] at h
  exact h

end MLEJets.ClosedformSmall
