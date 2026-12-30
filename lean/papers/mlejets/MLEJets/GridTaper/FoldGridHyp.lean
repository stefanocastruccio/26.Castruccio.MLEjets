import MLEJets.GridTaper.TaperLemma
import GaussianLean.Lattice.FoldingEuclid

/-!
# `lem:fold`(1) gives hypotheses (i), (iii), (iv) of `sec:taper` (`GridHyp`) for `F_h = f_h`

For a single density with `c(1+|η|_∞)^{-s} ≤ f ≤ C(1+|η|_∞)^{-s}`, `s > d`, the folded densities `f_h` satisfy
`GridHyp` with `β = s/2`, `C_f = C₁/c`, `c₀ = c(1+π)^{-s}`, `C_I = C₁∫(1+|x|_∞)^{-s}` (`C₁ = foldOneConst C s d`).
-/

noncomputable section
namespace GaussianLean.TaperGrid
open MeasureTheory Real GaussianLean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma norm_ofLp_le_of_mem_Ch {h : ℝ} {ω : E} (hω : ω ∈ Ch h) (hh : 0 < h) : ‖WithLp.ofLp ω‖ ≤ π / h :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by rw [Real.norm_eq_abs]; exact hω i

/-- **`lem:fold`(1) ⟹ `GridHyp`** for `F_h = f_h`. -/
theorem gridHyp_foldE {f : (Fin d → ℝ) → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlo : ∀ η, c * (1 + ‖η‖) ^ (-s) ≤ f η) (hhi : ∀ η, f η ≤ C * (1 + ‖η‖) ^ (-s)) (hs : (d : ℝ) < s)
    (hmeas : Measurable f) :
    GridHyp (fun h => foldE (d := d) h f) (s / 2) (foldOneConst C s d / c) (c * (1 + π) ^ (-s))
      (foldOneConst C s d * ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s)) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hC : 0 ≤ C := by have := (le_trans (by positivity) (hlo 0)).trans (hhi 0); simp at this; linarith
  have hC1 : 0 ≤ foldOneConst C s d := by
    unfold foldOneConst
    have : 0 ≤ ∑' q : Fin d → ℤ, ‖intVec q‖ ^ (-s) := tsum_nonneg fun q => rpow_nonneg (norm_nonneg _) _
    have := pi_pos
    positivity
  have hfm : ∀ h, Measurable (foldE (d := d) h f) := fun h =>
    (measurable_foldSum hmeas h).comp (PiLp.continuous_ofLp 2 _).measurable
  have hI : Integrable (fun x : Fin d → ℝ => (1 + ‖x‖) ^ (-s)) := integrable_one_add_norm (by simpa using hs)
  have hIE : Integrable (fun ω : E => (1 + ‖WithLp.ofLp ω‖) ^ (-s)) :=
    (PiLp.volume_preserving_ofLp (ι := Fin d)).integrable_comp_of_integrable
      (g := fun x : Fin d → ℝ => (1 + ‖x‖) ^ (-s)) hI
  have hIeq : ∫ ω : E, (1 + ‖WithLp.ofLp ω‖) ^ (-s) = ∫ x : Fin d → ℝ, (1 + ‖x‖) ^ (-s) := by
    have := MLEJets.PcLower.setIntegral_ofLp (d := d) Set.univ (fun x => (1 + ‖x‖) ^ (-s))
    simpa using this
  -- on `C_h`, `f_h ≍ (1+|ω|_∞)^{-s}`
  have hup : ∀ h, 0 < h → h ≤ 1 → ∀ ω ∈ Ch h, foldE (d := d) h f ω ≤
      foldOneConst C s d * (1 + ‖WithLp.ofLp ω‖) ^ (-s) := fun h hh hh1 ω hω => by
    have := (fold_one hc hlo hhi hs hh hh1 (WithLp.ofLp ω)).2
    rwa [mEnv_eq_wEnv hh (norm_ofLp_le_of_mem_Ch hω hh)] at this
  refine ⟨by positivity, fun h hh hh1 => ⟨fun ω => foldSum_pos hc hlo hhi hs hh _, hfm h, by positivity,
    fun ω η => ?_⟩, by positivity, fun h hh hh1 ω hω => ?_, fun h hh hh1 => ?_⟩
  · have := foldE_ratio hc hlo hhi hs hh hh1 ω (ω - η)
    rw [sub_sub_cancel] at this
    rw [show 2 * (s / 2) = s by ring]
    exact this
  · have hlow := (fold_one hc hlo hhi hs hh hh1 (WithLp.ofLp ω)).1
    rw [mEnv_eq_wEnv hh (norm_ofLp_le_of_mem_Ch hω hh)] at hlow
    refine le_trans ?_ hlow
    rw [show 2 * (s / 2) = s by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    unfold wEnv
    have hn := norm_ofLp_le_of_mem_Ch hω hh
    have h1 : 1 + ‖WithLp.ofLp ω‖ ≤ (1 + π) * h⁻¹ := by
      have : π / h = π * h⁻¹ := div_eq_mul_inv _ _
      have : 1 ≤ h⁻¹ := one_le_inv₀ hh |>.2 hh1
      nlinarith [pi_pos]
    calc (1 + π) ^ (-s) * h ^ s = ((1 + π) * h⁻¹) ^ (-s) := by
          rw [mul_rpow (by positivity) (by positivity), inv_rpow hh.le, rpow_neg hh.le, inv_inv]
      _ ≤ (1 + ‖WithLp.ofLp ω‖) ^ (-s) :=
          rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  · rw [← hIeq, ← integral_const_mul]
    have hg : Integrable (fun ω : E => foldOneConst C s d * (1 + ‖WithLp.ofLp ω‖) ^ (-s)) := hIE.const_mul _
    have hFi : IntegrableOn (foldE (d := d) h f) (Ch h) :=
      hg.integrableOn.mono' (hfm h).aestronglyMeasurable
        ((ae_restrict_iff' (measurableSet_Ch h)).2 (Filter.Eventually.of_forall fun ω hω => by
          rw [Real.norm_eq_abs, abs_of_pos (show 0 < foldE h f ω from foldSum_pos hc hlo hhi hs hh _)]
          exact hup h hh hh1 ω hω))
    refine (setIntegral_mono_on hFi hg.integrableOn (measurableSet_Ch h) (hup h hh hh1)).trans ?_
    exact setIntegral_le_integral hg (Filter.Eventually.of_forall fun ω => by positivity)

end GaussianLean.TaperGrid
