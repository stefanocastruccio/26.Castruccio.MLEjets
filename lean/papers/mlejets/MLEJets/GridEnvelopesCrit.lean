import MLEJets.GridEnvelopes
import GaussianLean.Lattice.LogGrowthIntegrals

/-!
# `lem:pc-env`: the boundary order `γ = d/2` (logarithmic growth of `∫_{C_h} m_{d/2}²`)

Paper: `supp/part3.tex`, Assumption `ass:B` (`γ_j ∈ [0, d/2]`) and the proof of Lemma `lem:pc-env`
(`Δ_{h,jj} → 0` since `J_{h,jj} ≥ c∫_{C_h}m_j² → ∞`). For `2γ < d` the growth is the power `h^{2γ-d}`
(`integral_mEnv_sq_lower`); at the boundary `2γ = d` it is logarithmic:

* `log_le_integral_mEnv_sq_crit`: `(d|B₁|/2^d) log(π/h) ≤ ∫_{C_h} m_γ²` for `2γ = d`, `0 < h ≤ 1`
  (the annulus `1 ≤ |ω| < π/h` lies in `C_h`, where `m_γ² = (1+|ω|)^{-d}`; library `log_le_integral_annulus_wpow`);
* `tendsto_integral_mEnv_sq_crit`: `∫_{C_h} m_γ² → ∞` as `hₙ → 0`, `2γ = d`.

Class 1.
-/

namespace MLEJets

open Real MeasureTheory Filter Topology GaussianLean Metric

variable {d : ℕ}

/-- **Boundary order, logarithmic lower bound**: for `2γ = d`, `0 < h ≤ 1`,
`(d|B₁|/2^d) log(π/h) ≤ ∫_{C_h} m_γ²` (`|B₁|` the volume of the unit sup-ball). -/
lemma log_le_integral_mEnv_sq_crit (hd : 1 ≤ d) {h γ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hγd : 2 * γ = d) :
    d * volume.real (ball (0 : Fin d → ℝ) 1) / 2 ^ d * Real.log (π / h) ≤
      ∫ ω in gridCube (d := d) h 0, mEnv h γ ω ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hp := pi_pos
  have hfr : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hR : 1 ≤ π / h := by rw [le_div_iff₀ hh]; linarith [pi_gt_three]
  have hL := log_le_integral_annulus_wpow (volume : Measure (Fin d → ℝ)) hR
  rw [hfr] at hL
  have hr0 : 0 ≤ (1 - 0) * π / h := by positivity
  have hsub : (annulus 1 (π / h) : Set (Fin d → ℝ)) ⊆ gridCube h 0 := fun ω hω => by
    rw [mem_gridCube hr0, sub_zero, one_mul]; exact le_of_lt hω.2
  have hcont : Continuous fun ω => mEnv (d := d) h γ ω ^ 2 := (continuous_mEnv h γ).pow 2
  have hint := integrableOn_gridCube hcont h 0
  have heq : ∫ ω in (annulus 1 (π / h) : Set (Fin d → ℝ)), (1 + ‖ω‖) ^ (-(d : ℝ)) =
      ∫ ω in annulus 1 (π / h), mEnv (d := d) h γ ω ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_annulus 1 (π / h)) fun ω hω => ?_
    rw [mEnv_eq_on_cube hh (hsub hω), ← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1; push_cast; linarith
  rw [heq] at hL
  exact hL.trans (setIntegral_mono_set hint (ae_of_all _ fun ω => sq_nonneg _) (Eventually.of_forall hsub))

/-- **`∫_{C_h} m_γ² → ∞` at the boundary order `2γ = d`** (`hₙ → 0`, `0 < hₙ ≤ 1`). -/
lemma tendsto_integral_mEnv_sq_crit (hd : 1 ≤ d) {h : ℕ → ℝ} {γ : ℝ} (hγd : 2 * γ = d)
    (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω in gridCube (d := d) (h n) 0, mEnv (h n) γ ω ^ 2) atTop atTop := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hV : 0 < volume.real (ball (0 : Fin d → ℝ) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Fin d → ℝ) one_pos).ne' measure_ball_lt_top.ne
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 < d * volume.real (ball (0 : Fin d → ℝ) 1) / 2 ^ d := by positivity
  have hw : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hh⟩
  have hinv : Tendsto (fun n => π / h n) atTop atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp hw).const_mul_atTop pi_pos
  have hT := (Real.tendsto_log_atTop.comp hinv).const_mul_atTop hc
  exact tendsto_atTop_mono (fun n => log_le_integral_mEnv_sq_crit hd (hh n) (hh1 n) hγd) hT

end MLEJets
