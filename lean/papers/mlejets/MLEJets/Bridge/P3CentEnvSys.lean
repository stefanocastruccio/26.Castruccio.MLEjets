import MLEJets.Bridge.P3InfoS

/-!
# The centred envelopes form a grid envelope system

Paper: `supp/part3.tex`, Section `sec:unknown` (envelopes `M^h_τ = 1`, `M^h_j = m_{γ_j}`, `M^h_β = Λ̄_h`, first part of
Assumption `ass:G`). Extracted from the proof of `P3_thm_infoS`:

* `centEnv_gridEnvSys`: for every coordinate `a`, `(M^h_a, Δ_{h,aa})` (`centEnv`) is a `GridEnvSys` with growth
  exponent `max 1 (d/2)`, from `∫_{C_h}(M^h_a)² ≤ CJ_{h,aa}`, `Δ_{h,aa} = J_{h,aa}^{-1/2}` and `h → 0`.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology GaussianLean MLEJets.Partials19b

set_option linter.unusedSectionVars false

variable {p d : ℕ}

/-- The centred envelopes `(M^h_a, Δ_{h,aa})` are grid envelope systems with exponent `max 1 (d/2)`. -/
theorem centEnv_gridEnvSys {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {γ : Fin p → ℝ}
    (hγ : ∀ j, 0 ≤ γ j) (hγd : ∀ j, γ j ≤ (d : ℝ) / 2) (hd : 1 ≤ d)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {Δ : ℕ → Fin (p + 2) → ℝ} (hΔ : ∀ n a, 0 < Δ n a) {cD : ℝ} (hcD : 0 < cD)
    (hΔdef : ∀ n a, Δ n a = (cD / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω) ^ (-(1 : ℝ) / 2))
    {CG : ℝ} (hCG : ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      CG * (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (a : Fin (p + 2)) :
    GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) (max 1 ((d : ℝ) / 2)) := by
  have hJ : ∀ n a, 0 < cD / 2 * ∫ ω in gridCube (d := d) (h n) 0,
      centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω :=
    fun n a => centJ_pos hγ hd (hh n) (hh1 n) hcD a (hCG n a)
  have hA0 : (0 : ℝ) ≤ max 1 ((d : ℝ) / 2) := le_max_of_le_left zero_le_one
  have hΔsq : ∀ n a, Δ n a ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤ CG := by
    intro n a
    have hJn := hJ n a
    have e : Δ n a ^ 2 = (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0,
        centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω)⁻¹ := by
      rw [hΔdef, ← rpow_natCast, ← rpow_mul hJn.le]; rw [show (-(1:ℝ) / 2 * ((2:ℕ):ℝ)) = -1 by norm_num, rpow_neg_one]
    rw [e, inv_mul_le_iff₀ hJn, mul_comm]; exact hCG n a
  induction a using Fin.cases with
  | zero =>
    have e : (fun n => centEnv γ (h n) (0 : Fin (p + 2))) = fun n => mEnv (d := d) (h n) 0 := by
      funext n ω; simp [mEnv]
    rw [e]
    refine pc_env hd le_rfl hA0 hh hh1 (fun n => hΔ n 0) (C := CG) (fun n => ?_)
      (tendsto_integral_mEnv_sq hd le_rfl (by norm_num) hh hh1 htend)
    have := hΔsq n 0
    simpa [mEnv] using this
  | succ b =>
    induction b using Fin.lastCases with
    | last =>
      have e : (fun n => centEnv γ (h n) (Fin.succ (Fin.last p))) =
          fun n => LambdaBar (h n) (dualLattice (d := d) (h n)) := by
        funext n ω; rw [centEnv_beta]
      rw [e]
      refine (gridEnvSys_LambdaBar_of_J hd hh hh1 htend (fun n => hJ n _) (fun n => hΔdef n _)
        (C := CG) fun n => ?_).mono (le_max_left _ _) fun n ω => (zero_le_one.trans (one_le_LambdaBar _ _ _))
      have := hCG n (Fin.succ (Fin.last p))
      simpa only [centEnv_beta] using this
    | cast j =>
      have e : (fun n => centEnv γ (h n) (Fin.succ (Fin.castSucc j))) = fun n => mEnv (d := d) (h n) (γ j) := by
        funext n ω; rw [centEnv_theta]
      rw [e]
      refine pc_env hd (hγ j) ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2 ?_ |>.trans (le_max_right _ _))
        hh hh1 (fun n => hΔ n _) (C := CG) (fun n => ?_)
        (tendsto_integral_mEnv_sq hd (hγ j) (by linarith [hγd j]) hh hh1 htend)
      · linarith [hγd j]
      · have := hΔsq n (Fin.succ (Fin.castSucc j))
        simpa only [centEnv_theta] using this

/-- `centEnv_gridEnvSys` from Assumption F (`γ_j ∈ [0, d/2]`). -/
theorem centEnv_gridEnvSys_of_assF {L : Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    (hF : AssF L x₀ U γ) (hd : 1 ≤ d)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1) (htend : Tendsto h atTop (𝓝 0))
    {Δ : ℕ → Fin (p + 2) → ℝ} (hΔ : ∀ n a, 0 < Δ n a) {cD : ℝ} (hcD : 0 < cD)
    (hΔdef : ∀ n a, Δ n a = (cD / 2 *
      ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω) ^ (-(1 : ℝ) / 2))
    {CG : ℝ} (hCG : ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      CG * (cD / 2 * ∫ ω in gridCube (d := d) (h n) 0, centSym L x₀ (h n) a ω * centSym L x₀ (h n) a ω))
    (a : Fin (p + 2)) :
    GridEnvSys (d := d) h (fun n => centEnv γ (h n) a) (fun n => Δ n a) (max 1 ((d : ℝ) / 2)) :=
  centEnv_gridEnvSys (fun j => (hF.order j).1) (fun j => (hF.order j).2) hd hh hh1 htend hΔ hcD hΔdef hCG a

end MLEJets.Bridge
