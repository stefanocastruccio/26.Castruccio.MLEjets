import MLEJets.GridEnvelopes
import GaussianLean.Lattice.LambdaBarEnv

/-!
# `sec:unknown`: the logarithmic envelope `Λ̄_h` is an envelope system

`gridEnvSys_LambdaBar`: for `d ≥ 1`, `0 < hₙ ≤ 1`, `hₙ → 0`, `Δₙ ≥ 0` with `Δₙ² ∫_{C_h} Λ̄_h² ≤ C` (the first part of
Assumption G for the coordinate `β`), `(Λ̄_h, Δ_n)` is an envelope system (`GridEnvSys`) with growth exponent `1`:

* (e1) `Λ̄(ω+ξ) ≤ (1+|ξ|)Λ̄(ω)` (`lem:symS`, last claim);
* (e2) the hypothesis;
* (e3b) `Δₙ² ≤ C h^d` (as `∫_{C_h} Λ̄² ≥ |C_h|`) and `Λ̄ ≤ C log(1/h)`;
* (e3a) `∫_{C_h} Λ̄² m₁² ≤ C log²(1/h) ((2R)^d + |C_h|/(1+R)²)` with `R = h^{-1/2}`;
* (e4) `Λ̄ ≤ 1 + log(1+π)` on `C_h \ C_h^δ` (`lem:intS`, last claim).

`continuous_LambdaBar` and `LambdaBar_le_log` give the continuity and the per-`n` bound required by
`P3_thm_info_folded_env`; `gridEnvSys_LambdaBar_of_J` takes Assumption G(1) in the form `∫ Λ̄² ≤ CJ`, `Δ = J^{-1/2}`.
-/

namespace MLEJets

open Real MeasureTheory Filter Topology GaussianLean

variable {d : ℕ}

/-- `∫_{C_h} 1 = (2π/h)^d`. -/
lemma volume_gridCube_zero {h : ℝ} (hh : 0 < h) :
    (volume (gridCube (d := d) h 0)).toReal = (2 * π / h) ^ d := by
  rw [volume_gridCube (by have := pi_pos; positivity)]; ring_nf

/-- `|C_h| ≤ ∫_{C_h} Λ̄_h²`. -/
lemma volume_le_integral_LambdaBar_sq {h : ℝ} (hh : 0 < h) :
    (2 * π / h) ^ d ≤ ∫ ω in gridCube (d := d) h 0, LambdaBar h (dualLattice h) ω ^ 2 := by
  calc (2 * π / h) ^ d = ∫ _ in gridCube (d := d) h 0, (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_gridCube_zero hh]
    _ ≤ _ := setIntegral_mono_on (integrableOn_gridCube continuous_const h 0)
      (integrableOn_gridCube ((continuous_LambdaBar hh _).pow 2) h 0) (gridCube_measurable h 0)
      (fun ω _ => one_le_pow₀ (one_le_LambdaBar h (dualLattice (d := d) h) ω))

/-- From `Δ² ∫_{C_h} Λ̄² ≤ C`: `Δ² ≤ C h^d` and `Δ ≤ √C h^{d/2}` (`0 < h`, `Δ ≥ 0`). -/
lemma delta_le_of_LambdaBar {h Δ C : ℝ} (hh : 0 < h) (hΔ : 0 ≤ Δ)
    (hC : Δ ^ 2 * ∫ ω in gridCube (d := d) h 0, LambdaBar h (dualLattice h) ω ^ 2 ≤ C) :
    0 ≤ C ∧ Δ ^ 2 ≤ C * h ^ d ∧ Δ ≤ √C * h ^ ((d : ℝ) / 2) := by
  have hv := volume_le_integral_LambdaBar_sq (d := d) hh
  have hp := pi_gt_three
  have hq : 0 < (2 * π / h) ^ d := by positivity
  have hI : Δ ^ 2 * (2 * π / h) ^ d ≤ C := le_trans (by gcongr) hC
  have hC0 : 0 ≤ C := le_trans (by positivity) hI
  have hhd : (h / (2 * π)) ^ d ≤ h ^ d := pow_le_pow_left₀ (by positivity)
    (div_le_self hh.le (by linarith)) d
  have e : (2 * π / h) ^ d * (h / (2 * π)) ^ d = 1 := by rw [← mul_pow]; field_simp; simp
  have hΔ2 : Δ ^ 2 ≤ C * h ^ d := by
    have := mul_le_mul_of_nonneg_right hI (by positivity : (0:ℝ) ≤ (h / (2 * π)) ^ d)
    rw [mul_assoc, e, mul_one] at this
    nlinarith
  refine ⟨hC0, hΔ2, ?_⟩
  have hs : √(h ^ d) = h ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hh.le]; ring_nf
  calc Δ = √(Δ ^ 2) := (Real.sqrt_sq hΔ).symm
    _ ≤ √(C * h ^ d) := Real.sqrt_le_sqrt hΔ2
    _ = √C * h ^ ((d : ℝ) / 2) := by rw [Real.sqrt_mul hC0, hs]

/-- `∫_{C_h} Λ̄_h² m₁² ≤ L_h² ((2R)^d + (2π/h)^d/(1+R)²)` with `L_h = 1 + log(1+π) + log(1/h)` (`0 < h ≤ 1`, `R > 0`). -/
lemma integral_LambdaBar_sq_m1_le {h R : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hR : 0 < R) :
    ∫ ω in gridCube (d := d) h 0, LambdaBar h (dualLattice h) ω ^ 2 * mEnv h 1 ω ^ 2 ≤
      (1 + Real.log (1 + π) + Real.log (1 / h)) ^ 2 * ((2 * R) ^ d + (2 * π / h) ^ d / (1 + R) ^ 2) := by
  set L := 1 + Real.log (1 + π) + Real.log (1 / h)
  have hL1 : 1 ≤ L := le_trans (one_le_LambdaBar h (dualLattice (d := d) h) 0) (LambdaBar_le_log hh hh1 0)
  have hsplit := integral_split_m1 (d := d) (γ := 0) hh le_rfl hR
  have hm0 : ∀ ω, mEnv (d := d) h 0 ω = 1 := fun ω => by simp [mEnv]
  have hone : ∫ _ in gridCube (d := d) h 0, (1 : ℝ) = (2 * π / h) ^ d := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_gridCube_zero hh]
  simp only [hm0, one_pow, one_mul] at hsplit
  rw [hone] at hsplit
  have hc1 : Continuous fun ω => mEnv (d := d) h 1 ω ^ 2 := (continuous_mEnv h 1).pow 2
  calc ∫ ω in gridCube (d := d) h 0, LambdaBar h (dualLattice h) ω ^ 2 * mEnv h 1 ω ^ 2
      ≤ ∫ ω in gridCube (d := d) h 0, L ^ 2 * mEnv h 1 ω ^ 2 :=
        setIntegral_mono_on (integrableOn_gridCube (((continuous_LambdaBar hh _).pow 2).mul hc1) h 0)
          (integrableOn_gridCube (continuous_const.mul hc1) h 0) (gridCube_measurable h 0) (fun ω _ => by
            have a := one_le_LambdaBar h (dualLattice (d := d) h) ω
            have b := LambdaBar_le_log hh hh1 ω
            have : LambdaBar h (dualLattice h) ω ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) b 2
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _))
    _ = L ^ 2 * ∫ ω in gridCube (d := d) h 0, mEnv h 1 ω ^ 2 := integral_const_mul _ _
    _ ≤ _ := by gcongr

/-- **`(Λ̄_h, Δ)` is an envelope system with growth exponent `1`** (`sec:unknown`): `d ≥ 1`, `0 < hₙ ≤ 1`, `hₙ → 0`,
`Δₙ ≥ 0` and `Δₙ² ∫_{C_h} Λ̄_h² ≤ C` (the first part of Assumption G for `β`). -/
theorem gridEnvSys_LambdaBar (hd : 1 ≤ d) {h Δ : ℕ → ℝ} {C : ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) (hΔ : ∀ n, 0 ≤ Δ n)
    (hC : ∀ n, Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0, LambdaBar (h n) (dualLattice (h n)) ω ^ 2 ≤ C) :
    GridEnvSys (d := d) h (fun n => LambdaBar (h n) (dualLattice (h n))) Δ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one hd
  have hH : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n => hh n⟩
  set c0 := 1 + Real.log (1 + π)
  have hc0 : 0 ≤ c0 := by have := Real.log_nonneg (by linarith [pi_pos] : (1:ℝ) ≤ 1 + π); simp only [c0]; linarith
  have hD := fun n => delta_le_of_LambdaBar (hh n) (hΔ n) (hC n)
  have hC0 : 0 ≤ C := (hD 0).1
  have hM0 : ∀ n ω, 0 ≤ LambdaBar (h n) (dualLattice (d := d) (h n)) ω :=
    fun n ω => le_trans zero_le_one (one_le_LambdaBar _ _ ω)
  refine ⟨⟨1, fun n ω ξ => ?_⟩, ⟨C, hC⟩, ?_, ?_, ⟨√C * c0, fun δ hδ hδ2 n ω hω => ?_⟩⟩
  · rw [rpow_one, one_mul]; exact LambdaBar_add_le_one_add (hh n) _ ω ξ
  · -- (e3a)
    set t : ℕ → ℝ := fun n => h n ^ ((1 : ℝ) / 4)
    have ht0 : ∀ n, 0 < t n := fun n => rpow_pos_of_pos (hh n) _
    have hpow : ∀ n (k : ℕ), t n ^ k = h n ^ ((k : ℝ) / 4) := fun n k => by
      simp only [t]; rw [← rpow_natCast, ← rpow_mul (hh n).le]; ring_nf
    have ht4 : ∀ n, t n ^ 4 = h n := fun n => by rw [hpow]; norm_num
    set L : ℕ → ℝ := fun n => c0 + Real.log (1 / h n)
    have hbound : ∀ n, Δ n ^ 2 * ∫ ω in gridCube (d := d) (h n) 0,
        LambdaBar (h n) (dualLattice (h n)) ω ^ 2 * mEnv (h n) 1 ω ^ 2 ≤
        C * (2 ^ d * (t n ^ d * L n) ^ 2 + (2 * π) ^ d * (t n ^ 2 * L n) ^ 2) := by
      intro n
      have htn := ht0 n
      have hI := integral_LambdaBar_sq_m1_le (d := d) (hh n) (hh1 n) (by positivity : 0 < 1 / t n ^ 2)
      have hI0 : 0 ≤ ∫ ω in gridCube (d := d) (h n) 0,
          LambdaBar (h n) (dualLattice (h n)) ω ^ 2 * mEnv (h n) 1 ω ^ 2 :=
        setIntegral_nonneg (gridCube_measurable _ 0) fun ω _ => by positivity
      have h1 := mul_le_mul (hD n).2.1 hI hI0 (by have := hh n; positivity)
      refine h1.trans ?_
      rw [← ht4 n]
      have e1 : (t n ^ 4) ^ d * (2 * (1 / t n ^ 2)) ^ d = 2 ^ d * (t n ^ d) ^ 2 := by
        rw [← mul_pow, show t n ^ 4 * (2 * (1 / t n ^ 2)) = 2 * t n ^ 2 by field_simp]; ring
      have e2 : (t n ^ 4) ^ d * (2 * π / t n ^ 4) ^ d = (2 * π) ^ d := by
        rw [← mul_pow, show t n ^ 4 * (2 * π / t n ^ 4) = 2 * π by field_simp]
      have e3 : 1 / (1 + 1 / t n ^ 2) ^ 2 ≤ (t n ^ 2) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (t n ^ 2) * (1 + 1 / t n ^ 2) = t n ^ 2 + 1 := by field_simp
        nlinarith [sq_nonneg (t n ^ 2)]
      have hLn : L n = c0 + Real.log (1 / t n ^ 4) := by simp only [L, ht4]
      rw [← hLn]
      have hp : 0 ≤ (2 * π) ^ d := by have := pi_pos; positivity
      calc C * (t n ^ 4) ^ d * (L n ^ 2 * ((2 * (1 / t n ^ 2)) ^ d + (2 * π / t n ^ 4) ^ d / (1 + 1 / t n ^ 2) ^ 2))
          = C * L n ^ 2 * ((t n ^ 4) ^ d * (2 * (1 / t n ^ 2)) ^ d +
              (t n ^ 4) ^ d * (2 * π / t n ^ 4) ^ d * (1 / (1 + 1 / t n ^ 2) ^ 2)) := by ring
        _ = C * L n ^ 2 * (2 ^ d * (t n ^ d) ^ 2 + (2 * π) ^ d * (1 / (1 + 1 / t n ^ 2) ^ 2)) := by rw [e1, e2]
        _ ≤ C * L n ^ 2 * (2 ^ d * (t n ^ d) ^ 2 + (2 * π) ^ d * (t n ^ 2) ^ 2) := by gcongr
        _ = _ := by ring
    have hu : Tendsto (fun n => t n ^ d * L n) atTop (𝓝 0) := by
      have := (tendsto_rpow_mul_const_add_log_inv (a := (d : ℝ) / 4) (by positivity) c0).comp hH
      refine this.congr fun n => ?_
      simp only [Function.comp, hpow, L]
    have hv : Tendsto (fun n => t n ^ 2 * L n) atTop (𝓝 0) := by
      have := (tendsto_rpow_mul_const_add_log_inv (a := ((2 : ℕ) : ℝ) / 4) (by positivity) c0).comp hH
      refine this.congr fun n => ?_
      simp only [Function.comp, hpow, L]
    have hg : Tendsto (fun n => C * (2 ^ d * (t n ^ d * L n) ^ 2 + (2 * π) ^ d * (t n ^ 2 * L n) ^ 2))
        atTop (𝓝 0) := by
      have := ((hu.pow 2).const_mul (2 ^ d)).add ((hv.pow 2).const_mul ((2 * π) ^ d)) |>.const_mul C
      simpa using this
    refine squeeze_zero (fun n => ?_) hbound hg
    have : 0 ≤ ∫ ω in gridCube (d := d) (h n) 0,
        LambdaBar (h n) (dualLattice (h n)) ω ^ 2 * mEnv (h n) 1 ω ^ 2 :=
      setIntegral_nonneg (gridCube_measurable _ 0) fun ω _ => by positivity
    positivity
  · -- (e3b)
    intro ε hε
    have hT : Tendsto (fun n => √C * (h n ^ ((d : ℝ) / 2) * (c0 + Real.log (1 / h n)))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_const_add_log_inv (a := (d : ℝ) / 2) (by positivity) c0).comp hH).const_mul √C
    filter_upwards [hT.eventually (eventually_le_nhds hε)] with n hn ω
    have hn' : √C * (h n ^ ((d : ℝ) / 2) * (c0 + Real.log (1 / h n))) ≤ ε := hn
    have := hh n
    calc Δ n * LambdaBar (h n) (dualLattice (h n)) ω ≤ (√C * h n ^ ((d : ℝ) / 2)) * (c0 + Real.log (1 / h n)) :=
          mul_le_mul (hD n).2.2 (LambdaBar_le_log (hh n) (hh1 n) ω) (hM0 n ω) (by positivity)
      _ ≤ ε := by rw [mul_assoc]; exact hn'
  · -- (e4)
    have hn := hh n
    have hp := pi_pos
    have hr0 : 0 ≤ (1 - 0) * π / h n := by positivity
    have hrδ : 0 ≤ (1 - δ) * π / h n := div_nonneg (mul_nonneg (by linarith) hp.le) hn.le
    have hhi : ‖ω‖ ≤ π / h n := by simpa using (mem_gridCube hr0).1 hω.1
    have hlo : π / (2 * h n) ≤ ‖ω‖ := by
      have h1 : (1 - δ) * π / h n < ‖ω‖ := lt_of_not_ge fun h' => hω.2 ((mem_gridCube hrδ).2 h')
      have h2 : π / (2 * h n) ≤ (1 - δ) * π / h n := by
        rw [div_le_div_iff₀ (by positivity) hn]
        have : 0 ≤ (1 - 2 * δ) * (π * h n) := mul_nonneg (by linarith) (by positivity)
        nlinarith
      linarith
    calc Δ n * LambdaBar (h n) (dualLattice (h n)) ω ≤ (√C * h n ^ ((d : ℝ) / 2)) * c0 :=
          mul_le_mul (hD n).2.2 (LambdaBar_le_shell hn (hh1 n) hlo hhi) (hM0 n ω) (by positivity)
      _ = √C * c0 * h n ^ ((d : ℝ) / 2) := by ring

/-- **Assumption G(1) form**: `∫_{C_h} Λ̄_h² ≤ C J_n`, `J_n > 0`, `Δ_n = J_n^{-1/2}` give `Δ_n² ∫_{C_h} Λ̄_h² ≤ C`, hence
the envelope system `gridEnvSys_LambdaBar`. -/
theorem gridEnvSys_LambdaBar_of_J (hd : 1 ≤ d) {h Δ J : ℕ → ℝ} {C : ℝ} (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 0)) (hJ : ∀ n, 0 < J n) (hΔ : ∀ n, Δ n = J n ^ (-(1 : ℝ) / 2))
    (hG : ∀ n, ∫ ω in gridCube (d := d) (h n) 0, LambdaBar (h n) (dualLattice (h n)) ω ^ 2 ≤ C * J n) :
    GridEnvSys (d := d) h (fun n => LambdaBar (h n) (dualLattice (h n))) Δ 1 := by
  refine gridEnvSys_LambdaBar hd hh hh1 htend (fun n => by rw [hΔ]; exact (rpow_pos_of_pos (hJ n) _).le)
    (C := C) fun n => ?_
  have hJn := hJ n
  have e : Δ n ^ 2 = (J n)⁻¹ := by
    rw [hΔ, ← rpow_natCast, ← rpow_mul hJn.le]; norm_num; exact rpow_neg_one _
  rw [e, inv_mul_le_iff₀ hJn, mul_comm]; exact hG n

/-- The per-`n` bound of `Λ̄_h` required by `P3_thm_info_folded_env`. -/
lemma LambdaBar_bdd {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∃ B, ∀ ω : Fin d → ℝ, LambdaBar h (dualLattice h) ω ≤ B := ⟨_, LambdaBar_le_log hh hh1⟩

end MLEJets
