import GaussianLean.Traces.ProjectionCommutators
import GaussianLean.Matrices.EfficientInfo
import GaussianLean.Traces.TestVectors

/-!
# Decoupling of a sharp coordinate (`lem:qucommute`, `prop:qucommute`), matrix form

**Setting (finite-rank form).** In the paper `Π` is the orthogonal projection onto the `n`-dimensional span `V` of the
observations in `𝓗 = L²(f₀)` (`⊕ ℓ²(T_n)` with noise), and `S_J`, `S_b` are multiplication operators. Every quantity in
`lem:qucommute` (`‖S_J Π‖_HS`, `‖Π S_J Π‖_HS`, `tr(Π S_J Π S_b)`, `tr(Π S_J S_b Π)`) is a trace of a finite-rank operator built
from `Π`, so the statement is proved for an orthogonal projection `Π` on `ℝ^ι` and symmetric `S_J`, `S_b` (in the frequency
discretization the multiplication operators are diagonal, `diagonal s`, and the spectral measure is `μ{a} = Π_aa`, as in
`L1FiniteTrace.lean`). The `o(·)` of the paper is made quantitative: if `‖S_J Π‖² ≤ (1 + ε)‖Π S_J Π‖²`, the defect is at most
`√ε ‖Π S_J Π‖_HS ‖S_b Π‖_HS`.

**`prop:qucommute`.** The efficient information about `θ_J` is the minimum over `x` of the information in the direction
`e_J - x` (`x` ranging over the other coordinates), i.e. the Schur complement `I_JJ - I_{J·} I_{··}⁻¹ I_{·J}`; we use this
variational form (`effInfo`). The combination step of the proof (Lemma `lem:qucommute` with the sharp first-order bound,
the upper bounds `‖S_b Π‖² ≤ C Δ_bb⁻²`, the cross integrals `∫|s_J s_b| dμ = O(Δ_bb⁻¹)`, `Δ_JJ → 0`, and the eigenvalue bound
of the other block, which give `(Γ_n)_{Jb} → 0` and the Schur complement) is proved from these inputs as hypotheses
(`prop_qucommute`).

`lem:qucommute` (section `Lemma`) is in `GaussianLean.Traces.ProjectionCommutators` and the efficient-information bounds
(section `Efficient`) in `GaussianLean.Matrices.EfficientInfo` (same names); this file keeps `prop_qucommute`.
-/

namespace GaussianLean.R1

open Matrix Filter Topology

set_option linter.unusedSectionVars false

/-! ## `prop:qucommute`: the combination (sequences in `n`) -/

section PropQu

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {κ : Type*} [Fintype κ]

/-- **`prop:qucommute`, from the sharp first-order bound and the upper bounds.** For each `n`, `Π n` is the projection,
`SJ n` the score operator of the boundary coordinate `J`, `Sb n b` those of the other coordinates `b` (jet coordinates, the
smoothness, the noise variance); the information is `I_{n,Jb} = ½ tr(Π S_J Π S_b)`, `I_{n,JJ} = ½ tr(Π S_J Π S_J)`, and
`B n` is the information block of the other coordinates. `Δ_n = diag(δJ, δ)` with `δJ² I_{n,JJ} = 1`.

Inputs (each from the paper's proof; the sharp bounds and the integral bounds are hypotheses here):
* `hsharp`: `‖S_J Π‖²_HS ≤ (1 + ε_n)‖Π S_J Π‖²_HS`, `ε_n → 0` (sharp bounds for `I_{n,JJ}`, `thm:part2`(a) with
  `prop:nlboundary`, or `thm:designs`(c));
* `hup`: `δ_b² ‖S_b Π‖²_HS ≤ C` (upper bounds `∫ s_b² dμ ≤ C Δ_bb⁻²` and `ass:info`/`ass:infoeps`);
* `hcross`: `δ_b |tr(Π S_J S_b Π)| ≤ C` (`|∫ s_J s_b dμ| ≤ ∫ |s_J s_b| dμ = O(Δ_bb⁻¹)`; zero for the noise variance);
* `hδJ`: `δ_J → 0` (`Δ_JJ ≍ (log N)^{-1/2}`);
* `hB`: the normalized block of the other coordinates has eigenvalues `≥ c`.

Conclusions: `(Γ_n)_{Jb} → 0` for every `b`, and the efficient information is `I_{n,JJ}{1 + o(1)}` and at most `I_{n,JJ}`. -/
theorem prop_qucommute (Pi SJ : ∀ n, Matrix (ι n) (ι n) ℝ) (Sb : ∀ n, κ → Matrix (ι n) (ι n) ℝ)
    (B : ℕ → Matrix κ κ ℝ) (δJ : ℕ → ℝ) (δ : ℕ → κ → ℝ) (ε : ℕ → ℝ) (C c : ℝ) (hc : 0 < c)
    (hP : ∀ n, Pi n * Pi n = Pi n) (hPt : ∀ n, (Pi n)ᵀ = Pi n) (hJt : ∀ n, (SJ n)ᵀ = SJ n)
    (hbt : ∀ n b, (Sb n b)ᵀ = Sb n b)
    (hδJ0 : ∀ n, 0 < δJ n) (hδ0 : ∀ n b, 0 < δ n b)
    (hnorm : ∀ n, δJ n ^ 2 * ((1 / 2) * (Pi n * SJ n * Pi n * SJ n).trace) = 1)
    (hε0 : ∀ n, 0 ≤ ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hsharp : ∀ n, (Pi n * (SJ n * SJ n) * Pi n).trace ≤ (1 + ε n) * (Pi n * SJ n * Pi n * SJ n).trace)
    (hup : ∀ n b, δ n b ^ 2 * (Pi n * (Sb n b * Sb n b) * Pi n).trace ≤ C)
    (hcross : ∀ n b, δ n b * |(Pi n * (SJ n * Sb n b) * Pi n).trace| ≤ C)
    (hδJ : Tendsto δJ atTop (𝓝 0))
    (hB : ∀ n, ∀ y : κ → ℝ, c * (y ⬝ᵥ y) ≤ ∑ b, ∑ b', δ n b * δ n b' * B n b b' * y b * y b') :
    (∀ b, Tendsto (fun n => δJ n * δ n b * ((1 / 2) * (Pi n * SJ n * Pi n * Sb n b).trace)) atTop (𝓝 0)) ∧
    (∀ n, effInfo ((1 / 2) * (Pi n * SJ n * Pi n * SJ n).trace)
        (fun b => (1 / 2) * (Pi n * SJ n * Pi n * Sb n b).trace) (B n) ≤
          (1 / 2) * (Pi n * SJ n * Pi n * SJ n).trace) ∧
    Tendsto (fun n => effInfo ((1 / 2) * (Pi n * SJ n * Pi n * SJ n).trace)
        (fun b => (1 / 2) * (Pi n * SJ n * Pi n * Sb n b).trace) (B n) /
          ((1 / 2) * (Pi n * SJ n * Pi n * SJ n).trace)) atTop (𝓝 1) := by
  set a : ℕ → ℝ := fun n => (1 / 2) * (Pi n * SJ n * Pi n * SJ n).trace
  set Γ : ℕ → κ → ℝ := fun n b => δJ n * δ n b * ((1 / 2) * (Pi n * SJ n * Pi n * Sb n b).trace)
  -- `(Γ_n)_{Jb} → 0`
  have hΓ : ∀ b, Tendsto (fun n => Γ n b) atTop (𝓝 0) := by
    intro b
    -- `|Γ| ≤ ½ (δJ C + √(2 C ε))`
    have hbound : ∀ n, |Γ n b| ≤ (1 / 2) * (δJ n * C + Real.sqrt (2 * C * ε n)) := by
      intro n
      have hq := qucommute_sq (Pi n) (SJ n) (Sb n b) (hP n) (hPt n) (hJt n) (hbt n b)
      set T := (Pi n * SJ n * Pi n * Sb n b).trace
      set X := (Pi n * (SJ n * Sb n b) * Pi n).trace
      set TJ := (Pi n * SJ n * Pi n * SJ n).trace
      set Tb := (Pi n * (Sb n b * Sb n b) * Pi n).trace
      have hTJ0 : 0 ≤ TJ := trace_proj_sq_nonneg _ _ (hP n) (hPt n) (hJt n)
      have hTb0 : 0 ≤ Tb := by
        have := trace_transpose_mul_self_nonneg (Sb n b * Pi n)
        rwa [Matrix.transpose_mul, hPt n, hbt n b, show Pi n * Sb n b * (Sb n b * Pi n) =
          Pi n * (Sb n b * Sb n b) * Pi n by simp only [Matrix.mul_assoc]] at this
      have hdef : (Pi n * (SJ n * SJ n) * Pi n).trace - TJ ≤ ε n * TJ := by
        have := hsharp n; linarith
      have hsq : (T - X) ^ 2 ≤ ε n * TJ * Tb := by
        exact hq.trans (mul_le_mul_of_nonneg_right hdef hTb0)
      have hδJTJ : δJ n ^ 2 * TJ = 2 := by have := hnorm n; linarith
      have hsq' : (δJ n * δ n b * (T - X)) ^ 2 ≤ 2 * C * ε n := by
        -- direct estimate
        have h1 : (δJ n * δ n b * (T - X)) ^ 2 ≤ δJ n ^ 2 * δ n b ^ 2 * (ε n * TJ * Tb) := by
          rw [mul_pow, mul_pow]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        have h2 : δJ n ^ 2 * δ n b ^ 2 * (ε n * TJ * Tb) = (δJ n ^ 2 * TJ) * ε n * (δ n b ^ 2 * Tb) := by ring
        rw [h2, hδJTJ] at h1
        have := mul_le_mul_of_nonneg_left (hup n b) (show 0 ≤ 2 * ε n by linarith [hε0 n])
        nlinarith
      have habs1 : |δJ n * δ n b * (T - X)| ≤ Real.sqrt (2 * C * ε n) := Real.abs_le_sqrt hsq'
      have habs2 : |δJ n * δ n b * X| ≤ δJ n * C := by
        rw [abs_mul, abs_of_pos (mul_pos (hδJ0 n) (hδ0 n b)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcross n b) (hδJ0 n).le
      have e : Γ n b = (1 / 2) * (δJ n * δ n b * (T - X) + δJ n * δ n b * X) := by simp only [Γ, T]; ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      gcongr
      calc |δJ n * δ n b * (T - X) + δJ n * δ n b * X| ≤ |δJ n * δ n b * (T - X)| + |δJ n * δ n b * X| :=
            abs_add_le _ _
        _ ≤ Real.sqrt (2 * C * ε n) + δJ n * C := add_le_add habs1 habs2
        _ = δJ n * C + Real.sqrt (2 * C * ε n) := add_comm _ _
    have hlim : Tendsto (fun n => (1 / 2) * (δJ n * C + Real.sqrt (2 * C * ε n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => δJ n * C) atTop (𝓝 0) := by simpa using hδJ.mul_const C
      have h2 : Tendsto (fun n => Real.sqrt (2 * C * ε n)) atTop (𝓝 0) := by
        have h3 : Tendsto (fun n => 2 * C * ε n) atTop (𝓝 0) := by simpa using hε.const_mul (2 * C)
        have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
        rw [Real.sqrt_zero] at h4
        exact h4
      have := (h1.add h2).const_mul (1 / 2)
      rw [add_zero, mul_zero] at this
      exact this
    exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hbound n) hlim
  have hbounds : ∀ n, a n * (1 - (Γ n ⬝ᵥ Γ n) / c) ≤ effInfo (a n)
      (fun b => (1 / 2) * (Pi n * SJ n * Pi n * Sb n b).trace) (B n) ∧
      effInfo (a n) (fun b => (1 / 2) * (Pi n * SJ n * Pi n * Sb n b).trace) (B n) ≤ a n := by
    intro n
    have := effInfo_bounds_normalized (a n) (δJ n) (fun b => (1 / 2) * (Pi n * SJ n * Pi n * Sb n b).trace)
      (δ n) (B n) c hc (hδJ0 n) (hδ0 n) (hnorm n) (hB n)
    exact this
  refine ⟨hΓ, fun n => (hbounds n).2, ?_⟩
  have ha0 : ∀ n, 0 < a n := by
    intro n
    have := hnorm n
    have h0 : 0 ≤ a n := by
      have := trace_proj_sq_nonneg _ _ (hP n) (hPt n) (hJt n); simp only [a]; positivity
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso; simp only [a] at h; rw [← h] at this; simp at this
  have hGG : Tendsto (fun n => Γ n ⬝ᵥ Γ n) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ b, Γ n b * Γ n b) atTop (𝓝 (∑ _b : κ, (0 : ℝ) * 0)) :=
      tendsto_finsetSum _ fun b _ => (hΓ b).mul (hΓ b)
    simpa [dotProduct] using this
  have hlow : Tendsto (fun n => 1 - (Γ n ⬝ᵥ Γ n) / c) atTop (𝓝 1) := by
    simpa using (hGG.div_const c).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · rw [le_div_iff₀ (ha0 n), mul_comm]; exact (hbounds n).1
  · rw [div_le_one (ha0 n)]; exact (hbounds n).2

end PropQu

end GaussianLean.R1
