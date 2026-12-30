import MLEJets.Bridge.P3L2LanPaper
import MLEJets.Bridge.L2PaperWrap

/-!
# Side conditions `RegEnv`, `BddOn` for the concrete representation `l2RepN`

For the model of Assumptions A–B (`P3FoldModelAB`) and its `L²(C_h)` representation `l2RepN C_s` (radius
`ρ = dist(ω,Λ_h^*)`, envelopes `Mₐ = C_s Δₙₐ m_{γ_a}`):

* `l2RepN_abs_r_le`: `|r_{u,η}| ≤ B` uniformly in `n`, `u`, `η` (Assumption A, `fold_ratio_bounds`, every `η`);
* `l2RepN_bddOn`: **`BddOn 𝒰 H`** for every `𝒰`, `H`;
* `l2RepN_regEnv`: **`RegEnv w'`** for the nuisance weight `w'(t) = (1+|t|)^{-γ'}` (`wN`), any `γ'`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.Poisson
open GaussianLean.L2Compression

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- `|r_{u,η}| ≤ B` for all `n`, `u`, `η`, `x` (Assumption A: `1 + r_{u,η} = f_{u,η,h}/f_{0,h} ∈ [c, C]`). -/
lemma l2RepN_abs_r_le (Cs : ℝ) : ∃ B : ℝ, ∀ n (u : Fin q → ℝ) (η : P3Vec r) x, |(M.l2RepN Cs).r n u η x| ≤ B := by
  have hD := p3DensU_of_assAB M.hAB (fun n u e => M.ptS n (WithLp.toLp 2 u) e) (M.ϑ0, M.η0) M.mem0
    (fun _ => Set.univ) Set.univ (fun n u _ e _ => M.ptS_mem n _ e)
  have hK := fun n (u : Fin q → ℝ) (η : P3Vec r) (ω : Fin d → ℝ) =>
    fold_ratio_bounds hD.c_pos (hD.lo n u trivial η trivial) (hD.hi n u trivial η trivial)
      (hD.base_lo n) (hD.base_hi n) hD.s_gt (M.hh n) (M.hh1 n) ω
  obtain ⟨c, C, hcC⟩ : ∃ c C : ℝ, ∀ n (u : Fin q → ℝ) (η : P3Vec r) (ω : Fin d → ℝ),
      c ≤ foldSum (M.h n) (M.fθ (M.ptS n (WithLp.toLp 2 u) η)) ω / M.Zc n ω ∧
        foldSum (M.h n) (M.fθ (M.ptS n (WithLp.toLp 2 u) η)) ω / M.Zc n ω ≤ C :=
    ⟨_, _, fun n u η ω => (hK n u η ω).2⟩
  refine ⟨max (C - 1) (1 - c), fun n u η x => ?_⟩
  obtain ⟨hl, hu⟩ := hcC n u η (WithLp.ofLp x.1)
  rw [l2RepN_r (M := M) Cs n u η x, abs_le]
  constructor
  · linarith [le_max_right (C - 1) (1 - c)]
  · linarith [le_max_left (C - 1) (1 - c)]

/-- **`BddOn 𝒰 H`** for `l2RepN` (every `𝒰`, `H`). -/
theorem l2RepN_bddOn (Cs : ℝ) (𝒰 : ℕ → Set (Fin q → ℝ)) (H : Set (P3Vec r)) : (M.l2RepN Cs).BddOn 𝒰 H := by
  obtain ⟨B, hB⟩ := M.l2RepN_abs_r_le Cs
  exact Eventually.of_forall fun n u _ η _ => ⟨B, ⟨M.l2RepN_r_meas Cs n u η, ae_of_all _ fun x => hB n u η x⟩⟩

/-- **`RegEnv w'`** for `l2RepN`, `w'(t) = (1+|t|)^{-γ'}`: `ρ` and `w'∘ρ` measurable, `Mₐ` measurable and
`Mₐ ≤ |C_s|Δₙₐ` (`m_γ ≤ 1`). -/
theorem l2RepN_regEnv (Cs γ' : ℝ) : (M.l2RepN Cs).RegEnv (wN γ') := by
  have hρ : ∀ n, Measurable ((M.l2RepN Cs).ρ n) := fun n => measurable_l2RhoD M.h n
  refine ⟨hρ, fun n => ?_, fun n a => M.l2RepN_M_meas Cs n a, Eventually.of_forall fun n a =>
    ⟨|Cs| * M.Δ n a, fun x => ?_⟩⟩
  · exact (((measurable_const.add (hρ n).abs).pow_const (-γ'))).aestronglyMeasurable
  · show Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) ≤ |Cs| * M.Δ n a
    have h1 := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg a) (WithLp.ofLp x.1)
    have h0 := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp x.1)
    have hΔ0 := (M.Δ_pos n a).le
    have e2 : 0 ≤ M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1) := mul_nonneg hΔ0 h0
    calc Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1))
        ≤ |Cs| * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) e2
      _ ≤ |Cs| * M.Δ n a := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hΔ0 h1) (abs_nonneg _)

end P3FoldModelAB

end MLEJets.Bridge
