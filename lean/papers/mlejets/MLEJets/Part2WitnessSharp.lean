import MLEJets.Part2PaperFSharp
import MLEJets.Part2Witness

/-!
# The sharp boundary clause of `part2_paper_F_sharp` on the witness family

`wFamily` (`q = 1`, `d = 4`, `γ = 2 = d/2`) on `D = B̄(0,1) ⊆ ℝ⁴`: its boundary score has the two-sided limit
`|ω|⁴v² → 1/4` (`vB_lim`), the sphere `∂D` is Lebesgue-null, and the remaining premises are those of
`part2_paper_F_witness`. So the (a)(iii) sharp-constant clause of `part2_paper_F_sharp` holds for it, with
`A = 1/4`, on every `ass:design` design of `n` distinct points in `D`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.Part2Witness

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 MLEJets.Bridge MLEJets.Part1Lower

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {r : ℕ}

/-- The boundary sphere of `B̄(0,1) ⊆ ℝ⁴` is Lebesgue-null. -/
lemma vol_frontier_closedBall : volume (frontier (closedBall (0 : E4) 1)) = 0 := by
  rw [frontier_closedBall (0 : E4) one_ne_zero]
  haveI : Nontrivial E4 := inferInstance
  exact Measure.addHaar_sphere (volume : Measure E4) (0 : E4) 1

/-- **`part2_paper_F_sharp`, sharp clause, instantiated on the witness**: on `D = B̄(0,1) ⊆ ℝ⁴`, for every design of
`n` distinct points in `D` satisfying `ass:design`, `I_{n,00}/log n`, `I^{eff,jet}_{n,0}/log n` and
`I^{eff}_{n,0}/log n` (with `σ_ε²` estimated) all converge to `κ = |D̄|(1/4)V₄/(8(2π)⁴)·(4/s)`. -/
theorem part2_paper_F_sharp_witness {σ0sq : ℝ} (hσ : 0 < σ0sq)
    (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E4) (hKn : ∀ n, K n = n) (hx : ∀ n, Function.Injective (x n))
    (hxD : ∀ n j, x n j ∈ closedBall (0 : E4) 1)
    (hdes : MLEJets.Part1Lower.AssDesign (closedBall (0 : E4) 1) x) :
    Tendsto (fun n : ℕ => (wFamily r).rawInfo K x σ0sq n (0 : Fin 1).castSucc (0 : Fin 1).castSucc / Real.log n)
        atTop (𝓝 ((volume (closure (closedBall (0 : E4) 1))).toReal * (1 / 4) * Vd 4 /
          (2 * (4 : ℕ) * (2 * Real.pi) ^ 4) * ((4 : ℕ) / (wFamily r).s))) ∧
      Tendsto (fun n : ℕ => P2effInfo ((wFamily r).jetInfo K x σ0sq n) 0 / Real.log n) atTop
        (𝓝 ((volume (closure (closedBall (0 : E4) 1))).toReal * (1 / 4) * Vd 4 /
          (2 * (4 : ℕ) * (2 * Real.pi) ^ 4) * ((4 : ℕ) / (wFamily r).s))) ∧
      Tendsto (fun n : ℕ => P2effInfo ((wFamily r).rawInfo K x σ0sq n) (0 : Fin 1).castSucc / Real.log n) atTop
        (𝓝 ((volume (closure (closedBall (0 : E4) 1))).toReal * (1 / 4) * Vd 4 /
          (2 * (4 : ℕ) * (2 * Real.pi) ^ 4) * ((4 : ℕ) / (wFamily r).s))) := by
  have hF := (wFamily r).part2_paper_F_sharp hσ wFamily_U (by norm_num)
    (fun j => by show (2 : ℝ) * 2 ≤ ((4 : ℕ) : ℝ); norm_num) (wFamily_nlNondegAt _)
    (isBounded_closedBall (x := (0 : E4)) (r := 1)) vol_closedBall_pos
  have hγJ : 2 * (wFamily r).γ 0 = ((4 : ℕ) : ℝ) := by show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ); norm_num
  have hγa : ∀ a : Fin 1, a ≠ 0 → 2 * (wFamily r).γ a < ((4 : ℕ) : ℝ) :=
    fun a ha => absurd (Subsingleton.elim a 0) ha
  have hlim : ∀ η > 0, ∃ R : ℝ, ∀ ω : E4, R ≤ ‖ω‖ →
      |‖ω‖ ^ 4 * (wFamily r).Dℓ (wFamily r).θ0 (wFamily r).η0 ω (Pi.single 0 1) ^ 2 - 1 / 4| ≤ η := by
    intro η hη
    obtain ⟨R, hR⟩ := vB_lim η hη
    exact ⟨R, fun ω hω => by rw [wFamily_score]; exact hR ω hω⟩
  exact hF.2 0 hγJ hγa (1 / 4) (by norm_num) hlim vol_frontier_closedBall K x hKn hx hxD hdes

end MLEJets.Bridge.Part2Witness
