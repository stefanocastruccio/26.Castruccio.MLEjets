import MLEJets.Bridge.NlRepeatDesign_51m

/-!
# The jet part of `ass:infoeps` as a hypothesis

`JetInfoLower P K x σ0sq`: there is `c > 0` with, eventually, `c∑_a v_a²J^ε_{n,a} ≤ vᵀIₙv` for every `v` in the jet span
(`v_ε = 0`), `Iₙ = P.rawInfo` the noisy information at the truth and `J^ε_{n,a} = ∫_{|ω|≤N_n}w_{γ_a}²` (the order the
model allows, `thm:part2`(a)(i)). It is the conclusion of `rawInfo_jet_lower` / `rawInfo_jet_lower_rep` (designs
without large gaps) and of `rawInfo_jet_lower_LR` (locally regular designs).

* `hinfo_of_jetInfoLower`: its diagonal form `cJ^ε_{n,j} ≤ I_{n,jj}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open Filter Topology MeasureTheory Matrix GaussianLean GaussianLean.Skeleton

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ)
  (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)

/-- **The jet part of `ass:infoeps`** (information as large as the model allows, on the jet span). -/
def JetInfoLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, v (Fin.last q) = 0 →
    c * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) ≤ v ⬝ᵥ (P.rawInfo K x σ0sq n *ᵥ v)

/-- The diagonal form of `JetInfoLower`. -/
theorem hinfo_of_jetInfoLower (h : P.JetInfoLower K x σ0sq) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
      c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
  obtain ⟨c, hc, hlow⟩ := h
  refine ⟨c, hc, hlow.mono fun n hn j => ?_⟩
  have h := hn (Pi.single (Fin.castSucc j) 1) (by simp [Fin.castSucc_ne_last])
  have e1 : ∑ a, (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) a ^ 2 *
      (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) = P.Jε K n j := by
    rw [Finset.sum_eq_single (Fin.castSucc j) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have e2 : (Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ
      (P.rawInfo K x σ0sq n *ᵥ Pi.single (Fin.castSucc j) 1) =
        P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) := by
    simp
  rw [e1, e2] at h
  exact h

end MLEJets.Bridge.P1ScoreFamily
