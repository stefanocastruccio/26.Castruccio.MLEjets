import MLEJets.Bridge.Part2BInfoEps_51m
import MLEJets.Bridge.P2NaturalNorm

/-!
# `thm:part2`(b) under the paper's `ass:infoeps`

Paper: `supp/notation.tex` l.72–75 (`ass:infoeps`: `I_{n,aa} ≥ c∫_{|ω|≤N_n}m_a²` for every jet coordinate,
`I_{n,εε} ≥ cn`, and the smallest eigenvalue of `Γₙ = ΔₙIₙΔₙ`, `Δₙ = diag(Iₙ)^{-1/2}`, is at least `c`).

* `InfoEpsJet P K x σ0sq`: the first and third clauses of `ass:infoeps` for the noisy information `Iₙ = P.rawInfo`
  (the second, `I_{εε} ≥ cn`, holds on every design: `thm:part2`(a)(ii)).
* **`jetInfoLower_of_infoEpsJet`**: `InfoEpsJet → JetInfoLower` (`vᵀIₙv = (Δ⁻¹v)ᵀΓₙ(Δ⁻¹v) ≥ c∑v_a²I_{aa}`).
* **`part2_b_infoeps_paper_51m`**: `part2_b_infoeps_51m` with the information hypotheses in the paper's form
  (`ass:infoeps` at the truth and at every nuisance value `η ∈ H'`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`ass:infoeps`**, jet diagonal and eigenvalue clauses, for the noisy information `Iₙ = P.rawInfo`. -/
def InfoEpsJet (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E) (σ0sq : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
    c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : Fin (q + 1) → ℝ,
    c * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((diagonal (fun a => 1 / Real.sqrt (P.rawInfo K x σ0sq n a a)) * P.rawInfo K x σ0sq n *
      diagonal (fun a => 1 / Real.sqrt (P.rawInfo K x σ0sq n a a))) *ᵥ u)

/-- **`ass:infoeps` gives the jet lower bound** `vᵀIₙv ≥ c∑v_a²J^ε_{n,a}` on the jet span. -/
theorem jetInfoLower_of_infoEpsJet [Nontrivial E] {K : ℕ → ℕ} {x : ∀ n, Fin (K n) → E} {σ0sq : ℝ}
    (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (h : P.InfoEpsJet K x σ0sq) : P.JetInfoLower K x σ0sq := by
  obtain ⟨⟨c1, hc1, h1⟩, c2, hc2, h2⟩ := h
  have hpos : ∀ᶠ n in atTop, ∀ j : Fin q, 0 < P.Jε K n j :=
    eventually_all.2 fun j => (P.Jε_tendsto K hK j (hγd j)).eventually_gt_atTop 0
  refine ⟨c2 * c1, mul_pos hc2 hc1, ?_⟩
  filter_upwards [h1, h2, hpos] with n hn1 hn2 hn3 v hv
  set I := P.rawInfo K x σ0sq n with hI
  set δ : Fin (q + 1) → ℝ := fun a => 1 / Real.sqrt (I a a) with hδ
  set u : Fin (q + 1) → ℝ := fun a => v a * Real.sqrt (I a a) with hu
  have hIpos : ∀ j : Fin q, 0 < I (Fin.castSucc j) (Fin.castSucc j) := fun j =>
    lt_of_lt_of_le (mul_pos hc1 (hn3 j)) (hn1 j)
  have hDu : diagonal δ *ᵥ u = v := by
    funext a
    rw [mulVec_diagonal]
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hu, hv]
    · have hs : 0 < Real.sqrt (I (Fin.castSucc j) (Fin.castSucc j)) := Real.sqrt_pos.2 (hIpos j)
      simp only [hδ, hu]
      field_simp
  have hDu' : u ᵥ* diagonal δ = v := by
    funext a
    rw [vecMul_diagonal, mul_comm]
    exact congrFun hDu a |>.symm.trans (by rw [mulVec_diagonal]) |>.symm
  have hquad : u ⬝ᵥ ((diagonal δ * I * diagonal δ) *ᵥ u) = v ⬝ᵥ (I *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hDu, dotProduct_mulVec, hDu']
  have huu : u ⬝ᵥ u = ∑ a, v a ^ 2 * I a a := by
    simp only [dotProduct, hu]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hv]
    · rw [show v (Fin.castSucc j) * Real.sqrt (I (Fin.castSucc j) (Fin.castSucc j)) *
          (v (Fin.castSucc j) * Real.sqrt (I (Fin.castSucc j) (Fin.castSucc j))) =
          v (Fin.castSucc j) ^ 2 * (Real.sqrt (I (Fin.castSucc j) (Fin.castSucc j)) ^ 2) by ring,
        Real.sq_sqrt (hIpos j).le]
  have hterm : c1 * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ) ≤
      ∑ a, v a ^ 2 * I a a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    refine Fin.lastCases ?_ (fun j => ?_) a
    · simp [hv]
    · simp only [Fin.lastCases_castSucc]
      have := mul_le_mul_of_nonneg_left (hn1 j) (sq_nonneg (v (Fin.castSucc j)))
      nlinarith [this]
  have hmain := hn2 u
  rw [hquad, huu] at hmain
  calc c2 * c1 * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ)
      = c2 * (c1 * ∑ a, v a ^ 2 * (Fin.lastCases (0 : ℝ) (fun j => P.Jε K n j) a : ℝ)) := by ring
    _ ≤ c2 * ∑ a, v a ^ 2 * I a a := mul_le_mul_of_nonneg_left hterm hc2.le
    _ ≤ v ⬝ᵥ (I *ᵥ v) := hmain

set_option maxHeartbeats 2000000 in
/-- **`thm:part2`(b), paper level, with `ass:infoeps` in the paper's form** (diagonal bounds and the smallest
eigenvalue of `Γₙ = ΔₙIₙΔₙ`) at the truth and at every nuisance value. -/
theorem part2_b_infoeps_paper_51m {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E} (hD : Bornology.IsBounded D) :
    ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop → P.InfoEpsJet K x σ0sq →
      (∀ η (hη : η ∈ P.H'), (P.rebase hη).InfoEpsJet K x σ0sq) →
      -- minimax at every nuisance value
      (∀ η ∈ P.H', LamMinimaxAt
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η) ∧
      -- the one-step estimator at every nuisance value
      (∀ η ∈ P.H', (∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ η ω) P.U) →
        ∀ (T : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ),
        BddP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (fun n ω => ‖T n ω‖) →
        ∀ (Ihat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
        (∀ i j, ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (fun n ω => Ihat n ω i j -
            (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.I n (T n ω) η i j)) →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖oneStepEst (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.sc
              Ihat T η n ω -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (oneStepEst (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.sc
              Ihat T η) η) ∧
      -- maximum likelihood with the nuisance fixed at `η`
      (∀ η (hη : η ∈ P.H'), ∀ Θ : Set (Fin q → ℝ), Θ ∈ 𝓝 P.θ0 →
        (∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) →
        (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
          ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η) →
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
          (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {η} S →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖(S n ω).1 -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (fun n ω => (S n ω).1) η) ∧
      -- maximum likelihood jointly over `Θ × H`, data from `P_{ϑ₀,η}`, `η ∈ H`
      (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → ∀ hH : H ⊆ P.H', ∀ η (hηH : η ∈ H),
        ∀ Θ : Set (Fin q → ℝ), Θ ∈ 𝓝 P.θ0 →
        (∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) →
        (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η' ∈ H,
          c * ‖u‖ ^ 2 - C₀ ≤
            ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η') →
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
          (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H S →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖(S n ω).1 -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (fun n ω => (S n ω).1) η) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  intro K x hxD hK hjet hjetη
  exact P.part2_b_infoeps_51m hσ hU hd hγd hD K x hxD hK (P.jetInfoLower_of_infoEpsJet hK hγd hjet)
    (fun η hη => (P.rebase hη).jetInfoLower_of_infoEpsJet hK hγd (hjetη η hη))

end MLEJets.Bridge.P1ScoreFamily
