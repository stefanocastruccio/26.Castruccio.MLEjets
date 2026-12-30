import MLEJets.Bridge.K2s.NlEffDesign
import MLEJets.Part2PaperFSharp

/-!
# `thm:part2`(a)(iii), sharp boundary constant on `ass:design` designs, locations not necessarily distinct

Paper: main text `sections/part2.tex` l.4–5 (Part II: "The data are `Y(t)+ε_t` at `n` locations `t` in `D`, not
necessarily distinct") and l.31–32 ((a)(iii): "At the boundary order this holds on a wider class of designs, also
when the other coordinates and the noise variance are estimated"); `supp/part2.tex` l.120–123 (prop:nlboundary).

* **`part2_a_iii_sharp_51m`**: the sharp-constant conjunct of `part2_paper_F_sharp` WITHOUT the injectivity of the
  design (`I_{n,JJ}/log n`, `I^{eff,jet}_{n,J}/log n`, `I^eff_{n,J}/log n → κ_Jd/(2β)` on `ass:design` designs with
  `K n = n` locations in `D`, `|∂D| = 0`). Proofs: the `…_S51` lemmas of `Bridge/K2s/` (injectivity was only used for
  the whitening of the separated LPR sub-design in `constr2HypCN_concrete`).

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

set_option maxHeartbeats 2000000 in
/-- **`thm:part2`(a)(iii), sharp constant at the boundary order on `ass:design` designs, locations not necessarily
distinct** (the other jet coordinates estimated, with `σ_ε²` known and with `σ_ε²` estimated). -/
theorem part2_a_iii_sharp_51m {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    ∀ J : Fin q, 2 * P.γ J = d → (∀ a, a ≠ J → 2 * P.γ a < d) → ∀ A : ℝ, 0 < A →
      (∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → |‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 - A| ≤ η) →
      volume (frontier D) = 0 →
      ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n, K n = n) →
        (∀ n j, x n j ∈ D) → MLEJets.Part1Lower.AssDesign D x →
        Tendsto (fun n : ℕ => P.rawInfo K x σ0sq n J.castSucc J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.jetInfo K x σ0sq n) J / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) ∧
          Tendsto (fun n : ℕ => P2effInfo (P.rawInfo K x σ0sq n) J.castSucc / Real.log n) atTop
            (𝓝 ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s))) := by
  intro J hγJ hγa A hA hlim hfr K x hKn hxD hdes
  have hB := P.boundaryScoreAss_of_nlNondegAt hd J hnd hγJ hγa hlim
  exact ⟨(P.noisy_jet_sharp_design_S51 K x σ0sq hσ hd J hB hA hnd.1 trivial hD hfr hvol hKn hxD hdes).1,
    (P.noisy_jet_sharp_design_S51 K x σ0sq hσ hd J hB hA hnd.1 trivial hD hfr hvol hKn hxD hdes).2,
    P.noisy_effInfo_sharp_design_S51 K x σ0sq hσ hd hγd hnd J hγJ hγa hA hlim trivial hD hfr hvol hKn hxD hdes⟩

end MLEJets.Bridge.P1ScoreFamily
