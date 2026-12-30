import MLEJets.Bridge.ThmPart2ABSc_52f
import MLEJets.Bridge.NoisyStabEta_52f

/-!
# main-text `thm:part2`(a),(b) with `ass:infoeps` at the truth only and the paper's compact `S`

* **`part2_b_Sc_paper_52f`**: `thm:part2`(b) (minimax and one step at every nuisance value, maximum likelihood over
  `Θ × {η} × S` and `Θ × H × S`, `S` any compact subset of `(0,∞)` with `σ₀²` interior, expansion, attainment and
  limit law) with `ass:infoeps` assumed at the truth only, as the paper states it; at the other nuisance values it is
  derived (`jetInfoLower_rebase_52f`, from `thm:lk-main`(c1) for the noisy data, `noisy_stab_eta_52f`). The 51m
  statement `part2_b_infoeps_paper_51m` assumed it at every `η ∈ H'`.
* **`thm_part2_ab_paper_52f`**: the bundle of (a) and (b) at the paper's level (supersedes `thm_part2_ab_Sc_paper_52f`).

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
/-- **`thm:part2`(b), paper level, with `ass:infoeps` AT THE TRUTH ONLY** (as the paper states it, `supp/notation.tex`
l.77–80) **and the paper's parameter set `Θ × H₁ × S`, `S` compact**: as `part2_b_infoeps_Sc_paper_52f`, without the
51m hypothesis that `ass:infoeps` also hold at every nuisance value `η ∈ H'`; that is derived here
(`jetInfoLower_rebase_52f`, through `thm:lk-main`(c1) at `η`, the paper's route). -/
theorem part2_b_Sc_paper_52f {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E} (hD : Bornology.IsBounded D) :
    ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop → P.InfoEpsJet K x σ0sq →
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
      -- maximum likelihood over `Θ × {η} × S`, data from `P_{ϑ₀,η}`
      (∀ η (hη : η ∈ P.H'), ∀ Θ : Set (Fin q → ℝ), Θ ∈ 𝓝 P.θ0 →
        (∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) →
        ∀ Sσ : Set ℝ, IsCompact Sσ → Sσ ⊆ Ioi 0 → Sσ ∈ 𝓝 σ0sq →
        (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
          c * ‖u‖ ^ 2 - C₀ ≤
          ((P.rebase hη).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η) →
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
          (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) {η} S →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖(S n ω).1 -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (fun n ω => (S n ω).1) η ∧
          ((∀ n, Measurable fun ω => (S n ω).1) →
            ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
              Tendsto (fun k =>
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ (φ k) η)
                atTop (𝓝 Γ) →
              TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
                (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η
                  (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
      -- maximum likelihood jointly over `Θ × H × S`, data from `P_{ϑ₀,η}`, `η ∈ H`
      (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → ∀ hH : H ⊆ P.H', ∀ η (hηH : η ∈ H),
        ∀ Θ : Set (Fin q → ℝ), Θ ∈ 𝓝 P.θ0 →
        (∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) →
        ∀ Sσ : Set ℝ, IsCompact Sσ → Sσ ⊆ Ioi 0 → Sσ ∈ 𝓝 σ0sq →
        (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ n,
          c * ‖u‖ ^ 2 - C₀ ≤
            ((P.rebase (hH hηH)).noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η) →
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).K n)) →
          (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.L
          (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
          (P.noisyLocSetS (P.natΔ K x σ0sq) σ0sq Θ Sσ) H S →
        ConvP (Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η)
            (fun n ω => ‖(S n ω).1 -
              ((P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ n η)⁻¹ *ᵥ
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Z n η ω‖) ∧
          AttainsAt (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
            (fun n ω => (S n ω).1) η ∧
          ((∀ n, Measurable fun ω => (S n ω).1) →
            ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ), StrictMono φ →
              Tendsto (fun k =>
                (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper.Γ (φ k) η)
                atTop (𝓝 Γ) →
              TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
                (fun k => Pb (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper η
                  (φ k)) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  intro K x hxD hK hjet
  have hj := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjη := fun η (hη : η ∈ P.H') => P.jetInfoLower_rebase_52f K x σ0sq hσ hU hd hγd hD hxD hK hj hη
  have h51 := P.part2_b_infoeps_51m hσ hU hd hγd hD K x hxD hK hj hjη
  refine ⟨h51.1, h51.2.1, ?_, ?_⟩
  · intro η hη Θ hΘ hΘU Sσ hSc hSpos hS0 hkl S hS
    exact P.noisy_mle_fixed_eta_Sc_paper_52f K x σ0sq hσ hU hd hγd hK hj hD hxD hη (hjη η hη) hΘ hΘU hSc hSpos
      hS0 hkl hS
  · intro hJ H hHc hHv hH η hηH Θ hΘ hΘU Sσ hSc hSpos hS0 hkl S hS
    exact P.noisy_mle_joint_eta_Sc_paper_52f K x σ0sq hσ hJ hHc hHv hH hU hd hγd hK hj hD hxD hηH (hjη η (hH hηH))
      hΘ hΘU hSc hSpos hS0 hkl hS

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge

/-- **`thm:part2`(a),(b) at the paper's level**: (a)(i)–(ii) on every design, (a)(iii) on designs
without large gaps and the sharp boundary constant (`thm_part2_paper_all_51m`); (b) with `ass:infoeps` at the truth
only and maximum likelihood over the paper's `Θ × H₁ × S`, `S` compact (`part2_b_Sc_paper_52f`); maximum likelihood
under the truth with the nuisance fixed at `η₀`, at any `η* ∈ H`, jointly over `H`, or over any `H₁ ⊆ H`
(`noisy_mle_{fixed,star,joint,sub}_Sc_paper_52f`, `ass:infoeps` and `ass:identeps` at the truth only), and under any
`P_{ϑ₀,η}`, `η ∈ H`, over any `H₁ ⊆ H` (`noisy_mle_sub_eta_Sc_paper_52f`); `thm:lk-main`(c1)–(c3) for the noisy
data at every `η ∈ H'` (`noisy_stab_eta_52f`) and the derived `ass:infoeps` at every nuisance value
(`jetInfoLower_rebase_52f`). -/
theorem thm_part2_ab_paper_52f :
    (type_of% @P1ScoreFamily.part2_a_every_design_paper_51m) ∧
    (type_of% @P1ScoreFamily.part2_a_iii_nlorders_51m) ∧
    (type_of% @P1ScoreFamily.part2_a_iii_sharp_51m) ∧
    (type_of% @P1ScoreFamily.part2_b_Sc_paper_52f) ∧
    (type_of% @P1ScoreFamily.noisy_mle_fixed_Sc_paper_52f) ∧
    (type_of% @P1ScoreFamily.noisy_mle_star_Sc_paper_52f) ∧
    (type_of% @P1ScoreFamily.noisy_mle_joint_Sc_paper_52f) ∧
    (type_of% @P1ScoreFamily.noisy_mle_sub_Sc_paper_52f) ∧
    (type_of% @P1ScoreFamily.noisy_mle_sub_eta_Sc_paper_52f) ∧
    (type_of% @P1ScoreFamily.noisy_stab_eta_52f) ∧
    (type_of% @P1ScoreFamily.jetInfoLower_rebase_52f) :=
  ⟨@P1ScoreFamily.part2_a_every_design_paper_51m, @P1ScoreFamily.part2_a_iii_nlorders_51m,
    @P1ScoreFamily.part2_a_iii_sharp_51m, @P1ScoreFamily.part2_b_Sc_paper_52f,
    @P1ScoreFamily.noisy_mle_fixed_Sc_paper_52f, @P1ScoreFamily.noisy_mle_star_Sc_paper_52f,
    @P1ScoreFamily.noisy_mle_joint_Sc_paper_52f, @P1ScoreFamily.noisy_mle_sub_Sc_paper_52f,
    @P1ScoreFamily.noisy_mle_sub_eta_Sc_paper_52f, @P1ScoreFamily.noisy_stab_eta_52f,
    @P1ScoreFamily.jetInfoLower_rebase_52f⟩

end MLEJets.Bridge
