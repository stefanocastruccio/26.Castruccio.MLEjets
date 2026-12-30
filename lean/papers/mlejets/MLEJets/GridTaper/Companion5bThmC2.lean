import MLEJets.GridTaper.Companion5bLamRate
import MLEJets.GridTaper.Companion5bGec
/-!
# Companion Theorem 5(b) under the paper's regularity: `Thm5b'` modulo conclusion (3)

Conclusions (1) (`thm5b_posDef`), (2) (`thm5b'_diag`) and (4) (`thm5b'_pilot`) of `Thm5b'` are proved from the
hypotheses of `Thm5b'` alone; `thm5b'_of_clt` reduces `Thm5b'` to conclusion (3) (the one-step CLT, P5).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Set
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- **`Thm5b'` from its conclusion (3)**: conclusions (1), (2), (4) are proved (`thm5b_posDef`, `thm5b'_diag`,
`thm5b'_pilot`), so `Thm5b'` holds as soon as the one-step CLT (3) holds under its hypotheses. -/
theorem thm5b'_of_clt {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}
    (H3 : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        AsymptoticStats.IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        ∀ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') [IsProbabilityMeasure P']
          (Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))),
          HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGec (eβ β) (ℓ β 0) β γ D.c)⁻¹)) P' →
          TendstoInDistribution
            (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))
              (WithLp.toLp 2 (thetaHatC D bβ N β (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) - WithLp.toLp 2 (snoc μ β)))
            atTop Y P P') :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  fun R Mo A => ⟨thm5b_posDef Mo A, thm5b'_diag R Mo A, H3 R Mo A, thm5b'_pilot R Mo A⟩

end Microergodic.C5b
