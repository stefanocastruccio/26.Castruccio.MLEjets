import MLEJets.GridTaper.Companion5bGNStep
import AsymptoticStats.Rates.Slutsky
/-!
# Companion Theorem 5(b), conclusion (3): reduction to the oracle CLT (Slutsky)

`clt3_of_negligible`: conclusion (3) of `Thm5b'` for a given pilot follows from the extended CLT at the truth
(`oracleE_clt`, which needs `LamRegInputs`) once
* the normalized estimator `D^{e 1/2}_N(θ̂^c - θ)` is measurable, and
* it differs from the oracle `D^{e 1/2}_N(μ̂^e_N - (μ, 0))` by `o_P(1)` (steps (b)–(d) of Proposition `onestep`).

`thm5b'_of_negligible`: `Thm5b'` from these two inputs (for every pilot with the rate) and `LamRegInputs`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- The normalized one-step estimator `D^{e 1/2}_N(θ̂^c - θ)` (the left side of conclusion (3)). -/
def thetaNorm (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ)
    (βt : ℝ) (y : Fin (D.n N) → ℝ) : EuclideanSpace ℝ (Fin (J + 2)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))
    (WithLp.toLp 2 (thetaHatC D bβ N β βt y) - WithLp.toLp 2 (snoc μ β))

/-- The normalized oracle `D^{e 1/2}_N(μ̂^e_N - (μ, 0))`. -/
def oracleNorm (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ) (N : ℕ)
    (y : Fin (D.n N) → ℝ) : EuclideanSpace ℝ (Fin (J + 2)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (aE D bβ N μ β))
    (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) (aE D bβ N μ β) ((withBasis D (bβ β)).B0 N) y) -
      WithLp.toLp 2 (snoc μ 0))

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- **Conclusion (3) from the oracle CLT and negligibility** (Slutsky). -/
theorem clt3_of_negligible (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    (hmeas : ∀ N, AEMeasurable (fun ω => thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (P N))
    (hneg : AsymptoticStats.IsLittleOP P atTop (fun N ω => thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
      oracleNorm D bβ μ β N (ξ N ω).ofLp) 1)
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGec (eβ β) (ℓ β 0) β γ D.c)⁻¹)) P') :
    TendstoInDistribution (fun N ω => thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) atTop Y P P' :=
  AsymptoticStats.tendstoInDistribution_of_isLittleOP_sub (oracleE_clt R Mo A H ξ hξ hY) hneg hmeas

/-- **`Thm5b'` from the inputs on `λ^h_N` and the negligibility of the one-step error** (steps (b)–(d)). -/
theorem thm5b'_of_negligible
    (HL : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR → LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f)
    (HN : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        AsymptoticStats.IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        (∀ N, AEMeasurable (fun ω => thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp) (P N)) ∧
        AsymptoticStats.IsLittleOP P atTop (fun N ω => thetaNorm D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          oracleNorm D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi := by
  refine thm5b'_of_clt fun R Mo A Ω mΩ P _ ξ hξ βt hβm hβ Ω' mΩ' P' _ Y hY => ?_
  obtain ⟨hm, hn⟩ := HN R Mo A Ω mΩ P ξ hξ βt hβm hβ
  exact clt3_of_negligible R Mo A (HL R Mo A) ξ hξ βt hm hn hY

end Microergodic.C5b
