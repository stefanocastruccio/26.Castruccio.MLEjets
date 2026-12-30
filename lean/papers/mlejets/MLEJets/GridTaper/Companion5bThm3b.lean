import MLEJets.GridTaper.Companion5bThm3
import MLEJets.GridTaper.Companion5bLamSmall
/-!
# Companion Theorem 5(b): `Thm5b'` with the Lindeberg bound on `λ^h_N` discharged

`LamRegRest`: the inputs of `LamRegInputs` other than `lam_small` (which `lam_small_of` proves): the Riemann-sum limit
`H̃^e_N → G_{e,c}` and the four Step-2 limits for the extended weights. `thm5b'_of_score'` is `thm5b'_of_score`
with `LamRegInputs` replaced by `LamRegRest`.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ}

/-- **The deterministic inputs on `λ^h_N` still open**: `LamRegInputs` without `lam_small`. -/
structure LamRegRest (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)
    (G : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (f : Freq d → ℝ) : Prop where
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (aE D bβ N μ β)) atTop (𝓝 G)
  step2_factors : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 *
      (|epsC (D.S f N) (D.w N) ((withBasis D (bβ β)).B0 N) (μ 0) k| +
        ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
          |epsC (D.S f N) (D.w N) ((withBasis D (bβ β)).B0 N) (μ 0) l|)) atTop (𝓝 0)
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (aE D bβ N μ β) t k - uW (D.K N) (aE D bβ N μ β) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (aE D bβ N μ β) t k| *
      |uW (D.K N) (aE D bβ N μ β) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

variable {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `LamRegInputs` from `LamRegRest` (`lam_small` is `lam_small_of`). -/
theorem LamRegRest.toInputs (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (H : LamRegRest D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f) :
    LamRegInputs D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f where
  lam_small := lam_small_of R Mo A
  normGram_tendsto := H.normGram_tendsto
  step2_factors := H.step2_factors
  step2_symm := H.step2_symm
  step2_complete := H.step2_complete
  step2_conj := H.step2_conj

/-- **`Thm5b'` from `LamRegRest`, measurability of `β' ↦ B^h_j(k;β')`, and the random Gram/score limits of
steps (b)–(d).** -/
theorem thm5b'_of_score'
    (HL : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR → LamRegRest D bβ μ β (gridGec (eβ β) (ℓ β 0) β γ D.c) f)
    (HB : ∀ N j m, Measurable fun β' => Bh D bβ N β' j m)
    (HS : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR →
      ∀ (Ω : ℕ → Type) (mΩ : ∀ N, MeasurableSpace (Ω N)) (P : (N : ℕ) → Measure (Ω N))
        [∀ N, IsProbabilityMeasure (P N)]
        (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))),
        (∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) →
        ∀ βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ, (∀ N, Measurable (βt N)) →
        IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (pilotRateH D) →
        TendstoInProb P atTop (fun N ω => toPi (HcT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp))
          (toPi (gridGec (eβ β) (ℓ β 0) β γ D.c)) ∧
        IsLittleOP P atTop (fun N ω => scT D bβ μ β N (βt N (ξ N ω).ofLp) (ξ N ω).ofLp -
          sE D bβ μ β N (ξ N ω).ofLp) 1) :
    Thm5b' D bβ eβ ℓ f μ β γ γR lo hi :=
  thm5b'_of_score (fun R Mo A => (HL R Mo A).toInputs R Mo A) HB HS

end Microergodic.C5b
