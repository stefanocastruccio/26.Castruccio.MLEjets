import MLEJets.GridTaper.Companion5bThm3c
import MLEJets.GridTaper.Companion5bFactorsW
/-!
# Companion Theorem 5(b): Step 2, item 1 for the extended regressors, and `Thm5b'` from three Step-2 limits

`step2_factorsE`: the `step2_factors` limit for `u^e_t` (from `step2_factors_of_decay_w`, the decay of `ε_k` and of its
local averages (Theorem 5(a) model), `H̃^e_N → G_{e,c}` and the Lindeberg bound on `λ^h_N`).
`thm5b'_of_step2'`: `Thm5b'` from the three remaining Step-2 limits (`LamStep2'`), measurability of
`β' ↦ B^h_j(k;β')`, and the random Gram/score limits of steps (b)–(d).
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Metric Matrix AsymptoticStats
open scoped Real Topology

noncomputable section

namespace Microergodic.C5b

variable {d J : ℕ} {D : GridDesign d J} {bβ eβ ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
  {μ : Fin (J + 1) → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR lo hi : ℝ}

/-- `D^e_{N,jj} → ∞` for every coordinate. -/
theorem aE_diag_tendsto (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∀ j, Tendsto (fun N => gramDiag (D.K N) (aE D bβ N μ β) j) atTop atTop := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact gramDiag_aE_last_tendsto R Mo A
  · exact (Mo.pgramInputs.diag_tendsto i).congr fun N => (gramDiag_aE_castSucc D bβ μ β N i).symm

/-- The Lindeberg bound for all extended regressors. -/
theorem aE_regressor_small (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR) :
    ∃ A' : ℕ → Fin (J + 2) → ℝ, (∀ N, ∀ k ∈ D.K N, ∀ j, |aE D bβ N μ β k j| ≤ A' N j) ∧
      ∀ j, Tendsto (fun N => A' N j / Real.sqrt (gramDiag (D.K N) (aE D bβ N μ β) j)) atTop (𝓝 0) := by
  obtain ⟨A0, hA0⟩ := Mo.pgramInputs.regressor_bdd
  obtain ⟨AL, hAL, hALs⟩ := lam_small_of R Mo A
  have hdiag := aE_diag_tendsto R Mo A
  refine ⟨fun N j => Fin.lastCases (AL N) (fun _ => A0) j, fun N k hk j => ?_, fun j => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hAL N k hk
    · simpa [aE_castSucc] using hA0 N k hk i
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hALs
    · have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hdiag i.castSucc))).const_mul A0
      simpa [div_eq_mul_inv] using this

/-- **Step 2, item 1 for `u^e_t`**. -/
theorem step2_factorsE (R : RegC2 bβ eβ f lo hi)
    (Mo : GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR) (A : AssD bβ eβ ℓ lo hi β γ γR)
    (t : Fin (J + 2) → ℝ) :
    Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 *
      (|epsC (D.S f N) (D.w N) ((withBasis D (bβ β)).B0 N) (μ 0) k| +
        ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
          |epsC (D.S f N) (D.w N) ((withBasis D (bβ β)).B0 N) (μ 0) l|)) atTop (𝓝 0) := by
  have GI := Mo.toGridInputs (Mo.toAnalytic (Mo.toAnalyticF_J ((Mo.gridRegJ.toRestJ2 Mo).toRestJ Mo)))
  have P0 := Mo.pgramInputs
  obtain ⟨η₁, hη₁, hε⟩ := GI.eps_decay
  obtain ⟨η₂, hη₂, hloc⟩ := GI.loc_eps_decay
  obtain ⟨A', hA', hA's⟩ := aE_regressor_small R Mo A
  exact step2_factors_of_decay_w (thm5b_posDef Mo A) (aE_diag_tendsto R Mo A) (normGramE_tendsto R Mo A)
    hA' hA's (fun N => epsC (D.S f N) (D.w N) ((withBasis D (bβ β)).B0 N) (μ 0))
    (fun N k l => rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l)
    (fun N k l => add_nonneg (rSq_nonneg (P0.posSemidef N) _ k l) (pSq_nonneg (P0.posSemidef N) _ k l))
    η₁ η₂ hε hloc hη₁ hη₂ t

/-- **The three Step-2 limits for `u^e_t` still open** (symmetrization, completion, conjugate terms). -/
structure LamStep2' (D : GridDesign d J) (bβ : ℝ → Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β : ℝ)
    (f : Freq d → ℝ) : Prop where
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (aE D bβ N μ β) t k - uW (D.K N) (aE D bβ N μ β) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (aE D bβ N μ β) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (aE D bβ N μ β) t k| *
      |uW (D.K N) (aE D bβ N μ β) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- **`Thm5b'` from the three remaining Step-2 limits for `u^e_t`, measurability of `β' ↦ B^h_j(k;β')`, and the
random Gram/score limits of steps (b)–(d).** -/
theorem thm5b'_of_step2'
    (HL : RegC2 bβ eβ f lo hi → GridModelPaper (withBasis D (bβ β)) f μ (eβ β) β γ γR →
      AssD bβ eβ ℓ lo hi β γ γR → LamStep2' D bβ μ β f)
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
  thm5b'_of_step2 (fun R Mo A => ⟨step2_factorsE R Mo A, (HL R Mo A).step2_symm, (HL R Mo A).step2_complete,
    (HL R Mo A).step2_conj⟩) HB HS

end Microergodic.C5b
