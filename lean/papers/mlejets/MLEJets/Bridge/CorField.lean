import MLEJets.Bridge.ComposeFieldP1

/-!
# `cor:field` (the field on `D` and the estimated nuisance), concrete conclusions

`supp/part1.tex`, Corollary `cor:field`: under the hypotheses of `M-thm:main1`(b), if the points of `Tₙ` become dense in
`D`, (1) `Zₙ(η₀)` is asymptotically independent of every fixed functional of the field on `D` and the experiments
converge (along subsequences with `Γₙ → Γ`) to the product of `N(u,Γ⁻¹)` and the field experiment; (2) with
`ass:ident`, in the joint case, `η̂` converges in probability to the set of maximizers over `H` of the field
log-likelihood ratio, hence to the maximizer when it is a.s. unique.

The paper's proof ("in the two proofs above") is `thm:lk-field`(ii)–(iv) applied with `pa-lem:verify`. Here, for the
Part 1 Gaussian experiment, with **concrete** conclusions (the path-space statements `P1FieldIndep`,
`P1FieldExpConv`, `P1FieldEtaConv` of `MLEJets.Bridge.IdentifyFieldP1`, not the opaque skeleton propositions):

* `cor_field_indep_expConv`: (1), from `p1FieldIndep_of_paperHyps`, `p1FieldExpConv_of_paperHyps`;
* `cor_field_etaConv`: (2), from `p1FieldEtaConv_of_paperHyps` with `H₁ = H` and `AllHyp` from `pa-lem:verify`
  (`allHyp_of_verify`);
* `cor_field_etaConv_unique`: the last clause (a.s. unique maximizer `η*`: `dist(η̂ₙ, η*) → 0` in probability).

Named hypotheses (class 2): `VerifyLemma` (`pa-lem:verify`), `KLComparable` (`lem:kl-main`(a) on the skeleton's
abstract divergences), and for (2) `LkNuisLip` ((d3), Lipschitz part) and `FieldRegular` (continuous version of the
field log-likelihood), as in `genmle_b_field_paper`; the equivalence of the field laws on `𝓕_D` (`hFH`, which the paper
derives from `|log(f_{ϑ₀,η}/f₀)| ≤ Cw_{γ'}`, `2γ' > d`, and `ass:ellip`: a Feldman–Hájek-type step not formalized).
Structural links: `IsCovExper`, `PaperHyp0`, `RepMatches`, `AllMatches`, `P1FieldLink`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set

section CorField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ : Measure E} [IsFiniteMeasure μ] {m : ℕ → ℕ} {q : ℕ} {N : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ} {C : CovData m q N} {F : FinRep q N m}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {M : Model (fun n => EuclideanSpace ℝ (Fin (m n))) q N d}
  {D : Set E} {t : ∀ n, Fin (m n) → E} {Qf : N → Measure (E → ℝ)} {Lc : N → (E → ℝ) → ℝ}

/-- **`cor:field`, first sentence** (concrete): with the design dense in `D` and the field laws at `(ϑ₀,η)`, `η ∈ H`,
equivalent to the truth on `𝓕_D`, `Zₙ(η₀)` is asymptotically independent of every bounded `𝓕_D`-measurable
functional (`P1FieldIndep`) and the log-likelihood-ratio processes converge to those of the product of
`N(u,Γ⁻¹)` and the field experiment, with mutual contiguity (`P1FieldExpConv`). -/
theorem cor_field_indep_expConv (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V) (hL : P1FieldLink μ M D t Qf Lc)
    (hd : M.Dense) {H : Set N} (he : M.Equiv H) :
    P1FieldIndep μ M.E t D ∧ P1FieldExpConv μ M.E t D Qf H :=
  ⟨p1FieldIndep_of_paperHyps hX h0 hL.law0 (hL.dense hd).subset,
    p1FieldExpConv_of_paperHyps hX h0 hL.law0 (hL.dense hd) hL.Qf_prob (hL.equiv H he)⟩

/-- **`cor:field`, second sentence** (concrete, joint case): under the hypotheses of `M-thm:main1`(b) with
`ass:ident` (`VerifyLemma`, `KLComparable`, `IdentAss`, `Norming`) and the design dense in `D`, every maximizer
`(ûₙ, η̂ₙ)` of the likelihood over `Θ × H` has `infDist(η̂ₙ, argmax_H Lc) → 0` in probability. -/
theorem cor_field_etaConv [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V) (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F)
    (hL : P1FieldLink μ M D t Qf Lc) (hlip : MLEJets.LkNuisLip M.E M.R)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → MLEJets.FieldRegular Lc H)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hHcl : IsClosed H) (hHne : H.Nonempty)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) (hd : M.Dense)
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (hS : MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S) :
    P1FieldEtaConv (q := q) μ t Lc H S :=
  p1FieldEtaConv_of_paperHyps hX h0 hM hA hL hlip hreg M.Uθ M.𝒰θ H H hd (hFH hel hsc)
    (allHyp_of_verify M hV hKL hid hH' subset_rfl hHcl hHne hel hsc hnorm) S hS

/-- **`cor:field`, last clause**: if the maximizer of the field log-likelihood ratio over `H₁` is almost surely
unique, `argmax_{H₁} Lc = {η*}` a.s., then `dist(η̂ₙ, η*) → 0` in probability. -/
theorem etaConv_of_unique {H₁ : Set N}
    {S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N} (h : P1FieldEtaConv (q := q) μ t Lc H₁ S)
    {ηstar : (E → ℝ) → N} (huniq : ∀ᵐ x ∂(gaussianField μ), AsymptoticStats.argmaxSet Lc H₁ x = {ηstar x}) :
    AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
      (fun n x => dist (S n (fieldData t n x)).2 (ηstar x)) :=
  convP_congr_ae (fun n => huniq.mono fun x hx => by
    change Metric.infDist _ _ = _
    rw [hx, Metric.infDist_singleton]) h

/-- **`cor:field`** (the two sentences and the last clause together). -/
theorem cor_field_paper [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]
    (hX : IsCovExper M.E C) (h0 : PaperHyp0 C F V) (hM : RepMatches M.E M.R C F) (hA : AllMatches M.E M.R C F)
    (hL : P1FieldLink μ M D t Qf Lc) (hlip : MLEJets.LkNuisLip M.E M.R)
    (hreg : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp M.E M.R U 𝒰 H H₁ → MLEJets.FieldRegular Lc H)
    (hV : VerifyLemma M) (hKL : KLComparable M) (hel : M.Ellip) (hsc : M.ScoreA) (hnorm : Norming M)
    {H : Set N} (hid : IdentAss M H) (hH' : H ⊆ M.H') (hHcl : IsClosed H) (hHne : H.Nonempty)
    (hFH : M.Ellip → M.ScoreA → M.Equiv H) (hd : M.Dense) :
    (P1FieldIndep μ M.E t D ∧ P1FieldExpConv μ M.E t D Qf H) ∧
    ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel M.E.L (Pb M.E M.E.η₀) M.Uθ H S →
      P1FieldEtaConv (q := q) μ t Lc H S ∧
      ∀ ηstar : (E → ℝ) → N, (∀ᵐ x ∂(gaussianField μ), AsymptoticStats.argmaxSet Lc H x = {ηstar x}) →
        AsymptoticStats.ConvP (Ω := fun _ => E → ℝ) (fun _ => gaussianField μ)
          (fun n x => dist (S n (fieldData t n x)).2 (ηstar x)) := by
  refine ⟨cor_field_indep_expConv hX h0 hL hd (hFH hel hsc), fun S hS => ?_⟩
  have h := cor_field_etaConv hX h0 hM hA hL hlip hreg hV hKL hel hsc hnorm hid hH' hHcl hHne hFH hd hS
  exact ⟨h, fun ηstar hu => etaConv_of_unique h hu⟩

end CorField

end MLEJets.Bridge
