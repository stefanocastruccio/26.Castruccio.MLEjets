import MLEJets.Bridge.K2r.W_NlBetaAffScoreK
import MLEJets.Bridge.LRc.W_NlBetaAffScoreK
import MLEJets.Bridge.P2CRawPartC_51m

/-!
# `thm:part2`(c), (a)(iii)+(b) with the smoothness estimated, without design atoms

Paper: main text `sections/part2.tex` l.36–38 ((c): "(a)(iii) and (b) hold with the smoothness estimated");
`supp/part2.tex` l.566–578 (prop:nlbeta (a), (b)).

`affFamilyK_nlbeta_b` and its design variants state `Ds.InfoEps` for a design atom `Ds` (envelope `Ds.menv`, named
design hypotheses `Ds.nlbeta`, `Ds.fill ∨ Ds.locregBeta`). Here `Ds` is the trivial atom with `menv = N_n^d`
(`trivDesign`), so the conclusion is explicit and no atom remains:

* **`affFamilyK_nlbeta_b_nlorders_paper_51m`**: on prop:nlorders designs (locations in a bounded `D`, repeats
  allowed, fill distance `≤ C K^{-1/d}` on a set with nonempty interior);
* **`affFamilyK_nlbeta_b_LR_paper_51m`**: on ass:nlregular designs (`NlRegData`, distinct locations).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta
open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks GaussianLean.L2Compression
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **`thm:part2`(c): (a)(iii) and (b) with the smoothness estimated, on prop:nlorders designs, without design
atoms**: `ass:infoeps` with `m_τ = m_β = N_n^d` (`I_{n,aa} ≥ cN_n^d` for `τᶜ, β`, `I_{n,εε} ≥ cn`, `Γₙ` with eigenvalues in
`[c, C]`), LAN at `η₀`, stability in the nuisance and the one-step expansion. -/
theorem affFamilyK_nlbeta_b_nlorders_paper_51m (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    (trivDesign (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) (fun n _ => noiseFreq β0 (K n) ^ d)).InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({η0} : Set (P2Vec r)), M.Expand T η) :=
  affFamilyK_nlbeta_b_K2r a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK hfill hcK hKn w Cn
    hw hCn (trivDesign _ (fun n _ => noiseFreq β0 (K n) ^ d)) one_pos
    (Eventually.of_forall fun n j => le_of_eq (one_mul _).symm) trivial (Or.inl trivial)

/-- **`thm:part2`(c): (a)(iii) and (b) with the smoothness estimated, on ass:nlregular designs (distinct locations,
`2β₀ < 2m+2`), without design atoms.** -/
theorem affFamilyK_nlbeta_b_LR_paper_51m (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) (hLR : MLEJets.Part1Lower.NlRegData (2 * β0) K xd)
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    (trivDesign (affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) (fun n _ => noiseFreq β0 (K n) ^ d)).InfoEps (Fin.last 2) ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec (2 + 1))),
      (∀ n, Convex ℝ (calU n)) → (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({η0} : Set (P2Vec r)), M.Expand T η) :=
  affFamilyK_nlbeta_b_LR51 a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hxD hx A0 hK hLR hcK hKn w Cn
    hw hCn (trivDesign _ (fun n _ => noiseFreq β0 (K n) ^ d)) one_pos
    (Eventually.of_forall fun n j => le_of_eq (one_mul _).symm) trivial (Or.inl trivial)

end MLEJets.NlBetaW
