import MLEJets.Bridge.RemlAffKTail_53f
import MLEJets.Bridge.RemlAffKDpr_53f

/-!
# `cor:reml` clause F for the affine-link Matérn model, nuisance fixed at `η₀`: only the far region named (53f)

`affK_reml_fix0_paper_53f` with its near-region inputs discharged:
* `TailHSBody` of the contrasts by `affK_contr_tailHSBody_raw_53f` (`H = {η₀}`; needs `d ≤ 3` and `a` `C¹` on an open
  set containing `η₀`, the Matérn reading of the paper's nuisance bounds);
* admissibility of the profile term by `affK_dadm_fix0_53f` (`s` large, as in the ML theorem).

**`affK_reml_fix0_far_53f`** (expansion) and **`affK_reml_law_fix0_far_53f`** (limit law): the only named input is
the far-region data of the contrasts (thm:far-U(c) for the contrasts on `(Uₙ ∖ Uₙ^near) × {η₀}`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.MeanE
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal Matrix

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η₀`, on the paper's raw `Θ × S`, only the far region named**
(affine-link Matérn, unknown smoothness, measurement error, `d ≤ 3`, prop:nlorders designs, `a` `C¹` near `η₀`):
every REML or profile maximiser over `Uₙ × {η₀}` satisfies `Δₙ⁻¹(ϑ̂ − ϑ₀) = Γₙ⁻¹Zₙ(y − Xξ) + o_P(1)` under every `P_ξ`.
Named: the far-region data of the contrasts. -/
theorem affK_reml_fix0_far_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hη0O : η0 ∈ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    -- named: far-region data of the contrasts
    ∀ {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)}, (∀ n, (U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r)) ⊆ Af n) →
    ∀ {κ an bn : ℕ → ℝ}, Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0) →
    (∀ n, 0 < an n) → (∀ n, an n ≤ bn n) →
    (∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    (∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U ({η0} : Set (P2Vec r)) S →
        ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) := by
  intro M Δ U Unear Af hA κ an bn hDf han hab heig heig0 hκ ξ G hG S hS
  have htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear ({η0} : Set (P2Vec r)) := by
    subst hDm
    exact affK_contr_tailHSBody_raw_53f a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w
      Cn Θr hslo hΘr isCompact_singleton (convex_singleton η0) rfl hO (Set.singleton_subset_iff.2 hη0O) hDa hDac _ _
  have hdadm := affK_dadm_fix0_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr
    hslo hΘr hΘ0 hsτ hsσ X hX Ac hspan hk hDm
  exact affK_reml_fix0_paper_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh Θr hslo hΘr hΘ0 X hX Ac hspan hk hDm htail hdadm hA hDf han hab heig heig0 hκ ξ G hG S hS

set_option maxHeartbeats 4000000 in
/-- **`cor:reml` clause F, nuisance fixed at `η₀`, limit law, only the far region named** (hypotheses of
`affK_reml_fix0_far_53f`). -/
theorem affK_reml_law_fix0_far_53f (s : ℝ) (hs : 0 ≤ s) (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn) (hCh : 0 < Ch) (hd3 : d ≤ 3)
    (Θr : Set (Fin 3 → ℝ)) {tlo thi blo bhi slo shi : ℝ} (hslo : 0 < slo)
    (hΘr : ∀ v ∈ Θr, tlo ≤ v 0 ∧ v 0 ≤ thi ∧ -blo ≤ v 1 ∧ v 1 ≤ bhi ∧ slo ≤ v 2 ∧ v 2 ≤ shi)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    (hsτ : max |tlo| |thi| + 4 + 6 ≤ s)
    (hsσ : (σ0sq * (|Real.log (slo / σ0sq)| + |Real.log (shi / σ0sq)|) + 1) / σ0sq ≤ s + 1)
    {O : Set (P2Vec r)} (hO : IsOpen O) (hη0O : η0 ∈ O) {Da : P2Vec r → P2Vec r →L[ℝ] ℝ}
    (hDa : ∀ η ∈ O, HasFDerivAt a (Da η) η) (hDac : ContinuousOn Da O)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {Dm : MeanData K (2 + 1) (P2Vec r) r₀}
    (hDm : Dm = meanDataOfSpan (affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn) X hX Ac hspan hk) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let Δ := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq
    let U : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | rawV Δ σ0sq L n u ∈ Θr}
    let Unear : ℕ → Set (Fin (2 + 1) → ℝ) := fun n => {u | WithLp.toLp 2 u ∈
      P2near M 1 L 2 (fun n => {v : P2Vec (2 + 1) | rawV Δ σ0sq L n v.ofLp ∈ Θr}) n}
    -- named: far-region data of the contrasts
    ∀ {Af : ℕ → Set ((Fin (2 + 1) → ℝ) × P2Vec r)}, (∀ n, (U n \ Unear n) ×ˢ ({η0} : Set (P2Vec r)) ⊆ Af n) →
    ∀ {κ an bn : ℕ → ℝ}, Tendsto (fun n => farDensProb Dm.contrastCov n (Af n) (κ n / 2)) atTop (𝓝 0) →
    (∀ n, 0 < an n) → (∀ n, an n ≤ bn n) →
    (∀ n, ∀ θ ∈ Af n, ∀ x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n θ.1 θ.2 *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    (∀ n x, an n * (x ⬝ᵥ x) ≤ x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ∧
      x ⬝ᵥ Dm.C.Sig n 0 Dm.C.η₀ *ᵥ x ≤ bn n * (x ⬝ᵥ x)) →
    Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (bn n / an n)) atTop atTop →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (2 + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (K n)) → (Fin (2 + 1) → ℝ) × P2Vec r,
        MaxSel G (fun n => Dm.meanExt.Pξ n ξ) U ({η0} : Set (P2Vec r)) S →
        (∀ n, Measurable fun ω => (S n ω).1) →
        ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ), StrictMono φ →
          Tendsto (fun k => Dm.C.toExper.Γ (φ k) Dm.C.toExper.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k ω => WithLp.toLp 2 ((S (φ k) ω).1)) atTop id
            (fun k => Dm.Pξ (φ k) ξ) (multivariateGaussian 0 Γ⁻¹) := by
  intro M Δ U Unear Af hA κ an bn hDf han hab heig heig0 hκ ξ G hG S hS
  have htail : TailHSBody (contrCov Dm.C Dm.A Dm.A_inj) Unear ({η0} : Set (P2Vec r)) := by
    subst hDm
    exact affK_contr_tailHSBody_raw_53f a ha hdm hmβ Wq τ0 η0 hd3 s hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w
      Cn Θr hslo hΘr isCompact_singleton (convex_singleton η0) rfl hO (Set.singleton_subset_iff.2 hη0O) hDa hDac _ _
  have hdadm := affK_dadm_fix0_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn Θr
    hslo hΘr hΘ0 hsτ hsσ X hX Ac hspan hk hDm
  exact affK_reml_law_fix0_paper_53f a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn hCh Θr hslo hΘr hΘ0 X hX Ac hspan hk hDm htail hdadm hA hDf han hab heig heig0 hκ ξ G hG S hS

end MLEJets.NlBetaW
