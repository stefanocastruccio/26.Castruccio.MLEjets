import MLEJets.NlBetaAffPartC
import MLEJets.NlBetaAffLinkWide
import MLEJets.W.NlBetaAffHypH
import MLEJets.Bridge.P2NearAllHyp

/-!
# `prop:nlbeta`(c) / `thm:part2`(c) for the affine-link family with noise: reduction on `H = {η₀}`

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(c) (near/far split with `L = log Nₙ`, `cor:far`(c), Le Cam's first
lemma, `thm:lk-main`(d1)). For the affine-link Matérn family with noise, natural norming, atoms `affAtomsNat`:

* `affModelNat`: the model;
* **`affFamily_slab`**: `Lₙ > 0` eventually and `Δₙ_β Lₙ → 0` (`linkNlBeta_natΔ_orders`, `Lₙ = log Nₙ`);
* **`affFamily_nuis`**: (N) (both atoms) on any `𝒰ₙ × {η₀}` (`l2Nuis_at_base`, `affEnv ≥ 0`, `l2Nuis2_at_base`);
* **`affFamily_hypNlBetaNear`**: `P2HypNlBetaNear` on `H = {η₀}`, `iβ = 1`, `Lh = L`, from (P) for `calU`, `U` and,
  for every `C₀ ≥ 2`, (F1), (E) on `P2near(2C₀, calU)` and (K) on `P2near(C₀, U)`; (F2)–(F5), (B) and (N) are
  proved (`affFamily_hypNlBetaLocal_nat`, `affFamily_nuis`);
* **`affFamily_nlbeta_c`**: `thm:part2`(c) on `H = H₁ = {η₀}`: every maximizer is efficient. Named hypotheses:
  `thm:lk-main` (`P2LkMain`), `cor:far`(c) (`P2HypCorFarNoise`); Le Cam's lemma is discharged
  (`P2Model.hypLeCam1_base`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.NlBetaW

open MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Skeleton MLEJets.Bridge GaussianLean.L2Compression

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- **The affine-link noisy model, natural norming, atoms `affAtomsNat`** (local atoms read on `noisyRepM`). -/
abbrev affModelNat (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) : P2Model (2 + 1) r :=
  (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toModel
    ((affAtomsNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).withL2Local
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).noisyRepM L K xd
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
      ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq) σ0sq hσ
      (affDrE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (affD2rE a η0 L ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq)
      (fun n b z => (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq n b *
        affEnv a η0 L σ0sq (affEps ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq)
          ((2 * β0 - d) / 16)) n b z)) d)

/-- **The slab of the near region**: `Lₙ = log Nₙ > 0` eventually and `Δₙ_β Lₙ → 0` (natural norming). -/
theorem affFamily_slab (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    (w : ℝ → ℝ) (Cn : ℝ) :
    (∀ᶠ n in atTop, 0 < L n) ∧
    Tendsto (fun n => (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).Δ n 1 * L n) atTop (𝓝 0) := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  obtain ⟨-, hlog⟩ := linkNlBeta_natΔ_orders a Wq.data ha hdm hmβ τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD
    hx A0 hK hfill
  have hβ0 : 0 < β0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hNT : Tendsto (fun n => noiseFreq β0 (K n)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_natCast_atTop_atTop.comp hK)
  refine ⟨((Real.tendsto_log_atTop.comp hNT).eventually_gt_atTop 0).mono fun n hn => ?_, ?_⟩
  · rw [hL n]; exact hn
  · have h := hlog 1
    simp_rw [hL, Lsc]
    exact h

/-- **(N) on any `𝒰ₙ × {η₀}`** for the affine-link model: the first-order atom (`l2Nuis_at_base`; the envelopes
`Δ_b·affEnv` are nonnegative) and the second-order atom (`l2Nuis2_at_base`). -/
theorem affFamily_nuis (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ)
    (hσ : 0 < σ0sq) (hβd : (d : ℝ) ≤ 2 * β0) (A0 : P2Atoms (2 + 1) r K) (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t)
    (hCn : 0 ≤ Cn) (n : ℕ) (u : P2Vec (2 + 1)) :
    (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).nuis1 n u η0 ∧
      (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).nuis2 n u η0 := by
  set P := linkNlBeta a Wq.data ha hdm hmβ τ0 η0
  have hε0 : ∀ n, 0 ≤ affEps (P.natΔ L K xd σ0sq) ((2 * β0 - d) / 16) n := fun n =>
    le_min (Real.sqrt_nonneg _) (by linarith)
  exact ⟨P2Atoms.l2Nuis_at_base (A0.withL2Spec (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ))
    (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ) w Cn hw hCn
    (fun n b z => mul_nonneg (P.natΔ_pos L K xd σ0sq n b).le
      (affEnv_nonneg a η0 L σ0sq hσ _ hε0 n b z)) n u,
    P2Atoms.l2Nuis2_at_base (A0.withL2Spec (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ))
      (affL2RepNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ) w Cn hw hCn n u⟩

/-- **`P2HypNlBetaNear` on `H = {η₀}` for the affine-link family** (`iβ = 1`, `Lh = L = log Nₙ`): from (P) for
`calU`, `U` and, for every `C₀ ≥ 2`, (F1), (E) on `P2near(2C₀, calU) × {η₀}` and (K) on `P2near(C₀, U)`.
(F2)–(F5), (B) at `η₀`, (N) and the slab orders are proved. -/
theorem affFamily_hypNlBetaNear (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {U calU : ℕ → Set (P2Vec (2 + 1))}
    (hconv : ∀ n, Convex ℝ (calU n)) (hcalU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n)
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n)
    (hrest : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) → ∀ C0 : ℝ, 2 ≤ C0 →
      let M := affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn
      M.HypF1 (P2near M 1 L (2 * C0) calU) {η0} ∧ M.HypE (P2near M 1 L (2 * C0) calU) {η0} ∧
      M.HypK (P2near M 1 L C0 U)) :
    P2HypNlBetaNear Ds (fun n => (K n : ℝ)) 1 L U calU {η0} := by
  have hdlt : (d : ℝ) < 2 * β0 := by
    have := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).dim_lt
    simpa [linkNlBeta] using this
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill w Cn
  refine Ds.hypNlBetaNear_singleton (fun n => (K n : ℝ)) 1
    (affFamily_hypNlBetaLocal_nat a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn
      w Cn hw hCn Ds hCm hmenv) hLpos hΔL hconv hcalU hU hcub fun hb hdes C0 hC0 => ?_
  obtain ⟨h1, hE, hK'⟩ := hrest hb hdes C0 hC0
  refine ⟨h1, hE, Eventually.of_forall fun n u hu η hη => ?_, hK'⟩
  rw [Set.mem_singleton_iff.1 hη]
  exact affFamily_nuis a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ hdlt.le A0 w Cn hw hCn n u

/-- **`thm:part2`(c) with the smoothness unknown, affine-link family with noise, `H = H₁ = {η₀}`**: every maximizer
of the likelihood over `Uₙ × {η₀}` is efficient. Named hypotheses: `thm:lk-main` (`tool`), `cor:far`(c) (`hfar`);
remaining analytic inputs: (F1), (E) and (K) on the near region (`hrest`), and (P) for
`calU`, `U`. -/
theorem affFamily_nlbeta_c (hd : 1 ≤ d) (L : ℕ → ℝ) (K : ℕ → ℕ)
    (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (hx : ∀ n, Function.Injective (xd n)) (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK : ℝ} (hcK : 0 < cK) (hKn : ∀ᶠ n : ℕ in atTop, cK * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Ds : P2Design (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn))
    {Cm : ℝ} (hCm : 0 < Cm)
    (hmenv : ∀ᶠ n in atTop, ∀ j : Fin 2, Ds.menv n (Fin.castSucc j) ≤ Cm * noiseFreq β0 (K n) ^ d)
    {U calU : ℕ → Set (P2Vec (2 + 1))}
    (hconv : ∀ n, Convex ℝ (calU n)) (hcalU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ calU n)
    (hU : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ U n)
    (hcub : ∀ᶠ n in atTop, P2cubeHull (U n) ⊆ calU n)
    (hrest : Ds.nlbeta → (Ds.fill ∨ Ds.locregBeta) → ∀ C0 : ℝ, 2 ≤ C0 →
      let M := affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn
      M.HypF1 (P2near M 1 L (2 * C0) calU) {η0} ∧ M.HypE (P2near M 1 L (2 * C0) calU) {η0} ∧
      M.HypK (P2near M 1 L C0 U))
    (tool : P2LkMain (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn) (fun n => (K n : ℝ)))
    (hfar : P2HypCorFarNoise Ds 1 L U {η0})
    (hb : Ds.nlbeta) (hdes : Ds.fill ∨ Ds.locregBeta) :
    ∀ uh eh, (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).IsMax
      (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).L U {η0} uh eh →
      (affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).Expand uh η0 :=
  Ds.nlbeta_c_singleton (fun n => (K n : ℝ)) tool 1 L U calU hfar
    (affFamily_hypNlBetaNear a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD hx A0 hK hfill hcK hKn w Cn hw hCn
      Ds hCm hmenv hconv hcalU hU hcub hrest) hb hdes

end MLEJets.NlBetaW
