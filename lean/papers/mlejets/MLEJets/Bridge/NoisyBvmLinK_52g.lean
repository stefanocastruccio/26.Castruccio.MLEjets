import MLEJets.Bridge.NoisyBvmLinGen_52g

/-!
# `thm:bvm` with measurement error, reparametrised local coordinates (generic norming)

The four wrappers of `NoisyBvmS_52g` (`noisy_bvm_{fixed,joint}_κ`, `noisy_reml_bvm_{fixed,joint}_κ`) for the
reparametrised log-likelihood `v ↦ Lₙ(gₙ(v), η)` on a set `Vₙ` (`gₙ(0) = 0`, `gₙ → id` uniformly on balls,
`gₙ(Vₙ) ⊆ Uₙ`, `‖gₙ(v)‖ ≥ a‖v‖` on `Vₙ`), via `bvmLik_comp_of_l2` and `MeanData.reml_bvm_comp_of_l2`.

* `P1ScoreFamily.noisy_bvm_lin_fixed_κ`, `noisy_bvm_lin_joint_κ`, `noisy_reml_bvm_lin_fixed_κ`,
  `noisy_reml_bvm_lin_joint_κ`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton Metric Set
open GaussianLean.L2Noisy GaussianLean.L2Compression GaussianLean.L2CosSin GaussianLean.Skeleton.LK
open MLEJets.NlMass GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module MLEJets.MeanE

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace P1ScoreFamily

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq) (κ : ℝ)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:bvm` (reparametrised local coordinates `v`, `uₙ = gₙ(v)`) with measurement error, full likelihood, nuisance prior the point mass at `η₀`, parameter set inside
`noisyUκ κ`**: as `noisy_bvm_fixed`, with `noisyU` replaced by `noisyUκ κ`, any `κ ≥ 0`. -/
theorem noisy_bvm_lin_fixed_κ [Nontrivial E] (hκ : 0 ≤ κ) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {V : ℕ → Set (Fin (q + 1) → ℝ)} (g : ℕ → (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    BvMLik (Pb X P.η0) (fun n v η ω => X.L n (g n v) η ω) (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) V {P.η0} := by
  intro X
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepS K x Δ hΔ σ0sq hσ κ
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : R.HF5 C₀ d := h5
  exact bvmLik_comp_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    (P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ) rfl C.covData_isDeriv hL.1 (P.noisyUκ_convex Δ κ) hball hUball
    hhull (convex_singleton _) isCompact_singleton rfl subset_rfl hc₁
    (P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem))
    hL.2.1 h5 R.hW_zero (P.noisyRepS_regEnv K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ (singleton_subset_iff.2 P.η0_mem))
    (R.hN1on_singleton _ _) (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem))
    (P.noisyRepS_hC1on K x Δ hΔ σ0sq hσ κ hκ)
    (R.hNmixOn_singleton _ _) (P.noisyRepS_regDer K x Δ hΔ σ0sq hσ κ)
    (by
      obtain ⟨c, C', hc, hev⟩ := hkl
      exact ⟨c, C', hc, hev.mono fun n hn u hu η hη => by rw [mem_singleton_iff.1 hη]; exact hn u hu⟩)
    hEig g hg0 hgc hgV ha hga

/-- **`thm:bvm` (reparametrised local coordinates `v`, `uₙ = gₙ(v)`) with measurement error, full likelihood, any nuisance prior on `H`, parameter set inside
`noisyUκ κ`, `ass:identeps` at `η₀` only**: with `ass:score`(a) (`hJ`), `H ⊆ H'` compact convex with `η₀ ∈ H`,
for every `H₁ ⊆ H` (point mass at any `η* ∈ H`: `H₁ = {η*}`; any probability on `H`: `H₁ = H`) the marginal
posterior of the local parameter is `BvMLik`. The KL lower bound on `Uₙ × H` comes from the one at `η₀`
(`klM_lower_of_l2`). -/
theorem noisy_bvm_lin_joint_κ [Nontrivial E] (hκ : 0 ≤ κ) {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {V : ℕ → Set (Fin (q + 1) → ℝ)} (g : ℕ → (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    ∀ H₁ ⊆ H, BvMLik (Pb X P.η0) (fun n v η ω => X.L n (g n v) η ω) (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) V H₁ := by
  intro X H₁ hH₁
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepS K x Δ hΔ σ0sq hσ κ
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyUκ Δ κ n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  have hWf := P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : R.HF5 C₀ d := h5
  have hspecF := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ hH
  -- the KL lower bound on `Uₙ × H` from `ass:identeps` at `η₀` (`klM_lower_of_l2`)
  obtain ⟨Dh, hDh⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - R.η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have hklH := klM_lower_of_l2 hWf rfl hUsub hHv hη₀ hDη hc₁ hspecF hkl h5 (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd)
    (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ) (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
  exact bvmLik_comp_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    hWf rfl C.covData_isDeriv hL.1 (P.noisyUκ_convex Δ κ) hball hUball
    hhull hHv hHc hη₀ hH₁ hc₁ hspecF hL.2.1 h5 (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd)
    (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ) (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH) (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hH)
    (P.noisyRepS_hC1on_H K x Δ hΔ σ0sq hσ κ hκ hJ hH) (P.noisyRepS_hNmixOn K x Δ hΔ σ0sq hσ κ hκ hJ hH)
    (P.noisyRepS_regDer_H K x Δ hΔ σ0sq hσ κ hH) hklH hEig g hg0 hgc hgV ha hga

/-- **`thm:bvm` (reparametrised local coordinates `v`, `uₙ = gₙ(v)`) with measurement error and an unknown mean, nuisance prior the point mass at `η₀`, parameter set
inside `noisyUκ κ`**: as `noisy_reml_bvm_fixed` (hypotheses of `noisy_reml_fixed_κ` without the maximiser), for every
`ξ`, the restricted posterior and the flat-prior (`dξ`) marginal posterior of `(ϑ, σ_ε²)` are `BvMLik` under `P_ξ`,
centred at `Zₙ(y - Xξ)`. -/
theorem noisy_reml_bvm_lin_fixed_κ [Nontrivial E] (hκ : 0 ≤ κ) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {V : ℕ → Set (Fin (q + 1) → ℝ)} (g : ℕ → (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖) :
    let Dm := meanDataOfSpan (P.noisyCov K x Δ hΔ σ0sq hσ).covData X hX Ac hspan hk
    ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.meanExt.LA n (g n v) η y)
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) V {P.η0} ∧
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.LFlat n (g n v) η y)
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) V {P.η0} := by
  intro Dm
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyUκ Δ κ n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  have hint : ∀ n u η, (P.noisyRepS K x Δ hΔ σ0sq hσ κ).IntSymb n ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ
  -- `Reg` of the full representation (as in `P2NoisyEta`)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR0 : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hR : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).Reg := L2Rep.reg_scaleM (Real.exp_pos _).le hR0
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF2
      {(P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).η₀} :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF4 :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HF5 C₀ d := h5
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n) z ≤ Cv := by
    classical
    obtain ⟨Cc, hCc, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
      (div_nonneg P.C0_pos.le P.c0_pos.le)
    have hf0 : ∀ ω, 0 < (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ω := (P.noisyBase K x Δ hΔ σ0sq hσ).f0_pos
    have hWW := fun n => (P.noisyBase K x Δ hΔ σ0sq hσ).eq' n
    refine ⟨max Cc 1, Eventually.of_forall fun n z => ?_⟩
    show chrW (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 (x n) ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ σ0sq) z ≤ _
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) _ (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hCc).1 ?_)
      refine (gramDensEps_le_christDens (x n) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch _ hf0 (P.noisyBase K x Δ hΔ σ0sq hσ).f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (x n) _ hσ
        (hWW n) j).trans (le_max_right _ _)
  obtain ⟨Cv, hchr⟩ := hchr
  have h5A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem)
  have hspecA := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the contrast data at `η₀` (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ ({P.η0} : Set (P2Vec r)),
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (P.cκ σ0sq κ) 1)⁻¹ +
      max (P.Cκ σ0sq κ) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    rw [mem_singleton_iff.1 hη]
    have hfull := hKn u hu
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ rfl i).1, (hspn _ (hUn hu) _ rfl i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0 =
        klPart (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
          ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u P.η0 =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
            ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).contr_l2Mat (hint n u _))
    rw [e2]
    rw [e1] at hfull
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).M n a)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) := fun n a =>
    ((((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  have key := Dm.reml_bvm_comp_of_l2 hWA rfl hdv h2A (P.noisyUκ_convex Δ κ) hball hUball hhull (convex_singleton _)
    isCompact_singleton rfl subset_rfl hc₁ hspecA h4A h5A
    (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).hW_zero (P.noisyRepS_regEnv K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ (singleton_subset_iff.2 P.η0_mem))
    ((P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).hN1on_singleton _ _)
    (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ (singleton_subset_iff.2 P.η0_mem))
    (P.noisyRepS_hC1on K x Δ hΔ σ0sq hσ κ hκ)
    ((P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).hNmixOn_singleton _ _)
    (P.noisyRepS_regDer K x Δ hΔ σ0sq hσ κ) hklA hop hEig g hg0 hgc hgV ha hga
  intro ξ
  exact ⟨key ξ, by rw [Dm.LFlat_eq_LA]; exact key ξ⟩

/-- **`thm:bvm` (reparametrised local coordinates `v`, `uₙ = gₙ(v)`) with measurement error and an unknown mean, any nuisance prior on `H`, parameter set inside
`noisyUκ κ`, `ass:identeps` at `η₀` only**: hypotheses of `noisy_reml_joint_eta0_κ` without the maximiser; for every
`H₁ ⊆ H` and every `ξ`, the restricted posterior and the flat-prior marginal posterior are `BvMLik` under `P_ξ`. -/
theorem noisy_reml_bvm_lin_joint_κ [Nontrivial E] (hκ : 0 ≤ κ) {H : Set (P2Vec r)} (hJ : P.JointC2) (hHc : IsCompact H)
    (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H') (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyUκ Δ κ n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n)
    {V : ℕ → Set (Fin (q + 1) → ℝ)} (g : ℕ → (Fin (q + 1) → ℝ) → (Fin (q + 1) → ℝ)) (hg0 : ∀ n, g n 0 = 0)
    (hgc : ∀ T δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ v : Fin (q + 1) → ℝ, ‖v‖ ≤ T → ‖g n v - v‖ ≤ δ)
    (hgV : ∀ᶠ n in atTop, ∀ v ∈ V n, g n v ∈ U n) {a : ℝ} (ha : 0 < a)
    (hga : ∀ᶠ n in atTop, ∀ v ∈ V n, a * ‖v‖ ≤ ‖g n v‖) :
    let Dm := meanDataOfSpan (P.noisyCov K x Δ hΔ σ0sq hσ).covData X hX Ac hspan hk
    ∀ H₁ ⊆ H, ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.meanExt.LA n (g n v) η y)
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) V H₁ ∧
      BvMLik (fun n => Dm.meanExt.Pξ n ξ) (fun n v η y => Dm.LFlat n (g n v) η y)
        (fun n ω => Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω))
        (fun n => Dm.C.toExper.Γ n Dm.C.toExper.η₀) V H₁ := by
  intro Dm
  have hL := P.noisyRepS_localM K x Δ hΔ σ0sq hσ κ hκ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyUκ Δ κ n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hUsub : ∀ᶠ n in atTop, U n ⊆ P.noisyUκ Δ κ n := hhull.mono fun n hn => (subset_cubeHull _).trans hn
  have hc₁ : 0 < P.cκ σ0sq κ := P.cκ_pos σ0sq κ
  have hint : ∀ n u η, (P.noisyRepS K x Δ hΔ σ0sq hσ κ).IntSymb n ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :=
    fun n u η => P2CovData.l2Rep_intSymb (C := P.noisyCov K x Δ hΔ σ0sq hσ) (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq)
      (fun n a z => P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)) n u η
  have hWf := P.noisyRepS_whitens K x Δ hΔ σ0sq hσ κ
  -- `Reg` of the full representation (as in `P2NoisyEta`)
  have hdm : ∀ n a, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).dF n (P.noisyCov K x Δ hΔ σ0sq hσ).η0 a) :=
    fun n a => by
    show Measurable (P.noisyDF Δ n P.η0 a)
    unfold noisyDF
    split_ifs with h
    · exact measurable_const
    · exact (P.hdr (jetΔ Δ) n _ 0 P.η0).mul (Real.measurable_exp.comp (P.meas _ _))
  have hFm : ∀ n u, Measurable ((P.noisyCov K x Δ hΔ σ0sq hσ).F n u (P.noisyCov K x Δ hΔ σ0sq hσ).η0) :=
    fun n u => Real.measurable_exp.comp (P.meas _ _)
  have hR0 : (P.noisyRepM K x Δ hΔ σ0sq hσ).Reg := P2CovData.l2Rep_Reg (P.noisyBase K x Δ hΔ σ0sq hσ) (P.noisyDr Δ σ0sq) (P.noisyD2r Δ σ0sq) _
    (P.noisy_Dr0 K x Δ hΔ σ0sq hσ) hFm hdm
    (fun n a => ((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _)
    (fun n a => ⟨P.nCs * (Δ n a * max 1 σ0sq⁻¹), fun z => by
      have hCs : 0 ≤ P.nCs := zero_le_one.trans (le_max_right _ _)
      show |P.nCs * (Δ n a * P.noisyEnv σ0sq n a z)| ≤ _
      rw [abs_of_nonneg (mul_nonneg hCs (mul_nonneg (hΔ n a).le (P.noisyEnv_nonneg hσ n a z)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.noisyEnv_le σ0sq n a z) (hΔ n a).le) hCs⟩)
  have hR : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).Reg := L2Rep.reg_scaleM (Real.exp_pos _).le hR0
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  have hWA : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).WhitensCov
      (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).Sig
      (contrW (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj) :=
    L2Rep.whitens_contr (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl hint
  have hdv : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).IsDeriv :=
    contrCov_isDeriv _ Ac hAinj (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv
  have h2A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF2
      {(P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).η₀} :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF2_contr hL.1 hL.2.2 (hR.2.2.mono fun n hn a => (hn a).1)
      (fun n a u => (P.measurable_noisyDr Δ σ0sq n a u _).aestronglyMeasurable)
  have h4A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF4 :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF4_contr hL.2.1 hR
  -- (F5): the Christoffel weight is bounded (as in `noisyRepM_hF5`)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  replace h5 : (P.noisyRepS K x Δ hΔ σ0sq hσ κ).HF5 C₀ d := h5
  have hchr : ∃ Cv : ℝ, ∀ᶠ n in atTop, ∀ z, chrW ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n) z ≤ Cv := by
    classical
    obtain ⟨Cc, hCc, hch⟩ := GaussianLean.Christoffel.christDens_le hD (P.C0 / P.c0) P.s
      (div_nonneg P.C0_pos.le P.c0_pos.le)
    have hf0 : ∀ ω, 0 < (P.noisyBase K x Δ hΔ σ0sq hσ).f0 ω := (P.noisyBase K x Δ hΔ σ0sq hσ).f0_pos
    have hWW := fun n => (P.noisyBase K x Δ hΔ σ0sq hσ).eq' n
    refine ⟨max Cc 1, Eventually.of_forall fun n z => ?_⟩
    show chrW (noisyBasisN (P.noisyBase K x Δ hΔ σ0sq hσ).f0 (x n) ((P.noisyBase K x Δ hΔ σ0sq hσ).W n)⁻¹ σ0sq) z ≤ _
    cases z with
    | inl p =>
      refine (chrW_noisyBasisN_inl_le (fun ω => (hf0 ω).le) (x n) _ (hWW n) p).trans ?_
      refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal_iff hCc).1 ?_)
      refine (gramDensEps_le_christDens (x n) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (fun ω => (hf0 ω).le)
        (fun ω => show Real.exp _ = Real.exp _ by rw [P.even]) hσ p.1).trans ?_
      refine hch _ hf0 (P.noisyBase K x Δ hΔ σ0sq hσ).f0_meas (fun ω ζ => P.ratio0 ω ζ) _ (fun t ht => ?_) p.1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht; exact hxD n j
    | inr j =>
      exact (chrW_noisyBasisN_inr_le (fun ω => (hf0 ω).le) (P.noisyBase K x Δ hΔ σ0sq hσ).f0_int (x n) _ hσ
        (hWW n) j).trans (le_max_right _ _)
  obtain ⟨Cv, hchr⟩ := hchr
  have h5A : (P.noisyRepAS K x Δ hΔ σ0sq hσ κ X hX Ac hspan hk).HF5 C₀ d :=
    (P.noisyRepS K x Δ hΔ σ0sq hσ κ).hF5_contr h5 (fun n => measurable_radius _) hchr
  -- (F1) for the full and the contrast data
  have hspecF := P.noisyRepS_specOn K x Δ hΔ σ0sq hσ κ hκ hH
  have hspecA := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).specOn_contr
    (Q := contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W)
    (hQ := contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj hWf rfl) hint hspecF
  -- the KL lower bound of the full data on `Uₙ × H` from `ass:identeps` at `η₀` (`klM_lower_of_l2`)
  obtain ⟨Dh, hDh⟩ := (hHc.isBounded.sub (Bornology.isBounded_singleton (x := P.η0))).subset_closedBall 0
  have hDη : ∀ e ∈ H, ‖e - (P.noisyRepS K x Δ hΔ σ0sq hσ κ).η₀‖ ≤ Dh := fun e he => by
    have h1 := hDh (Set.sub_mem_sub he (Set.mem_singleton P.η0))
    show ‖e - P.η0‖ ≤ Dh
    simpa using h1
  have hkl := klM_lower_of_l2 hWf rfl hUsub hHv hη₀ hDη hc₁ hspecF hkl h5 (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd)
    (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ) (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
  -- the KL lower bound of the contrast data (`klPart_compress_ge`)
  have hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η := by
    obtain ⟨ck, Ck, hck, hKev⟩ := hkl
    refine ⟨ck, Ck + r₀ * ((min (P.cκ σ0sq κ) 1)⁻¹ +
      max (P.Cκ σ0sq κ) 1), hck, ?_⟩
    filter_upwards [hKev, hspecF, hUsub] with n hKn hspn hUn u hu η hη
    have hfull := hKn u hu η hη
    have hS0 := l2Mat_isHermitian (ν := (P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η)
    have hcmp := klPart_compress_ge (hk n) hS0 (contrQ_mul_transpose_l2 (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac
      hAinj hWf rfl n) hc₁ fun i => ⟨(hspn _ (hUn hu) _ hη i).1, (hspn _ (hUn hu) _ hη i).2⟩
    have e1 : (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η =
        klPart (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
          ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η)) :=
      (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM_eq_klPart_l2Mat hWf rfl n u _
    have e2 : (contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM n u η =
        klPart (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n *
          (l2Mat ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).φ n)
            ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).r n u η) :
            Matrix (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) (Fin ((P.noisyCov K x Δ hΔ σ0sq hσ).K n)) ℝ) *
          (contrQ (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj (P.noisyBase K x Δ hΔ σ0sq hσ).W n)ᵀ) := by
      rw [(contrCov (P.noisyCov K x Δ hΔ σ0sq hσ).covData Ac hAinj).klM_eq_klPart_l2Mat hWA rfl]
      exact congrArg klPart ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).contr_l2Mat (hint n u _))
    rw [e2]
    have hfull' := hfull.trans_eq e1
    refine le_trans ?_ hcmp
    exact (le_of_eq (by ring)).trans (sub_le_sub_right hfull' _)
  -- `lem:remlfin` and the profile correction
  have hMm : ∀ n a, AEStronglyMeasurable ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).M n a)
      ((P.noisyRepS K x Δ hΔ σ0sq hσ κ).ν n) := fun n a =>
    ((((P.measurable_noisyEnv σ0sq n a).const_mul _).const_mul _).const_mul _).aestronglyMeasurable
  have hop := remlOpCond_of_l2 hWf rfl (P.noisyCov K x Δ hΔ σ0sq hσ).covData_isDeriv hL hR hMm
  intro H₁ hH₁ ξ
  have key := Dm.reml_bvm_comp_of_l2 hWA rfl hdv h2A (P.noisyUκ_convex Δ κ) hball hUball hhull hHv hHc hη₀ hH₁
    hc₁ hspecA h4A h5A (P.noisyRepS_hW K x Δ hΔ σ0sq hσ κ hd) (P.noisyRepS_regEnvN K x Δ hΔ σ0sq hσ κ)
    (P.noisyRepS_bddOn K x Δ hΔ σ0sq hσ κ hH) (P.noisyRepS_hN1on K x Δ hΔ σ0sq hσ κ hH)
    (P.noisyRepS_hE K x Δ hΔ σ0sq hσ κ hκ hH) (P.noisyRepS_hC1on_H K x Δ hΔ σ0sq hσ κ hκ hJ hH)
    (P.noisyRepS_hNmixOn K x Δ hΔ σ0sq hσ κ hκ hJ hH) (P.noisyRepS_regDer_H K x Δ hΔ σ0sq hσ κ hH) hklA hop hEig g hg0 hgc hgV ha hga
  exact ⟨key ξ, by rw [Dm.LFlat_eq_LA]; exact key ξ⟩

end P1ScoreFamily

end

end MLEJets.Bridge
