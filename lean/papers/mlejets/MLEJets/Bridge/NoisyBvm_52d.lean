import MLEJets.Bridge.P2NoisyJoint
import MLEJets.Bridge.MeanBvmReml
import MLEJets.Bridge.InfoEpsJet_51m

/-!
# `thm:bvm` (ii): Bernstein–von Mises with measurement error, full likelihood

`supp/remlbvm.tex`, `thm:bvm`: "It also holds with measurement error under the hypotheses of Theorem `thm:part2`(b) and
Assumption `ass:identeps`, with a prior on `σ_ε²` as well and `σ_ε²` included in the local parameter"; `prop:bvm`
(proof: `thm:lk-main`(f) with the hypotheses verified in `sec:nuggetlan`, `H₁ = H` or `H₁ = {η*}`).

* **`bvmLik_of_l2`** (general): `BvMLik` (total variation and posterior mean, every admissible prior on the local
  parameter and every nuisance prior carried by `H₁`) for the Gaussian experiment of covariance data `C` with an `L²`
  representation `R`, under `P₀`, centred at `Γₙ⁻¹Zₙ(η₀)`, from the inputs of `mle_conv_of_l2` (the hypotheses of
  `lkSupMatWithin_l2` and `lkTailHS_l2`, the KL lower bound on `Uₙ × H`, `EigBdd Γₙ(η₀)`), **without contiguity**:
  (d3) by `lkSupMatWithin_l2`; (d2) by `CovDataTail.d2_of_kl_tailHSBody`; the nuisance bound by
  `CovDataTail.nuisBdd_of_tailHSBody` with `|𝒦ₙ(0,η)| ≤ K` on `H` from `klM_zero_abs_le_of_l2`; `bvmLik_of_parts`.
  The parameter set `Uₙ` is arbitrary (balls eventually inside, cube hull inside the set `𝒰ₙ` of the representation).
* **`noisy_bvm_fixed`**: the noisy model of a family, nuisance prior the point mass at `η₀`, any norming with (V3),
  any parameter set `Uₙ` (jet coordinates and `σ_ε²`) with `cubeHull Uₙ ⊆ noisyU`.
* **`noisy_bvm_joint`**: the same with `ass:score`(a) (`JointC2`), `H ⊆ H'` compact convex, `η₀ ∈ H`, and **any**
  nuisance prior carried by any `H₁ ⊆ H` (point mass at any `η* ∈ H`, or any probability on `H`).
* **`noisy_bvm_paper_52d`**: `thm:bvm` with measurement error from the paper's conditions (those of
  `part2_b_infoeps_paper_51m`: `ass:infoeps` at the truth and at every `η ∈ H'`, natural norming
  `Δₙ = diag(Iₙ)^{-1/2}` of the truth, locations in a bounded set, `Kₙ → ∞`), for an **arbitrary** local parameter
  set `Uₙ` of `(ϑ, σ_ε²)` with `Uₙ ⊇` every ball eventually and `cubeHull Uₙ ⊆ noisyU`, and `ass:identeps` (`hkl`, the
  KL lower bound on `Uₙ × {η₀}` resp. `Uₙ × H`). Not tied to `noisyLocSet`.
* `noisy_bvm_paper_locSet_52d`: the same for the parameter set `noisyLocSet Θ` of `part2_b_infoeps_paper_51m`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory Set GaussianLean GaussianLean.Skeleton.LK
open MLEJets.DeriveSup MLEJets.HSAnalysis
open scoped ENNReal

set_option linter.unusedSectionVars false

section Generic

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {X : Type*} [MeasurableSpace X]

/-- **`thm:lk-main`(f) from the `L²` hypotheses** (see the module docstring): `BvMLik` under `P₀` for the experiment
of `C`, on `Uₙ × H₁`, `H₁ ⊆ H`, from the inputs of `mle_conv_of_l2` without the contiguity and maximiser inputs. -/
theorem bvmLik_of_l2 {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}
    (hX : IsCovExper Xp C) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hW : R.WhitensCov C.Sig V) (hη : R.η₀ = C.η₀) (hdv : C.IsDeriv) (h2 : R.HF2 {R.η₀})
    {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} (h𝒰c : ∀ n, Convex ℝ (𝒰 n))
    (hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ 𝒰 n)
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ 𝒰 n) (hconv : Convex ℝ H) (hcpt : IsCompact H) (hη₀ : C.η₀ ∈ H)
    (hsub : H₁ ⊆ H) {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hspec : R.SpecOn 𝒰 H c₁ C₁)
    (h4 : R.HF4) {C₀ : ℝ} {d' : ℕ} {w : ℝ → ℝ} (h5 : R.HF5 C₀ d') (hw : R.HW w) (hreg : R.RegEnv w)
    (hbdd : R.BddOn 𝒰 H) (hN1 : R.HN1on w 𝒰 H) (hE : R.HE 𝒰 H) (hC1 : R.HC1on 𝒰 H)
    {Lη : ℕ → (Fin q → ℝ) → N → X → N →L[ℝ] ℝ} (hmix : R.HNmixOn w 𝒰 H Lη) (hder : R.RegDer 𝒰 H Lη)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η)
    (hEig : EigBdd (fun n => Xp.Γ n Xp.η₀)) :
    BvMLik (Pb Xp Xp.η₀) Xp.L (fun n => Xp.Z n Xp.η₀) (fun n => Xp.Γ n Xp.η₀) U H₁ := by
  -- (d3)
  obtain ⟨r, L, H₁', Hc, s, M', c', hH, hc⟩ := lkSupMatWithin_l2 hW hη hdv h2 h𝒰c hball hconv hcpt hη₀ hsub hc₁
    hspec h4 h5 hw hreg hbdd hN1 hE hC1 hmix hder
  have hd3 := unifQuadApproxOn_of_lkSupMatCondWithin_comp hX _ (by simp) hH hc
  -- the tail body on `Uₙ × H₁`
  have htail : TailHSBody C U H₁ :=
    lkTailHS_l2 hW hη h𝒰c hball hhull hcpt hconv hη₀ hsub hc₁ hspec h4 h5 hw hreg hbdd hN1 hE hC1
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n :=
    (hUball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  have h𝒰0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
    (hball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  -- `|𝒦ₙ(0,η)| ≤ K` on `H`
  obtain ⟨ρ, hρ⟩ := hcpt.isBounded.subset_closedBall R.η₀
  have hK0 := klM_zero_abs_le_of_l2 hW hη h𝒰0 hconv (hη ▸ hη₀) (D := ρ)
    (fun η hη' => by have := hρ hη'; rwa [Metric.mem_closedBall, dist_eq_norm] at this) hc₁ hspec h5 hw hreg hbdd
    hN1
  have hK0₁ : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H₁, |C.klM n 0 η| ≤ K := by
    obtain ⟨K, hK⟩ := hK0
    exact ⟨K, hK.mono fun n hn η hη' => hn η (hsub hη')⟩
  have hkl₁ : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η := by
    obtain ⟨c, C', hc, hev⟩ := hkl
    exact ⟨c, C', hc, hev.mono fun n hn u hu η hη' => hn u hu η (hsub hη')⟩
  -- transport to the experiment `Xp`
  have hP : ∀ n, Pb Xp Xp.η₀ n = multivariateGaussian 0 (C.Sig n 0 C.η₀) := fun n => by
    simp only [Pb, hX.P_eq, hX.η₀_eq]
  have hL : Xp.L = C.logLik := hX.L_eq
  obtain ⟨c'', hc'', hd2c⟩ := MLEJets.MeanE.CovDataTail.d2_of_kl_tailHSBody C hkl₁ htail
  have hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      Pb Xp Xp.η₀ n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, Xp.L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
    refine ⟨c'', hc'', fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := hd2c ε hε
    exact ⟨T₀, hT.mono fun n hn => by rw [hP, hL]; exact hn⟩
  have hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop,
      Pb Xp Xp.η₀ n {ω | ∃ η ∈ H₁, M < |Xp.L n 0 η ω|} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := MLEJets.MeanE.CovDataTail.nuisBdd_of_tailHSBody C htail h0 hK0₁ ε hε
    exact ⟨M, hM.mono fun n hn => by rw [hP, hL]; exact hn⟩
  -- the score and the information
  have hZ : AsymptoticStats.BddP (Pb Xp Xp.η₀) (fun n ω => ‖Xp.Z n Xp.η₀ ω‖) := by
    obtain ⟨c, K, _, hev⟩ := hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hsymm : ∀ᶠ n in atTop, (Xp.Γ n Xp.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show Xp.Γ n Xp.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  obtain ⟨c, C', hc, hev⟩ := hEig
  exact bvmLik_of_parts hd3 hd2 hnuis hc hsymm hev hZ

end Generic

/-! ### The noisy model of a family -/

set_option autoImplicit false

noncomputable section

namespace P1ScoreFamily

open GaussianLean.L2Compression GaussianLean.L2Noisy GaussianLean.Skeleton

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d) (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
  (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a) (σ0sq : ℝ) (hσ : 0 < σ0sq)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **`thm:bvm` with measurement error, nuisance prior the point mass at `η₀`, on the noisy model** (any norming `Δ`
with (V3), any design in a bounded set, `d ≥ 1`): for any local parameter set `Uₙ` of `(ϑ, σ_ε²)` containing every
ball eventually with `cubeHull Uₙ ⊆ noisyU`, and the KL lower bound `hkl` on `Uₙ` (`ass:identeps`), the posterior of
the local parameter (prior density on `Uₙ`, admissible: `BvMPrior`) is asymptotically `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total
variation in probability under the truth, with posterior mean `Γₙ⁻¹Zₙ + o_P(1)`. -/
theorem noisy_bvm_fixed [Nontrivial E] (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u P.η0)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    BvMLik (Pb X P.η0) X.L (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) U {P.η0} := by
  intro X
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  exact bvmLik_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    (P.noisyRepM_whitens K x Δ hΔ σ0sq hσ) rfl C.covData_isDeriv hL.1 (P.noisyU_convex Δ σ0sq hσ) hball hUball
    hhull (convex_singleton _) isCompact_singleton rfl subset_rfl hc₁ (P.noisyRepM_specOn K x Δ hΔ σ0sq hσ)
    hL.2.1 h5 (R.hW_zero) (P.noisyRepM_regEnv K x Δ hΔ σ0sq hσ) (P.noisyRepM_bddOn K x Δ hΔ σ0sq hσ)
    (R.hN1on_singleton _ _) (P.noisyRepM_hE K x Δ hΔ σ0sq hσ) (P.noisyRepM_hC1on K x Δ hΔ σ0sq hσ)
    (R.hNmixOn_singleton _ _) (P.noisyRepM_regDer K x Δ hΔ σ0sq hσ)
    (by
      obtain ⟨c, C', hc, hev⟩ := hkl
      exact ⟨c, C', hc, hev.mono fun n hn u hu η hη => by rw [mem_singleton_iff.1 hη]; exact hn u hu⟩)
    hEig

variable {H : Set (P2Vec r)}

/-- **`thm:bvm` with measurement error, any nuisance prior on `H`, on the noisy model**: as `noisy_bvm_fixed`, with
`ass:score`(a) (`hJ`), `H ⊆ H'` compact convex with `η₀ ∈ H`, and the KL lower bound on `Uₙ × H`; then for **every**
`H₁ ⊆ H` (a point mass at any `η* ∈ H`: `H₁ = {η*}`; any probability on `H`: `H₁ = H`) the marginal posterior of the
local parameter is asymptotically `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` (`BvMLik`). -/
theorem noisy_bvm_joint (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) {D : Set E} (hD : Bornology.IsBounded D)
    (hxD : ∀ n j, x n j ∈ D) (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hΔ0 : ∀ a, Tendsto (fun n => Δ n a) atTop (𝓝 0))
    (hnJ : ∃ Cn : ℝ, ∀ᶠ n in atTop, ∀ j : Fin q, Δ n (Fin.castSucc j) ^ 2 * P.Jε K n j ≤ Cn)
    (hnE : ∃ Cn : ℝ, ∀ᶠ n in atTop, Δ n (Fin.last q) ^ 2 * (K n : ℝ) ≤ Cn)
    (hJ : P.JointC2) (hHc : IsCompact H) (hHv : Convex ℝ H) (hη₀ : P.η0 ∈ H) (hH : H ⊆ P.H')
    {U : ℕ → Set (Fin (q + 1) → ℝ)}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n)
    (hhull : ∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU Δ σ0sq n)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (P.noisyCov K x Δ hΔ σ0sq hσ).covData.klM n u η)
    (hEig : EigBdd fun n => (P.noisyCov K x Δ hΔ σ0sq hσ).covData.info n P.η0) :
    let X := (P.noisyCov K x Δ hΔ σ0sq hσ).covData.toExper
    ∀ H₁ ⊆ H, BvMLik (Pb X P.η0) X.L (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) U H₁ := by
  intro X H₁ hH₁
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set C := P.noisyCov K x Δ hΔ σ0sq hσ
  set R := P.noisyRepM K x Δ hΔ σ0sq hσ
  have hL := P.noisyRepM_localM K x Δ hΔ σ0sq hσ (P.noisy_localM K x Δ hΔ σ0sq hσ hU hD hxD hK hΔ0 hnJ hnE)
  have hball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ P.noisyU Δ σ0sq n := fun T =>
    (hUball T).and hhull |>.mono fun n hn => hn.1.trans ((subset_cubeHull _).trans hn.2)
  have hc₁ : 0 < min (Real.exp (-P.Kr)) (Real.exp (-1)) := lt_min (Real.exp_pos _) (Real.exp_pos _)
  obtain ⟨C₀, h5⟩ := P.noisyRepM_hF5 K x Δ hΔ σ0sq hσ hd hD hxD
  exact bvmLik_of_l2 (Xp := C.covData.toExper) (C := C.covData) C.covData.isCovExper_toExper (R := R)
    (P.noisyRepM_whitens K x Δ hΔ σ0sq hσ) rfl C.covData_isDeriv hL.1 (P.noisyU_convex Δ σ0sq hσ) hball hUball
    hhull hHv hHc hη₀ hH₁ hc₁ (P.noisyRepM_specOn_H K x Δ hΔ σ0sq hσ hH)
    hL.2.1 h5 (P.noisyRepM_hW K x Δ hΔ σ0sq hσ hd) (P.noisyRepM_regEnvN K x Δ hΔ σ0sq hσ)
    (P.noisyRepM_bddOn_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hN1on K x Δ hΔ σ0sq hσ hH)
    (P.noisyRepM_hE_H K x Δ hΔ σ0sq hσ hH) (P.noisyRepM_hC1on_H K x Δ hΔ σ0sq hσ hJ hH)
    (P.noisyRepM_hNmixOn K x Δ hΔ σ0sq hσ hJ hH) (P.noisyRepM_regDer_H K x Δ hΔ σ0sq hσ hH)
    hkl hEig

/-! ### From the paper's conditions -/

section Paper

open MLEJets.NlMass Metric GaussianLean.R1 GaussianLean.Taper MLEJets.Part1Lower Module

include hσ in
/-- **`thm:bvm` with measurement error, from the paper's conditions** (those of `part2_b_infoeps_paper_51m`, i.e. of
`thm:part2`(b): `ass:infoeps` at the truth and at every `η ∈ H'`, natural norming `Δₙ = diag(Iₙ)^{-1/2}` of the
truth, locations in a bounded set, `Kₙ → ∞`, `2γ_j ≤ d`), with `σ_ε²` in the local parameter (`Fin (q+1)`, last
coordinate) and a prior on it: for **any** local parameter set `Uₙ` of `(ϑ, σ_ε²)` that eventually contains every ball
and whose cube hull lies in `noisyU` (where the noisy representation is set up), and `ass:identeps` on it (`hkl`),

* nuisance prior the point mass at `η₀`: `BvMLik` on `Uₙ × {η₀}`;
* with `ass:score`(a) (`JointC2`), `H ⊆ H'` compact convex with `η₀ ∈ H` and `ass:identeps` on `Uₙ × H`: `BvMLik` on
  `Uₙ × H₁` for every `H₁ ⊆ H` (point mass at any `η* ∈ H`, or any probability measure on `H`).

`BvMLik`: for every prior density on `Uₙ` that is bounded and converges to a positive constant locally uniformly
(`BvMPrior`, the paper's "bounded, continuous and positive at `ϑ₀`" in local coordinates) and every nuisance prior
carried by `H₁`, the posterior of `Δₙ⁻¹(ϑ^ε - ϑ^ε₀)` is `N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` up to `o_P(1)` in total variation under
the truth, and its mean is `Γₙ⁻¹Zₙ(η₀) + o_P(1)`. -/
theorem noisy_bvm_paper_52d (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hjet : P.InfoEpsJet K x σ0sq) (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).InfoEpsJet K x σ0sq) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    -- nuisance prior the point mass at `η₀`
    (∀ U : ℕ → Set (Fin (q + 1) → ℝ),
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n) →
      (∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU (P.natΔ K x σ0sq) σ0sq n) →
      (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C₀ ≤
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0) →
      BvMLik (Pb X P.η0) X.L (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) U {P.η0}) ∧
    -- any nuisance prior carried by a subset of `H`
    (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' →
      ∀ U : ℕ → Set (Fin (q + 1) → ℝ),
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin (q + 1) → ℝ) T ⊆ U n) →
      (∀ᶠ n in atTop, cubeHull (U n) ⊆ P.noisyU (P.natΔ K x σ0sq) σ0sq n) →
      (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η) →
      ∀ H₁ ⊆ H, BvMLik (Pb X P.η0) X.L (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0) U H₁) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hjet' := P.jetInfoLower_of_infoEpsJet hK hγd hjet
  have hjetη' := fun η (hη : η ∈ P.H') => (P.rebase hη).jetInfoLower_of_infoEpsJet hK hγd (hjetη η hη)
  obtain ⟨hΔ0, hnJ, hnE⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq hjet')
  have hEig := P.noisy_eigBdd_eta_IE K x σ0sq hσ hd hγd hK hjet' hjetη' hD hxD P.η0_mem
  have hK1 : ∀ᶠ n in atTop, 1 ≤ K n := hK.eventually_ge_atTop 1 |>.mono fun n hn => by exact_mod_cast hn
  refine ⟨fun U hUball hhull hkl => ?_, fun hJ H hHc hHv hη₀ hH U hUball hhull hkl => ?_⟩
  · exact P.noisy_bvm_fixed K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD hK1 hΔ0 hnJ hnE
      hUball hhull hkl hEig
  · exact P.noisy_bvm_joint K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ hU hd hD hxD hK1 hΔ0 hnJ hnE
      hJ hHc hHv hη₀ hH hUball hhull hkl hEig

include hσ in
/-- `noisy_bvm_paper_52d` for the parameter set `noisyLocSet Θ` of `part2_b_infoeps_paper_51m` (`Θ ∈ 𝓝ϑ₀` at
positive distance from `Uᶜ`). -/
theorem noisy_bvm_paper_locSet_52d (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d) {D : Set E}
    (hD : Bornology.IsBounded D) (hxD : ∀ n j, x n j ∈ D) (hK : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop)
    (hjet : P.InfoEpsJet K x σ0sq) (hjetη : ∀ η (hη : η ∈ P.H'), (P.rebase hη).InfoEpsJet K x σ0sq)
    {Θ : Set (Fin q → ℝ)} (hΘ : Θ ∈ 𝓝 P.θ0)
    (hΘU : ∃ ε > 0, ∀ θ ∈ Θ, ∀ θ' : Fin q → ℝ, ‖θ' - θ‖ < ε → θ' ∈ P.U) :
    let X := (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.toExper
    ((∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, c * ‖u‖ ^ 2 - C₀ ≤
        (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u P.η0) →
      BvMLik (Pb X P.η0) X.L (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0)
        (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) {P.η0}) ∧
    (P.JointC2 → ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' →
      (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ n, ∀ η ∈ H,
        c * ‖u‖ ^ 2 - C₀ ≤
          (P.noisyCov K x (P.natΔ K x σ0sq) (P.natΔ_pos K x σ0sq) σ0sq hσ).covData.klM n u η) →
      ∀ H₁ ⊆ H, BvMLik (Pb X P.η0) X.L (fun n => X.Z n P.η0) (fun n => X.Γ n P.η0)
        (P.noisyLocSet (P.natΔ K x σ0sq) σ0sq Θ) H₁) := by
  intro X
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hΔ0, -, -⟩ := P.natΔ_V3 K x σ0sq hσ (P2Atoms.triv (q + 1) r K) hD hxD hK hγd
    (P.hinfo_of_jetInfoLower K x σ0sq (P.jetInfoLower_of_infoEpsJet hK hγd hjet))
  have hb := P.balls_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘ
  have hh := P.cubeHull_noisyLocSet (P.natΔ K x σ0sq) σ0sq hσ hΔ0 hΘU
  obtain ⟨h1, h2⟩ := P.noisy_bvm_paper_52d K x σ0sq hσ hU hd hγd hD hxD hK hjet hjetη
  exact ⟨fun hkl => h1 _ hb hh hkl, fun hJ H hHc hHv hη₀ hH hkl => h2 hJ H hHc hHv hη₀ hH _ hb hh hkl⟩

end Paper

end P1ScoreFamily

end

end MLEJets.Bridge
