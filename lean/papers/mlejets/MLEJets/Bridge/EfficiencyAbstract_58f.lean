import MLEJets.Bridge.LkMainBounds_57n
import MLEJets.Bridge.CoverageExper_57f
import MLEJets.Bridge.NoisyReml51t

/-!
# `thm:efficiency` as one theorem, under the conditions (R1)-(R6) of `sec:lk-mainthm`

`thm_efficiency_abstract_58f`: the main-text theorem, every sentence, from the hypotheses of `thm:lk-main` (`LkFull_57e`), as
`supp/tool_lik.tex`, section "Theorem 1 of the main text", reads it.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean GaussianLean.Skeleton Set
open MLEJets.MeanE MLEJets.Shared56b
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
variable {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- **An efficient estimator** `T_n = Δ_n⁻¹(ϑ̂-ϑ₀)` under `P_{ϑ₀,η}` (`eq:clt` and "attains the bound of (a)"): along every subsequence
with `Γ_n(η) → Γ ≻ 0`, `T_n ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀,η}`, and the bound is attained under all local alternatives; and the standard errors from
the Fisher information at the estimate, nuisance held at any `η* ∈ H`, are asymptotically correct, with nominal coverage (`SECov_57f`). -/
structure Efficient_58f (E : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N) (H : Set N)
    (T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ) (η : N) : Prop where
  prob : ∀ n, IsProbabilityMeasure (Pb E η n)
  clt : ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ → Tendsto (fun k => E.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
    TendstoInDistribution (fun k ω => WithLp.toLp 2 (T (φ k) ω)) atTop id (fun k => Pb E η (φ k)) (multivariateGaussian 0 Γ⁻¹)
  attains : AttainsAt E T η
  se : ∀ ηs ∈ H, SECov_57f E T ηs η

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- An expansion `T_n = Γ_n⁻¹Z_n(η*) + o_P(1)` at some `η* ∈ H` gives efficiency under every `P_{ϑ₀,η}`. -/
theorem efficient_of_expand_58f (h : LkFull_57e C R V U 𝒰 H H₁) {ηe : N} (hηe : ηe ∈ H)
    {T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ} (hTm : ∀ n, Measurable (T n)) (hT : ExpandsUnder C.toExper T ηe ηe)
    {η : N} (hη : η ∈ H) : Efficient_58f C.toExper H T η := by
  obtain ⟨-, ⟨-, hI0⟩, hc, h5, hF⟩ := thm_lk_main_paper_57e h.all.loc
  have hC := (hF U 𝒰 H H₁ h).1
  have hatt := ((h5 ηe (hC ηe hηe) η (hC η hη)).2 T hT).2
  have hP : ∀ n u, IsProbabilityMeasure (C.toExper.P n u η) := fun n u =>
    (CovData.isCovExper_toExper C).isProbabilityMeasure_all n u η
  have hP0 : ∀ n, IsProbabilityMeasure (Pb C.toExper η n) := fun n => hP n 0
  have hclt : ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
      Tendsto (fun k => C.toExper.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
      TendstoInDistribution (fun k ω => WithLp.toLp 2 (T (φ k) ω)) atTop id (fun k => Pb C.toExper η (φ k))
        (multivariateGaussian 0 Γ⁻¹) := fun φ Γ hφ hΓ hpd =>
    law_of_attains_57f (X := C.toExper) (hatt hP (fun n => (hTm n).aemeasurable) φ Γ hφ hΓ hpd)
  refine ⟨hP0, hclt, hatt, fun ηs hηs => ?_⟩
  exact secov_of_57f (X := C.toExper) (fun n => (CovData.info_posSemidef C n _).isHermitian) h.all.loc.eig
    (hc η (hC η hη)).1 ((hc ηs (hC ηs hηs)).2.2.2.2.2.2.2.2.2) hclt

/-- **`thm:efficiency`, all sentences, under (R1)-(R6)** (`LkFull_57e`: (F1) = R1, (F2) = R2, (F3), (F5) = R3, (F4), (E) = R4, (N), (B) = R5,
(P), (K) = R6), `Δ_n = diag(I_n)^{-1/2}` included in the local coordinates of `C`.

* "suppose `Γ_n` converges": not needed; every subsequence has a further one along which `Γ_n(η) → Γ ≻ 0` (first conjunct).
* (a): the local asymptotic minimax bound for every estimator and every bowl-shaped loss (`LamMinimaxAt`), the convolution theorem, and the
  bound for the mean squared error of every combination `aᵀϑ̂`; at every value `η ∈ H` of the nuisance.
* (b): the one-step estimator from any pilot with `Δ_n⁻¹(ϑ̃-ϑ₀) = O_P(1)`, nuisance fixed at any `η* ∈ H`, information `I_n(ϑ̃,η*)` or any
  consistent substitute; `eq:clt`, attainment, standard errors and coverage under every `P_{ϑ₀,η}` (`Efficient_58f`).
* (c): the maximum likelihood estimator over `U_n × H₁`, `H₁ = {η*}` or `H` or any `H₁` allowed in (P): the same.
* (c), unknown mean `M_nξ`: REML and profile maximisers: `Δ_n⁻¹(ϑ̂-ϑ₀) = Γ_n⁻¹Z_n + o_P(1)` and `eq:clt`, for every `ξ`. -/
theorem thm_efficiency_abstract_58f (h : LkFull_57e C R V U 𝒰 H H₁) :
    let E := C.toExper
    (∀ η ∈ H, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ ∧
      Tendsto (fun k => E.Γ (ψ (φ k)) η) atTop (𝓝 Γ) ∧ Γ.PosDef) ∧
    -- (a)
    (∀ η ∈ H, LamMinimaxAt E η ∧ ConvSub_56b E η ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ → Tendsto (fun k => E.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
        ∀ T : ∀ k, EuclideanSpace ℝ (Fin (m (φ k))) → Fin q → ℝ, (∀ k, AEMeasurable (T k) (E.P (φ k) 0 η)) → ∀ a : Fin q → ℝ,
          ENNReal.ofReal (a ⬝ᵥ Γ⁻¹ *ᵥ a) ≤ ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
            liminf (fun k => I.sup fun v => ∫⁻ ω, ENNReal.ofReal ((a ⬝ᵥ (T k ω - v.ofLp)) ^ 2) ∂(E.P (φ k) v.ofLp η)) atTop) ∧
    -- (b)
    (∀ ηs ∈ H, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
      (ExpandsUnder E (oneStepEst E.sc (fun n ω => E.I n (T n ω) ηs) T ηs) E.η₀ E.η₀) ∧
      ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
        (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) ηs i j)) →
        (∀ n, Measurable (oneStepEst E.sc Ihat T ηs n)) → ∀ η ∈ H, Efficient_58f E H (oneStepEst E.sc Ihat T ηs) η) ∧
    -- (c), maximum likelihood
    (∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel E.L (Pb E E.η₀) U H₁ S →
      ExpandsUnder E (fun n ω => (S n ω).1) E.η₀ E.η₀ ∧
      ((∀ n, Measurable fun ω => (S n ω).1) → ∀ η ∈ H, Efficient_58f E H (fun n ω => (S n ω).1) η)) ∧
    -- (c), unknown mean
    ∀ (r₀ : ℕ) (D : MeanData m q N r₀), D.C = C → ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel G (fun n => D.Pξ n ξ) U H₁ S →
        ConvP (fun n => D.Pξ n ξ) (fun n y => ‖(S n y).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ (y - D.meanVec n ξ)‖) ∧
        ((∀ n, Measurable fun y => (S n y).1) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
          Tendsto (fun k => E.Γ (φ k) E.η₀) atTop (𝓝 Γ) →
          TendstoInDistribution (fun k y => WithLp.toLp 2 ((S (φ k) y).1)) atTop id (fun k => D.Pξ (φ k) ξ)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro E
  have hη0 : C.η₀ ∈ H := h.all.sets.2.2.2.2.2.2.1
  obtain ⟨-, -, hc, h5, hF⟩ := thm_lk_main_paper_57e h.all.loc
  obtain ⟨hC, d1, -, -, -, he⟩ := hF U 𝒰 H H₁ h
  have hP : ∀ (η : N) n u, IsProbabilityMeasure (E.P n u η) := fun η n u =>
    (CovData.isCovExper_toExper C).isProbabilityMeasure_all n u η
  have hLam : ∀ η ∈ H, LamMinimaxAt E η ∧ ConvSub_56b E η := fun η hη => (RvL2.lk_main_bounds h.all.loc).2 η (hC η hη)
  refine ⟨fun η hη ψ hψ => ?_, fun η hη => ⟨(hLam η hη).1, (hLam η hη).2, fun φ Γ hφ hΓ hpd T hTm a =>
    (hLam η hη).1.mse (hP η) hφ hΓ hpd T hTm a⟩, fun ηs hηs T hT => ⟨?_, fun Ihat hI hm η hη => ?_⟩, fun S hS => ?_, ?_⟩
  · obtain ⟨c, K, hc0, hev⟩ := h.all.loc.eig
    exact exists_subseq_posDef_of_eigBdd_near (Γ := fun k => E.Γ (ψ k) E.η₀) (Γ' := fun k => E.Γ (ψ k) η)
      (fun n => (CovData.info_posSemidef C _ _).isHermitian) ⟨c, K, hc0, hψ.tendsto_atTop.eventually hev⟩
      (fun i j => ((hc η (hC η hη)).1 i j).comp hψ.tendsto_atTop)
  · exact (h5 ηs (hC ηs hηs) C.η₀ (hC _ hη0)).1 T hT _ fun i j => by
      intro ε hε
      have e : ∀ n, {ω | ε ≤ |E.I n (T n ω) ηs i j - E.I n (T n ω) ηs i j|} = ∅ := fun n =>
        Set.eq_empty_of_forall_notMem fun ω (hω : ε ≤ |E.I n (T n ω) ηs i j - E.I n (T n ω) ηs i j|) => by
          have e0 := sub_self (E.I n (T n ω) ηs i j)
          rw [e0, abs_zero] at hω; exact absurd hω (not_le.2 hε)
      refine tendsto_const_nhds.congr fun n => ?_
      exact ((congrArg (Pb E E.η₀ n) (e n)).trans measure_empty).symm
  · exact efficient_of_expand_58f h hη0 hm ((h5 ηs (hC ηs hηs) C.η₀ (hC _ hη0)).1 T hT Ihat hI) hη
  · have h1 : ExpandsUnder E (fun n ω => (S n ω).1) E.η₀ E.η₀ :=
      d1 _ (GaussianLean.Skeleton.LK.dAdm_zero U H) S (by simpa using hS)
    exact ⟨h1, fun hm η hη => efficient_of_expand_58f h hη0 hm h1 hη⟩
  · rintro r₀ D rfl ξ G hG S hS
    have h1 := (he r₀ D rfl ξ).1 G hG S hS
    exact ⟨h1, fun hm => MeanData.law_of_expand_51t D (fun T hT => ((h5 _ (hC _ hη0) _ (hC _ hη0)).2 T hT).2)
      h.all.loc.eig ξ h1 hm⟩

end MLEJets.Bridge
