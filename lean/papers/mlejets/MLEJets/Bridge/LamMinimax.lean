import MLEJets.Bridge.ComposeLikThm
import AsymptoticStats.LAMAeMeasurable

/-!
# The local asymptotic minimax bound for **every** estimator, in the skeleton's experiments

`LamAt` (`MLEJets.Skeleton.Tools`) is the Hájek–Le Cam *convolution* theorem: it bounds the limit risk of **regular**
estimators only. The paper's efficiency statements (`thm:efficiency`: "the worst-case mean squared error (or any similar
risk) of any combination of jet-term estimators is asymptotically at least that given by the inverse Fisher
information"; `thm:genlan`: "no estimator does better than the bound") are the local asymptotic **minimax** theorem,
which bounds the worst-case risk of *every* estimator. This file states it for the skeleton's experiments and derives
it, through the proved local asymptotic minimax theorem `AsymptoticStats.lamStatement_holds`, along the same route as
`LamAt`:

* `LamMinimaxAt X η`: along every strictly monotone `φ` with `Γ_{φ k}(η) → Γ ≻ 0`, for every estimator sequence
  `T_k` of the local parameter (local coordinates `Δ⁻¹(ϑ̂ - ϑ₀)`, `P_{φ k,0,η}`-a.e. measurable) and every bowl-shaped
  lower semicontinuous loss `ℓ`, `∫ℓ dN(0,Γ⁻¹) ≤ sup_{I finite} liminf_k max_{h ∈ I} E_{φ k,h,η} ℓ(T_k - h)`;
* `LamMinimaxAt.mse`: its squared-error form for every linear combination `aᵀϑ̂` (`thm:efficiency` wording): the
  worst-case asymptotic MSE of `aᵀT_k` is at least `aᵀΓ⁻¹a`;
* `lamMinimaxAt_of_gaussian` (whitened Gaussian experiments; hypotheses those of `localMinimaxConv_of_gaussian`),
  `lamMinimaxAt_of_experMap`, `lamMinimaxAt_rebase_iff` (transport), `lamMinimaxAt_of_cov` (at any `η`, from the
  `η`-whitened (H1)–(H3)), `lamMinimaxAt_η₀_of_cov` (`GaussCond0`), `lamMinimaxAt_of_nuisCondEigen` (at `η`, from
  `NuisCondEigen`).

The subsequence form is the paper's: the local experiments converge along subsequences on which `Γₙ` converges
(`Γₙ` has eigenvalues in `[c,C]`, `EigBdd`), and the bound `Γ⁻¹` is the limit of `Γₙ⁻¹` there.

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean WithLp
open AsymptoticStats (gRem IsBowlShaped)
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

variable {q : ℕ} {N : Type*}

section Def

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]

/-- **Local asymptotic minimax bound at `(ϑ₀,η)` along subsequences, for every estimator** (`thm:lk-main`(a),
minimax form; van der Vaart Thm 8.11): provided the laws `P_{u,η}` are probability measures, along every strictly
monotone `φ` with `Γ_{φ k}(η) → Γ ≻ 0`, every estimator sequence `T_k` of the local parameter (local coordinates,
`P_{φ k,0,η}`-a.e. measurable; *no regularity*) and every bowl-shaped lower semicontinuous loss `ℓ`:
`∫ ℓ dN(0,Γ⁻¹) ≤ sup_{I finite} liminf_k max_{h ∈ I} ∫ ℓ(T_k - h) dP_{φ k,h,η}`. -/
def LamMinimaxAt (X : Exper Ω q N) (η : N) : Prop :=
  ∀ (_hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), StrictMono φ →
    Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ) → Γ.PosDef →
    ∀ T : ∀ k, Ω (φ k) → Fin q → ℝ, (∀ k, AEMeasurable (T k) (X.P (φ k) 0 η)) →
    ∀ ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
      ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
        ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
          liminf (fun k => I.sup fun h => ∫⁻ ω, ℓ (toLp 2 (T k ω) - h) ∂(X.P (φ k) h.ofLp η)) atTop

/-- **Squared-error form** (`thm:efficiency`: "the worst-case mean squared error of any combination of jet-term
estimators is asymptotically at least that given by the inverse Fisher information"): under `LamMinimaxAt X η`, along
`φ` with `Γ_{φ k}(η) → Γ ≻ 0`, for every a.e.-measurable `T_k` and every `a`,
`aᵀΓ⁻¹a ≤ sup_{I finite} liminf_k max_{h ∈ I} E_{φ k,h,η} (aᵀ(T_k - h))²`. -/
theorem LamMinimaxAt.mse {X : Exper Ω q N} {η : N} (hL : LamMinimaxAt X η)
    (hP : ∀ n u, IsProbabilityMeasure (X.P n u η)) {φ : ℕ → ℕ} {Γ : Matrix (Fin q) (Fin q) ℝ} (hφ : StrictMono φ)
    (hΓ : Tendsto (fun k => X.Γ (φ k) η) atTop (𝓝 Γ)) (hpd : Γ.PosDef)
    (T : ∀ k, Ω (φ k) → Fin q → ℝ) (hT : ∀ k, AEMeasurable (T k) (X.P (φ k) 0 η)) (a : Fin q → ℝ) :
    ENNReal.ofReal (a ⬝ᵥ Γ⁻¹ *ᵥ a) ≤
      ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
        liminf (fun k => I.sup fun h => ∫⁻ ω, ENNReal.ofReal ((a ⬝ᵥ (T k ω - h.ofLp)) ^ 2) ∂(X.P (φ k) h.ofLp η))
          atTop := by
  have h := hL hP φ Γ hφ hΓ hpd T hT _ (AsymptoticStats.isBowlShaped_inner_sq (toLp 2 a))
    (AsymptoticStats.lowerSemicontinuous_inner_sq (toLp 2 a))
  rw [AsymptoticStats.lintegral_inner_sq_multivariateGaussian hpd.inv.posSemidef (toLp 2 a)] at h
  have heq : ∀ k ω (h' : EuclideanSpace ℝ (Fin q)),
      ⟪(toLp 2 a : EuclideanSpace ℝ (Fin q)), toLp 2 (T k ω) - h'⟫ = a ⬝ᵥ (T k ω - h'.ofLp) := by
    intro k ω h'
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp only [heq] at h
  exact h

end Def

/-! ### Transport and rebasing -/

section Transport

variable {Ω β : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (β n)]

/-- `LamMinimaxAt` is invariant under rebasing (it does not involve `L`). -/
theorem lamMinimaxAt_rebase_iff (X : Exper Ω q N) (η : N) : LamMinimaxAt (rebase X) η ↔ LamMinimaxAt X η :=
  Iff.rfl

/-- **The minimax bound transfers back from the image experiment** under measurable equivalences `gₙ`: an estimator
`Tₙ` of `X` gives the estimator `Tₙ ∘ gₙ⁻¹` of `experMap X g`, with the same risks. -/
theorem lamMinimaxAt_of_experMap (X : Exper Ω q N) (g : ∀ n, Ω n ≃ᵐ β n) {η : N}
    (h : LamMinimaxAt (experMap X g) η) : LamMinimaxAt X η := by
  intro hP φ Γ hφ hΓ hpd T hT ℓ hℓ hlsc
  have hP' : ∀ n u, IsProbabilityMeasure ((X.P n u η).map (g n)) := fun n u =>
    inferInstance
  have hT' : ∀ k, AEMeasurable (fun y => T k ((g (φ k)).symm y)) ((X.P (φ k) 0 η).map (g (φ k))) := fun k => by
    rw [aemeasurable_map_equiv_iff]
    simpa [Function.comp_def] using hT k
  have H := h hP' φ Γ hφ hΓ hpd (fun k y => T k ((g (φ k)).symm y)) hT' ℓ hℓ hlsc
  refine H.trans_eq ?_
  congr 1; funext I; congr 1; funext k; congr 1; funext v
  show ∫⁻ y, ℓ (toLp 2 (T k ((g (φ k)).symm y)) - v) ∂((X.P (φ k) v.ofLp η).map (g (φ k))) = _
  rw [lintegral_map_equiv]
  simp

end Transport

/-! ### Gaussian experiments -/

section Gaussian

variable {m : ℕ → ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N}
  {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **The minimax bound for whitened Gaussian experiments**: under (H1)–(H3), `‖D n a‖ → 0` and `I + E n u ≻ 0`
(the hypotheses of `lamAt_of_gaussian`), `LamMinimaxAt X X.η₀`: one application of the proved local asymptotic
minimax theorem (`lam_of_aemeasurable`) along each subsequence, with `hQP`, `hΛ`, LAN and `Δ ⇒ N(0,Γ)` from
`MLEJets.GaussianEfficiency`. -/
theorem lamMinimaxAt_of_gaussian (hX : IsGaussianExper X E D)
    (h1 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) → Tendsto (fun n => ‖E n (u n)‖) atTop (𝓝 0))
    (h2 : ∀ u : ℕ → Fin q → ℝ, (∃ T, ∀ n, ‖u n‖ ≤ T) →
      Tendsto (fun n => (gRem E D n (u n) * gRem E D n (u n)).trace) atTop (𝓝 0))
    (hC : ∃ C, ∀ n a, (D n a * D n a).trace ≤ C)
    (hnorm : ∀ a, Tendsto (fun n => ‖D n a‖) atTop (𝓝 0)) (hpos : ∀ n u, (1 + E n u).PosDef) :
    LamMinimaxAt X X.η₀ := by
  intro hP φ Γ hφ hΓ hpd T hT ℓ hℓ hlsc
  exact AsymptoticStats.lam_of_aemeasurable (Ω := fun k => EuclideanSpace ℝ (Fin (m (φ k))))
    (fun k => X.P (φ k) 0 X.η₀) (fun h k => X.P (φ k) h.ofLp X.η₀)
    (fun k z => toLp 2 (X.Z (φ k) X.η₀ z)) (fun h k => X.L (φ k) h.ofLp X.η₀) hpd
    (fun h k => hX.absolutelyContinuous (hpos (φ k) h.ofLp))
    (fun h k => hX.rnDeriv_eq_exp (hpos (φ k) h.ofLp))
    (fun h => hX.convP_lan_comp h1 h2 hC hφ hΓ h)
    (hX.tendstoInDistribution_score_comp hC hnorm hφ hΓ) (fun k z => toLp 2 (T k z))
    (fun k => (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin q => ℝ)).measurable.comp_aemeasurable (hT k)) ℓ hℓ hlsc

end Gaussian

/-! ### The Gaussian experiment of covariance data -/

section Cov

variable {m : ℕ → ℕ} {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {C : CovData m q N}

/-- The laws of the Gaussian experiment of covariance data are probability measures (at every `η`). -/
lemma IsCovExper.isProbabilityMeasure_all (hX : IsCovExper X C) (n : ℕ) (u : Fin q → ℝ) (η : N) :
    IsProbabilityMeasure (X.P n u η) := by
  rw [hX.P_eq]; infer_instance

/-- **Minimax bound at `(ϑ₀,η)`** for the Gaussian experiment of `C`, from (H1)–(H3) and `‖D'ₙₐ‖ → 0` for the
`η`-whitened perturbations (`lamMinimaxAt_of_gaussian` for `whitenedAt X C η`, transported back; as `lamAt_of_cov`). -/
theorem lamMinimaxAt_of_cov (hX : IsCovExper X C) {η : N}
    (hlan : LANCond (fun n u => C.Ew n η u) (fun n a => C.Dw n η a))
    (hlind : ∀ a, Tendsto (fun n => ‖C.Dw n η a‖) atTop (𝓝 0)) : LamMinimaxAt X η := by
  have h := lamMinimaxAt_of_gaussian (hX.isGaussianExper_whitenedAt η) hlan.h1 hlan.h2 hlan.h3 hlind
    (fun n u => C.posDef_one_add_Ew n η u)
  exact lamMinimaxAt_of_experMap { X with η₀ := η } (fun n => C.gEquivAt n η)
    ((lamMinimaxAt_rebase_iff _ η).1 h)

/-- **Minimax bound at the truth** under `GaussCond0` (as `lamAt_η₀_of_cov`). -/
theorem lamMinimaxAt_η₀_of_cov (hX : IsCovExper X C) (h0 : GaussCond0 C) : LamMinimaxAt X X.η₀ := by
  have hlan := h0.lan
  have hlind := h0.hnorm
  rw [← hX.η₀_eq] at hlan hlind
  exact lamMinimaxAt_of_cov hX hlan hlind

/-- **Minimax bound at a nuisance value `η`** from `NuisCondEigen C η` (the conditions used for `thm:lk-main`(c)). -/
theorem lamMinimaxAt_of_nuisCondEigen (hX : IsCovExper X C) {η : N} (hη : NuisCondEigen C η) :
    LamMinimaxAt X η :=
  lamMinimaxAt_of_cov hX hη.lan hη.hlind

end Cov

end MLEJets.Bridge
