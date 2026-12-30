import MLEJets.Bridge.BvmProper_52h
import MLEJets.Bridge.P1OneStepMeas
import MLEJets.Bridge.FlatPriorReml_52d

/-!
# continuity of the likelihood ratio on compact sets (for properness of the posterior)

* `CovData.continuousOn_logLik`: if `(u,η) ↦ Σₙ(u,η)` is continuous on a set `A`, so is `(u,η) ↦ Lₙ(u,η)(y)`;
  `MeanData.continuousOn_LA`: the same for the restricted log-likelihood (`Σᴬ = AᵀΣA`).
* `P1ScoreFamily.ell_lip`: `|ℓ(θ,η) - ℓ(θ',η')| ≤ C_ℓ‖η-η'‖ + qC_ℓ‖θ-θ'‖` on `U × H'` (mean value theorem);
  `P1ScoreFamily.continuousOn_Sig_joint`: `(u,η) ↦ Σₙ(u,η)` is continuous on `{p3Loc u ∈ U} × H'` (dominated
  convergence with the bound `f_{θ,η} ≤ e^{K_r}f₀`, `ratio_bd`).
* `P1ScoreFamily.isCompact_locImage`: with `Δₙ > 0` and `Θ` compact, the local set `Δₙ⁻¹(Θ - ϑ₀)` lies in a compact
  set mapped into `Θ` (it is that set).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.Skeleton.LK GaussianLean.Density

set_option linter.unusedSectionVars false
set_option linter.deprecated false

section Cov

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [TopologicalSpace N]

/-- **Continuity of the log-likelihood ratio in `(u,η)`** on any set where `Σₙ(u,η)` is continuous. -/
theorem CovData.continuousOn_logLik (C : CovData m q N) {n : ℕ} {A : Set ((Fin q → ℝ) × N)}
    (hS : ContinuousOn (fun z : (Fin q → ℝ) × N => C.Sig n z.1 z.2) A) (y : EuclideanSpace ℝ (Fin (m n))) :
    ContinuousOn (fun z : (Fin q → ℝ) × N => C.logLik n z.1 z.2 y) A := by
  rw [continuousOn_iff_continuous_restrict] at hS ⊢
  replace hS : Continuous fun b : A => C.Sig n b.1.1 b.1.2 := hS
  have h1 := continuous_pdf (β := A) (S := fun b => C.Sig n b.1.1 b.1.2) hS (fun b => C.Sig_pd n _ _)
  have h2 : Continuous fun b : A => ((b, y) : A × EuclideanSpace ℝ (Fin (m n))) :=
    continuous_id.prodMk continuous_const
  have h1' := h1.comp h2
  have hpos : ∀ (S : Matrix (Fin (m n)) (Fin (m n)) ℝ), S.PosDef → 0 < mvGaussianPDFReal S y :=
    fun S hS => by
      unfold mvGaussianPDFReal
      exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hS.det_pos _)) (Real.exp_pos _)
  have : Continuous fun b : A => Real.log (mvGaussianPDFReal (C.Sig n b.1.1 b.1.2) y /
      mvGaussianPDFReal (C.Sig n 0 C.η₀) y) :=
    (h1'.div_const _).log fun b => (div_pos (hpos _ (C.Sig_pd n _ _)) (hpos _ (C.Sig_pd n 0 C.η₀))).ne'
  refine this.congr fun b => ?_
  simp only [Set.restrict_apply, CovData.logLik]

/-- **Continuity of the restricted log-likelihood ratio** in `(u,η)` where `Σₙ(u,η)` is continuous. -/
theorem _root_.MLEJets.MeanE.MeanData.continuousOn_LA {r₀ : ℕ} (D : MLEJets.MeanE.MeanData m q N r₀) {n : ℕ}
    {A : Set ((Fin q → ℝ) × N)} (hS : ContinuousOn (fun z : (Fin q → ℝ) × N => D.C.Sig n z.1 z.2) A)
    (y : EuclideanSpace ℝ (Fin (m n))) :
    ContinuousOn (fun z : (Fin q → ℝ) × N => D.LA n z.1 z.2 y) A := by
  have hA : ContinuousOn (fun z : (Fin q → ℝ) × N => D.contrastCov.Sig n z.1 z.2) A := by
    show ContinuousOn (fun z : (Fin q → ℝ) × N => (D.A n)ᵀ * D.C.Sig n z.1 z.2 * D.A n) A
    have hc : Continuous fun M : Matrix (Fin (m n)) (Fin (m n)) ℝ => (D.A n)ᵀ * M * D.A n :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hc.comp_continuousOn hS
  exact D.contrastCov.continuousOn_logLik hA (D.contr n y)

end Cov

section Family

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}

namespace P1ScoreFamily

variable (P : P1ScoreFamily q N d)

/-- **Lipschitz bound of `ℓ` on `U × H'`** (mean value theorem in `η` at fixed `θ ∈ U`, then in `θ` at `η' ∈ H'`). -/
lemma ell_lip {θ θ' : Fin q → ℝ} (hθ : θ ∈ P.U) (hθ' : θ' ∈ P.U) {η η' : N} (hη : η ∈ P.H') (hη' : η' ∈ P.H')
    (ω : EuclideanSpace ℝ (Fin d)) :
    |P.ℓ θ η ω - P.ℓ θ' η' ω| ≤ P.Cℓ * ‖η - η'‖ + q * P.Cℓ * ‖θ - θ'‖ := by
  have hA : |P.ℓ θ η ω - P.ℓ θ η' ω| ≤ P.Cℓ * ‖η - η'‖ :=
    GaussianLean.R1.mvt_nuis (fun e => P.ℓ θ e ω) (fun e => P.Dηℓ θ e ω) P.H' P.H'_convex
      (fun e he => (P.dη θ hθ e he ω).hasFDerivWithinAt) P.Cℓ
      (fun e he => (P.bη θ hθ e he ω).trans (by
        simpa using mul_le_mul_of_nonneg_left (wN_le_one (by linarith [P.γ'_gt, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]) ‖ω‖) P.Cℓ_nonneg))
      hη' hη
  have hB : |P.ℓ θ η' ω - P.ℓ θ' η' ω| ≤ q * P.Cℓ * ‖θ - θ'‖ :=
    GaussianLean.R1.mvt_nuis (fun t => P.ℓ t η' ω) (fun t => P.Dℓ t η' ω) P.U P.U_convex
      (fun t _ => (P.d1 t η' ω).hasFDerivWithinAt) (q * P.Cℓ)
      (fun t ht => norm_clm_le_of_single fun a => (P.b1 t ht η' hη' a ω).trans (by
        simpa using mul_le_mul_of_nonneg_left (wN_le_one (P.γ_nonneg a) ‖ω‖) P.Cℓ_nonneg))
      hθ' hθ
  calc |P.ℓ θ η ω - P.ℓ θ' η' ω| ≤ |P.ℓ θ η ω - P.ℓ θ η' ω| + |P.ℓ θ η' ω - P.ℓ θ' η' ω| := by
        rw [← sub_add_sub_cancel _ (P.ℓ θ η' ω)]; exact abs_add_le _ _
    _ ≤ _ := add_le_add hA hB

/-- `(θ,η) ↦ ℓ(θ,η)(ω)` is continuous on `U × H'`. -/
lemma continuousOn_ell (ω : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun z : (Fin q → ℝ) × N => P.ℓ z.1 z.2 ω) (P.U ×ˢ P.H') := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hC : 0 ≤ P.Cℓ := P.Cℓ_nonneg
  set M := P.Cℓ + q * P.Cℓ + 1 with hM
  have hMpos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hMpos, fun z' hz' hd => ?_⟩
  rw [Real.dist_eq]
  have h := P.ell_lip hz'.1 hz.1 hz'.2 hz.2 ω
  have h1 : ‖z'.2 - z.2‖ ≤ dist z' z := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have h2 : ‖z'.1 - z.1‖ ≤ dist z' z := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have h3 : P.Cℓ * ‖z'.2 - z.2‖ + q * P.Cℓ * ‖z'.1 - z.1‖ ≤ M * dist z' z := by
    have hq : 0 ≤ (q : ℝ) * P.Cℓ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hq, dist_nonneg (x := z') (y := z)]
  calc |P.ℓ z'.1 z'.2 ω - P.ℓ z.1 z.2 ω| ≤ M * dist z' z := h.trans h3
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hd hMpos
    _ = ε := by field_simp

/-- **`(u,η) ↦ Σₙ(u,η)` is continuous on `{p3Loc u ∈ U} × H'`** (dominated convergence, `f_{θ,η} ≤ e^{K_r}f₀`). -/
theorem continuousOn_Sig_joint (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (Δ : ℕ → Fin q → ℝ)
    (n : ℕ) :
    ContinuousOn (fun z : (Fin q → ℝ) × N => (P.cov K x Δ).Sig n z.1 z.2)
      {z | p3Loc P.θ0 (Δ n) z.1 ∈ P.U ∧ z.2 ∈ P.H'} := by
  set A := {z : (Fin q → ℝ) × N | p3Loc P.θ0 (Δ n) z.1 ∈ P.U ∧ z.2 ∈ P.H'}
  rw [continuousOn_iff_continuous_restrict]
  have hp : Continuous fun u : Fin q → ℝ => p3Loc P.θ0 (Δ n) u := by unfold p3Loc; fun_prop
  have hw : ∀ ω, Continuous fun b : A => Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) b.1.1) b.1.2 ω) := by
    intro ω
    have hc := P.continuousOn_ell ω
    have hmap : Continuous fun b : A => ((p3Loc P.θ0 (Δ n) b.1.1, b.1.2) : (Fin q → ℝ) × N) :=
      (hp.comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)
    refine Real.continuous_exp.comp ?_
    exact hc.comp_continuous hmap fun b => ⟨b.2.1, b.2.2⟩
  have hint0 : Integrable fun ω : EuclideanSpace ℝ (Fin d) => Real.exp P.Kr * Real.exp (P.ℓ P.θ0 P.η0 ω) :=
    (P.integrable_exp P.θ0 P.η0).const_mul _
  have := continuous_specCov_of_dominated (μ := volume) (β := A) (x n)
    (w := fun b ω => Real.exp (P.ℓ (p3Loc P.θ0 (Δ n) b.1.1) b.1.2 ω))
    (fun b => (Real.measurable_exp.comp (P.meas _ _)).aestronglyMeasurable) hw
    (fun b₀ => ⟨_, hint0, Eventually.of_forall fun b ω => by
      rw [abs_of_pos (Real.exp_pos _)]
      have h := (P.ratio_bd b.2.1 b.2.2 ω).2
      rw [div_le_iff₀ (Real.exp_pos _)] at h
      exact h⟩)
  exact this

/-- With `Δₙ > 0`, the local set `Δₙ⁻¹(Θ - ϑ₀)` is the image of `Θ` under `θ ↦ Δₙ⁻¹(θ - ϑ₀)`; for `Θ` compact it is
compact, and `p3Loc` maps it into `Θ`. -/
theorem locSet_sub_compact {Δ : ℕ → Fin q → ℝ} {n : ℕ} (hΔ : ∀ a, 0 < Δ n a) {Θ : Set (Fin q → ℝ)}
    (hΘc : IsCompact Θ) :
    ∃ Kc : Set (Fin q → ℝ), IsCompact Kc ∧ P.locSet Δ Θ n ⊆ Kc ∧ ∀ u ∈ Kc, p3Loc P.θ0 (Δ n) u ∈ Θ := by
  set g : (Fin q → ℝ) → (Fin q → ℝ) := fun θ a => (θ a - P.θ0 a) / Δ n a with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hpg : ∀ θ, p3Loc P.θ0 (Δ n) (g θ) = θ := by
    intro θ; ext a
    simp only [p3Loc, hg, Pi.add_apply]
    field_simp [(hΔ a).ne']
    ring
  refine ⟨g '' Θ, hΘc.image hgc, fun u hu => ⟨p3Loc P.θ0 (Δ n) u, hu, ?_⟩, ?_⟩
  · ext a
    simp only [p3Loc, hg, Pi.add_apply]
    field_simp [(hΔ a).ne']
    ring
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [hpg]; exact hθ

end P1ScoreFamily

end Family

end MLEJets.Bridge
