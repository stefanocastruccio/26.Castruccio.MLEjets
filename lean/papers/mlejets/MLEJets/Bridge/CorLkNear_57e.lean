import MLEJets.Bridge.ThmLkMainPaper_57e

/-!
# `cor:lk-near` (near region) on a general `L²` representation

`Uₙ = Δ⁻¹(Θ_near - ϑ₀)` satisfies (P) with a convex `𝒰ₙ ⊇ Uₙ⁺`, and all the hypotheses hold on it (`LkFull_57e`);
`U'ₙ ⊇ Uₙ` is the image of `Θ`.

**`cor_lk_near_full_57e`**: 1. (d1)-(d3), (e) and (f) with the maximisation and the posterior restricted to
`Θ_near × H₁`; 2. if every maximiser over `Θ × H₁` lies in `Θ_near × H₁` with probability tending to one, it is
`Γₙ⁻¹Zₙ + o_P(1)`; 3. the condition of 2. follows from `P₀(sup_{(Θ∖Θ_near)×H₁} Lₙ ≥ -M) → 0` for every `M` (the bound of
`prop:far`).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.MeanE
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox LipInProb)
open scoped ENNReal

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
variable {U U' 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N} [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- **`cor:lk-near`** (see the module docstring). -/
theorem cor_lk_near_full_57e (h : LkFull_57e C R V U 𝒰 H H₁) (hU : ∀ n, U n ⊆ U' n) :
    let E := C.toExper
    -- 1. the near region
    (-- (d1)
    (∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => E.L n u η ω + D n u η) (Pb E E.η₀) U H₁ S →
      ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
    -- (d2)
    (∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      Pb E E.η₀ n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H, E.L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε) ∧
    -- (d3)
    (UnifQuadApproxOn (Pb E E.η₀) (fun n u η ω => E.L n u η ω - E.L n 0 η ω)
        (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) H ∧
      LipInProb (Pb E E.η₀) (fun n η ω => E.L n 0 η ω) H ∧
      ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, Pb E E.η₀ n {ω | ∃ η ∈ H, M < |E.L n 0 η ω|} ≤ ε) ∧
    -- (f), full likelihood
    (((∀ᶠ n in atTop, IsCompact (U n)) →
        BvMLik' (Pb E E.η₀) E.L (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) U H₁) ∧
      BvMAt E U H₁ ∧
      (∀ (U' : ℕ → Set (Fin q → ℝ)) (t logdet : ℕ → ℝ), (∀ n, U n ⊆ U' n) →
        Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -t n ≤ E.L n u η ω}) atTop (𝓝 0) →
        Tendsto (fun n => t n + logdet n) atTop atTop →
        (∀ n, MeasurableSet (U' n)) → (∀ n, MeasurableSet (U n)) →
        (∃ K : ℝ, ∀ᶠ n in atTop, volume (U' n) ≤ ENNReal.ofReal (K * Real.exp (-logdet n))) → BvMAtTV E U' H₁)) ∧
    -- (e) and (f), restricted likelihood
    ∀ (r₀ : ℕ) (D : MeanData m q N r₀), D.C = C → ∀ ξ : Fin r₀ → ℝ,
      let ZN := fun n (y : EuclideanSpace ℝ (Fin (m n))) => E.Z n E.η₀ (y - D.meanVec n ξ)
      (∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
        ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel G (fun n => D.Pξ n ξ) U H₁ S →
          ConvP (fun n => D.Pξ n ξ) (fun n y => ‖(S n y).1 - (E.Γ n E.η₀)⁻¹ *ᵥ ZN n y‖)) ∧
      (∀ n, (D.Pξ n ξ).map (ZN n) = (Pb E E.η₀ n).map (E.Z n E.η₀)) ∧
      ((∀ᶠ n in atTop, IsCompact (U n)) → BvMLik' (fun n => D.Pξ n ξ) D.LA ZN (fun n => E.Γ n E.η₀) U H₁) ∧
      BvMLik (fun n => D.Pξ n ξ) D.LA ZN (fun n => E.Γ n E.η₀) U H₁ ∧
      (∀ (U' : ℕ → Set (Fin q → ℝ)) (t logdet : ℕ → ℝ), (∀ n, U n ⊆ U' n) →
        Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -t n ≤ D.LA n u η y}) atTop (𝓝 0) →
        Tendsto (fun n => t n + logdet n) atTop atTop →
        (∀ n, MeasurableSet (U' n)) → (∀ n, MeasurableSet (U n)) →
        (∃ K : ℝ, ∀ᶠ n in atTop, volume (U' n) ≤ ENNReal.ofReal (K * Real.exp (-logdet n))) →
          BvMLikTV (fun n => D.Pξ n ξ) D.LA ZN (fun n => E.Γ n E.η₀) U' H₁) ∧
      D.LFlat = D.LA) ∧
    -- 2. maximisers over `Θ × H₁`
    (∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel E.L (Pb E E.η₀) U' H₁ S →
      Tendsto (fun n => Pb E E.η₀ n {ω | (S n ω).1 ∉ U n}) atTop (𝓝 0) →
        ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) ∧
    -- 3. the far-region bound puts every maximiser in the near region
    ((∀ M : ℝ, Tendsto (fun n => Pb E E.η₀ n {ω | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -M ≤ E.L n u η ω}) atTop (𝓝 0)) →
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel E.L (Pb E E.η₀) U' H₁ S →
        Tendsto (fun n => Pb E E.η₀ n {ω | (S n ω).1 ∉ U n}) atTop (𝓝 0) ∧
        ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) := by
  intro E
  have hmain := ((thm_lk_main_paper_57e h.all.loc).2.2.2.2 U 𝒰 H H₁ h).2
  have h2 := cor_lk_near_paper_57e h hU
  refine ⟨hmain, h2, fun hfar S hS => ?_⟩
  have hin : Tendsto (fun n => Pb E E.η₀ n {ω | (S n ω).1 ∉ U n}) atTop (𝓝 0) := by
    have hs := h.all.sets
    obtain ⟨η₁, hη₁⟩ := hs.2.2.2.2.2.2.2.2.2.2
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨M, hM⟩ := hmain.2.2.1.2.2 (ε / 3) h3
    filter_upwards [hM, (hfar M).eventually (gt_mem_nhds h3), hS.eventually (gt_mem_nhds h3), hs.2.2.1 0]
      with n b1 b2 b3 b4
    have h0 : (0 : Fin q → ℝ) ∈ U' n := hU n (b4 (Metric.mem_closedBall_self le_rfl))
    rw [← ENNReal.add_thirds ε]
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add b1 b2.le)) b3.le))
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_exists, not_and, not_lt, not_le] at hcon
    obtain ⟨⟨c1, c2⟩, hSu, hSη, hmax⟩ := hcon
    have e1 := c2 _ ⟨hSu, hω⟩ _ hSη
    have e2 := hmax 0 h0 η₁ hη₁
    have e3 := (abs_le.1 (c1 η₁ (hs.2.2.2.2.2.2.2.2.1 hη₁))).1
    simp only at e2
    linarith
  exact ⟨hin, h2 S hS hin⟩

end MLEJets.Bridge
#print axioms MLEJets.Bridge.cor_lk_near_full_57e
