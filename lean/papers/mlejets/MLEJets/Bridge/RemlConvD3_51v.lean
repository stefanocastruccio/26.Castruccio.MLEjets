import MLEJets.Bridge.FarURemlL2_51u

/-!
# REML / profile likelihood from (d3) and the far chaos bound of the contrast data

`MeanData.reml_conv_of_l2` and `far_U_c_l2` derive (d3) (`lkSupMatWithin_l2`) and the Hilbert–Schmidt far bound
(`lkTailHS_l2`) of the contrast data from bounded envelopes (`BddOn`, `RegEnv`), which fail for the quasi-uniform
family with unknown smoothness (logarithmic score envelopes). Here those two facts are inputs:

* `MeanData.reml_conv_of_d3`: REML and profile maximisers over `Uₙ × H₁`, every `ξ`, from (d3) of the contrast
  experiment on `H₁`, `TailHSBody` of the contrast data, the KL bound of the contrasts, `lem:remlfin`, `EigBdd`,
  contiguity at `η₁ ∈ H₁`, admissibility of `Dpr`;
* `MeanData.far_U_c_d3`: `thm:far-U`(c) with that near-region input.

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.DeriveSup MLEJets.HSAnalysis MLEJets.FarBlocks
open AsymptoticStats (UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MeanData

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N] {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀)

/-- **REML and profile likelihood from (d3) and the Hilbert–Schmidt far bound of the contrast data**: the argument of
`reml_conv_of_l2` with its two derived intermediate facts taken as inputs (no bounded-envelope conditions `BddOn`,
`RegEnv`; these are where `reml_conv_of_l2` uses them). -/
theorem reml_conv_of_d3
    {U : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U n) (hsub : H₁ ⊆ H)
    (hd3A : UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁)
    (htail : TailHSBody (contrCov D.C D.A D.A_inj) U H₁)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov D.C D.A D.A_inj).klM n u η)
    (hop : MLEJets.RemlFin.RemlOpCond D.C) (hEig : EigBdd (fun n => D.C.toExper.Γ n D.C.toExper.η₀))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n):
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) U H₁ S →
        ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
            D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω)‖) := by
  set X := D.C.toExper with hXdef
  have hX : IsCovExper X D.C := D.C.isCovExper_toExper
  set CA := contrCov D.C D.A D.A_inj with hCA
  have hXA : IsCovExper CA.toExper CA := CA.isCovExper_toExper
  have hmeas : ∀ n, AEMeasurable (D.contr n) (D.Pξ n 0) := fun n =>
    (D.contr n).continuous.measurable.aemeasurable
  have hlaw : (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀)) =
      fun n => (D.Pξ n 0).map (D.contr n) := funext fun n => (D.law_contrast n 0).symm
  have hd3 : UnifQuadApproxOn (fun n => D.Pξ n 0) (fun n u η y => D.LA n u η y - D.LA n 0 η y)
      (fun n y => D.contrastCov.score n D.contrastCov.η₀ (D.contr n y))
      (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁ := by
    have h := hd3A
    rw [hlaw] at h
    exact h.comp_of_map hmeas
  -- the information and the score (`lem:remlfin`)
  have hinfo := D.hinfo_of_opCond hX hop
  have hscore := D.hscore0_of_opCond hX hop
  have hZA : AsymptoticStats.BddP (fun n => D.Pξ n 0)
      (fun n y => ‖D.contrastCov.score n D.contrastCov.η₀ (D.contr n y)‖) := by
    have hEigA := eigBdd_of_tendsto_sub hEig hinfo
    obtain ⟨c, K, _, hev⟩ := hEigA
    have h := bddP_score_of_cov (X := D.contrastCov.toExper) D.contrastCov.isCovExper_toExper (K := K)
      (hev.mono fun n hn x => (hn x).2)
    have h' : AsymptoticStats.BddP (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n w => ‖D.contrastCov.score n D.contrastCov.η₀ w‖) := h
    rw [hlaw] at h'
    exact h'.comp_of_map hmeas
  -- the far bound of the contrast data
  have h0U : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n :=
    (hUball 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  -- the expansion at `ξ = 0` for `LA + D'`, `D'` admissible
  have key : ∀ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H → ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => D.LA n u η ω + D' n u η) (fun n => D.Pξ n 0) U H₁ S →
      ConvP (fun n => D.Pξ n 0) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
    intro D' hD' S hS
    have hrate := D.hrate_of_contrBounds hsub h0U hη₁ hcf hklA htail 0 hD' hS
    exact expand_of_contrast (Z := fun n ω => X.Z n X.η₀ ω) X.η₀ hsub hUball hD' hS hd3 hZA hrate
      (Eventually.of_forall fun n => D.info_symm n) hEig hinfo hscore
  -- REML and profile at `ξ = 0`
  have key0 : ∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel G (fun n => D.Pξ n 0) U H₁ S →
      ConvP (fun n => D.Pξ n 0) (fun n ω => ‖(S n ω).1 - (X.Γ n X.η₀)⁻¹ *ᵥ X.Z n X.η₀ ω‖) := by
    intro G hG S hS
    rcases hG with rfl | hG
    · exact key _ (dAdm_zero U H) S (by simpa using hS)
    · rw [Set.mem_singleton_iff] at hG
      subst hG
      obtain ⟨D', hD', hev⟩ := hdadm
      refine key D' hD' S ?_
      unfold MaxSel at hS ⊢
      refine hS.congr' ?_
      filter_upwards [hev] with n hn
      simp only [hn, D.Lpr_eq]
  -- every `ξ`, by translation
  intro ξ G hG S hS
  replace hS : MaxSel G (fun n => D.Pξ n ξ) U H₁ S := hS
  replace hG : G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)) := hG
  have hS' : MaxSel G (fun n => D.Pξ n 0) U H₁ (fun n Y => S n (D.shift n ξ Y)) := by
    refine hS.congr fun n => ?_
    simp only
    rw [D.Pξ_eq_map n ξ, MeasurableEquiv.map_apply]
    congr 1
    ext Y
    simp only [mem_ofPred_eq, mem_preimage]
    have e : (fun u η => G n u η (D.shift n ξ Y)) = fun u η => G n u η Y :=
      funext fun u => funext fun η => D.crit_shift hG n u η ξ Y
    rw [e]
  have hc := key0 G hG _ hS'
  refine D.convP_of_zero (fun n Y => ?_) hc
  show ‖_ - _ *ᵥ X.Z n X.η₀ (D.shift n ξ Y - D.meanVec n ξ)‖ = ‖_ - _ *ᵥ X.Z n X.η₀ Y‖
  rw [shift_apply, add_sub_cancel_left]

/-- **`thm:far-U`(c) with (U1) as (d3) + far Hilbert–Schmidt bound + KL of the contrasts** (as `far_U_c_l2`). -/
theorem far_U_c_d3
    {U Unear : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}
    (hUball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ Unear n) (hsubH : H₁ ⊆ H)
    (hd3A : UnifQuadApproxOn (fun n => multivariateGaussian 0 (D.contrastCov.Sig n 0 D.contrastCov.η₀))
        (fun n u η w => D.contrastCov.logLik n u η w - D.contrastCov.logLik n 0 η w)
        (fun n => D.contrastCov.score n D.contrastCov.η₀) (fun n => D.contrastCov.info n D.contrastCov.η₀) H₁)
    (htail : TailHSBody (contrCov D.C D.A D.A_inj) Unear H₁)
    (hklA : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ Unear n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ (contrCov D.C D.A D.A_inj).klM n u η)
    (hop : MLEJets.RemlFin.RemlOpCond D.C) (hEig : EigBdd (fun n => D.C.toExper.Γ n D.C.toExper.η₀))
    {η₁ : N} (hη₁ : η₁ ∈ H₁) (hcf : Contig (Pb D.C.toExper η₁) (Pb D.C.toExper D.C.toExper.η₀))
    (hdadm : ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' Unear H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n)
    (hsub : ∀ n, Unear n ⊆ U n)
    {A : ℕ → Set ((Fin q → ℝ) × N)} (hA : ∀ n, (U n \ Unear n) ×ˢ H₁ ⊆ A n) {κ a b : ℕ → ℝ}
    (hD : Tendsto (fun n => farDensProb D.contrastCov n (A n) (κ n / 2)) atTop (𝓝 0))
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n ≤ b n)
    (heig : ∀ n, ∀ θ ∈ A n, ∀ x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n θ.1 θ.2 *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (heig0 : ∀ n x, a n * (x ⬝ᵥ x) ≤ x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ∧
      x ⬝ᵥ D.C.Sig n 0 D.C.η₀ *ᵥ x ≤ b n * (x ⬝ᵥ x))
    (hκ : Tendsto (fun n => κ n / 2 - (r₀ / 2) * Real.log (b n / a n)) atTop atTop) :
    ∀ ξ : Fin r₀ → ℝ,
      ∀ G ∈ ({D.meanExt.LA, D.meanExt.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N,
        MaxSel G (fun n => D.meanExt.Pξ n ξ) U H₁ S →
        ConvP (fun n => D.meanExt.Pξ n ξ)
          (fun n ω => ‖(S n ω).1 - (D.C.toExper.Γ n D.C.toExper.η₀)⁻¹ *ᵥ
            D.C.toExper.Z n D.C.toExper.η₀ (D.meanExt.noise n ξ ω)‖) := by
  intro ξ G hG S hS
  have hnear := D.reml_conv_of_d3 hUball hsubH hd3A htail hklA hop hEig hη₁ hcf hdadm
  have hlog : ∀ n, 0 ≤ (r₀ / 2 : ℝ) * Real.log (b n / a n) := fun n =>
    mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (ha n)).2 (hab n)))
  have hfarA : ∀ M : ℝ, Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ D.LA n u η y})
      atTop (𝓝 0) := by
    intro M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hκ.eventually_ge_atTop M] with n hn
    refine le_trans (measure_mono ?_) (D.pξ_far_LA_le n ξ (A n) (κ n / 2))
    rintro y ⟨u, hu, η, hη, hL⟩
    exact ⟨(u, η), hA n (Set.mk_mem_prod hu hη), by simp only; linarith [hlog n]⟩
  have hfarP : ∀ M : ℝ, Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ U n \ Unear n, ∃ η ∈ H₁, -M ≤ D.Lpr n u η y})
      atTop (𝓝 0) := by
    intro M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hκ.eventually_ge_atTop M] with n hn
    refine le_trans (measure_mono ?_) (D.pξ_far_LA_le n ξ (A n) (κ n / 2))
    rintro y ⟨u, hu, η, hη, hL⟩
    have hθ := hA n (Set.mk_mem_prod hu hη)
    have hDb := (abs_le.1 (D.abs_Dpr_le_of_eig n u η (ha n) (hab n) (heig n (u, η) hθ) (heig0 n))).2
    rw [D.Lpr_eq] at hL
    exact ⟨(u, η), hθ, by simp only; linarith⟩
  have hx₀ : ∀ᶠ n in atTop, ((0 : Fin q → ℝ), η₁).1 ∈ Unear n := by
    filter_upwards [hUball 0] with n hn
    exact hn (Metric.mem_closedBall_self le_rfl)
  have hfeasA := D.bddBelowP_LA_of_contig ξ hcf
  have hfeasP : BddBelowP (fun n => D.Pξ n ξ) (fun n y => D.Lpr n 0 η₁ y) := by
    obtain ⟨D', hD', hev⟩ := hdadm
    obtain ⟨CD, hCD⟩ := hD'.1
    intro ε hε
    obtain ⟨M, hM⟩ := hfeasA ε hε
    refine ⟨M + CD, ?_⟩
    filter_upwards [hM, hx₀, hev] with n hn hn0 hn'
    refine le_trans (measure_mono fun y hy => ?_) hn
    simp only [mem_ofPred_eq] at hy ⊢
    rw [D.Lpr_eq] at hy
    have hb := (abs_le.1 (hCD n 0 hn0 η₁ (hsubH hη₁))).1
    rw [hn'] at hb
    linarith
  replace hS : MaxSel G (fun n => D.Pξ n ξ) U H₁ S := hS
  have hin : Tendsto (fun n => D.Pξ n ξ {ω | (S n ω).1 ∉ Unear n}) atTop (𝓝 0) := by
    rcases hG with rfl | hG
    · exact localize ((0 : Fin q → ℝ), η₁) hx₀ hη₁ hsub hfarA hfeasA hS
    · rw [mem_singleton_iff] at hG
      subst hG
      exact localize ((0 : Fin q → ℝ), η₁) hx₀ hη₁ hsub hfarP hfeasP hS
  exact hnear ξ G hG S (hS.restrict hsub hin)

end MeanData

end MLEJets.MeanE
