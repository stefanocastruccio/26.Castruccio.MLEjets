import MLEJets.Bridge.P3RemlNuisL2
import MLEJets.Bridge.MeanDprL2

/-!
# Part 3, `cor:reml` / `prop:reml`, **profile ML** on grids with a nuisance (known smoothness, no noise)

The REML part is `P3FoldModelABH.P3_thm_grid_reml_paper_H` (`P3RemlNuisL2.lean`). The profile likelihood is
`Lpr = LA + Dpr` (`MeanE.MeanData.Lpr_eq`, Harville), with the deterministic correction
`Dprₙ(u,η) = ½(log det XᵀΣₙ(u,η)⁻¹X - log det XᵀΣₙ(0,η₀)⁻¹X)`, which is admissible (`DAdm`) for large `n`
(`MeanE.MeanData.dAdm_Dpr_ev_l2`). Here:

* `MeanE.expand_euclid_D` (general): `expand_euclid` for `Lik + D'`, `D'` admissible (`expand_of_contrast`).
* `covPath_inputs_of_far_D` (general): `covPath_inputs_of_far` for asymptotic maximizers of `Lik + D'`, `D'` bounded
  on `Uₙ × H₁` (feasibility and far region shifted by the bound).
* `p3Reml_inputs_l2_D`, `P3_prof_expand_l2_H` (general P3 `L²` route): the REML inputs and the expansion for the
  maximisers of `Lreml + D'`, and for the profile criterion `p3Lpr` (via `dAdm_Dpr_ev_l2`).
* `P3FoldModelAB.P3_thm_prof_of_NJHg`, `P3FoldModelABH.P3_thm_prof_H`, `P3FoldModelABH.P3_thm_grid_prof_paper_H`
  and **`MaternGrid.MaternParams.matern_grid_prof`**: profile ML on the grid (counterparts of the REML statements).

No `sorry`, no `axiom`.
-/

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open AsymptoticStats (quadCrit UnifQuadApproxOn matCLM)
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.MeanE

variable {q r : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- **`expand_euclid` for a perturbed criterion `Lik + D'`**, `D'` admissible on `Uₙ × H` (`H₁ ⊆ H`): asymptotic
maximizers of `Lik + D'` with (d3) for `Lik`, `Zᴬ = O_P(1)`, `ûₙ = O_P(1)`, `Γᴬ - Γ → 0`, `Zᴬ - Z = o_P(1)`, `EigBdd Γ`
satisfy `ûₙ - Γₙ⁻¹Zₙ → 0` in `μ`-measure. -/
theorem expand_euclid_D (μ : Measure Ω) (η₀ : EuclideanSpace ℝ (Fin r)) {U : ℕ → Set (EuclideanSpace ℝ (Fin q))}
    {H H₁ : Set (EuclideanSpace ℝ (Fin r))} (hH₁ : H₁ ⊆ H)
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {D' : ℕ → (Fin q → ℝ) → EuclideanSpace ℝ (Fin r) → ℝ}
    (hD : DAdm D' (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) H)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω + D' n u.ofLp η ≤ Lik n (uh n ω) (eh n ω) ω + D' n (uh n ω).ofLp (eh n ω))})
      atTop (𝓝 0))
    {ZA Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {ΓA Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
    (hd3 : UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
      (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n 0 η ω) (fun n ω => (ZA n ω).ofLp) ΓA H₁)
    (hZA : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(ZA n ω).ofLp‖))
    (hrate : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(uh n ω).ofLp‖))
    (hsymmA : ∀ᶠ n in atTop, (ΓA n).IsSymm) (hEig : EigBdd Γ)
    (hΓ : ∀ i j, Tendsto (fun n => ΓA n i j - Γ n i j) atTop (𝓝 0))
    (hZ : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(ZA n ω - Z n ω).ofLp‖)) :
    TendstoInMeasure μ (fun n ω => uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)) atTop 0 := by
  set U' : ℕ → Set (Fin q → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ U n}
  have hU' : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : Fin q → ℝ) T ⊆ U' n := by
    intro T
    filter_upwards [hU (q * T)] with n hn u hu
    refine hn (mem_closedBall_zero_iff.2 ((norm_le_card_mul_norm_ofLp _).trans ?_))
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hu) (Nat.cast_nonneg q)
  have hS : MaxSel (Ω := fun _ => Ω) (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω + D' n u η)
      (fun _ => μ) U' H₁ (fun n ω => ((uh n ω).ofLp, eh n ω)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω ⟨?_, h.2.1, fun u hu η hη => ?_⟩
    · show WithLp.toLp 2 (uh n ω).ofLp ∈ U n
      simpa using h.1
    · have := h.2.2 (WithLp.toLp 2 u) hu η hη
      simpa using this
  have hd3' : UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
      (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n (WithLp.toLp 2 0) η ω)
      (fun n ω => (ZA n ω).ofLp) ΓA H₁ := by simpa using hd3
  have hZ' : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ)
      (fun n ω => ‖(ZA n ω).ofLp - (Z n ω).ofLp‖) := by simpa using hZ
  have h1 := expand_of_contrast (Ω := fun _ => Ω) η₀ (H := H) hH₁ hU' hD hS hd3' hZA hrate
    hsymmA hEig hΓ hZ'
  have h2 : AsymptoticStats.ConvP (Ω := fun _ => Ω) (fun _ => μ)
      (fun n ω => ‖uh n ω - toEuclideanCLM (𝕜 := ℝ) (Γ n)⁻¹ (Z n ω)‖) := by
    refine (AsymptoticStats.ConvP.const_mul (show AsymptoticStats.ConvP (Ω := fun _ => Ω) _ _ from h1)
      (q : ℝ)).of_abs_le fun n ω => ?_
    rw [abs_norm, abs_of_nonneg (by positivity)]
    refine (norm_le_card_mul_norm_ofLp _).trans (le_of_eq ?_)
    simp
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simpa using h2 ε hε

end MLEJets.MeanE

namespace MLEJets.Bridge

section CoreD

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ → ℕ} {q r : ℕ}

/-- **`covPath_inputs_of_far` for asymptotic maximizers of `Lik + D'`**, `D'` deterministic and bounded by `Cd` on
`Uₙ × H₁` (the bound shifts the feasibility level and the far-region level of `bddP_of_maxSel_far`). -/
theorem covPath_inputs_of_far_D (C : CovData m q (EuclideanSpace ℝ (Fin r))) (μ : Measure Ω)
    (y : ∀ n, Ω → EuclideanSpace ℝ (Fin (m n))) (hy : ∀ n, AEMeasurable (y n) μ)
    (hlaw : ∀ n, μ.map (y n) = multivariateGaussian 0 (C.Sig n 0 C.η₀))
    {U : ℕ → Set (EuclideanSpace ℝ (Fin q))} {H₁ : Set (EuclideanSpace ℝ (Fin r))}
    (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    {Lik : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) → Ω → ℝ}
    (hpath : ∀ n, ∀ᵐ ω ∂μ, ∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω))
    {Z : ℕ → Ω → EuclideanSpace ℝ (Fin q)} (hZ : ∀ n, ∀ᵐ ω ∂μ, (Z n ω).ofLp = C.score n C.η₀ (y n ω))
    {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ} (hΓ : ∀ n, Γ n = C.info n C.η₀) (hEig : EigBdd Γ)
    {uh : ℕ → Ω → EuclideanSpace ℝ (Fin q)} {eh : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    {D' : ℕ → (Fin q → ℝ) → EuclideanSpace ℝ (Fin r) → ℝ} {Cd : ℝ}
    (hDb : ∀ n, ∀ u ∈ U n, ∀ η ∈ H₁, |D' n u.ofLp η| ≤ Cd)
    (hmax : Tendsto (fun n => μ {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H₁ ∧
      ∀ u ∈ U n, ∀ η ∈ H₁, Lik n u η ω + D' n u.ofLp η ≤
        Lik n (uh n ω) (eh n ω) ω + D' n (uh n ω).ofLp (eh n ω))}) atTop (𝓝 0))
    (hd3E : UnifQuadApproxOn (Pb C.toExper C.toExper.η₀)
      (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) H₁)
    {c C₀ : ℝ} (hc : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H₁, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η)
    (hfarE : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}, T < ‖u‖ ∧
        ∃ η ∈ H₁, c' * ‖u‖ ^ 2 ≤ |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
          (C.chaosMat n u η).trace)|} ≤ ε)
    {η₁ : EuclideanSpace ℝ (Fin r)} (hη₁ : η₁ ∈ H₁)
    (hcontig : Contig (fun n => multivariateGaussian 0 (C.Sig n 0 η₁))
      (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))) :
    UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
        (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n 0 η ω) (fun n ω => (Z n ω).ofLp) Γ H₁ ∧
      AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(Z n ω).ofLp‖) ∧
      AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(uh n ω).ofLp‖) := by
  set X := C.toExper with hXdef
  have hX : IsCovExper X C := C.isCovExper_toExper
  have hmapP : ∀ n, μ.map (y n) = Pb X X.η₀ n := hlaw
  -- the good set of `ω`
  have hgood : ∀ n, ∀ᵐ ω ∂μ, (∀ u, ∀ η ∈ H₁, Lik n u η ω = C.logLik n u.ofLp η (y n ω)) ∧
      (Z n ω).ofLp = C.score n C.η₀ (y n ω) := fun n => (hpath n).and (hZ n)
  -- (d3) on `Ω`
  have hd3 : UnifQuadApproxOn (Ω := fun _ => Ω) (fun _ => μ)
      (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω - Lik n 0 η ω) (fun n ω => (Z n ω).ofLp) Γ H₁ := by
    have hE := hd3E
    intro T ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hE T ε hε) (fun _ => zero_le)
      fun n => ?_
    rw [← hmapP n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    obtain ⟨u, hu, η, hη, hle⟩ := hs
    refine ⟨u, hu, η, hη, ?_⟩
    simp only at hle
    rw [hω.1 _ η hη, hω.1 _ η hη, hω.2, hΓ n] at hle
    simpa [hXdef, CovData.toExper] using hle
  -- the score is `O_P(1)`
  have hZA : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(Z n ω).ofLp‖) := by
    have hEig' : EigBdd (fun n => X.Γ n X.η₀) := by
      have : (fun n => X.Γ n X.η₀) = Γ := funext fun n => (hΓ n).symm
      rw [this]; exact hEig
    obtain ⟨c', K, _, hev⟩ := hEig'
    have hB := bddP_score_of_cov_p23 hX (hev.mono fun n hn x => (hn x).2)
    intro ε hε
    obtain ⟨M, hM⟩ := hB ε hε
    refine ⟨M, hM.mono fun n hn => le_trans ?_ hn⟩
    rw [← hmapP n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    simp only [mem_ofPred_eq, hω.2] at hs ⊢
    exact hs
  -- the rate
  set U' : ℕ → Set (Fin q → ℝ) := fun n => {u | WithLp.toLp 2 u ∈ U n} with hU'
  have hS : MaxSel (Ω := fun _ => Ω) (fun n u η ω => Lik n (WithLp.toLp 2 u) η ω + D' n u η) (fun _ => μ) U' H₁
      (fun n ω => ((uh n ω).ofLp, eh n ω)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
      fun n => measure_mono fun ω hω h => hω ⟨?_, h.2.1, fun u hu η hη => ?_⟩
    · show WithLp.toLp 2 (uh n ω).ofLp ∈ U n
      simpa using h.1
    · have := h.2.2 (WithLp.toLp 2 u) hu η hη
      simpa using this
  have h0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U' n := by
    filter_upwards [hU 0] with n hn
    exact hn (by simp)
  have hfeas : BddBelowP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => Lik n (WithLp.toLp 2 0) η₁ ω) := by
    have hE : BddBelowP (Pb X X.η₀) (fun n y => X.L n 0 η₁ y) :=
      bddBelowP_of_contig hcontig (pb_logLik_lt_le hX η₁)
    intro ε hε
    obtain ⟨M, hM⟩ := hE ε hε
    refine ⟨M, hM.mono fun n hn => le_trans ?_ hn⟩
    rw [← hmapP n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    simp only [mem_ofPred_eq, WithLp.toLp_zero, hω.1 0 η₁ hη₁] at hs ⊢
    simpa [hXdef, CovData.toExper] using hs
  have hfar : ∀ (M : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
      μ {ω | ∃ u ∈ U' n, T < ‖u‖ ∧ ∃ η ∈ H₁, -M ≤ Lik n (WithLp.toLp 2 u) η ω} ≤ ε := by
    intro M ε hε
    obtain ⟨T, hT⟩ := hfarE (half_pos hc) hε
    refine ⟨max T (Real.sqrt (2 * (M + C₀) / c)), ?_⟩
    filter_upwards [hT, hkl] with n hn hkn
    refine le_trans ?_ hn
    rw [← hlaw n]
    refine measure_le_map_of_ae (hy n) ((hgood n).mono fun ω hω hs => ?_)
    obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hs
    refine ⟨u, hu, (le_max_left _ _).trans_lt hTu, η, hη, ?_⟩
    have hsq := (le_max_right _ _).trans_lt hTu
    have hu0 : 0 < ‖u‖ := (Real.sqrt_nonneg _).trans_lt hsq
    have hsq' : 2 * (M + C₀) / c < ‖u‖ ^ 2 := (Real.sqrt_lt' hu0).1 hsq
    have hsq'' : 2 * (M + C₀) < c * ‖u‖ ^ 2 := by
      rw [div_lt_iff₀ hc] at hsq'; linarith
    have hL := C.logLik_eq_chaos_sub_kl n u η (y n ω)
    rw [hω.1 _ η hη, WithLp.ofLp_toLp] at hMu
    have hk := hkn _ hu η hη
    rw [WithLp.ofLp_toLp] at hk
    have hnorm : ‖u‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ := by
      simpa using GaussianLean.Skeleton.norm_ofLp_le_P2Vec (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))
    have hnorm2 : ‖u‖ ^ 2 ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  have hDb' : ∀ n, ∀ u ∈ U' n, ∀ η ∈ H₁, |D' n u η| ≤ Cd := fun n u hu η hη => by
    simpa using hDb n (WithLp.toLp 2 u) hu η hη
  have hfeas' : BddBelowP (Ω := fun _ => Ω) (fun _ => μ)
      (fun n ω => Lik n (WithLp.toLp 2 0) η₁ ω + D' n 0 η₁) := by
    intro ε hε
    obtain ⟨M, hM⟩ := hfeas ε hε
    refine ⟨M + Cd, ?_⟩
    filter_upwards [hM, h0] with n hn h0n
    refine le_trans (measure_mono fun ω hω => ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have := (abs_le.1 (hDb' n 0 h0n η₁ hη₁)).1
    linarith
  have hfar' : ∀ (M : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T : ℝ, ∀ᶠ n in atTop,
      μ {ω | ∃ u ∈ U' n, T < ‖u‖ ∧ ∃ η ∈ H₁, -M ≤ Lik n (WithLp.toLp 2 u) η ω + D' n u η} ≤ ε := by
    intro M ε hε
    obtain ⟨T, hT⟩ := hfar (M + Cd) ε hε
    refine ⟨T, hT.mono fun n hn => le_trans (measure_mono fun ω hω => ?_) hn⟩
    obtain ⟨u, hu, hTu, η, hη, hMu⟩ := hω
    refine ⟨u, hu, hTu, η, hη, ?_⟩
    have := (abs_le.1 (hDb' n u hu η hη)).2
    linarith
  have hrate : AsymptoticStats.BddP (Ω := fun _ => Ω) (fun _ => μ) (fun n ω => ‖(uh n ω).ofLp‖) :=
    bddP_of_maxSel_far (Ω := fun _ => Ω) (G := fun n u η ω => Lik n (WithLp.toLp 2 u) η ω + D' n u η)
      (P := fun _ => μ) (U := U') (H₁ := H₁) (S := fun n ω => ((uh n ω).ofLp, eh n ω)) h0 hη₁ hfeas' hfar' hS
  exact ⟨hd3, hZA, hrate⟩

end CoreD

end MLEJets.Bridge

namespace MLEJets.Bridge

section P3RemlD

open Real GaussianLean.Skeleton GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson

variable {q r : ℕ} {k : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {C : CovData M.N q (P3Vec r)} {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
  {nobs : ℕ → ℝ}

/-- **The REML inputs for maximizers of `Lreml + D'`** (`p3Reml_inputs_l2` with `D'` deterministic, bounded on
`Uₙ × H₁`; the rate through `covPath_inputs_of_far_D`). -/
theorem p3Reml_inputs_l2_D (hCv : P3CovLik M C) (hM : P3RepMatchesL2 M nobs C R V) (hA : P3AllMatchesL2 M C R)
    (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R)
    {r₀ : ℕ} (A : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ) (hAinj : ∀ n, Function.Injective (A n).mulVec)
    (hk : ∀ n, k n + r₀ = M.N n) (hLreml : P3RemlPath M C A hAinj)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    {η₁ : P3Vec r} (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov C A hAinj).Sig n 0 M.η0)))
    {D' : ℕ → (Fin q → ℝ) → P3Vec r → ℝ} {Cd : ℝ} (hDpb : ∀ n, ∀ u ∈ U n, ∀ η ∈ H1, |D' n u.ofLp η| ≤ Cd)
    {uh : ℕ → M.Ω → P3Vec q} {eh : ℕ → M.Ω → P3Vec r}
    (hmax : M.IsAsMax (fun n u η ω => M.Lreml n u η ω + D' n u.ofLp η) U H1 uh eh) :
    UnifQuadApproxOn (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n u η ω => M.Lreml n (WithLp.toLp 2 u) η ω - M.Lreml n 0 η ω)
        (fun n ω => (P3RemlScore M C A n ω).ofLp)
        (fun n => MLEJets.RemlFin.contrInfo C A n C.η₀) H1 ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
        (fun n ω => ‖(P3RemlScore M C A n ω).ofLp‖) ∧
      AsymptoticStats.BddP (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0) (fun n ω => ‖(uh n ω).ofLp‖) := by
  set CA := contrCov C A hAinj with hCA
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  -- `EigBdd` of `Γᴬ` (`lem:remlfin`)
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  have hEig : EigBdd (fun n => M.Γn n M.η0) := MLEJets.MeanE.eigBdd_of_euclid hc0 hev
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo C A n C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto C hAinj hk hop i j).congr fun n => by rw [hCv.Γ_eq n]
  have hEigA := MLEJets.MeanE.eigBdd_of_tendsto_sub hEig hΓA
  -- the hypotheses of the full data in `L²` form
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, h2, -, h4, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, hmix, hder⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  -- the compressed representation of the contrast data
  have hQ := contrQ_mul_transpose_l2 C A hAinj hM.whitens hM.η₀_eq
  set Rc := R.contr (contrQ C A hAinj V) hQ with hRc
  have hWc : Rc.WhitensCov CA.Sig (contrW C A hAinj) := L2Rep.whitens_contr C A hAinj hM.whitens hM.η₀_eq hS.intR
  have hηc : Rc.η₀ = CA.η₀ := hM.η₀_eq
  obtain ⟨Cv, hCv'⟩ := hS.chr
  have h2c : Rc.HF2 {Rc.η₀} := R.hF2_contr (hM.hf2 hP.η0_mem h2) hS.loc.2.2
    (hS.reg.2.2.mono fun n hn a => (hn a).1) hS.dm
  have h4c : Rc.HF4 := R.hF4_contr (hM.hf4 h4) hS.reg
  have h5c : Rc.HF5 C₀ d' := R.hF5_contr h5' hreg.1 hCv'
  have hspecc : Rc.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ := R.specOn_contr hS.intR hspec
  have hwc : Rc.HW w := hw
  have hregc : Rc.RegEnv w := hreg
  have hbddc : Rc.BddOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hbdd
  have hN1c : Rc.HN1on w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hN1
  have hEc : Rc.HE (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hE'
  have hC1c : Rc.HC1on (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H := hC1
  have hmixc : Rc.HNmixOn w (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη := hmix
  have hderc : Rc.RegDer (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H Lη := hder
  have hη₀ : CA.η₀ ∈ H := hM.η₀_M ▸ hP.η0_mem
  -- (d3) for the contrast experiment
  obtain ⟨r', L, H₁', Hc, s, M', c', hH₁, hs⟩ := lkSupMatWithin_l2 hWc hηc (contrCov_isDeriv C A hAinj hM.deriv) h2c
    (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball) hP.H_convex
    hP.H_compact hη₀ hP.H1_sub hc₁ hspecc h4c h5c hwc hregc hbddc hN1c hEc hC1c hmixc hderc
  have hd3E := unifQuadApproxOn_of_lkSupMatCondWithin_comp CA.isCovExper_toExper _ (by simp [hCA]) hH₁ hs
  -- (K) at `η₀` for the contrast data, from (K) for the full data by `klPart_compress_ge`
  obtain ⟨cF, CF, hcF, hKF⟩ := p3LkKLMat_of_l2 nobs hM.whitens hM.η₀_eq hM.η₀_M hA calU U H H1 hAll
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  have hC0H : C.η₀ ∈ H := hη₀
  have hK' : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n,
      c * ‖u‖ ^ 2 - CK ≤ CA.klM n u CA.η₀ := by
    refine ⟨cF, CF + r₀ * ((min c₁ 1)⁻¹ + max C₁ 1), hcF, ?_⟩
    filter_upwards [hKF, hspec, hU] with n hKn hspn hUn u hu
    have hfull := hKn (WithLp.toLp 2 u) hu C.η₀ hC0H
    have hS0 := l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)
    have hcmp := klPart_compress_ge (hk n) hS0 (hQ n) hc₁ fun i =>
      ⟨(hspn _ (hUn hu) _ (hM.η₀_eq ▸ hC0H) i).1, (hspn _ (hUn hu) _ (hM.η₀_eq ▸ hC0H) i).2⟩
    have e1 : C.klM n u C.η₀ = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := by
      rw [C.klM_eq_klPart_l2Mat hM.whitens hM.η₀_eq, ← hM.η₀_eq]; rfl
    have e2 : CA.klM n u CA.η₀ = klPart (contrQ C A hAinj V n * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) *
        (contrQ C A hAinj V n)ᵀ) := by
      rw [CA.klM_eq_klPart_l2Mat hWc hηc, ← hηc]
      exact congrArg klPart (R.contr_l2Mat (hS.intR n u R.η₀))
    have h2' : cF * ‖u‖ ^ 2 ≤ cF * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_toLp u) 2) hcF.le
    have hfull' : cF * ‖(WithLp.toLp 2 u : P3Vec q)‖ ^ 2 - CF ≤ C.klM n u C.η₀ := hfull
    rw [e2]
    rw [e1] at hfull'
    linarith
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 hP.H_compact.isBounded
  have hD : ∀ η ∈ H, ‖η - Rc.η₀‖ ≤ Db + ‖Rc.η₀‖ := fun η hη =>
    (norm_sub_le _ _).trans (by linarith [hDb η hη])
  obtain ⟨cL, CL, hcL, hevL⟩ := klM_lower_of_l2 hWc hηc hU hP.H_convex (hηc ▸ hη₀) hD hc₁ hspecc hK' h5c hwc
    hregc hbddc hN1c
  obtain ⟨Kn, hK0, hKu⟩ := exists_sq_norm_toLp_le q
  have hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H1, cL / Kn ^ 2 * ‖u‖ ^ 2 - CL ≤ CA.klM n u.ofLp η :=
    hevL.mono fun n hn v hv η hη =>
      kl_lower_euclid (f := fun u => CA.klM n u η) hcL hK0 hKu (fun u hu => hn u hu η (hP.H1_sub hη)) v hv
  -- the far-region chaos bound
  have ht := lkTailHS_l2 hWc hηc (fun n => convex_toLp_preimage (hP.calU_convex n)) (ball_toLp_preimage hP.calU_ball)
    (hP.U_cubes.mono fun n hn => (cubeHull_toLp_subset_p3 (U n)).trans fun x hx => hn hx)
    hP.H_compact hP.H_convex hη₀ hP.H1_sub hc₁ hspecc h4c h5c hwc hregc hbddc hN1c hEc hC1c
  -- the contrast data on `Ω`
  set y : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (k n)) := fun n ω => matCLM (A n)ᵀ (WithLp.toLp 2 (M.data n ω))
    with hy
  have hdm : ∀ n, AEMeasurable (fun ω => WithLp.toLp 2 (M.data n ω)) (M.QM M.η0) := fun n =>
    (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hCv.data_meas n)
  have hym : ∀ n, AEMeasurable (y n) (M.QM M.η0) := fun n =>
    (matCLM (A n)ᵀ).continuous.measurable.comp_aemeasurable (hdm n)
  have hlaw : ∀ n, (M.QM M.η0).map (y n) = multivariateGaussian 0 (CA.Sig n 0 CA.η₀) := fun n => by
    rw [show y n = matCLM (A n)ᵀ ∘ (fun ω => WithLp.toLp 2 (M.data n ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (matCLM (A n)ᵀ).continuous.measurable.aemeasurable (hdm n),
      hCv.map_data n, AsymptoticStats.map_multivariateGaussian_rect _ _ (C.Sig_pd n 0 C.η₀).posSemidef,
      map_zero, transpose_transpose]
    rfl
  exact covPath_inputs_of_far_D CA (M.QM M.η0) y hym hlaw hP.U_ball (Lik := M.Lreml)
    (fun n => ae_of_all _ fun ω u η _ => hLreml n u η ω) (Z := P3RemlScore M C A)
    (fun n => ae_of_all _ fun ω => rfl) (Γ := fun n => MLEJets.RemlFin.contrInfo C A n C.η₀)
    (fun n => rfl) hEigA hDpb hmax hd3E (by positivity) hkl (fun hc' _ hε => farChaos_of_tailHSBody ht hc' hε) hη₁
    (by rw [← hCv.η₀_eq] at hcontig; exact hcontig)

end P3RemlD

end MLEJets.Bridge

namespace MLEJets.Bridge

section P3Prof

open Real GaussianLean.Skeleton GaussianLean.L2Compression

variable {q r : ℕ} {X : Type*} [MeasurableSpace X] {M : P3Model q r}
  {R : L2Rep q (P3Vec r) M.N X} {V : ∀ n, Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ} {nobs : ℕ → ℝ}

/-- The profile log-likelihood ratio of the P3 data, `Lprₙ(u,η)(ω) = sup_ξ ℓ(u,η,ξ; yₙ(ω)) - sup_ξ ℓ(0,η₀,ξ; yₙ(ω))`,
for the regressors `D.Mx` (`MeanE.MeanData.Lpr`). -/
noncomputable def p3Lpr {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀) :
    ℕ → P3Vec q → P3Vec r → M.Ω → ℝ :=
  fun n u η ω => D.Lpr n u.ofLp η (WithLp.toLp 2 (M.data n ω))

/-- **`thm:lk-main`(e) for the profile likelihood, `L²` route, general `H`, `H₁`**: for regressors/contrasts
`D` over the covariance data `C` with `P3RemlPath`, and envelopes uniformly small, every exact maximiser of the
profile criterion `p3Lpr D` over `Uₙ × H₁` satisfies `ûₙ = Γₙ⁻¹Zₙ(η₀) + o_P(1)` (`Lpr = Lreml + Dpr`, `Dpr`
eventually admissible by `dAdm_Dpr_ev_l2`, rate by `p3Reml_inputs_l2_D`, `expand_euclid_D`). -/
theorem P3_prof_expand_l2_H {r₀ : ℕ} (D : MLEJets.MeanE.MeanData M.N q (P3Vec r) r₀)
    (hCv : P3CovLik M D.C) (hM : P3RepMatchesL2 M nobs D.C R V) (hA : P3AllMatchesL2 M D.C R)
    (hR : P3RegMatchesL2 M R) (hS : L2RemlSide R) (hLreml : P3RemlPath M D.C D.A D.A_inj)
    (hMenv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, R.M n a x ≤ ε)
    {calU U : ℕ → Set (P3Vec q)} {H H1 : Set (P3Vec r)} (hAll : M.AllHyp nobs calU U H H1)
    {η₁ : P3Vec r} (hη₁ : η₁ ∈ H1)
    (hcontig : AsymptoticStats.Contig (fun n => multivariateGaussian 0 ((contrCov D.C D.A D.A_inj).Sig n 0 η₁))
      (fun n => multivariateGaussian 0 ((contrCov D.C D.A D.A_inj).Sig n 0 D.C.η₀)))
    (uh : ℕ → M.Ω → P3Vec q) (eh : ℕ → M.Ω → P3Vec r) (hmax : M.IsMax (p3Lpr D) U H1 uh eh) :
    M.Expand uh M.η0 := by
  have hop := remlOpCond_of_l2 hM.whitens hM.η₀_eq hM.deriv hS.loc hS.reg hS.Mm
  have hΓA : ∀ i j, Tendsto (fun n => MLEJets.RemlFin.contrInfo D.C D.A n D.C.η₀ i j - M.Γn n M.η0 i j)
      atTop (𝓝 0) := fun i j =>
    (MLEJets.RemlFin.contrInfo_sub_tendsto D.C D.A_inj D.card hop i j).congr fun n => by rw [hCv.Γ_eq n]
  -- `Lpr = Lreml + Dpr`
  have hLpr : ∀ n u η ω, p3Lpr D n u η ω = M.Lreml n u η ω + D.Dpr n u.ofLp η := fun n u η ω => by
    rw [p3Lpr, D.Lpr_eq, hLreml]; rfl
  -- `Dpr` eventually admissible
  obtain ⟨hP, ⟨c₁, C₁, hc₁, hF1⟩, -, -, -, h5, hE, hN, -, -⟩ := id hAll
  obtain ⟨w, C₀, d', Lη, h5', hw, hreg, hbdd, hN1, hE', hC1, hmix, hder⟩ := hR.reg calU H h5 hE hN
  have hspec : R.SpecOn (fun n => {u | WithLp.toLp 2 u ∈ calU n}) H c₁ C₁ :=
    hF1.mono fun n hn u hu η hη i =>
      ⟨(hn _ hu η hη).1.trans (hA.specLo_le n u η i), (hA.le_specHi n u η i).trans (hn _ hu η hη).2.1⟩
  have hU : ∀ᶠ n in atTop, (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}) n ⊆
      (fun n => {u : Fin q → ℝ | WithLp.toLp 2 u ∈ calU n}) n :=
    hP.U_cubes.mono fun n hn u hu => hn (subset_p3CubeHull (U n) hu)
  obtain ⟨D', hD', hDev⟩ := D.dAdm_Dpr_ev_l2 hM.whitens hM.η₀_eq hc₁ hspec hE' hbdd hMenv
    (ball_toLp_preimage hP.calU_ball) hU
  obtain ⟨Cd, hCd⟩ := hD'.1
  have hDb : ∀ n, ∀ u ∈ U n, ∀ η ∈ H1, |D' n u.ofLp η| ≤ Cd := fun n u hu η hη =>
    hCd n u.ofLp (by simpa using hu) η (hP.H1_sub hη)
  -- the maximisers of `Lpr` are asymptotic maximisers of `Lreml + D'`
  have hm : M.IsAsMax (fun n u η ω => M.Lreml n u η ω + D' n u.ofLp η) U H1 uh eh := by
    unfold P3Model.IsAsMax
    refine tendsto_nhds_of_eventually_eq (hDev.mono fun n hn => ?_)
    have : {ω | ¬ (uh n ω ∈ U n ∧ eh n ω ∈ H1 ∧ ∀ u ∈ U n, ∀ η ∈ H1,
        M.Lreml n u η ω + D' n u.ofLp η ≤ M.Lreml n (uh n ω) (eh n ω) ω + D' n (uh n ω).ofLp (eh n ω))} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      obtain ⟨h1, h2, h3⟩ := hmax n ω
      refine ⟨h1, h2, fun u hu η hη => ?_⟩
      have := h3 u hu η hη
      rw [hLpr, hLpr] at this
      rw [hn]; exact this
    rw [this, measure_empty]
  obtain ⟨hd3A, hZA, hrateA⟩ := p3Reml_inputs_l2_D hCv hM hA hR hS D.A D.A_inj D.card hLreml hAll hη₁
    (by rw [← hCv.η₀_eq]; exact hcontig) hDb hm
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  exact MLEJets.MeanE.expand_euclid_D (M.QM M.η0) M.η0 hP.H1_sub hAll.1.U_ball hD' hm hd3A hZA hrateA
    (Eventually.of_forall fun n => MLEJets.RemlFin.contrInfo_isSymm D.C D.A n D.C.η₀)
    (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hΓA (hCv.convP_remlScore_sub D.A_inj D.card hop)

end P3Prof

end MLEJets.Bridge

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open AsymptoticStats (matCLM UnifQuadApproxOn)

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Contrasts spanning `{v : Xᵀv = 0}` annihilate the regressors: `AᵀX = 0`. -/
lemma contrasts_transpose_mul_eq_zero {Nn k r₀ : ℕ} (X : Matrix (Fin Nn) (Fin r₀) ℝ) (A : Matrix (Fin Nn) (Fin k) ℝ)
    (hspan : LinearMap.range A.mulVecLin = LinearMap.ker Xᵀ.mulVecLin) : Aᵀ * X = 0 := by
  have hv : ∀ v, (Xᵀ * A) *ᵥ v = 0 := fun v => by
    rw [← mulVec_mulVec]
    have : A *ᵥ v ∈ LinearMap.ker Xᵀ.mulVecLin := hspan ▸ ⟨v, rfl⟩
    exact this
  have h : Xᵀ * A = 0 := by
    ext i j
    have := congrFun (hv (Pi.single j 1)) i
    simpa [mulVec_single] using this
  rw [← transpose_transpose (Aᵀ * X), transpose_mul, transpose_transpose, h, transpose_zero]

/-- The regressors/contrasts data (`MeanE.MeanData`) of `r₀` linearly independent regressors `Xₙ` and contrasts `Aₙ`
spanning `{v : Xₙᵀv = 0}`, `kₙ + r₀ = mₙ`, over covariance data `C`. -/
noncomputable def meanDataOfSpan {m k : ℕ → ℕ} {N : Type*} {r₀ : ℕ} (C : CovData m q N)
    (X : ∀ n, Matrix (Fin (m n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (A n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = m n) :
    MLEJets.MeanE.MeanData m q N r₀ where
  C := C
  k := k
  Mx := X
  A := A
  AM n := contrasts_transpose_mul_eq_zero (X n) (A n) (hspan n)
  A_inj n := contrasts_injective (X n) (hX n) (A n) (hspan n) (hk n)
  M_inj := hX
  card := hk

/-- The envelopes of `l2RepN` are uniformly small (`Mₐ ≤ |C_s|Δ_aa`, `m_γ ≤ 1`). -/
lemma P3FoldModelAB.l2RepN_M_small {M : P3FoldModelAB q r d} (Cs : ℝ)
    (hΔ : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, M.Δ n a ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a x, (M.l2RepN Cs).M n a x ≤ ε := by
  intro ε hε
  have hC : 0 < |Cs| + 1 := by positivity
  filter_upwards [eventually_all.2 fun a => hΔ a (ε / (|Cs| + 1)) (div_pos hε hC)] with n hn a x
  show Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) ≤ ε
  have h1 := mEnv_le_one (h := M.h n) (M.hAB.γ_nonneg a) (WithLp.ofLp x.1)
  have h0 := mEnv_nonneg (M.h n) (M.γ a) (WithLp.ofLp x.1)
  have hΔ0 := (M.Δ_pos n a).le
  have e1 : M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1) ≤ ε / (|Cs| + 1) :=
    (mul_le_of_le_one_right hΔ0 h1).trans (hn a)
  have e2 : 0 ≤ M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1) := mul_nonneg hΔ0 h0
  calc Cs * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1))
      ≤ |Cs| * (M.Δ n a * mEnv (M.h n) (M.γ a) (WithLp.ofLp x.1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) e2
    _ ≤ (|Cs| + 1) * (ε / (|Cs| + 1)) :=
        mul_le_mul (by linarith) e1 e2 hC.le
    _ = ε := by field_simp

namespace P3FoldModelAB

open P3FoldModelAB (InBox)

variable {M : P3FoldModelAB q r d} {H H' : Set (P3Vec r)} {γ' CN : ℝ}
  {g : P3Vec q × P3Vec r → (Fin d → ℝ) → ℝ} {gd : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`cor:reml` (profile ML part) on grids with a nuisance, product-space realization, model of `P3AssNJHg`**:
the hypotheses of `P3_thm_reml_of_NJHg`. With `D` the regressors/contrasts over the model's covariance data: the profile
log-likelihood ratio `Lpr` (`sup_ξ` of the Gaussian log-likelihood with mean `Xₙξ`) is unchanged by a mean `Xₙξ`, and
every exact maximiser `(uh, eh)` of it over `Uₙ × H₁` (`H₁ ⊆ H` closed nonempty) satisfies
`uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)` under `P₀` and, when measurable, `uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_prof_of_NJHg (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
    (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → (ϑ, M.η0) ∈ M.Θ')
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : P3AssNJHg M M.Uθ H H' γ' CN g gd dηfJ dηdJ) (hHv : Convex ℝ H) (hHi : (interior H).Nonempty)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H (max (max M'.CbAB 1) (M'.KN CN)) A')
    let Dm := meanDataOfSpan M'.toFoldCov.toCovData.toCovData X hX Ac hspan hk
    (∀ n (u : Fin q → ℝ) η (y : EuclideanSpace ℝ (Fin (M.N n))) (ξ : Fin r₀ → ℝ),
      Dm.Lpr n u η (WithLp.toLp 2 (X n *ᵥ ξ) + y) = Dm.Lpr n u η y) ∧
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax (p3Lpr (M := P) Dm) (M'.boxU lo hi) H1 uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' A' P Dm
  have hAinj : ∀ n, Function.Injective (Ac n).mulVec := fun n =>
    contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n)
  refine ⟨fun n u η y ξ => Dm.Lpr_add_mean n u η ξ y, ?_⟩
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H A') hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJHg M' M'.Uθ H H' γ' CN g gd dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H A').withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H A') _ d _ _ H
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_HG (M := M') hJ' hB hCs A' hP.calU_ball hΔs
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_HG (M := M') hJ' hB hCs A'
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem_G hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H Cs A') { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H A').withL2Spec (M'.l2RepN Cs))
      (M'.l2RepN Cs) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H Cs A')
  have hS := l2RepN_remlSide (M := M') hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hΔs hLM
  intro uh eh hmax
  obtain ⟨η₁, hη₁⟩ := hH1n
  have hcf := contig_l2AtomsH_HG (M := M') hJ' hHv Cs A' h5 hNh (hH1 hη₁)
  have hexp := P3_prof_expand_l2_H (M := P) Dm hc.covLik
    (l2RepN_repMatchesL2H (M := M') hLM (A'.withL2Spec (M'.l2RepN Cs)) M'.Uθ H nobs)
    (l2RepN_allMatchesL2Hg hJ' hHv hHi Cs A')
    (l2RepN_regMatchesL2Hg hJ' hHv hHi hB hCs hCsN (A'.withL2Spec (M'.l2RepN Cs)))
    hS (fun _ _ _ _ => rfl) (l2RepN_M_small Cs hΔs) hAll hη₁ (contrContig_of_p3Contig _ Ac hAinj hcf) uh eh hmax
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

end P3FoldModelAB

end MLEJets.Bridge

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.L2Compression GaussianLean.TaperGrid GaussianLean.Poisson GaussianLean.Skeleton.LK
open AsymptoticStats (matCLM UnifQuadApproxOn)

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
namespace P3FoldModelABH

open P3FoldModelAB (InBox)

variable {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- **`cor:reml` (profile ML part) on grids with a nuisance, product-space realization, the paper's assumptions**
(those of `P3_thm_reml_H`): `P3_thm_prof_of_NJHg` through `toAB`. -/
theorem P3_thm_prof_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    let Dm := meanDataOfSpan M'.toFoldCov.toCovData.toCovData X hX Ac hspan hk
    (∀ n (u : Fin q → ℝ) η (y : EuclideanSpace ℝ (Fin (M.N n))) (ξ : Fin r₀ → ℝ),
      Dm.Lpr n u η (WithLp.toLp 2 (X n *ᵥ ξ) + y) = Dm.Lpr n u η y) ∧
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax (p3Lpr (M := P) Dm) (M'.boxU lo hi) H1 uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  have hAssD' : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.toAB.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.toAB.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2 := by
    obtain ⟨c, C, hc, hev⟩ := hAssD
    refine ⟨c, C, hc, hev.mono fun n hn u hu => ?_⟩
    rw [M.toAB_fθ (p := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0) M.η0_mem,
      M.toAB_fθ (p := (M.ϑ0, M.η0)) M.η0_mem]
    exact hn u hu
  exact P3FoldModelAB.P3_thm_prof_of_NJHg (M := M.toAB) hq hN A (toAB_assBC2 hB) hd
    (M.toAB_convex hJ.U_convex) hDm hDd hDd0 hDf hgrid (toAB_B2 hB2) (toAB_even heven) hlo hhi
    (fun ϑ h => hΘ ϑ h) hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD' hJ.toG hHv hHi hH1 hH1c hH1n X hX Ac hspan hk

/-- **`cor:reml` / `prop:reml` (profile ML part, known smoothness, no noise) on grids with a nuisance, the paper's
assumptions** (profile counterpart of `P3_thm_grid_reml_paper_H`, same hypotheses). With `Dm` the regressors/contrasts
over the model's covariance data:
0. The profile log-likelihood ratio `Lpr` (`sup_ξ` over the mean `Xₙξ`) is unchanged by a mean `Xₙξ`.
1. For every `η* ∈ H`, every maximiser `uh` of `Lpr` over `Uₙ × {η*}` computed from the grid data satisfies, for every
   `η ∈ H`, `uh = Γₙ⁻¹Zₙ(η) + o_P(1)` under `P_{ϑ₀,η}` and, when measurable, `⇒ N(0,Γ⁻¹)`.
2. Every joint maximiser over `Uₙ × H` satisfies the same under `P₀`, and, if computed from the grid data, under
   every `P_{ϑ₀,η}`, `η ∈ H`. -/
theorem P3_thm_grid_prof_paper_H (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2H)
    (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hAssD : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q,
      InBox lo hi ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0).1 →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).pt n u M.η0)) ω /
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) (hHi : (interior M.H).Nonempty)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (M.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (M.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = M.N n) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
    let Dm := meanDataOfSpan M'.toFoldCov.toCovData.toCovData X hX Ac hspan hk
    (∀ n (u : Fin q → ℝ) η (y : EuclideanSpace ℝ (Fin (M.N n))) (ξ : Fin r₀ → ℝ),
      Dm.Lpr n u η (WithLp.toLp 2 (X n *ᵥ ξ) + y) = Dm.Lpr n u η y) ∧
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax (p3Lpr (M := P) Dm) (M'.boxU lo hi) {ηs} uh eh →
      M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
    (∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax (p3Lpr (M := P) Dm) (M'.boxU lo hi) M.H uh eh →
      (P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)))) := by
  intro M' A' P Dm
  obtain ⟨hΓn, ⟨K, hK⟩, hH⟩ := P3FoldModelABH.nuis_transfer_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0
    hγd hC1 hnoise nobs hC2 hΓ hJ (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN CN)) A')
  have tr : ∀ uh : ℕ → P.Ω → P3Vec q, P.Expand uh P.η0 → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, P.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (P.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM η) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
    intro uh hexp0 hs η hη
    obtain ⟨hc, hZ, hclt⟩ := hH η hη
    have hexp : P.Expand uh η := M'.toFoldCov.toCovData.expand_transfer_stat _ hc.2 hZ hK hs hexp0
    exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩
  have R := fun (H1 : Set (P3Vec r)) (hH1 : H1 ⊆ M.H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty) =>
    P3_thm_prof_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise nobs hC2 hΓ hAssD
      hJ hHv hHi hH1 hH1c hH1n X hX Ac hspan hk
  refine ⟨(R M.H le_rfl hJ.H_compact.isClosed ⟨_, M.η0_mem⟩).1, fun ηs hηs uh eh hmax hs => ?_,
    fun uh eh hmax => ?_⟩
  · have h1 := (R {ηs} (by simpa using hηs) isClosed_singleton (Set.singleton_nonempty ηs)).2 uh eh hmax
    exact tr uh h1.1 hs
  · have h1 := (R M.H le_rfl hJ.H_compact.isClosed ⟨_, M.η0_mem⟩).2 uh eh hmax
    exact ⟨h1, fun hs => tr uh h1.1 hs⟩

end P3FoldModelABH

namespace MaternGrid.MaternParams

variable (P : MaternParams d)

/-- **`cor:reml` / `prop:reml` (profile ML part, known `ν`, no noise) on the Matérn grid model (`1 ≤ d ≤ 3`)**:
`P3_thm_grid_prof_paper_H` with every hypothesis on `f` derived (as in `matern_grid_reml`; `Γ = 1`). The profile
likelihood does not see a mean `Xₙξ`; with the range fixed at any `α* ∈ H` or maximised jointly over `H`, the profile
ML estimator of `ϑ = log(C_νφ)` on the box satisfies the efficient expansion and `ûₙ ⇒ N(0,1)` (under every true
range `α ∈ H` for statistics of the grid data). Kept: the design, the box, the regressors/contrasts. -/
theorem matern_grid_prof (hd : 1 ≤ d) (hd3 : d ≤ 3) (hN : ∀ n, 0 < P.N n) (A : P3Atoms 1 1 P.N)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), P.h n • zE k ∈ Dd ↔ ∃ j, P.m n j = k)
    {lo hi : Fin 1 → ℝ} (hlo : ∀ b, lo b < P.ϑ0.ofLp b) (hhi : ∀ b, P.ϑ0.ofLp b < hi b)
    (hL : P.L < lo 0) (hR : hi 0 < P.R) (hh0 : Tendsto P.h atTop (𝓝 0)) (nobs : ℕ → ℝ)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (P.N n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (P.N n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = P.N n) :
    let M := P.model
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let A' := A.withReml M'.toFoldCov.toCovData.toCovData Ac
      (fun n => contrasts_injective (X n) (hX n) (Ac n) (hspan n) (hk n))
    let Pm := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ M.H (max (max M'.CbAB 1) (M'.KN P.CN)) A')
    let Dm := meanDataOfSpan M'.toFoldCov.toCovData.toCovData X hX Ac hspan hk
    (∀ n (u : Fin 1 → ℝ) η (y : EuclideanSpace ℝ (Fin (P.N n))) (ξ : Fin r₀ → ℝ),
      Dm.Lpr n u η (WithLp.toLp 2 (X n *ᵥ ξ) + y) = Dm.Lpr n u η y) ∧
    (∀ ηs ∈ M.H, ∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1),
      Pm.IsMax (p3Lpr (M := Pm) Dm) (M'.boxU lo hi) {ηs} uh eh → M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (∀ (uh : ℕ → Pm.Ω → P3Vec 1) (eh : ℕ → Pm.Ω → P3Vec 1), Pm.IsMax (p3Lpr (M := Pm) Dm) (M'.boxU lo hi) M.H uh eh →
      (Pm.Expand uh Pm.η0 ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM Pm.η0)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM Pm.η0)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
      (M'.toFoldCov.toCovData.IsStageStat uh →
      ∀ η ∈ M.H, Pm.Expand uh η ∧ ((∀ n, AEMeasurable (uh n) (Pm.QM η)) →
        TendstoInDistribution uh atTop id (fun _ => Pm.QM η)
          (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))))) := by
  have hcD := cD_pos hDd0
  have h := P3FoldModelABH.P3_thm_grid_prof_paper_H (M := P.model) one_pos hN A P.assBC2H hd hDm hDd hDd0 hDf
    hgrid P.assB2 P.evenH hlo hhi (P.hΘ hL hR) hh0 (fun _ => by simp [model]) (P.hC1 hcD) rfl nobs
    (P.hC2 hcD) Matrix.PosDef.one (P.hAssD hcD) (P.assHi hd3) (convex_closedBall _ _) P.interior_H_nonempty
    X hX Ac hspan hk
  simp only [inv_one] at h
  exact h

end MaternGrid.MaternParams

end MLEJets.Bridge
