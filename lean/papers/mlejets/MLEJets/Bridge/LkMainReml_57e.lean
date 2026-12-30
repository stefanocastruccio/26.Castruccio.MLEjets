import MLEJets.Bridge.LkMainContr_57e
import MLEJets.Bridge.FlatPriorReml_52d
import MLEJets.Bridge.GdmleAttains_55e

/-!
# `thm:lk-main`(e) and the restricted-likelihood sentences of (f) on `L2Rep`

* `lk_parts_57e`: generic: (d3) on `H₁`, (d2), `sup|Lₙ(0,·)| = O_P(1)` give (d1), (f) and the far-region sentence of
  (f), for any criterion `L` and centring `Z`, `Γ`;
* **`thm_lk_main_e_57e`**: under all the hypotheses `LkFull_57e`, for every `ξ`: REML and profile maximisers; the law of
  the known-mean score; Bernstein–von Mises for the restricted likelihood (with the far-region sentence); the restricted
  likelihood is the marginal likelihood under a flat prior on `ξ`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.HSAnalysis MLEJets.MeanE GaussianLean.Skeleton
open AsymptoticStats (UnifQuadApproxOn)
open scoped ENNReal Matrix.Norms.L2Operator

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

section Generic

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {L : ∀ n, (Fin q → ℝ) → N → Ω n → ℝ} {Z : ∀ n, Ω n → (Fin q → ℝ)} {Γ : ℕ → Matrix (Fin q) (Fin q) ℝ}
  {U : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- **The rate of maximisers** of `Lₙ + Dₙ` from the tails (d2) and `sup_{H₁}|Lₙ(0,·)| = O_P(1)`. -/
theorem rate_of_d2_57e (hH₁ : H₁ ⊆ H) (hne : H₁.Nonempty) (hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n)
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    {D : ℕ → (Fin q → ℝ) → N → ℝ} (hD : DAdm D U H) {S : ∀ n, Ω n → (Fin q → ℝ) × N}
    (hS : MaxSel (fun n u η ω => L n u η ω + D n u η) P U H₁ S) :
    AsymptoticStats.BddP P (fun n ω => ‖(S n ω).1‖) := by
  obtain ⟨c', hc', hd2⟩ := hd2
  obtain ⟨η₁, hη₁⟩ := hne
  obtain ⟨Cd, hCd⟩ := hD.1
  intro ε hε
  have h3 : (0 : ℝ≥0∞) < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨T₀, hT⟩ := hd2 _ h3
  obtain ⟨M, hM⟩ := hnuis _ h3
  set T := max T₀ (max 1 ((M + 2 * Cd) / c' + 1)) with hTdef
  refine ⟨T, ?_⟩
  filter_upwards [hT, hM, hS.eventually (gt_mem_nhds h3), hU0] with n h1 h2 h4 h0
  have hsum : ε / 3 + ε / 3 + ε / 3 = ε := ENNReal.add_thirds ε
  rw [← hsum]
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add h1 h2)) h4.le))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_exists, not_and, not_lt] at hcon
  obtain ⟨⟨a, b⟩, hSu, hSη, hmax⟩ := hcon
  simp only [mem_ofPred_eq, abs_norm] at hω
  have hω' : T < ‖(S n ω).1‖ := hω
  have e1 := a _ hSu ((le_max_left _ _).trans hω'.le) _ hSη
  have e2 := hmax 0 h0 η₁ hη₁
  have e3 := (abs_le.1 (b η₁ hη₁)).1
  have e4 := (abs_le.1 (hCd n _ hSu _ (hH₁ hSη))).2
  have e5 := (abs_le.1 (hCd n 0 h0 _ (hH₁ hη₁))).1
  have hT1 : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT2 : (M + 2 * Cd) / c' + 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hx1 : 1 < ‖(S n ω).1‖ := hT1.trans_lt hω'
  have hx2 : (M + 2 * Cd) / c' < ‖(S n ω).1‖ := by linarith
  rw [div_lt_iff₀ hc'] at hx2
  have hx3 : ‖(S n ω).1‖ ≤ ‖(S n ω).1‖ ^ 2 := by nlinarith
  have hx4 := mul_le_mul_of_nonneg_left hx3 hc'.le
  simp only at e2
  linarith

/-- **(d1), (f) and the far-region sentence of (f)** from (d3), (d2), the nuisance bound, `Zₙ = O_P(1)` and the
eigenvalue bounds. -/
theorem lk_parts_57e [MeasurableSpace N] (hP : ∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n) (hH₁ : H₁ ⊆ H)
    (hne : H₁.Nonempty) (hd3 : UnifQuadApproxOn P (fun n u η ω => L n u η ω - L n 0 η ω) Z Γ H₁)
    (hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      P n {ω | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, L n u η ω ≤ -c' * ‖u‖ ^ 2} ≤ ε)
    (hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, P n {ω | ∃ η ∈ H₁, M < |L n 0 η ω|} ≤ ε)
    (hEig : EigBdd Γ) (hsymm : ∀ᶠ n in atTop, (Γ n).IsSymm) (hZ : AsymptoticStats.BddP P fun n ω => ‖Z n ω‖) :
    (∀ D : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D U H → ∀ S : ∀ n, Ω n → (Fin q → ℝ) × N,
      MaxSel (fun n u η ω => L n u η ω + D n u η) P U H₁ S →
        ConvP P (fun n ω => ‖(S n ω).1 - (Γ n)⁻¹ *ᵥ Z n ω‖)) ∧
    BvMLik P L Z Γ U H₁ ∧
    (∀ (U' : ℕ → Set (Fin q → ℝ)) (t logdet : ℕ → ℝ), (∀ n, U n ⊆ U' n) →
      Tendsto (fun n => P n {ω | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -t n ≤ L n u η ω}) atTop (𝓝 0) →
      Tendsto (fun n => t n + logdet n) atTop atTop →
      (∀ n, MeasurableSet (U' n)) → (∀ n, MeasurableSet (U n)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, volume (U' n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) →
        BvMLikTV P L Z Γ U' H₁) := by
  obtain ⟨c, K, hc, hev⟩ := id hEig
  have hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := (hP 0).mono fun n hn => hn (Metric.mem_closedBall_self le_rfl)
  refine ⟨fun D hD S hS => ?_, bvmLik_of_parts hd3 hd2 hnuis hc hsymm hev hZ, fun U' t logdet _ hfar ht hm hm' hv =>
    bvmLikTV_far_of_parts hm hm' hd3 hd2 hnuis hfar ht hv hc hsymm hev hZ⟩
  obtain ⟨η₁, hη₁⟩ := hne
  let E : Exper Ω q N := ⟨fun n _ _ => P n, η₁, L, fun n _ => Z n, fun n _ => Γ n, fun _ _ _ _ => 0, fun _ _ _ => 0⟩
  exact d1_of_unifQuadApproxOn (X := E) hH₁ hP hD hS hd3 hZ (rate_of_d2_57e hH₁ ⟨η₁, hη₁⟩ hU0 hd2 hnuis hD hS) hEig hsymm

end Generic

variable {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] {r₀ : ℕ} (D : MeanData m q N r₀) {R : L2Rep q N m X}
  {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- **The profile correction is admissible for large `n`** ((F1), (F2) on `H`, (E)). -/
theorem LkFull_57e.dpr (h : LkFull_57e D.C R V U 𝒰 H H₁) :
    ∃ D' : ℕ → (Fin q → ℝ) → N → ℝ, DAdm D' U H ∧ ∀ᶠ n in atTop, D' n = D.Dpr n := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.all.F1
  obtain ⟨Cg, -, hg⟩ := h.all.hs_lip
  refine D.dAdm_Dpr_ev_L4 h.all.loc.whitens h.all.loc.base hc₁ hF1 h.all.E h.F2 h.all.rmeas h.drm
    (L2Rep.envInt_of_regL4 h.all.loc.reg) ?_ h.all.sets.2.1
    (h.all.sets.2.2.2.1.mono fun n hn => (subset_cubeHull _).trans hn)
  filter_upwards [hg, h.all.ball0] with n hn h0 η hη
  refine integrable_abs_mul_chrW_of_sq (R.ortho n) (h.all.rmeas n 0 η)
    ((hn (0, η) ⟨h0, hη⟩ (0, R.η₀) ⟨h0, h.all.η0_mem⟩).1.1.congr (ae_of_all _ fun x => ?_))
  simp [R.r_zero]

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- **`thm:lk-main`(e) and the restricted-likelihood sentences of (f)**: data `y = Mₙξ + Y`, `Mₙ` of rank `r₀`,
`Aₙ` a contrast matrix (`AᵀM = 0`, full rank); `D.LA` the restricted, `D.Lpr` the profile log-likelihood ratio, `Pξ` the
law of `y`. Under all the hypotheses, for every `ξ`:
1. every maximiser of either over `Uₙ × H₁` (on events of probability tending to one) is `Γₙ⁻¹Zₙ + o_P(1)`, `Zₙ` the
   score of the known-mean model at the noise `y - Mₙξ`;
2. the law of this `Zₙ` is the same for every `ξ`;
3. Bernstein–von Mises for the restricted likelihood (total variation and posterior mean);
4. its version with the hypotheses on a near region only;
5. the restricted likelihood ratio is the marginal likelihood ratio under a flat prior on `ξ`, so the posteriors agree. -/
theorem thm_lk_main_e_57e (h : LkFull_57e D.C R V U 𝒰 H H₁) (ξ : Fin r₀ → ℝ) :
    let E := D.C.toExper
    let ZN := fun n (y : EuclideanSpace ℝ (Fin (m n))) => E.Z n E.η₀ (y - D.meanVec n ξ)
    (∀ G ∈ ({D.LA, D.Lpr} : Set (∀ n, (Fin q → ℝ) → N → EuclideanSpace ℝ (Fin (m n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel G (fun n => D.Pξ n ξ) U H₁ S →
        ConvP (fun n => D.Pξ n ξ) (fun n y => ‖(S n y).1 - (E.Γ n E.η₀)⁻¹ *ᵥ ZN n y‖)) ∧
    (∀ n, (D.Pξ n ξ).map (ZN n) = (Pb E E.η₀ n).map (E.Z n E.η₀)) ∧
    BvMLik (fun n => D.Pξ n ξ) D.LA ZN (fun n => E.Γ n E.η₀) U H₁ ∧
    (∀ (U' : ℕ → Set (Fin q → ℝ)) (t logdet : ℕ → ℝ), (∀ n, U n ⊆ U' n) →
      Tendsto (fun n => D.Pξ n ξ {y | ∃ u ∈ U' n \ U n, ∃ η ∈ H₁, -t n ≤ D.LA n u η y}) atTop (𝓝 0) →
      Tendsto (fun n => t n + logdet n) atTop atTop →
      (∀ n, MeasurableSet (U' n)) → (∀ n, MeasurableSet (U n)) →
      (∃ C : ℝ, ∀ᶠ n in atTop, volume (U' n) ≤ ENNReal.ofReal (C * Real.exp (-logdet n))) →
        BvMLikTV (fun n => D.Pξ n ξ) D.LA ZN (fun n => E.Γ n E.η₀) U' H₁) ∧
    D.LFlat = D.LA := by
  intro E ZN
  have hX : IsCovExper E D.C := D.C.isCovExper_toExper
  obtain ⟨-, d2A, ⟨d3A, nuA⟩, -, -⟩ := thm_lk_main_df_56e (h.contr D)
  have hop := h.all.loc.opCond D
  have hsets := h.all.sets
  have hH₁ : H₁ ⊆ H := hsets.2.2.2.2.2.2.2.2.1
  set CA := D.contrastCov with hCA
  have hmeas : ∀ n, AEMeasurable (D.contr n) (D.Pξ n ξ) := fun n => (D.contr n).continuous.measurable.aemeasurable
  have hlaw : (fun n => multivariateGaussian 0 (CA.Sig n 0 CA.η₀)) = fun n => (D.Pξ n ξ).map (D.contr n) :=
    funext fun n => (D.law_contrast n ξ).symm
  have hd3 : UnifQuadApproxOn (fun n => D.Pξ n ξ) (fun n u η y => D.LA n u η y - D.LA n 0 η y) ZN
      (fun n => E.Γ n E.η₀) H₁ := by
    have h1 : UnifQuadApproxOn (fun n => multivariateGaussian 0 (CA.Sig n 0 CA.η₀))
        (fun n u η w => CA.logLik n u η w - CA.logLik n 0 η w) (fun n => CA.score n CA.η₀)
        (fun n => CA.info n CA.η₀) H₁ := fun T ε hε =>
      tendsto_zero_of_le' (d3A T ε hε) (Eventually.of_forall fun n => measure_mono fun ω hω => by
        obtain ⟨u, hu, η, hη, hle⟩ := hω
        exact ⟨u, hu, η, hH₁ hη, hle⟩)
    rw [hlaw] at h1
    refine (h1.comp_of_map hmeas).recenter ?_ (fun i j => D.hinfo_of_opCond hX hop i j)
    refine D.convP_of_zero (f := fun n y => ‖CA.score n CA.η₀ (D.contr n y) - E.Z n E.η₀ y‖)
      (fun n Y => ?_) (D.hscore0_of_opCond hX hop)
    have hc : D.contr n (D.meanVec n ξ + Y) = D.contr n Y := by
      ext i
      simp only [MeanData.contr, AsymptoticStats.matCLM_ofLp, MeanData.meanVec]
      exact congrFun (AsymptoticStats.contrast_add_mean (D.AM n) ξ Y.ofLp) i
    simp only [ZN, MeanData.shift_apply, add_sub_cancel_left]
    rw [hc]
  have hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      D.Pξ n ξ {y | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, D.LA n u η y ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
    obtain ⟨c', hc', h2⟩ := d2A
    refine ⟨c', hc', fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := h2 ε hε
    refine ⟨T₀, hT.mono fun n hn => le_trans ?_ hn⟩
    refine le_trans (measure_mono fun y hy => ?_) ((Measure.le_map_apply (hmeas n) _).trans
      (le_of_eq (congrArg (fun μ : Measure _ => μ _) (D.law_contrast n ξ))))
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    exact fun hall => hy fun u hu hT η hη => hall u hu hT η (hH₁ hη)
  have hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop, D.Pξ n ξ {y | ∃ η ∈ H₁, M < |D.LA n 0 η y|} ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := nuA ε hε
    refine ⟨M, hM.mono fun n hn => le_trans ?_ hn⟩
    refine le_trans (measure_mono fun y hy => ?_) ((Measure.le_map_apply (hmeas n) _).trans
      (le_of_eq (congrArg (fun μ : Measure _ => μ _) (D.law_contrast n ξ))))
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    obtain ⟨η, hη, h'⟩ := hy
    exact ⟨η, hH₁ hη, h'⟩
  have hEig : EigBdd (fun n => E.Γ n E.η₀) := h.all.loc.eig
  have hZ0 : AsymptoticStats.BddP (fun n => D.Pξ n 0) (fun n y => ‖E.Z n E.η₀ y‖) := by
    have e : (fun n => D.Pξ n 0) = Pb E E.η₀ := funext fun n => D.Pξ_zero n
    rw [e]
    obtain ⟨c, K, _, hev⟩ := id hEig
    exact bddP_score_of_cov hX (hev.mono fun n hn x => (hn x).2)
  have hZ : AsymptoticStats.BddP (fun n => D.Pξ n ξ) (fun n y => ‖ZN n y‖) :=
    D.bddP_noise_of_zero (f := fun n y => ‖E.Z n E.η₀ y‖) hZ0
  have hsymm : ∀ᶠ n in atTop, (E.Γ n E.η₀).IsSymm := Eventually.of_forall fun n => by
    rw [show E.Γ n E.η₀ = _ from hX.isGaussianExper.Γ_eq n]
    exact AsymptoticStats.gInfo_transpose _ n
  obtain ⟨p1, p2, p3⟩ := lk_parts_57e hsets.2.2.1 hH₁ hsets.2.2.2.2.2.2.2.2.2.2 hd3 hd2 hnuis hEig hsymm hZ
  refine ⟨?_, fun n => ?_, p2, p3, D.LFlat_eq_LA⟩
  · intro G hG S hS
    rcases hG with rfl | hG
    · exact p1 _ (GaussianLean.Skeleton.LK.dAdm_zero U H) S (by simpa using hS)
    · rw [Set.mem_singleton_iff] at hG
      subst hG
      obtain ⟨D', hD', hev⟩ := h.dpr D
      refine p1 D' hD' S ?_
      unfold MaxSel at hS ⊢
      refine hS.congr' ?_
      filter_upwards [hev] with n hn
      simp only [hn, D.Lpr_eq]
  · have hZm : Measurable (E.Z n E.η₀) := by
      exact measurable_score_55e hX n E.η₀
    have hsub : Measurable fun y : EuclideanSpace ℝ (Fin (m n)) => y - D.meanVec n ξ := measurable_id.sub_const _
    show (D.Pξ n ξ).map (fun y => E.Z n E.η₀ (y - D.meanVec n ξ)) = _
    have e := Measure.map_map (μ := D.Pξ n 0) (g := fun y => E.Z n E.η₀ (y - D.meanVec n ξ)) (hZm.comp hsub)
      (D.shift n ξ).measurable
    rw [D.Pξ_eq_map n ξ, e, D.Pξ_zero]
    show _ = (multivariateGaussian 0 (D.C.Sig n 0 D.C.η₀)).map (E.Z n E.η₀)
    congr 1
    funext Y
    simp [MeanData.shift_apply]

end MLEJets.Bridge
#print axioms MLEJets.Bridge.thm_lk_main_e_57e
