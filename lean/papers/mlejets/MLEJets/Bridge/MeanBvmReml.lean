import MLEJets.Bridge.MeanContrInputs
import MLEJets.Bridge.P1BvmL2
import AsymptoticStats.UnifQuadRecenter

/-!
# `thm:lk-main`(f) for the restricted likelihood (flat prior on `ξ`): `LikThmMeanBvM` from contrast-data inputs

`supp_core/remlbvm.tex`, `thm:bvm`, restricted-likelihood clause: the posterior built from the REML log-likelihood
(the flat prior on the mean coefficients `ξ` integrated out) is, under every `Pξ`, asymptotically
`N(Γₙ⁻¹Zₙ(η₀), Γₙ⁻¹)` in total variation, with posterior mean `Γₙ⁻¹Zₙ + o_P(1)`, `Zₙ` the known-mean score of the noise
`y - Mξ`. The proof: (f) for the contrast experiment `Aᵀy ~ N(0, AᵀΣ₀A)` (its law under every `Pξ`) and
`lem:remlfin` to recentre at the full-data score and information.

* `CovData.d2_of_kl_tailHSBody`, `CovData.nuisBdd_of_tailHSBody`: (d2) and the nuisance bound of (d3) for the
  Gaussian experiment of any covariance data `C`, under its base law, from a KL lower bound and `TailHSBody` (the
  arguments of `lkD2_of_cov_far`, `lkNuisBdd_of_klZero_tailHS`, without `AllHyp`);
* `MeanData.likThmMeanBvM_of_contrInputs`: **`LikThmMeanBvM X R D.meanExt`** from `RemlOpCond`, the contrast inputs
  `ContrSigC1`, `ContrKL`, `ContrTailHS` and the KL bound at `u = 0` of the contrast data: `bvmLik_of_parts` under
  `Pξ` with (d3) transported by `y ↦ Aᵀy` (`UnifQuadApproxOn.comp_of_map`) and recentred
  (`UnifQuadApproxOn.recenter`, `Zᴬ - Z = o_P(1)`, `Γᴬ - Γ → 0`), (d2) and the nuisance bound transported by
  `Measure.le_map_apply`, the eigenvalue bounds and symmetry of `Γₙ` from `AllHyp`, `Zₙ(y - Mξ) = O_P(1)`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.MeanE

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open MLEJets.Bridge MLEJets.DeriveSup MLEJets.HSAnalysis
open AsymptoticStats (UnifQuadApproxOn matCLM dirMat MatC1On)
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-! ### (d2) and the nuisance bound for any covariance data -/

namespace CovDataTail

variable {k : ℕ → ℕ} (C : CovData k q N)

/-- **(d2) for the Gaussian experiment of `C`** from a KL lower bound on `Uₙ × H` and `TailHSBody C U H`. -/
theorem d2_of_kl_tailHSBody {U : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η)
    (ht : TailHSBody C U H) :
    ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 C.η₀)
        {y | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H, C.logLik n u η y ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
  obtain ⟨c, C₀, hc, hkl'⟩ := hkl
  refine ⟨c / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := farChaos_of_tailHSBody ht (half_pos hc) hε
  refine ⟨max (T + 1) (Real.sqrt (4 * C₀ / c)), ?_⟩
  filter_upwards [hT, hkl'] with n hn hkn
  refine le_trans (measure_mono fun y hy => ?_) hn
  simp only [mem_ofPred_eq, not_forall, not_le] at hy ⊢
  obtain ⟨u, hu, hTu, η, hη, hL⟩ := hy
  refine ⟨u, hu, by linarith [le_max_left (T + 1) (Real.sqrt (4 * C₀ / c))], η, hη, ?_⟩
  have hsq : 4 * C₀ / c ≤ ‖u‖ ^ 2 := by
    by_cases hx : 0 ≤ 4 * C₀ / c
    · calc 4 * C₀ / c = Real.sqrt (4 * C₀ / c) ^ 2 := (Real.sq_sqrt hx).symm
        _ ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hTu) 2
    · linarith [sq_nonneg ‖u‖]
  have hC₀ : 4 * C₀ ≤ c * ‖u‖ ^ 2 := by
    rw [div_le_iff₀ hc] at hsq; linarith
  have hdec := C.logLik_eq_chaos_sub_kl n u η y
  have hk := hkn u hu η hη
  refine le_trans ?_ (le_abs_self _)
  nlinarith

/-- **The nuisance bound `sup_{η∈H}|Lₙ(0,η)| = O_P(1)` for the Gaussian experiment of `C`**, from `TailHSBody C U H`,
`0 ∈ Uₙ` eventually, and `|𝒦ₙ(0,η)| ≤ K` on `H` (the argument of `lkNuisBdd_of_klZero_tailHS`). -/
theorem nuisBdd_of_tailHSBody [FiniteDimensional ℝ N] {U : ℕ → Set (Fin q → ℝ)} {H : Set N}
    (ht : TailHSBody C U H) (hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n)
    (hK : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |C.klM n 0 η| ≤ K) :
    ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ η ∈ H, M < |C.logLik n 0 η y|} ≤ ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := hK
  obtain ⟨r, L, H₁', Hc, s, ctr, Np', Cg, hH₁, hH₁c, hcv, hcp, hint, hs1, hsk, hcov, hreg, hg, -⟩ := ht
  have hψ : (fun p : EuclideanSpace ℝ (Fin r) => L p + C.η₀) 0 = C.η₀ := by simp
  set C' := C.comp (fun p => L p + C.η₀) 0 with hC'
  have hloc : ∀ᶠ n in atTop, ∃ a : Fin q → ℝ, ‖a‖ ≤ 1 / 2 ∧
      MatC1On (cyl a Hc) (fun w => C'.chaosMat n w.1 w.2) (Np' n) (fun _ => 0) (fun _ => 0) ∧
      ∀ w ∈ cyl a Hc, (C'.chaosMat n w.1 w.2 * C'.chaosMat n w.1 w.2).trace ≤ Cg * (1 + ‖w.1‖) ^ 2 ∧
        ∀ i, (dirMat (Np' n w) (stdBasis q r i) * dirMat (Np' n w) (stdBasis q r i)).trace ≤ Cg := by
    filter_upwards [hcov, hreg, hg, hU0] with n hc hr hgn h0n
    obtain ⟨j, hj⟩ := hc 0 h0n
    exact ⟨ctr n j, by rwa [zero_sub, norm_neg] at hj, hr j, hgn j⟩
  obtain ⟨t, -, hT⟩ := zero_chaos_le_within (C := C') (ν := (volume : Measure (EuclideanSpace ℝ (Fin r))))
    hcv hcp hint hs1 (by simpa using hsk) hloc ε hε
  refine ⟨t + K, ?_⟩
  filter_upwards [hT, hK] with n hn hKn
  have hS : C'.Sig n 0 C'.η₀ = C.Sig n 0 C.η₀ := by simp only [hC', CovData.comp, hψ]
  rw [hS] at hn
  refine le_trans (measure_mono fun y hy => ?_) hn
  obtain ⟨η, hη, hLy⟩ := hy
  have hk := hKn η hη
  obtain ⟨p, hp, rfl⟩ := hH₁ hη
  refine ⟨p, hH₁c hp, ?_⟩
  rw [hC', C.comp_wh_base (fun p => L p + C.η₀) hψ, C.comp_chaosMat (fun p => L p + C.η₀) hψ]
  have hdec := C.logLik_eq_chaos_sub_kl n 0 (L p + C.η₀) y
  rw [hdec] at hLy
  have h1 := abs_sub (1 / 2 * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n 0 (L p + C.η₀) * C.wh n C.η₀) y -
    (C.chaosMat n 0 (L p + C.η₀)).trace)) (C.klM n 0 (L p + C.η₀))
  linarith

end CovDataTail

/-! ### `LikThmMeanBvM` from the contrast-data inputs -/

namespace MeanData

variable {d : ℕ} {m : ℕ → ℕ} {r₀ : ℕ} (D : MeanData m q N r₀)
  {X : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} {R : Rep q N d}

/-- `Zₙ(y - Mξ) = O_P(1)` under `Pξ` from `Zₙ(Y) = O_P(1)` under `P₀` (translation). -/
lemma bddP_noise_of_zero {ξ : Fin r₀ → ℝ} {f : ∀ n, EuclideanSpace ℝ (Fin (m n)) → ℝ}
    (h : AsymptoticStats.BddP (fun n => D.Pξ n 0) f) :
    AsymptoticStats.BddP (fun n => D.Pξ n ξ) (fun n y => f n (D.meanExt.noise n ξ y)) := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M, hM.mono fun n hn => le_of_eq_of_le ?_ hn⟩
  simp only
  rw [D.Pξ_eq_map n ξ, MeasurableEquiv.map_apply]
  congr 1
  ext Y
  simp only [mem_ofPred_eq, mem_preimage, meanExt_noise, shift_apply, add_sub_cancel_left]

/-- **`thm:lk-main`(f) for the restricted likelihood from contrast-data inputs** (see the module docstring). -/
theorem likThmMeanBvM_of_contrInputs [FiniteDimensional ℝ N] [MeasurableSpace N] (hX : IsCovExper X D.C)
    (hop : MLEJets.RemlFin.RemlOpCond D.C)
    (hsigA : ContrSigC1 X R (contrCov D.C D.A D.A_inj)) (hklA : ContrKL X R (contrCov D.C D.A D.A_inj))
    (htailA : ContrTailHS X R (contrCov D.C D.A D.A_inj))
    (hklZ : ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), AllHyp X R U 𝒰 H H₁ →
      ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |(contrCov D.C D.A D.A_inj).klM n 0 η| ≤ K) :
    LikThmMeanBvM X R D.meanExt := by
  refine ⟨fun U 𝒰 H H₁ hAll ξ => ?_⟩
  set CA := D.contrastCov with hCA
  have hmeas : ∀ n, AEMeasurable (D.contr n) (D.Pξ n ξ) := fun n =>
    (D.contr n).continuous.measurable.aemeasurable
  have hlaw : (fun n => multivariateGaussian 0 (CA.Sig n 0 CA.η₀)) = fun n => (D.Pξ n ξ).map (D.contr n) :=
    funext fun n => (D.law_contrast n ξ).symm
  have hsubH : H₁ ⊆ H := hAll.1.2.2.2.2.2.2.2.2.1
  -- (d3), transported and recentred
  have hd3 : UnifQuadApproxOn (fun n => D.meanExt.Pξ n ξ)
      (fun n u η y => D.meanExt.LA n u η y - D.meanExt.LA n 0 η y)
      (fun n y => X.Z n X.η₀ (D.meanExt.noise n ξ y)) (fun n => X.Γ n X.η₀) H₁ := by
    have h := D.hd3_of_sigC1Contr hX.η₀_eq.symm hsigA hAll
    rw [hlaw] at h
    have h' := h.comp_of_map hmeas
    refine h'.recenter ?_ (fun i j => D.hinfo_of_opCond hX hop i j)
    refine D.convP_of_zero (f := fun n y => ‖CA.score n CA.η₀ (D.contr n y) - X.Z n X.η₀ y‖)
      (fun n Y => ?_) (D.hscore0_of_opCond hX hop)
    have hc : D.contr n (D.meanVec n ξ + Y) = D.contr n Y := by
      ext i
      simp only [contr, AsymptoticStats.matCLM_ofLp, meanVec]
      exact congrFun (AsymptoticStats.contrast_add_mean (D.AM n) ξ Y.ofLp) i
    simp only [meanExt_noise, shift_apply, add_sub_cancel_left]
    rw [hc]
  -- (d2) for the contrast experiment on `Uₙ × H`, transported
  have hd2 : ∃ c' > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ T₀ : ℝ, ∀ᶠ n in atTop,
      D.meanExt.Pξ n ξ {y | ¬ ∀ u ∈ U n, T₀ ≤ ‖u‖ → ∀ η ∈ H₁, D.meanExt.LA n u η y ≤ -c' * ‖u‖ ^ 2} ≤ ε := by
    obtain ⟨c', hc', h⟩ := CovDataTail.d2_of_kl_tailHSBody CA (hklA U 𝒰 H H₁ hAll)
      (htailA U 𝒰 H H (AllHyp.self hAll))
    refine ⟨c', hc', fun ε hε => ?_⟩
    obtain ⟨T₀, hT⟩ := h ε hε
    refine ⟨T₀, hT.mono fun n hn => le_trans ?_ hn⟩
    rw [congrFun hlaw n]
    refine le_trans (measure_mono fun y hy => ?_) (Measure.le_map_apply (hmeas n) _)
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    exact fun hall => hy fun u hu hT η hη => hall u hu hT η (hsubH hη)
  -- the nuisance bound, transported
  have hnuis : ∀ ε > (0 : ℝ≥0∞), ∃ M : ℝ, ∀ᶠ n in atTop,
      D.meanExt.Pξ n ξ {y | ∃ η ∈ H₁, M < |D.meanExt.LA n 0 η y|} ≤ ε := by
    have hU0 : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ U n := by
      filter_upwards [hAll.1.2.2.1 0] with n hn
      exact hn (Metric.mem_closedBall_self le_rfl)
    have h := CovDataTail.nuisBdd_of_tailHSBody CA (htailA U 𝒰 H H (AllHyp.self hAll)) hU0
      (hklZ U 𝒰 H H₁ hAll)
    intro ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, hM.mono fun n hn => le_trans ?_ hn⟩
    rw [congrFun hlaw n]
    refine le_trans (measure_mono fun y hy => ?_) (Measure.le_map_apply (hmeas n) _)
    simp only [mem_ofPred_eq, mem_preimage] at hy ⊢
    obtain ⟨η, hη, h'⟩ := hy
    exact ⟨η, hsubH hη, h'⟩
  obtain ⟨c, C, hc, hev⟩ := hAll.2.2.2.2.1.1
  have hsb := symm_bddP_of_cov hX hAll
  have hZ : AsymptoticStats.BddP (fun n => D.meanExt.Pξ n ξ)
      (fun n y => ‖X.Z n X.η₀ (D.meanExt.noise n ξ y)‖) := by
    refine D.bddP_noise_of_zero (f := fun n y => ‖X.Z n X.η₀ y‖) ?_
    have e : (fun n => D.Pξ n 0) = Pb X X.η₀ := funext fun n => by
      rw [D.Pξ_zero]; simp only [Pb, hX.P_eq, hX.η₀_eq]
    rw [e]; exact hsb.2
  exact bvmLik_of_parts hd3 hd2 hnuis hc hsb.1 hev hZ

end MeanData

end MLEJets.MeanE
