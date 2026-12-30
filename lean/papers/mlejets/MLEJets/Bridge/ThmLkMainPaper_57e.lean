import MLEJets.Bridge.LkMainReml_57e
import MLEJets.Bridge.LkMainLip_57e
import MLEJets.Bridge.LkMomentC3_57e
import MLEJets.Bridge.BvmProperModel_52h

/-!
# `thm:lk-main` (Likelihood theorem), all clauses, on a general `L²` representation

`C.toExper`: `P_{u,η} = N(0,Σₙ(u,η))`, `Lₙ(u,η) = log dP_{u,η}/dP₀`, `Zₙ(η)`, `Γₙ(η)` the normalised score and information
at `(ϑ₀,η)`, all explicit functions of the covariance matrices. The hypotheses of `sec:lk-hyp` are read on a
representation `R` (`V` an orthonormal family in `L²(ν)`, symbols `r_{u,η}`, envelopes `M_a`): nothing is assumed bounded
for fixed `n`, there is no restriction to finitely many frequencies.

* `LkLoc_56e` = the local hypotheses; `LkNuis_C_56e η` = the additional hypotheses of (c) at `η`;
  `LkFull_57e` = all the hypotheses ((P), (F1)-(F5), (E), (N), (K), (B)) on `Uₙ`, `𝒰ₙ × H`, `H₁`.
* **`thm_lk_main_paper_57e`**: (a), (b), (c1)-(c5), (d1)-(d3), (e), (f). See its docstring for the clause map.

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
variable {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- The covariance data with the truth moved to `(ϑ₀,η)` (same `Σ`, `Σ'`; `P₀` becomes `P_{ϑ₀,η}`). -/
def CovData.at_57e (C : CovData m q N) (η : N) : CovData m q N := { C with η₀ := η }

/-- **(a) at the base point `(ϑ₀,η)`** from a representation there ((B)). -/
theorem base_a_57e (hd : C.IsDeriv) {η : N} (hB : LkBase_56e X C η) :
    ScoreMoments (C.at_57e η).toExper ∧ ScoreCLT (C.at_57e η).toExper ∧ LamAt C.toExper η := by
  obtain ⟨R', V', rfl, hW, hL, hR, -⟩ := hB
  have hη : NuisCondEigen (C.at_57e R'.η₀) R'.η₀ :=
    L2Rep.nuisCondEigen_base_L4 (C := C.at_57e R'.η₀) hd hW rfl hL hR
  have h0 : GaussCond0 (C.at_57e R'.η₀) := ⟨hη.lan, hη.hlind⟩
  have hX := (C.at_57e R'.η₀).isCovExper_toExper
  obtain ⟨-, h1, h2⟩ := partA_of_cov hX h0
  exact ⟨h1, h2, lamAt_η₀_of_cov hX h0⟩

/-- `Σₙ(u,η)` is continuous on `𝒰ₙ × H` for large `n`. -/
theorem LkAll_56e.contSig (h : LkAll_56e C R V U 𝒰 H H₁) :
    ∀ᶠ n in atTop, ContinuousOn (fun z : (Fin q → ℝ) × N => C.Sig n z.1 z.2) (𝒰 n ×ˢ H) := by
  obtain ⟨Cg, hCg, hev⟩ := h.hs_lip
  filter_upwards [hev] with n hn
  have hE : ContinuousOn (fun z : (Fin q → ℝ) × N => R.Eη n z.1 z.2) (𝒰 n ×ˢ H) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun l => ?_
    refine LipschitzOnWith.continuousOn (K := ⟨Real.sqrt Cg, Real.sqrt_nonneg _⟩)
      (LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_)
    have h1 := (hn z hz z' hz').2
    rw [MLEJets.DeriveRes.hs2_eq_sum] at h1
    have h2 : (R.Eη n z.1 z.2 i l - R.Eη n z'.1 z'.2 i l) ^ 2 ≤ Cg * ‖z - z'‖ ^ 2 := by
      refine le_trans ?_ h1
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, (R.Eη n z.1 z.2 - R.Eη n z'.1 z'.2) i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j => (R.Eη n z.1 z.2 - R.Eη n z'.1 z'.2) i j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    rw [Real.dist_eq, dist_eq_norm]
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hCg, Real.sqrt_sq (norm_nonneg _)] at h3
  have e : (fun z : (Fin q → ℝ) × N => C.Sig n z.1 z.2) = fun z => V n * (1 + R.Eη n z.1 z.2) * (V n)ᵀ :=
    funext fun z => sig_eq_of_whitens_l2 C h.loc.whitens n z.1 z.2
  rw [e]
  have h1 : ContinuousOn (fun z : (Fin q → ℝ) × N => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) + R.Eη n z.1 z.2)
      (𝒰 n ×ˢ H) := continuousOn_const.add hE
  have hc : Continuous fun M : Matrix (Fin (m n)) (Fin (m n)) ℝ => V n * M * (V n)ᵀ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact hc.comp_continuousOn h1

variable [FiniteDimensional ℝ N] [MeasurableSpace N] [BorelSpace N]

/-- **`thm:lk-main`**. Clause map (`E = C.toExper`):

From the local hypotheses `LkLoc_56e`:
* (a): LAN for every bounded `uₙ`; `E Zₙ = 0`, `Cov Zₙ = Γₙ`; `Γₙ^{-1/2}Zₙ ⇒ N(0,I)`; minimax and convolution bounds along
  every subsequence with `Γₙ → Γ`;
* (b), first display: uniform expansion of the score field and of the information field on balls.

From these and the hypotheses of (c) at the points concerned (`LkNuis_C_56e`):
* (c1); (c2); (c3) mutual contiguity and `sup_n E₀e^{(1+δ)Lₙ(η)} < ∞` for some `δ > 0`; (c4) LAN at `(ϑ₀,η)`, the other
  statements of (a) there, `Zₙ(η) - Zₙ → 0` under `P_{ϑ₀,η}`, and (b) at `(ϑ₀,η)` (under `P₀` and `P_{ϑ₀,η}`);
* (b), one-step estimator with any admissible `Î`, under every `P_{ϑ₀,η}`; (c5) transfer, regularity, attainment.

From all the hypotheses `LkFull_57e`:
* (d1) for `Lₙ + Dₙ`, `(û,η̂)` maximiser on events of probability tending to one; (d2) on `H`; (d3) expansion on
  compacts uniformly on `H`, Lipschitz constant `O_P(1)`, `sup_H|Lₙ(η)| = O_P(1)`;
* (f) total variation and posterior mean, for every admissible prior when `Uₙ` is compact for large `n` (no condition on
  the posterior: `BvMLik'`), and for general `Uₙ` when the posterior has a first moment (`BvMAt`); the last sentence of
  (f), hypotheses on the near region `Uₙ` of `U'ₙ`;
* (e) for data `Mₙξ + Y`, `Mₙ` of rank `r₀`, for every `ξ`: REML and profile maximisers; the law of the score does not
  depend on `ξ`; and the restricted-likelihood sentences of (f), with the flat prior on `ξ`. -/
theorem thm_lk_main_paper_57e (h : LkLoc_56e C R V) :
    let E := C.toExper
    -- (a)
    (LANAt E E.η₀ ∧ ScoreMoments E ∧ ScoreCLT E ∧ LamAt E E.η₀) ∧
    -- (b), first display
    (UnifScoreApprox (Pb E E.η₀) (fun n u ω => E.sc n u E.η₀ ω) (fun n => E.Z n E.η₀) (fun n => E.Γ n E.η₀) ∧
      E.InfoUnif E.η₀) ∧
    -- (c1)-(c4)
    (∀ η, LkNuis_C_56e C R η → (∀ i j, Tendsto (fun n => E.Γ n η i j - E.Γ n E.η₀ i j) atTop (𝓝 0)) ∧
      ConvP (Pb E E.η₀) (fun n ω => ‖E.Z n η ω - E.Z n E.η₀ ω‖) ∧
      (MutContig (Pb E E.η₀) (Pb E η) ∧ ∃ δ > (0 : ℝ), ∃ K : ℝ, ∀ᶠ n in atTop,
        ∫⁻ y, ENNReal.ofReal (Real.exp ((1 + δ) * E.L n 0 η y)) ∂(Pb E E.η₀ n) ≤ ENNReal.ofReal K) ∧
      (LANAt E η ∧ ScoreMoments (C.at_57e η).toExper ∧ ScoreCLT (C.at_57e η).toExper ∧ LamAt E η ∧
        ConvP (Pb E η) (fun n ω => ‖E.Z n η ω - E.Z n E.η₀ ω‖) ∧
        (∀ η' ∈ ({E.η₀, η} : Set N), UnifScoreApprox (Pb E η') (fun n u ω => E.sc n u η ω) (fun n => E.Z n E.η₀)
          (fun n => E.Γ n E.η₀)) ∧ E.InfoUnif η)) ∧
    -- (b), one-step estimator; (c5)
    (∀ ηs, LkNuis_C_56e C R ηs → ∀ η, LkNuis_C_56e C R η →
      (∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ, BddP (Pb E E.η₀) (fun n ω => ‖T n ω‖) →
        ∀ Ihat : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Matrix (Fin q) (Fin q) ℝ,
        (∀ i j, ConvP (Pb E E.η₀) (fun n ω => Ihat n ω i j - E.I n (T n ω) ηs i j)) →
        ExpandsUnder E (oneStepEst E.sc Ihat T ηs) η η) ∧
      ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → Fin q → ℝ,
        ExpandsUnder E T ηs ηs → ExpandsUnder E T η η ∧ AttainsAt E T η) ∧
    ∀ (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N), LkFull_57e C R V U 𝒰 H H₁ →
      -- all the hypotheses imply those of (c) at every `η ∈ H`
      (∀ η ∈ H, LkNuis_C_56e C R η) ∧
      -- (d1)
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
        D.LFlat = D.LA := by
  intro E
  obtain ⟨a1, a2, a3, a4, b1, b2⟩ := thm_lk_main_ab_56e h
  obtain ⟨hc, hbc⟩ := thm_lk_main_bc_56e h
  refine ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, fun η hη => ?_, hbc, fun U 𝒰 H H₁ hF => ?_⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc η hη
    obtain ⟨m1, m2, m3⟩ := base_a_57e h.deriv hη.baseB
    exact ⟨c1, c2, ⟨c3, c3_moment_57e (hη.condEigen h)⟩, c4, m1, m2, m3, c5, c6, c7⟩
  · obtain ⟨d1, d2, ⟨d3, d3'⟩, f1, f2⟩ := thm_lk_main_df_56e hF.all
    have hs := hF.all.sets
    have hH₁ : H₁ ⊆ H := hs.2.2.2.2.2.2.2.2.1
    have hUs : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := hs.2.2.2.1.mono fun n hn => (subset_cubeHull _).trans hn
    refine ⟨fun η hη => hF.all.nuis_at hη, d1, d2, ⟨d3, lip_57e hF.all hF.N2, d3'⟩, ⟨fun hUc => ?_, f1, f2⟩, ?_⟩
    · refine bvmLik'_of_bvmLik_ev f1 hs.2.2.2.2.1 hH₁ ?_
      filter_upwards [hUc, hUs, hF.all.contSig] with n h1 h2 h3
      exact ⟨U n, h1, subset_rfl, fun ω => C.continuousOn_logLik (h3.mono (prod_mono h2 subset_rfl)) ω⟩
    · rintro r₀ D rfl ξ
      obtain ⟨e1, e2, e3, e4, e5⟩ := thm_lk_main_e_57e D hF ξ
      refine ⟨e1, e2, fun hUc => ?_, e3, e4, e5⟩
      refine bvmLik'_of_bvmLik_ev e3 hs.2.2.2.2.1 hH₁ ?_
      filter_upwards [hUc, hUs, (hF.contr D).contSig] with n h1 h2 h3
      exact ⟨U n, h1, subset_rfl, fun ω => D.contrastCov.continuousOn_logLik (h3.mono (prod_mono h2 subset_rfl)) _⟩

/-- `cor:lk-near`, second sentence: a maximiser over `U'ₙ × H₁`, `U'ₙ ⊇ Uₙ`, that lies in `Uₙ` with probability tending to
one satisfies the expansion (the full corollary is `cor_lk_near_full_57e`). -/
theorem cor_lk_near_paper_57e (h : LkFull_57e C R V U 𝒰 H H₁) {U' : ℕ → Set (Fin q → ℝ)} (hU : ∀ n, U n ⊆ U' n) :
    let E := C.toExper
    -- maximum likelihood over `Θ × H₁`
    (∀ S : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ) × N, MaxSel E.L (Pb E E.η₀) U' H₁ S →
      Tendsto (fun n => Pb E E.η₀ n {ω | (S n ω).1 ∉ U n}) atTop (𝓝 0) →
        ConvP (Pb E E.η₀) (fun n ω => ‖(S n ω).1 - (E.Γ n E.η₀)⁻¹ *ᵥ E.Z n E.η₀ ω‖)) := by
  intro E S hS hin
  have hD : DAdm (fun _ _ _ => (0 : ℝ)) U H := GaussianLean.Skeleton.LK.dAdm_zero U H
  refine (thm_lk_main_df_56e h.all).1 _ hD S ?_
  simpa using hS.restrict hU hin

end MLEJets.Bridge
#print axioms MLEJets.Bridge.thm_lk_main_paper_57e
#print axioms MLEJets.Bridge.cor_lk_near_paper_57e
