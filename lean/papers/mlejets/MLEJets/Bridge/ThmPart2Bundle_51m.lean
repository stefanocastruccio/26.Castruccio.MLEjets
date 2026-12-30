import MLEJets.Part2PaperFSharp
import MLEJets.Bridge.P2CRawPartC_51m
import MLEJets.NlBetaAffWideC
import MLEJets.Bridge.Part2PaperFK2_51m
import MLEJets.Bridge.Part2PaperFLR_51m
import MLEJets.Bridge.Part2CNlOrders_51m
import MLEJets.Bridge.LRc.W_NlBetaAffScoreK
import MLEJets.Bridge.Part2CBPaper_51m
import MLEJets.Bridge.Part2BInfoEps_51m
import MLEJets.Bridge.Part2SharpRep_51m
import MLEJets.Bridge.InfoEpsJet_51m

/-!
# Main-text `thm:part2`: audit bundles

* **`part2_a_every_design_51m`**: `thm:part2`(a)(i) (jet, boundary-order and noise bounds, MSE bound for every
  measurable estimator) and (a)(ii) (noise variance learned as if observed, decoupling) on EVERY design in a bounded `D`
  with `|D̄| > 0`, for the general family `P1ScoreFamily` (projection of `part2_paper_F`).
* **`part2_a_iii_nlorders_51m`**: `thm:part2`(a)(iii) on designs without large gaps (prop:nlorders' class).
* **`thm_part2_paper_all_51m`**: the clauses of `thm:part2` proved at the paper's level of generality ((a), (b);
  (b) as `part2_b_infoeps_51m`).
 (c): the affine-link Matérn example with the nuisance at `η₀`, on prop:nlorders designs
  (fill on a subset, repeats allowed), not on prop:nlregular designs).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Bridge.P1ScoreFamily

open MeasureTheory Filter Topology Matrix Set Metric GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK
  GaussianLean.R1 GaussianLean.Taper MLEJets.NlMass MLEJets.Part1Lower

variable {q r d : ℕ} (P : P1ScoreFamily q (P2Vec r) d)

local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- **`thm:part2`(a)(i)–(ii) on every design** (paper level). -/
theorem part2_a_every_design_51m {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hnd : P.NlNondegAt P.η0)
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    -- (a)(i), every design: the jet terms
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      ∃ Cu : ℝ, 0 < Cu ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) ≤ Cu * P.Jε K n j) ∧
    -- (a)(i), every design: a term of the boundary order, information bound and MSE bound
    (∀ J : Fin q, (d : ℝ) ≤ 2 * P.γ J → ∀ A : ℝ, 0 < A →
      (∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η) →
      (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
        ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ K n → P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) ≤
          ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s) + ε) *
            Real.log (K n)) ∧
      (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → ∀ (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
        ∀ (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
          (θhat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → ℝ), (∀ n, Measurable (θhat n)) →
        ∀ c : ℝ, c < 1 / ((volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) *
          (d / P.s) / 2) →
        ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ t ∈ Icc (-(M / √(Real.log (K n)))) (M / √(Real.log (K n))),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log (K n)) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - P.θ0 J - t) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              ((P.noisyCov K x Δ hΔ σ0sq hσ).Sig n ((t / Δ n J.castSucc) • EuclideanSpace.single J.castSucc 1)
                P.η0)))) ∧
    -- (a)(i) noise bound and (a)(ii), every design
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)))
        atTop (𝓝 1) ∧
      ∀ j : Fin q, (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) →
        Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) /
          Real.sqrt (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) *
            P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q))) atTop (𝓝 0) ∧
        Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) -
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
            P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) /
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop (𝓝 1) ∧
        Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) -
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
            P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) /
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) atTop (𝓝 1)) := by
  have h := P.part2_paper_F hσ hU hd hγd hnd hD hvol
  exact ⟨h.1, h.2.1, h.2.2.1⟩

set_option maxHeartbeats 2000000 in
/-- **`thm:part2`(a)(i)–(ii) on every design, with the paper's hypotheses only**: as `part2_a_every_design_51m`, with
the standing assumption of `thm:part2` ("`log f` varying slowly in frequency at the truth") in place of the whole of
`ass:nlnondeg`. -/
theorem part2_a_every_design_paper_51m {σ0sq : ℝ} (hσ : 0 < σ0sq) (hU : P.U ∈ 𝓝 P.θ0) (hd : 1 ≤ d)
    (hγd : ∀ j, 2 * P.γ j ≤ d) (hslow : SlowVar fun ω : E => Real.exp (P.ℓ P.θ0 P.η0 ω))
    {D : Set E} (hD : Bornology.IsBounded D) (hvol : 0 < (volume (closure D)).toReal) :
    -- (a)(i), every design: the jet terms
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      ∃ Cu : ℝ, 0 < Cu ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) ≤ Cu * P.Jε K n j) ∧
    -- (a)(i), every design: a term of the boundary order, information bound and MSE bound
    (∀ J : Fin q, (d : ℝ) ≤ 2 * P.γ J → ∀ A : ℝ, 0 < A →
      (∀ η > 0, ∃ R : ℝ, ∀ ω : E, R ≤ ‖ω‖ → ‖ω‖ ^ d * P.Dℓ P.θ0 P.η0 ω (Pi.single J 1) ^ 2 ≤ A + η) →
      (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
        ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ K n → P.rawInfo K x σ0sq n (Fin.castSucc J) (Fin.castSucc J) ≤
          ((volume (closure D)).toReal * A * Vd d / (2 * d * (2 * Real.pi) ^ d) * (d / P.s) + ε) *
            Real.log (K n)) ∧
      (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → ∀ (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
        ∀ (Δ : ℕ → Fin (q + 1) → ℝ) (hΔ : ∀ n a, 0 < Δ n a)
          (θhat : ∀ n, EuclideanSpace ℝ (Fin (K n)) → ℝ), (∀ n, Measurable (θhat n)) →
        ∀ c : ℝ, c < 1 / ((volume (closure D)).toReal / (2 * Real.pi) ^ d * A * volume.real (ball (0 : E) 1) *
          (d / P.s) / 2) →
        ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ t ∈ Icc (-(M / √(Real.log (K n)))) (M / √(Real.log (K n))),
          ENNReal.ofReal c < ENNReal.ofReal (Real.log (K n)) *
            ∫⁻ y, ENNReal.ofReal ((θhat n y - P.θ0 J - t) ^ 2) ∂(ProbabilityTheory.multivariateGaussian 0
              ((P.noisyCov K x Δ hΔ σ0sq hσ).Sig n ((t / Δ n J.castSucc) • EuclideanSpace.single J.castSucc 1)
                P.η0)))) ∧
    -- (a)(i) noise bound and (a)(ii), every design
    (∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), (∀ n j, x n j ∈ D) →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) / (((K n : ℕ) : ℝ) / (2 * σ0sq ^ 2)))
        atTop (𝓝 1) ∧
      ∀ j : Fin q, (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
          c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) →
        Tendsto (fun n => P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) /
          Real.sqrt (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) *
            P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q))) atTop (𝓝 0) ∧
        Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q) -
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
            P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) /
          P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) atTop (𝓝 1) ∧
        Tendsto (fun n => (P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j) -
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.last q) ^ 2 /
            P.rawInfo K x σ0sq n (Fin.last q) (Fin.last q)) /
          P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) atTop (𝓝 1))  := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact ⟨fun K x hxD hK => P.rawInfo_jet_le K x σ0sq hσ hD hxD hK,
    fun J hγJ A hA hlim => ⟨fun K x hxD => P.noisy_info_JJ_upper K x σ0sq hσ J hA.le hlim hslow hD hvol hxD,
      fun K hK x hxD Δ hΔ θhat hT c hc =>
        P.noisy_mse_boundary_model hσ J hU hγJ hA hlim hslow hD hvol K hK x hxD Δ hΔ hT hc⟩,
    fun K x hxD hK => P.noisy_part2_a_ii K x σ0sq hσ hd hD hxD hK hγd⟩

/-- **`thm:part2`(a)(iii) on designs without large gaps** (paper level: prop:nlorders' design class, supp/part2.tex
l.114–117: locations in a bounded `D`, repeats allowed, fill distance `≤ C K^{-1/d}` on a set with nonempty interior):
each jet term alone, and with all other coordinates and `σ_ε²` estimated, has information of the order the model
allows; at the boundary order, of order `log n`. Assumption ass:nlnondeg at the truth (`P.NlNondegAt P.η0`). -/
theorem part2_a_iii_nlorders_51m {σ0sq : ℝ} (hσ : 0 < σ0sq) (hd : 1 ≤ d) (hγd : ∀ j, 2 * P.γ j ≤ d)
    (hnd : P.NlNondegAt P.η0) {D : Set E} (hD : Bornology.IsBounded D) :
    ∀ (K : ℕ → ℕ) (x : ∀ n, Fin (K n) → E), QuasiUnifK2 D K x →
      Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P.rawInfo K x σ0sq n (Fin.castSucc j) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ j : Fin q,
        c * P.Jε K n j ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc j)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ J : Fin q, 2 * P.γ J = d →
        c * Real.log ((K n : ℕ) : ℝ) ≤ P2effInfo (P.rawInfo K x σ0sq n) (Fin.castSucc J)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  obtain ⟨hslow, hdiff, hgrad, hbl, hgr⟩ := hnd
  intro K x hQ hK
  obtain ⟨hxD, D₂, hDi, Ch, hfill⟩ := hQ
  exact ⟨P.noisy_hinfo_rep K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hDi hK hfill,
    P.noisy_effInfo_lower_K2 K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hDi hK hfill,
    P.noisy_effInfo_boundary_log_K2 K x σ0sq hσ hd hγd hslow hdiff hgrad hbl hgr hD hxD hDi hK hfill⟩

end MLEJets.Bridge.P1ScoreFamily

namespace MLEJets.Bridge

/-- **`thm:part2`, clauses at the paper's level of generality**: (a)(i)–(ii) on every design for the general
family, (a)(iii) on designs without large gaps (prop:nlorders' class, repeats allowed), the sharp boundary constant of
(a)(iii) on `ass:design` designs with the other coordinates and `σ_ε²` estimated (`part2_a_iii_sharp_51m`, locations
not necessarily distinct), (b) on every design whose information is as large as the model allows
(`part2_b_infoeps_51m`; with `ass:infoeps` in the paper's form: `part2_b_infoeps_paper_51m`), and (a)(iii)+(b) together on designs without large gaps (`part2_paper_F_K2_51m`). -/
theorem thm_part2_paper_all_51m :
    (type_of% @P1ScoreFamily.part2_a_every_design_paper_51m) ∧
    (type_of% @P1ScoreFamily.part2_a_iii_nlorders_51m) ∧
    (type_of% @P1ScoreFamily.part2_a_iii_sharp_51m) ∧
    (type_of% @P1ScoreFamily.part2_b_infoeps_51m) ∧
    (type_of% @P1ScoreFamily.part2_b_infoeps_paper_51m) ∧
    (type_of% @P1ScoreFamily.part2_paper_F_K2_51m) :=
  ⟨@P1ScoreFamily.part2_a_every_design_paper_51m, @P1ScoreFamily.part2_a_iii_nlorders_51m,
    @P1ScoreFamily.part2_a_iii_sharp_51m, @P1ScoreFamily.part2_b_infoeps_51m,
    @P1ScoreFamily.part2_b_infoeps_paper_51m, @P1ScoreFamily.part2_paper_F_K2_51m⟩

/-- **`thm:part2`, clauses with remaining non-paper restrictions**:
(a)(iii) and (b) on the designs of prop:nlorders (fill distance `O(n^{-1/d})` on some set with nonempty interior,
repeated locations allowed: `part2_paper_F_K2_51m`), on the locally regular designs of `ass:nlregular` with distinct
locations (`part2_paper_F_LR_51m`, Construction 4: `constr4HypCN_concrete`, `noisy_hinfo_locreg`; random designs,
`lem:nliid`, not covered), and the earlier
version on all of `D` with distinct points (`part2_paper_F`);
(c) for the affine-link Matérn example with the nuisance at `η₀`: (a)(iii)+(b) with the smoothness estimated
(`affFamilyK_nlbeta_b`; on prop:nlorders designs, fill distance on a subset and repeats allowed:
`affFamilyK_nlbeta_b_nlorders_51m`; on locally regular designs with distinct locations: `affFamilyK_nlbeta_b_LR51`; without design atoms:
`affFamilyK_nlbeta_b_nlorders_paper_51m`, `affFamilyK_nlbeta_b_LR_paper_51m`) and maximum likelihood over the paper's RAW parameter set (`affFamilyK_nlbeta_c_raw_paper_51m`,
`affFamilyK_nlbeta_c_raw_51m`; on prop:nlorders designs: `affFamilyK_nlbeta_c_raw_paper_nlorders_51m`), and the earlier centred-box version (`affFamilyK_nlbeta_c_box_up''_asym`). -/
theorem thm_part2_partial_51m :
    (type_of% @P1ScoreFamily.part2_paper_F_K2_51m) ∧
    (type_of% @P1ScoreFamily.quasiUnifK2_of_quasiUnif) ∧
    (type_of% @P1ScoreFamily.noisy_hinfo_rep) ∧
    (type_of% @P1ScoreFamily.part2_paper_F_LR_51m) ∧
    (type_of% @P1ScoreFamily.noisy_hinfo_locreg) ∧
    (type_of% @MLEJets.Part1Lower.constr4HypCN_concrete) ∧
    (type_of% @GaussianLean.isLPRWeights_nllpr) ∧
    (type_of% @P1ScoreFamily.part2_paper_F) ∧
    (type_of% @P1ScoreFamily.part2_paper_F_sharp) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_b) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_b_nlorders_51m) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_b_LR51) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_b_nlorders_paper_51m) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_b_LR_paper_51m) ∧
    (type_of% @MLEJets.Part1Lower.constr4_mixed_concrete) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_c_raw_paper_nlorders_51m) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_c_raw_paper_51m) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_c_raw_51m) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_c_box_Far_U51m) ∧
    (type_of% @MLEJets.NlBetaW.affK_blocksEv_raw) ∧
    (type_of% @MLEJets.NlBetaW.affFamilyK_nlbeta_c_box_up''_asym) ∧
    (type_of% @MLEJets.NlBeta.wpar_exists) :=
  ⟨@P1ScoreFamily.part2_paper_F_K2_51m, @P1ScoreFamily.quasiUnifK2_of_quasiUnif, @P1ScoreFamily.noisy_hinfo_rep,
    @P1ScoreFamily.part2_paper_F_LR_51m, @P1ScoreFamily.noisy_hinfo_locreg, @MLEJets.Part1Lower.constr4HypCN_concrete,
    @GaussianLean.isLPRWeights_nllpr,
    @P1ScoreFamily.part2_paper_F, @P1ScoreFamily.part2_paper_F_sharp, @MLEJets.NlBetaW.affFamilyK_nlbeta_b, @MLEJets.NlBetaW.affFamilyK_nlbeta_b_nlorders_51m,
    @MLEJets.NlBetaW.affFamilyK_nlbeta_b_LR51, @MLEJets.NlBetaW.affFamilyK_nlbeta_b_nlorders_paper_51m,
    @MLEJets.NlBetaW.affFamilyK_nlbeta_b_LR_paper_51m, @MLEJets.Part1Lower.constr4_mixed_concrete,
    @MLEJets.NlBetaW.affFamilyK_nlbeta_c_raw_paper_nlorders_51m,
    @MLEJets.NlBetaW.affFamilyK_nlbeta_c_raw_paper_51m, @MLEJets.NlBetaW.affFamilyK_nlbeta_c_raw_51m,
    @MLEJets.NlBetaW.affFamilyK_nlbeta_c_box_Far_U51m, @MLEJets.NlBetaW.affK_blocksEv_raw,
    @MLEJets.NlBetaW.affFamilyK_nlbeta_c_box_up''_asym, @MLEJets.NlBeta.wpar_exists⟩

end MLEJets.Bridge
