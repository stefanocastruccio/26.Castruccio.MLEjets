import MLEJets.Bridge.P2NlBetaC2
import MLEJets.GaussianD1P23
import MLEJets.GaussianB
import MLEJets.Bridge.ConcreteLinks

/-!
# Part 2, `prop:nlbeta` on `H = H₁ = {η₀}` with the tool `thm:lk-main` replaced by its base-point content

Paper: `supp/part2.tex`, proof of `prop:nlbeta`(b),(c) (l. 594–629). With `H = H₁ = {η₀}` the proofs use
`thm:lk-main` only at the base point: (a) LAN at `η₀`, (b) the one-step expansion at `η* = η₀`, (c) at `η = η₀`
(trivial: `Γₙ(η₀) - Γₙ(η₀) = 0`, `Zₙ(η₀) - Zₙ(η₀) = 0`), the comparison point `η_c = η₀` (`Lₙ(0,η₀) = 0`, no
contiguity), and (d1) on the near region only. This file states (b) and (c) with exactly these inputs, and reduces
(d1) on the near region for a Gaussian covariance model to (d3) and the far-region chaos bound on that region, the
(K) lower bound being turned into the Gaussian divergence `𝒦ₙ` (`toReal_klDiv_eq_klM`).

* `P2Model.expand_of_cov_base`: (d1) over `Uₙ × {η₀}` from `P2CovLik`, `P2LikPath`, `EigBdd Γₙ(η₀)`, (d3) on
  `{η₀}`, `𝒦ₙ(u,η₀) ≥ c|u|² - C` on `Uₙ` and the far-region chaos bound on `Uₙ` (`expand_of_covPath_of_far`;
  contiguity is `Contig.refl`);
* `P2IsCovModel.klM_of_hypK`: (K) on `Uₙ` gives `𝒦ₙ(u,η₀) ≥ c|u|² - C` for the covariance data of the model;
* **`P2Design.nlbeta_c2_base`**: `prop:nlbeta`(c) on `{η₀}` from the regions at `C₀ = 2` and (d1) on the near region
  (no field of `P2LkMain`);
* **`P2IsCovModel.nlbeta_c2_base_cov`**: the same with (d1) reduced to (d3) and the far-region chaos bound on
  `P2near(2,U) × {η₀}`;
* **`P2Design.nlbeta_ab_base`**: `prop:nlbeta`(a),(b) on `{η₀}` from LAN at `η₀` and the uniform score/information
  approximations at `η₀` (no field of `P2LkMain`).

No `sorry`, no `axiom`.
-/

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge GaussianLean
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox Contig)
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {q r : ℕ} {M : P2Model q r}

namespace P2Model

/-- **(d1) over `Uₙ × {η₀}` for a Gaussian covariance model, from its analytic inputs on `Uₙ`**: (d3) on `{η₀}`, the
Kullback–Leibler lower bound on `Uₙ` and the far-region chaos bound on `Uₙ` (`expand_of_covPath_of_far`, with
`η₁ = η₀`, contiguity `Contig.refl`). -/
theorem expand_of_cov_base {C : CovData M.N q (P2Vec r)} (hC : P2CovLik M C) (hpath : P2LikPath M C)
    {U : ℕ → Set (P2Vec q)} (hU : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n)
    (hEig : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0))
    (hd3 : UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
      (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) {M.η0})
    {c C₀ : ℝ} (hc : 0 < c) (hkl : ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp M.η0)
    (hfar : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ U n}, T < ‖u‖ ∧
        ∃ η ∈ ({M.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y - (C.chaosMat n u η).trace)|} ≤ ε) :
    ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r), M.IsAsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hη : M.η0 = C.η₀ := hC.η₀_eq.symm
  exact expand_of_covPath_of_far C (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hU (Lik := M.L) (fun n => (hpath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hmax hd3 hc
    (hkl.mono fun n hn u hu η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hn u hu)
    (fun hc' _ hε => hfar hc' hε) (Set.mem_singleton M.η0) (by rw [hη]; exact Contig.refl _)

end P2Model

/-- **(K) gives the Gaussian divergence lower bound** for the covariance data of a `P2IsCovModel`:
`KL(P_{0,η₀} ‖ P_{u,η₀}) ≥ c|u|² - C` on `Uₙ` (second half of (K)) is `𝒦ₙ(u,η₀) ≥ c|u|² - C`
(`klDiv_map_ofLp`, `klDiv_multivariateGaussian_ne_top`, `CovData.toReal_klDiv_eq_klM`). -/
theorem _root_.MLEJets.Bridge.P2IsCovModel.klM_of_hypK {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hc : P2IsCovModel M Sig dSig SigN dSigN) {U : ℕ → Set (P2Vec q)} (hK : M.HypK U) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, c * ‖u‖ ^ 2 - C₀ ≤ hc.cov.klM n u.ofLp M.η0 := by
  obtain ⟨c, C₀, hc0, hev⟩ := hK
  refine ⟨c, C₀, hc0, hev.mono fun n hn u hu => ?_⟩
  have hS : ∀ v : P2Vec q, Sig n v = hc.cov.Sig n v.ofLp hc.cov.η₀ := fun v => by
    rw [← hc.Sig_eq, hc.SigN_eq]; rfl
  have h2 := (hn u hu).2
  rw [hc.Pn_eq n u, hc.Pn_eq n 0, GaussianLean.klDiv_map_ofLp, hS u, hS 0] at h2
  have hne := AsymptoticStats.klDiv_multivariateGaussian_ne_top (hc.cov.Sig n u.ofLp hc.cov.η₀)
    (hc.cov.Sig n (WithLp.ofLp (0 : P2Vec q)) hc.cov.η₀) (hc.cov.Sig_pd n _ _) (hc.cov.Sig_pd n _ _)
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hne).1 h2
  rw [show (WithLp.ofLp (0 : P2Vec q) : Fin q → ℝ) = 0 from rfl, CovData.toReal_klDiv_eq_klM] at h3
  exact h3

namespace P2Design

variable (D : P2Design M)

/-- **`prop:nlbeta`(c) on `H = H₁ = {η₀}` from the regions at `C₀ = 2` and (d1) on the near region**: as
`nlbeta_c2_singleton`, without `P2LkMain`. The comparison point is `η_c = η₀` (`Lₙ(0,η₀) = 0`, so no contiguity is
used), and `thm:lk-main`(d1) is needed only for the hypotheses on `P2near(4,calU) × P2near(2,U) × {η₀}`. -/
theorem nlbeta_c2_base (nobs : ℕ → ℝ) (iβ : Fin q) (Lh : ℕ → ℝ) (U calU : ℕ → Set (P2Vec q))
    (hfar : P2HypCorFarNoise2 D iβ Lh U {M.η0}) (hnear : P2HypNlBetaNear2 D nobs iβ Lh U calU {M.η0})
    (hd1 : M.AllHyp nobs (P2near M iβ Lh (2 * 2) calU) (P2near M iβ Lh 2 U) {M.η0} {M.η0} →
      ∀ (uh : ℕ → M.Ω → P2Vec q) (eh : ℕ → M.Ω → P2Vec r),
        M.IsAsMax M.L (P2near M iβ Lh 2 U) {M.η0} uh eh → M.Expand uh M.η0)
    (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hall := hnear hb hdes {M.η0} subset_rfl isClosed_singleton ⟨M.η0, rfl⟩
  have hfb := hfar hb hdes
  have hcmp : P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 M.η0 ω) := fun ε hε =>
    ⟨0, Eventually.of_forall fun n => by
      have h : {ω | M.L n 0 M.η0 ω < -0} = (∅ : Set M.Ω) := by
        ext ω; simp [M.L_base n ω]
      rw [h, measure_empty]; exact zero_le⟩
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P2near M iβ Lh 2 U n → ∀ η ∈ ({M.η0} : Set (P2Vec r)),
      (u, η) ∈ P2far M iβ Lh 2 U {M.η0} n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ U n := by
    filter_upwards [hall.1.U_ball 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 (Set.mem_singleton M.η0) (by intro K; exact hfb K) hcmp
    (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P2near M iβ Lh 2 U n ⊆ U n := fun n u hu => hu.1
  exact hd1 hall uh eh (M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin)

/-- **`prop:nlbeta`(a),(b) on `H = {η₀}` without `P2LkMain`**: `ass:infoeps`, LAN at `η₀` (input `hlan`), the
stability in the nuisance (trivial at `η = η₀`), and the one-step expansion at `η* = η₀`
(`p2_expand_oneStep_of_unif`: the uniform score approximation `hscore` and information approximation `hinfo'` at
`η₀`, the eigenvalue bounds of `Γₙ(η₀)` from (F4)). -/
theorem nlbeta_ab_base (nobs : ℕ → ℝ) (e : Fin q) {m : ℕ → ℕ} {z : ∀ n, M.Ω → EuclideanSpace ℝ (Fin (m n))}
    {E : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ} {Dm : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hG : M.IsGaussian z E Dm) (hlan : M.LAN M.η0)
    (hscore : UnifScoreApprox (Ω := fun _ => M.Ω) (fun _ => M.QM M.η0)
      (fun n v ω => WithLp.ofLp (M.score n (WithLp.toLp 2 v) M.η0 ω)) (fun n ω => WithLp.ofLp (M.Z n M.η0 ω))
      (fun n => M.Γn n M.η0))
    (hinfo' : M.InfoUnif M.η0)
    (hinfo : D.HypNlBetaInfo e) (hloc : D.HypNlBetaLocal nobs {M.η0}) (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    D.InfoEps e ∧ M.LAN M.η0 ∧
    (∀ η ∈ ({M.η0} : Set (P2Vec r)), Tendsto (fun n => M.Γn n η - M.Γn n M.η0) atTop (𝓝 0) ∧
      TendstoInMeasure (M.QM M.η0) (fun n ω => M.Z n η ω - M.Z n M.η0 ω) atTop 0) ∧
    (∀ (ηs : P2Vec r), ηs ∈ ({M.η0} : Set (P2Vec r)) → ∀ (calU : ℕ → Set (P2Vec q)), (∀ n, Convex ℝ (calU n)) →
      (∀ T, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ calU n) →
      ∀ ut Ihat T, P2OP (M.QM M.η0) ut → M.AdmissibleI ηs ut Ihat → M.IsOneStep ηs calU ut Ihat T →
        ∀ η ∈ ({M.η0} : Set (P2Vec r)), M.Expand T η) := by
  obtain ⟨hL, -, -⟩ := hloc hb hdes
  obtain ⟨c, C, hc, hEig, -⟩ := hL.2.2.1
  refine ⟨hinfo hb hdes, hlan, fun η hη => ?_, fun ηs hηs calU _ hballs ut Ihat T hut hadm hT η hη => ?_⟩
  · rw [Set.mem_singleton_iff.1 hη]
    simp only [sub_self]
    exact ⟨tendsto_const_nhds, tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)⟩
  · rw [Set.mem_singleton_iff.1 hη]
    rw [Set.mem_singleton_iff.1 hηs] at hadm hT
    exact P2Model.p2_expand_oneStep_of_unif hG hc hEig hscore hinfo' hballs hut hadm hT

end P2Design

/-- **`prop:nlbeta`(c) on `H = H₁ = {η₀}` for a Gaussian covariance model, (d1) reduced to its analytic inputs on the
near region**: (d3) on `{η₀}` and the far-region chaos bound on `P2near(2,U)` for `hc.cov`; (K) on `P2near(2,U)`
(part of the near hypotheses) gives the divergence bound (`klM_of_hypK`), (F4) the eigenvalue bounds. -/
theorem _root_.MLEJets.Bridge.P2IsCovModel.nlbeta_c2_base_cov {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hc : P2IsCovModel M Sig dSig SigN dSigN) (D : P2Design M) (nobs : ℕ → ℝ) (iβ : Fin q) (Lh : ℕ → ℝ)
    (U calU : ℕ → Set (P2Vec q))
    (hfar : P2HypCorFarNoise2 D iβ Lh U {M.η0}) (hnear : P2HypNlBetaNear2 D nobs iβ Lh U calU {M.η0})
    (hd3 : UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω) (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀)
      (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) {M.η0})
    (hfarC : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈ P2near M iβ Lh 2 U n},
        T < ‖u‖ ∧ ∃ η ∈ ({M.η0} : Set (P2Vec r)), c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε)
    (hb : D.nlbeta) (hdes : D.fill ∨ D.locregBeta) :
    ∀ uh eh, M.IsMax M.L U {M.η0} uh eh → M.Expand uh M.η0 := by
  refine D.nlbeta_c2_base nobs iβ Lh U calU hfar hnear (fun hAll uh eh hmax => ?_) hb hdes
  obtain ⟨c, K, hc0, hev, -⟩ := hAll.2.2.2.2.1
  obtain ⟨c', C₀, hc', hkl⟩ := hc.klM_of_hypK hAll.2.2.2.2.2.2.2.2.1
  exact M.expand_of_cov_base hc.covLik hc.likPath hAll.1.U_ball (MLEJets.MeanE.eigBdd_of_euclid hc0 hev) hd3 hc'
    hkl hfarC uh eh hmax

end GaussianLean.Skeleton
