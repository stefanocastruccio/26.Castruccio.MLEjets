import MLEJets.Bridge.P2CNuisMLExistH_52c
import MLEJets.Bridge.P2NlBetaBase

/-!
# `thm:part2`(c): joint maximum likelihood over a compact nuisance set, reduction to the paper's four uniform
inputs

Main text `thm:part2` (`sections/part2.tex` l.20–41), clause (c) l.36–37; supplement `supp/part2.tex` l.536–539
(maximisation over `Θ × H₁ × S`, `H₁ = H`), proof of `prop:nlbeta`(c) l.594–629: the paper verifies
`thm:far-U` with `𝒫 = Θ × H × S`, i.e. the near region (U1) and the far region (U2) UNIFORMLY over the nuisance set.

`P2IsCovModel.nlbeta_c2_base_cov` proves the expansion of every maximiser over `U × {η₀}` from the far
bound, (d3), (K) and the chaos bound at `η₀`. Here the same is done for an arbitrary nuisance set `H ∋ η₀` (the
comparison point is `η₀`, so no contiguity is used):

* **`P2IsCovModel.expand_joint_cov_52c`** (generic, any Gaussian covariance model of Part 2): every exact JOINT
  maximiser over `Uₙ × H` satisfies `Expand ϑ̂ η₀`, given
  - (FarH) the far bound on `P2far(2, U, H) = {|β − β₀| ≥ 2/L} × H`;
  - (d3H) the uniform quadratic approximation of `Lₙ(u,η) − Lₙ(0,η)` by `uᵀZₙ(η₀) − ½uᵀΓₙ(η₀)u` on balls,
    uniformly in `η ∈ H`;
  - (KH) the divergence bound `𝒦ₙ(u,η) ≥ c|u|² − C` on the near region, uniformly in `η ∈ H`;
  - (ChH) the chaos bound on the near region, uniformly in `η ∈ H`;
  - the eigenvalue bounds of `Γₙ(η₀)` and balls inside the near region.
  With `H = {η₀}` these are exactly the inputs of `nlbeta_c2_base_cov`.
* **`affFamilyK_nlbeta_c_jointH_52c`**: for the (c) model over the paper's raw `Θ × H × S`, `H` compact, the
  existence of a stage-statistic joint maximiser (`affModelK_exists_isMax_jointH_52c`) together with the expansion of
  every joint maximiser from (FarH), (d3H), (KH), (ChH).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Skeleton

open MeasureTheory Filter Topology Matrix ProbabilityTheory MLEJets.Bridge GaussianLean
open AsymptoticStats (UnifQuadApproxOn UnifScoreApprox Contig)
open scoped ENNReal

variable {q r : ℕ} {M : P2Model q r}

/-- **Joint ML over `Uₙ × H` for a Gaussian covariance model of Part 2, from the four uniform-in-`η` inputs**
((FarH), (d3H), (KH), (ChH); see the module docstring). `η₀ ∈ H` (the paper's `H ∋ η₀`, supp l.538). -/
theorem _root_.MLEJets.Bridge.P2IsCovModel.expand_joint_cov_52c
    {Sig : ∀ n, P2Vec q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSig : ∀ n, Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {SigN : ∀ n, P2Vec q → P2Vec r → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    {dSigN : ∀ n, P2Vec r → Fin q → Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ}
    (hc : P2IsCovModel M Sig dSig SigN dSigN) (iβ : Fin q) (Lh : ℕ → ℝ) (U : ℕ → Set (P2Vec q))
    {H : Set (P2Vec r)} (hη0 : M.η0 ∈ H)
    (hfar : P2FarBound M (P2far M iβ Lh 2 U H))
    (hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec q) T ⊆ P2near M iβ Lh 2 U n)
    (hEig : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0))
    (hd3 : UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb hc.cov.toExper hc.cov.toExper.η₀)
      (fun n u η ω => hc.cov.toExper.L n u η ω - hc.cov.toExper.L n 0 η ω)
      (fun n => hc.cov.toExper.Z n hc.cov.toExper.η₀) (fun n => hc.cov.toExper.Γ n hc.cov.toExper.η₀) H)
    {c C₀ : ℝ} (hc0 : 0 < c)
    (hkl : ∀ᶠ n in atTop, ∀ u ∈ P2near M iβ Lh 2 U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ hc.cov.klM n u.ofLp η)
    (hfarC : ∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (hc.cov.Sig n 0 hc.cov.η₀) {y | ∃ u ∈ {u : Fin q → ℝ | WithLp.toLp 2 u ∈
        P2near M iβ Lh 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((hc.cov.wh n hc.cov.η₀)ᵀ * hc.cov.chaosMat n u η * hc.cov.wh n hc.cov.η₀) y -
            (hc.cov.chaosMat n u η).trace)|} ≤ ε) :
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro uh eh hmax
  have hcmp : P2LowerTight (M.QM M.η0) (fun n ω => M.L n 0 M.η0 ω) := fun ε hε =>
    ⟨0, Eventually.of_forall fun n => by
      have h : {ω | M.L n 0 M.η0 ω < -0} = (∅ : Set M.Ω) := by
        ext ω; simp [M.L_base n ω]
      rw [h, measure_empty]; exact zero_le⟩
  have hcov : ∀ n, ∀ u ∈ U n, u ∉ P2near M iβ Lh 2 U n → ∀ η ∈ H, (u, η) ∈ P2far M iβ Lh 2 U H n := by
    intro n u hu hnu η hη
    refine ⟨hu, ?_, hη⟩
    by_contra hc
    exact hnu ⟨hu, lt_of_not_ge hc⟩
  have h0 : ∀ᶠ n in atTop, (0 : P2Vec q) ∈ U n := by
    filter_upwards [hUb 0] with n hn
    exact (hn (Metric.mem_closedBall_self le_rfl)).1
  have hin := M.max_in_near hcov h0 hη0 (by intro K; exact hfar K) hcmp (M.isAsMax_of_max hmax)
  have hsubn : ∀ n, P2near M iβ Lh 2 U n ⊆ U n := fun n u hu => hu.1
  have hnearmax := M.isAsMax_near hsubn (M.isAsMax_of_max hmax) hin
  have hC := hc.covLik
  have hη : M.η0 = hc.cov.η₀ := hC.η₀_eq.symm
  exact expand_of_covPath_of_far hc.cov (M.QM M.η0) (fun n ω => WithLp.toLp 2 (M.data n ω))
    (fun n => (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (hC.data_meas n)) hC.map_data
    hUb (Lik := M.L) (fun n => (hc.likPath n).mono fun ω h u η _ => h u η) (Z := fun n => M.Z n M.η0)
    hC.Z_eq hC.Γ_eq hEig hnearmax hd3 hc0 hkl (fun hc' _ hε => hfarC hc' hε) hη0
    (by rw [hη]; exact Contig.refl _)

end GaussianLean.Skeleton

namespace MLEJets.NlBetaW

open MLEJets.NlBeta MLEJets.Bridge
open Filter Topology MeasureTheory Set GaussianLean GaussianLean.Skeleton Matrix
open AsymptoticStats (UnifQuadApproxOn)
open ProbabilityTheory (multivariateGaussian)
open scoped ENNReal

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (Wq : WPar βm β0) (τ0 : ℝ) (η0 : P2Vec r)

set_option maxHeartbeats 4000000 in
/-- **`thm:part2`(c), maximum likelihood over all parameters jointly, the nuisance maximised over a COMPACT `H`**
(the paper's `H₁ = H`, supp l.536–539), for the (c) model on prop:nlorders designs, any `d`, from the paper's four
uniform inputs over the nuisance set (stated for the covariance data `affCovK` of the model):
(FarH) the far bound on `{|β − β₀| ≥ 2/L} × H`; (d3H) the uniform quadratic approximation on balls, uniformly in
`η ∈ H`; (KH) `𝒦ₙ(u,η) ≥ c|u|² − C` on the near region, uniformly in `η ∈ H`; (ChH) the chaos bound on the near
region, uniformly in `η ∈ H`. Conclusion: a stage-statistic joint maximiser over `Θr × H` exists, and EVERY joint
maximiser is efficient under `P₀`. -/
theorem affFamilyK_nlbeta_c_jointH_52c (hd : 1 ≤ d) (s : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ)
    (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d))
    (σ0sq : ℝ) (hσ : 0 < σ0sq) (hL : ∀ n, L n = Lsc β0 (K n))
    {D D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hDi : (interior D₂).Nonempty)
    (hxD : ∀ n j, xd n j ∈ D)
    (A0 : P2Atoms (2 + 1) r K) (hK : Tendsto K atTop atTop) {Ch : ℝ}
    (hfill : ∀ᶠ n in atTop, ∀ y ∈ D₂, ∃ i, dist (xd n i) y ≤ Ch * ((K n : ℕ) : ℝ) ^ (-(1 / (d : ℝ))))
    {cK' : ℝ} (hcK' : 0 < cK') (hKn : ∀ᶠ n : ℕ in atTop, cK' * (n : ℝ) ≤ (K n : ℝ))
    (w : ℝ → ℝ) (Cn : ℝ) (hw : ∀ t, 0 ≤ w t) (hCn : 0 ≤ Cn)
    (Θr : Set (Fin 3 → ℝ)) (hΘc : IsCompact Θr) {slo : ℝ} (hslo : 0 < slo) (hΘσ : ∀ v ∈ Θr, slo ≤ v 2)
    (hΘ0 : Θr ∈ 𝓝 ![0, 0, σ0sq])
    {H : Set (P2Vec r)} (hHc : IsCompact H) (hη0 : η0 ∈ H) (haH : ContinuousOn a H) :
    let M := affModelK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let C := affCovK a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn
    let U := fun n => {v : P2Vec (2 + 1) |
      rawV ((linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ L K xd σ0sq) σ0sq L n v.ofLp ∈ Θr}
    -- (FarH)
    P2FarBound M (P2far M 1 L 2 U H) →
    -- (d3H)
    UnifQuadApproxOn (GaussianLean.Skeleton.LK.Pb C.toExper C.toExper.η₀)
      (fun n u η ω => C.toExper.L n u η ω - C.toExper.L n 0 η ω) (fun n => C.toExper.Z n C.toExper.η₀)
      (fun n => C.toExper.Γ n C.toExper.η₀) H →
    -- (KH)
    (∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ P2near M 1 L 2 U n, ∀ η ∈ H,
      c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u.ofLp η) →
    -- (ChH)
    (∀ {c' : ℝ}, 0 < c' → ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ T : ℝ, ∀ᶠ n in atTop,
      multivariateGaussian 0 (C.Sig n 0 C.η₀) {y | ∃ u ∈ {u : Fin (2 + 1) → ℝ | WithLp.toLp 2 u ∈
        P2near M 1 L 2 U n}, T < ‖u‖ ∧ ∃ η ∈ H, c' * ‖u‖ ^ 2 ≤
          |(1 / 2) * (quadForm ((C.wh n C.η₀)ᵀ * C.chaosMat n u η * C.wh n C.η₀) y -
            (C.chaosMat n u η).trace)|} ≤ ε) →
    (∃ uh eh, M.IsMax M.L U H uh eh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat uh ∧
      (affCNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ).toGauss.IsStageStat eh) ∧
    ∀ uh eh, M.IsMax M.L U H uh eh → M.Expand uh M.η0 := by
  intro M C U hfar hd3 hkl hfarC
  have hpos : ∀ p ∈ Θr, 0 < p 2 := fun p hp => hslo.trans_le (hΘσ p hp)
  have h0 : ![0, 0, σ0sq] ∈ Θr := mem_of_mem_nhds hΘ0
  refine ⟨affModelK_exists_isMax_jointH_52c a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn hΘc hpos h0 hHc
    ⟨η0, hη0⟩ haH, ?_⟩
  -- balls inside the near region
  have hΔ0 := affNat_natΔ_tendsto_zero_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK
    hfill
  obtain ⟨hLpos, hΔL⟩ := affFamily_slab_K2r a ha hdm hmβ Wq τ0 η0 hd L K xd σ0sq hσ hL hD hDi hxD trivial A0 hK
    hfill w Cn
  have hUb0 := rawV_ball hσ hΔ0 hΔL hΘ0
  have hUb : ∀ T : ℝ, ∀ᶠ n in atTop, Metric.closedBall (0 : P2Vec (2 + 1)) T ⊆ P2near M 1 L 2 U n := by
    intro T
    set T' := max T 0 + 1 with hT'
    have hT'0 : 0 < T' := by positivity
    have hΔL' : Tendsto (fun n => |(affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).Δ n 1 * L n|)
        atTop (𝓝 0) := by simpa using hΔL.abs
    have hev := hΔL'.eventually (gt_mem_nhds (show (0 : ℝ) < 2 / T' by positivity))
    filter_upwards [hUb0 T, hev, hLpos] with n h1 h2 h3 u hu
    refine ⟨h1 hu, ?_⟩
    have hu' : |u 1| ≤ T' := by
      have := PiLp.norm_apply_le u 1
      rw [Real.norm_eq_abs] at this
      have := mem_closedBall_zero_iff.1 hu
      linarith [le_max_left T 0]
    have hΔpos : 0 < M.Δ n 1 := (linkNlBeta a Wq.data ha hdm hmβ τ0 η0).natΔ_pos L K xd σ0sq n 1
    rw [abs_mul, lt_div_iff₀ h3, abs_of_pos hΔpos]
    rw [abs_mul, abs_of_pos h3] at h2
    have h2' : |(affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).Δ n 1| * L n < 2 / T' := h2
    have e : |(affModelNat a ha hdm hmβ Wq τ0 η0 L K xd σ0sq hσ A0 w Cn).Δ n 1| = M.Δ n 1 := by
      exact abs_of_pos hΔpos
    rw [e] at h2'
    calc M.Δ n 1 * |u 1| * L n ≤ M.Δ n 1 * T' * L n := by gcongr
      _ = (M.Δ n 1 * L n) * T' := by ring
      _ < 2 / T' * T' := mul_lt_mul_of_pos_right h2' hT'0
      _ = 2 := by field_simp
  -- the eigenvalue bounds of `Γₙ(η₀)`
  obtain ⟨hinfo, -, -, -⟩ := affFamilyK_nlbeta_b_nlorders_paper_51m a ha hdm hmβ Wq τ0 η0 s hs hd L K xd σ0sq hσ
    hL hD hDi hxD A0 hK hfill hcK' hKn w Cn hw hCn
  obtain ⟨-, ce, Ce, hce, hev⟩ := hinfo
  have hEig : GaussianLean.Skeleton.LK.EigBdd (fun n => M.Γn n M.η0) :=
    MLEJets.MeanE.eigBdd_of_euclid hce (hev.mono fun n hn => hn.2.2)
  obtain ⟨c, C₀, hc0, hkl'⟩ := hkl
  exact (affModelK_isCovModel a ha hdm hmβ Wq τ0 η0 s L K xd σ0sq hσ A0 w Cn).expand_joint_cov_52c 1 L U hη0
    hfar hUb hEig hd3 hc0 hkl' hfarC

end MLEJets.NlBetaW
