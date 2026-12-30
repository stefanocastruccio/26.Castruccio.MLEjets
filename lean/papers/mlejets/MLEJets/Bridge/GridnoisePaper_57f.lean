import MLEJets.Bridge.Gridnoise_56w
import MLEJets.Bridge.CoverageNoisy_57f
import MLEJets.Bridge.CorRemlPaper_55j

/-!
# `thm:gridnoise` (= `thm:main4`), regular grids with measurement error, main text

`sections/part2.tex` l.51, outline `supp/outlines.tex` l.57. Hypotheses throughout: those of `thm:nugget`; `ass:infoeps` is derived
(`gridnoise_56w`), so `thm:efficiency` and `thm:part2` apply. Bundle: `thm_gridnoise_paper_57f`.

No `sorry`, no new axiom.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix Set GaussianLean GaussianLean.Skeleton GaussianLean.Skeleton.LK Metric
open MLEJets.MeanE ProbabilityTheory

variable {q r d : ℕ} (P : P1ScoreLocal' q (P2Vec r) d) (hd : 1 ≤ d)
  (hB : GradB2_56d (P.ℓ P.θ0 P.η0) (fun a ω => P.Dℓ P.θ0 P.η0 ω (Pi.single a 1)) P.γ) (hγd : ∀ j, 2 * P.γ j ≤ d)
  {σ : ℝ} (hσ : 0 < σ) {Dd : Set (EuclideanSpace ℝ (Fin d))} {h : ℕ → ℝ} {K : ℕ → ℕ} {m : ∀ n, Fin (K n) → Fin d → ℤ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)}
  (G : GridDesign_56d Dd h K m x) {N : ℕ → ℝ} {c₁ c₂ : ℝ} (hN : NoiseFreq_56d d P.s h N c₁ c₂)
  {Γ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hC : P.AssCNoise_56d Dd σ h N Γ)

section AnyExt

variable (D : P1ScoreLocal.RetData (P1ScoreLocal'.toLocal P)) {R : ℝ} (hR : 0 < R)

local notation "Q" => P1ScoreLocal.RetData.extend D R hR
local notation "Δw" => P1ScoreFamily.natΔ (Q) K x σ
local notation "Cw" => P1ScoreFamily.noisyCov (Q) K x (Δw) (P1ScoreFamily.natΔ_pos (Q) K x σ) σ hσ

include hd hB hγd hσ G hN hC in
lemma gridnoise_jet_57f : (Q).InfoEpsJet K x σ :=
  (P1ScoreLocal'.infoEpsJet_ext_53x P K x σ D hR).2 (P.gridnoise_56w hd hB hγd hσ G hN hC).2.1.1

include hd G in
lemma gridnoise_card_57f : Tendsto (fun n => ((K n : ℕ) : ℝ)) atTop atTop :=
  card_grid_56d hd G.pos G.tendsto G.bdd G.vol G.frontier G.grid

include G in
lemma gridnoise_mem_57f (n : ℕ) (j : Fin (K n)) : x n j ∈ Dd := by
  rw [G.x_eq n]; exact (G.grid n _).2 ⟨j, rfl⟩

lemma D2c_ext_57f {ηs : P2Vec r} (hηs : ηs ∈ (Q).H') (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U) :
    ∀ a ω, ContinuousOn (fun θ => (Q).D2ℓ a θ ηs ω) (Q).U := fun a ω =>
  ((hD2c a ω).mono fun θ hθ => D.W_sub hθ).congr fun θ hθ => D.D2ℓe_eq R hR hθ hηs a ω

include hd hB hγd G hN hC in
/-- **The normalised information converges to the limit `Γ` of the normalised Whittle information**, at every value `η` of the nuisance. -/
theorem gridnoise_Gamma_57f {η : P2Vec r} (hη : η ∈ (Q).H') :
    Tendsto (fun n => (Cw).covData.toExper.Γ n η) atTop (𝓝 Γ) := by
  have hw := P.gridnoise_56w hd hB hγd hσ G hN hC
  have h1 := ((Q).infoUnif_noisy_57f K x σ hσ (D.W_open.mem_nhds D.θ0_mem) hd hγd (gridnoise_card_57f hd G) G.bdd
    (gridnoise_mem_57f G) (gridnoise_jet_57f P hd hB hγd hσ G hN hC D hR)).2.1 η hη
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  have h2 := (h1 a b).add (hw.2.2.1 a b)
  rw [zero_add] at h2
  have hpos : ∀ c, ∀ᶠ n in atTop, 0 < P.rawInfo_53x K x σ n c c := fun c => by
    filter_upwards [(hw.2.2.1 c c).eventually (lt_mem_nhds (hC.posDef.diag_pos (i := c)))] with n hn
    by_contra hcon
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 hcon)] at hn
    simp at hn
  refine h2.congr' ?_
  filter_upwards [hpos a, hpos b] with n ha hb
  have e : (Cw).covData.info n (Q).η0 a b = P.rawInfo_53x K x σ n a b /
      (√(P.rawInfo_53x K x σ n a a) * √(P.rawInfo_53x K x σ n b b)) := by
    set A := P2Atoms.triv (q + 1) r K
    have hΓ : (Cw).covData.info n (Q).η0 = ((Cw).toModel A).Γn n (Q).η0 := (((Cw).isCovModel A).Γn_eq_info n (Q).η0).symm
    have hI : ((Cw).toModel A).Info n 0 ((Cw).toModel A).η0 = (Q).rawInfo K x σ n :=
      (Q).noisy_info_eq K x σ hσ (Δw) ((Q).natΔ_pos K x σ) A n
    have hr := P.rawInfo_ext_53x K x σ D hR
    have hN : ∀ c, 0 < P.rawInfo_53x K x σ n c c → (Δw) n c = (√(P.rawInfo_53x K x σ n c c))⁻¹ := fun c hc => by
      unfold P1ScoreFamily.natΔ
      rw [hr, if_pos hc]
    have h3 : ((Cw).toModel A).Γn n (Q).η0 = P2norm ((Δw) n) ((Q).rawInfo K x σ n) := by
      rw [← hI]; rfl
    rw [hΓ, h3, P2norm_apply, hr, hN a ha, hN b hb, div_eq_mul_inv, mul_inv]
    ring
  show _ = (Cw).covData.info n η a b
  rw [e]; ring

include hd hB hγd G hN hC in
/-- **One step** (`thm:part2`(b)): pilot within a few standard errors, nuisance at any `η*`; data under any `P_{ϑ₀,η}`. -/
theorem gridnoise_onestep_57f {η : P2Vec r} (hη : η ∈ (Q).H') {ηs : P2Vec r} (hηs : ηs ∈ (Q).H')
    (hD2c : ∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U)
    {Tl : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Fin (q + 1) → ℝ}
    (hT : AsymptoticStats.BddP (Pb (Cw).covData.toExper η) (fun n ω => ‖Tl n ω‖))
    {Il : ∀ n, EuclideanSpace ℝ (Fin (K n)) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hadm : ∀ i j, AsymptoticStats.ConvP (Pb (Cw).covData.toExper η)
      (fun n (ω : EuclideanSpace ℝ (Fin (K n))) => Il n ω i j -
        (kLin_53p (Δw) σ n (Tl n ω) i)⁻¹ * (Cw).covData.toExper.I n (P1ScoreFamily.noisyLinG (Δw) σ n (Tl n ω)) ηs i j *
          (kLin_53p (Δw) σ n (Tl n ω) j)⁻¹)) :
    (Q).EffK_55i K x σ hσ (fun n ω => oneStepLin_53p (Δw) σ n (Tl n ω) (Il n ω)
      ((Cw).covData.toExper.sc n (P1ScoreFamily.noisyLinG (Δw) σ n (Tl n ω)) ηs ω)) η :=
  (Q).part2_b_onestep_lin_55i K x σ hσ (D.W_open.mem_nhds D.θ0_mem) hd hγd (gridnoise_card_57f hd G) G.bdd (gridnoise_mem_57f G)
    (gridnoise_jet_57f P hd hB hγd hσ G hN hC D hR) hη hηs (D2c_ext_57f P D hR hηs hD2c) hT hadm

include hd hB hγd G hN hC in
/-- **Explicit limit law, standard errors, coverage**, for every efficient estimator `T_n = Δ_n⁻¹(ϑ̂-ϑ₀)` (one step, maximum likelihood):
`T_n ⇒ N(0,Γ⁻¹)` along the whole sequence, `Γ` the limit of `Δ_hĨ^ε_hΔ_h`; standard errors from the information at the estimate; coverage
in the original scale. -/
theorem gridnoise_law_57f {η : P2Vec r} (hη : η ∈ (Q).H') {T : ∀ n, EuclideanSpace ℝ (Fin ((Cw).K n)) → Fin (q + 1) → ℝ}
    (hT : (Q).EffK_55i K x σ hσ T η) (hTm : ∀ n, Measurable (T n)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (T n ω)) atTop id (fun n => Pb (Cw).covData.toExper η n)
      (multivariateGaussian 0 Γ⁻¹) ∧
    ∀ ηs ∈ (Q).H', (∀ a ω, ContinuousOn (fun θ => P.D2ℓ a θ ηs ω) P.U) →
      SECov_57f (Cw).linExper_55i T ηs η ∧
      ∀ (a : Fin (q + 1)) (z : ℝ), Tendsto (fun n => Pb (Cw).linExper_55i η n {ω | |(Δw) n a * T n ω a| ≤
        z * Real.sqrt (((diagonal ((Δw) n))⁻¹ᵀ * (Cw).linExper_55i.I n (T n ω) ηs * (diagonal ((Δw) n))⁻¹)⁻¹ a a)}) atTop
        (𝓝 (gaussianReal 0 1 (Icc (-z) z))) :=
  ⟨hT.2.2 hTm id Γ strictMono_id (gridnoise_Gamma_57f P hd hB hγd hσ G hN hC D hR hη), fun ηs hηs hD2c =>
    (Q).part2_b_secov_57f K x σ hσ (D.W_open.mem_nhds D.θ0_mem) hd hγd (gridnoise_card_57f hd G) G.bdd (gridnoise_mem_57f G)
      (gridnoise_jet_57f P hd hB hγd hσ G hN hC D hR) hη hηs (D2c_ext_57f P D hR hηs hD2c) hT hTm⟩

end AnyExt

section Mle

variable {R : ℝ} (hR : 0 < R) {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ) (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR
local notation "Δε" => P1ScoreFamily.natΔ (Pe) K x σ
local notation "Cε" => P1ScoreFamily.noisyCov (Pe) K x (Δε) (P1ScoreFamily.natΔ_pos (Pe) K x σ) σ hσ

include hd hB hγd G hN hC in
/-- **Maximum likelihood** (`thm:part2`(b), with `ass:identeps`), nuisance fixed (`H₁ = {η*}`) or joint (`H₁ = H`), every `P_{ϑ₀,η}`. -/
theorem gridnoise_ml_57f (hC2 : P.ScoreC2)
    {H H₁ : Set (P2Vec r)} (hHc : IsCompact H) (hHv : Convex ℝ H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R) (hH₁ : H₁ ⊆ H)
    (hne : H₁.Nonempty) {η : P2Vec r} (hηH : η ∈ H)
    {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (Pe).noisyLinSet (Δε) σ Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Cε).covData.Sig n (P1ScoreFamily.noisyLinG (Δε) σ n v) η))
        (multivariateGaussian 0 ((Cε).covData.Sig n 0 η))).toReal)
    {S : ∀ n, EuclideanSpace ℝ (Fin ((Cε).K n)) → (Fin (q + 1) → ℝ) × P2Vec r}
    (hS : MaxSel (Cε).covData.toExper.L (Pb (Cε).covData.toExper η) ((Pe).noisyLocSetS (Δε) σ Θ Sσ) H₁ S) :
    (Pe).EffK_55i K x σ hσ (fun n ω => P1ScoreFamily.noisyLinH (Δε) σ n (S n ω).1) η := by
  have hJ := P.jointC2_extend hC2 (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hR
  exact (Pe).part2_b_ml_lin_55i K x σ hσ (hJ.1.mem_nhds (Pe).θ0_mem) hd hγd (gridnoise_card_57f hd G) G.bdd (gridnoise_mem_57f G)
    (gridnoise_jet_57f P hd hB hγd hσ G hN hC _ hR) hJ hHc hHv (fun η hη => ⟨hH hη, hHR hη⟩) hH₁ hne hηH hΘ
    (P.toLocal.retΘ_margin hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) hSc hSpos hS0 hkl hS

include hd hB hγd hσ G hN hC in
/-- `JetInfoLower_53x` on the noisy grid. -/
lemma gridnoise_jetLower_57f (hR : 0 < R) : P.JetInfoLower_53x K x σ := by
  obtain ⟨D⟩ := P.exists_ext_53x
  exact (P.jetInfoLower_ext_53x K x σ D hR).1 (P1ScoreFamily.jetLower_55i _ hd (gridnoise_card_57f hd G) hγd
    (gridnoise_jet_57f P hd hB hγd hσ G hN hC D hR))

include hd hB hγd G hN hC in
/-- **REML and profile maximum likelihood** (`cor:reml`) on the noisy grid: `noisy_reml_lin_paper_53x`, its `ass:infoeps` derived. -/
theorem gridnoise_reml_57f (hC2 : P.ScoreC2) {Sσ : Set ℝ} (hSc : IsCompact Sσ) (hSpos : Sσ ⊆ Ioi 0) (hS0 : Sσ ∈ 𝓝 σ)
    (hkl : ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ v ∈ (Pe).noisyLinSet (Δε) σ Θ Sσ n,
      c * ‖v‖ ^ 2 - C₀ ≤ (InformationTheory.klDiv
        (multivariateGaussian 0 ((Cε).covData.Sig n (P1ScoreFamily.noisyLinG (Δε) σ n v) P.η0))
        (multivariateGaussian 0 ((Cε).covData.Sig n 0 P.η0))).toReal)
    {r₀ : ℕ} {k : ℕ → ℕ} (X : ∀ n, Matrix (Fin (K n)) (Fin r₀) ℝ) (hX : ∀ n, Function.Injective (X n).mulVec)
    (Ac : ∀ n, Matrix (Fin (K n)) (Fin (k n)) ℝ)
    (hspan : ∀ n, LinearMap.range (Ac n).mulVecLin = LinearMap.ker (X n)ᵀ.mulVecLin) (hk : ∀ n, k n + r₀ = K n) :
    let Dm := meanDataOfSpan (Cε).covData X hX Ac hspan hk
    ∀ H : Set (P2Vec r), IsCompact H → Convex ℝ H → P.η0 ∈ H → H ⊆ P.H' → H ⊆ Metric.ball P.η0 R →
    ∀ H₁ : Set (P2Vec r), (H₁ = H ∨ ∃ ηs ∈ H, H₁ = {ηs}) →
    ∀ ξ : Fin r₀ → ℝ,
      ∀ L ∈ ({Dm.meanExt.LA, Dm.meanExt.Lpr} :
        Set (∀ n, (Fin (q + 1) → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin (K n)) → ℝ)),
      ∀ S : ∀ n, EuclideanSpace ℝ (Fin ((Cε).K n)) → (Fin (q + 1) → ℝ) × P2Vec r,
        MaxSel L (fun n => Dm.meanExt.Pξ n ξ) ((Pe).noisyLocSetS (Δε) σ Θ Sσ) H₁ S →
        AsymptoticStats.ConvP (fun n => Dm.meanExt.Pξ n ξ)
          (fun n ω => ‖P1ScoreFamily.noisyLinH (Δε) σ n (S n ω).1 - (Dm.C.toExper.Γ n Dm.C.toExper.η₀)⁻¹ *ᵥ
            Dm.C.toExper.Z n Dm.C.toExper.η₀ (Dm.meanExt.noise n ξ ω)‖) ∧
        ((∀ n, Measurable fun ω => (S n ω).1) →
          TendstoInDistribution (fun n ω => WithLp.toLp 2 (P1ScoreFamily.noisyLinH (Δε) σ n (S n ω).1))
            atTop id (fun n => Dm.Pξ n ξ) (multivariateGaussian 0 Γ⁻¹)) := by
  intro Dm H hHc hHv hη₀ hH hHR H₁ hH₁ ξ L hL S hS
  obtain ⟨h1, h2⟩ := noisy_reml_lin_paper_53x P hR hΘc hΘcv hΘU hΘ K x σ hσ hC2 hd hγd (gridnoise_card_57f hd G)
    (gridnoise_jetLower_57f P hd hB hγd hσ G hN hC hR) G.bdd (gridnoise_mem_57f G) hSc hSpos hS0 hkl X hX Ac hspan hk
    H hHc hHv hη₀ hH hHR H₁ hH₁ ξ L hL S hS
  exact ⟨h1, fun hm => h2 hm id Γ strictMono_id (gridnoise_Gamma_57f P hd hB hγd hσ G hN hC _ hR (Pe).η0_mem)⟩

end Mle

end MLEJets.Bridge
