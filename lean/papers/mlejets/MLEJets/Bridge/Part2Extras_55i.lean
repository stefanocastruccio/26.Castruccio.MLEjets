import MLEJets.Bridge.NlBetaMLPaper_55f
import MLEJets.Bridge.ThmPart2Lin_55i
import MLEJets.Bridge.Part2LocReg_55i
import MLEJets.Bridge.RawCoordinates_54c
import MLEJets.Bridge.GridCoverage50c

/-!
# `thm:part2`(c) in the paper's coordinate on both design classes; raw one-step; interval coverage

* `AssNlRegular_55f.toK_55i`: 55f's design predicate gives the predicate of `part2_a_iii_locreg_55i`;
* **`NlBetaFamily.part2_c_lamMin_lin_design_55i`**, **`NlBetaFamily.thm_part2_c_paper_55i`**: `thm_part2_c_paper_55f` with the
  minimax bound in the paper's coordinate (`linExper_55i`: local alternatives and loss in `Δₙ⁻¹(ϑ − ϑ₀)`, `σ_ε²` linear);
* **`onestep_raw_55i`**, **`onestep_raw_chain_55i`**: the one-step estimator, computed on the local scale (which involves `ϑ₀`, `Δₙ`
  and the centring), is the raw Fisher-scoring step `ϑ̃ + I(ϑ̃)⁻¹∇ℓ(ϑ̃)`;
* **`coverage_of_effOn_55i`**, **`NlBetaFamily.part2_c_coverage_55i`**: `P(|ϑ̂_a − ϑ₀_a| ≤ z·se_a) → N(0,1)([−z,z])` for every
  efficient estimator and every consistent information estimate.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix GaussianLean GaussianLean.Skeleton ProbabilityTheory

/-! ### The one-step estimator in raw coordinates -/

/-- **The one step is a raw Fisher-scoring step**: raw parameter `ϑ = ϑ₀ + Bv` (`B` = centring times `diag Δₙ`, invertible), raw
information `I`, raw score `g` at `ϑ̃ = ϑ₀ + Bv`. With the local information `BᵀIB` and local score `Bᵀg`, the estimate
`ϑ₀ + B(v + (BᵀIB)⁻¹Bᵀg)` is `ϑ̃ + I⁻¹g`: neither `ϑ₀` nor `B` enters. -/
theorem onestep_raw_55i {q : ℕ} (B I : Matrix (Fin q) (Fin q) ℝ) (hB : IsUnit B.det) (ϑ0 v g : Fin q → ℝ) :
    ϑ0 + B *ᵥ (v + (Bᵀ * I * B)⁻¹ *ᵥ (Bᵀ *ᵥ g)) = (ϑ0 + B *ᵥ v) + I⁻¹ *ᵥ g := by
  rw [Matrix.mulVec_add, RawR54c.fisher_step_reparam_54c B I g hB, add_assoc]

/-- The same for the library's `oneStepLin_53p`. The score hypothesis is the chain rule: `kLin⁻¹ ⊙ s` is the gradient of
`v ↦ Lₙ(noisyLinG v)` (`hasDerivAt_linG_ray_53p`) and `Lₙ(noisyLinG v') = ℓ(ϑ₀ + Bv')` near `v`, with `∇ℓ(ϑ̃) = g`. -/
theorem onestep_raw_chain_55i {q : ℕ} (Δ : ℕ → Fin (q + 1) → ℝ) (σ0sq : ℝ) (n : ℕ) (v s g ϑ0 : Fin (q + 1) → ℝ)
    (B I M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (hB : IsUnit B.det) (hM : M = Bᵀ * I * B)
    {Lloc ℓ : (Fin (q + 1) → ℝ) → ℝ} {Gloc : (Fin (q + 1) → ℝ) →L[ℝ] ℝ} {Graw : (Fin (q + 1) → ℝ) →L[ℝ] ℝ}
    (hloc : HasFDerivAt Lloc Gloc v) (hs : ∀ a, Gloc (Pi.single a 1) = (kLin_53p Δ σ0sq n v a)⁻¹ * s a)
    (hraw : HasFDerivAt ℓ Graw (ϑ0 + B *ᵥ v)) (hg : ∀ a, Graw (Pi.single a 1) = g a)
    (hfac : Lloc =ᶠ[𝓝 v] fun v' => ℓ (ϑ0 + B *ᵥ v')) :
    ϑ0 + B *ᵥ oneStepLin_53p Δ σ0sq n v M s = (ϑ0 + B *ᵥ v) + I⁻¹ *ᵥ g := by
  have hB' : HasFDerivAt (fun v' : Fin (q + 1) → ℝ => ϑ0 + B *ᵥ v') (Matrix.mulVecLin B).toContinuousLinearMap v :=
    (Matrix.mulVecLin B).toContinuousLinearMap.hasFDerivAt.const_add ϑ0
  have hc := (hraw.comp v hB').congr_of_eventuallyEq hfac
  have hG := hloc.unique hc
  have hgr : ∀ w : Fin (q + 1) → ℝ, Graw w = ∑ b, w b * g b := fun w => by
    have hw : w = ∑ b, w b • (Pi.single b 1 : Fin (q + 1) → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp [map_sum, hg]
  have hsc : (fun a => (kLin_53p Δ σ0sq n v a)⁻¹ * s a) = Bᵀ *ᵥ g := by
    funext a
    rw [← hs a, hG]
    show Graw (B *ᵥ Pi.single a 1) = _
    rw [hgr]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
  unfold oneStepLin_53p
  rw [hsc, hM]
  exact onestep_raw_55i B I hB ϑ0 v g

/-! ### Interval coverage -/

lemma tendstoInProb_of_tim_55i {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {G : ℕ → ℝ} {g : ℝ} (h : TendstoInMeasure μ (fun n ω => f n ω - G n) atTop 0)
    (hG : Tendsto (fun k => G (φ k)) atTop (𝓝 g)) :
    ∀ δ > 0, Tendsto (fun k => μ {ω | δ ≤ |f (φ k) ω - g|}) atTop (𝓝 0) := by
  intro δ hδ
  have h1 := (tendstoInMeasure_iff_norm.1 h (δ / 2) (by positivity)).comp hφ.tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hG.eventually (Metric.ball_mem_nhds g (by positivity : 0 < δ / 2))] with k hk
  refine measure_mono fun ω hω => ?_
  rw [Real.dist_eq] at hk
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, Function.comp] at hω ⊢
  have : |f (φ k) ω - g| ≤ |f (φ k) ω - G (φ k)| + |G (φ k) - g| := by
    have := abs_add_le (f (φ k) ω - G (φ k)) (G (φ k) - g); simpa using this
  linarith

/-- **Interval coverage of an efficient estimator** (`thm:efficiency`(b) for Part 2): `T` efficient under `P_{ϑ₀,η}` (`EffOn_55a`),
eigenvalues of `Γₙ` in `[c, C]`, `Ĝₙ` a consistent estimate of the normed information (`Ĝₙ − Γₙ → 0`). Then
`P_{ϑ₀,η}(|T_a| ≤ z((Ĝₙ)⁻¹)_{aa}^{1/2}) → N(0,1)([−z,z])`. No convergence of `Γₙ` is assumed. -/
theorem coverage_of_effOn_55i {q r : ℕ} (M : P2Model q r) {T : ℕ → M.Ω → P2Vec q} {η : P2Vec r} (hT : NlBeta.EffOn_55a M T η)
    (hTm : ∀ n, AEMeasurable (T n) (M.QM η)) (hsym : ∀ n, (M.Γn n M.η0).IsHermitian) {c C : ℝ} (hc : 0 < c)
    (hEig : ∀ᶠ n in atTop, P2EigIn (M.Γn n M.η0) c C)
    {Gh : ℕ → M.Ω → Matrix (Fin q) (Fin q) ℝ} (a : Fin q)
    (hGm : ∀ n, AEMeasurable (fun ω => Real.sqrt ((Gh n ω)⁻¹ a a)) (M.QM η))
    (hG : ∀ i j, TendstoInMeasure (M.QM η) (fun n ω => Gh n ω i j - M.Γn n M.η0 i j) atTop 0) (z : ℝ) :
    Tendsto (fun n => M.QM η {ω | |T n ω a| ≤ z * Real.sqrt ((Gh n ω)⁻¹ a a)}) atTop
      (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ₁, hφ₁, hφ₁m⟩ := strictMono_subseq_of_tendsto_atTop hns
  have hEB : GaussianLean.Skeleton.LK.EigBdd (fun k => M.Γn (ns (φ₁ k)) M.η0) := by
    refine ⟨c, C, hc, (hφ₁m.tendsto_atTop.eventually hEig).mono fun k hk x => ?_⟩
    have h := hk (WithLp.toLp 2 x)
    have e : ‖(WithLp.toLp 2 x : P2Vec q)‖ ^ 2 = x ⬝ᵥ x := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [e] at h
    exact h
  obtain ⟨φ₂, Γ, hφ₂, hΓ, hΓp⟩ := exists_subseq_posDef_of_eigBdd (fun k => hsym _) hEB
  refine ⟨fun k => φ₁ (φ₂ k), ?_⟩
  have hφ : StrictMono fun k => ns (φ₁ (φ₂ k)) := hφ₁m.comp hφ₂
  have hlaw0 := hT.2 hTm _ Γ hφ hΓ hΓp
  have hpos : 0 < Γ⁻¹ a a := hΓp.inv.diag_pos
  have hspos : 0 < Real.sqrt (Γ⁻¹ a a) := Real.sqrt_pos.2 hpos
  have hga : Continuous (fun x : P2Vec q => x a) := by fun_prop
  have hXa : TendstoInDistribution (fun k ω => T (ns (φ₁ (φ₂ k))) ω a) atTop (fun x : P2Vec q => x a) (fun _ => M.QM η)
      (multivariateGaussian 0 Γ⁻¹) := AsymptoticStats.TendstoInDistribution.continuous_comp' hga hlaw0
  have hse : AsymptoticStats.TendstoInProb (Ω := fun _ => M.Ω) (fun _ => M.QM η) atTop
      (fun k ω => Real.sqrt ((Gh (ns (φ₁ (φ₂ k))) ω)⁻¹ a a)) (Real.sqrt (Γ⁻¹ a a)) := by
    intro ε hε
    have hcs : ContinuousAt (fun G : Matrix (Fin q) (Fin q) ℝ => Real.sqrt (G⁻¹ a a)) Γ :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_inv_apply hΓp.det_pos.ne' a a)
    have hcs' : ContinuousAt (fun G : Fin q → Fin q → ℝ => Real.sqrt ((Matrix.of G)⁻¹ a a)) Γ := hcs
    obtain ⟨δ, hδ, hφδ⟩ := Metric.continuousAt_iff.mp hcs' ε hε
    have hent : ∀ p : Fin q × Fin q, Tendsto (fun k => M.QM η {ω | δ ≤ |Gh (ns (φ₁ (φ₂ k))) ω p.1 p.2 - Γ p.1 p.2|})
        atTop (𝓝 0) := fun p => tendstoInProb_of_tim_55i hφ (hG p.1 p.2) (((hΓ.apply_nhds p.1)).apply_nhds p.2) δ hδ
    have hsum : Tendsto (fun k => ∑ p : Fin q × Fin q, M.QM η {ω | δ ≤ |Gh (ns (φ₁ (φ₂ k))) ω p.1 p.2 - Γ p.1 p.2|})
        atTop (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ fun p _ => hent p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun k => ?_
    refine (measure_mono (t := ⋃ p : Fin q × Fin q, {ω | δ ≤ |Gh (ns (φ₁ (φ₂ k))) ω p.1 p.2 - Γ p.1 p.2|})
      fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    have hd : dist (fun i j => Gh (ns (φ₁ (φ₂ k))) ω i j) (fun i j => Γ i j) < δ :=
      (dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => by rw [Real.dist_eq]; exact hno (i, j)
    have := hφδ hd
    rw [Real.dist_eq] at this
    exact absurd this (not_lt.2 hω)
  have hpair := AsymptoticStats.TendstoInDistribution.prodMk_tendstoInProb hXa hse (fun k => hGm _)
  have hlaw : (multivariateGaussian (0 : P2Vec q) Γ⁻¹).map (fun x : P2Vec q => x a) =
      gaussianReal 0 ((Real.sqrt (Γ⁻¹ a a)) ^ 2).toNNReal := by
    rw [Real.sq_sqrt hpos.le]
    simpa using (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin q)))
      hΓp.inv.posSemidef (i := a)).map_eq
  exact P3Model.coverage_of_pair (by fun_prop) hspos hlaw hpair z

end MLEJets.Bridge

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set Metric GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
open GaussianLean.L2Compression GaussianLean.L2Noisy ProbabilityTheory
open MLEJets.Bridge.P1ScoreFamily (jetΔ nc QuasiUnifK2)
open scoped ENNReal Matrix

variable {d : ℕ}

/-- `ass:nlregular` with the degree condition of `prop:nlbeta` implies `ass:nlregular`. -/
theorem AssNlRegular_55f.toK_55i {β₀ βhi : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ → ℕ}
    {xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (h : AssNlRegular_55f β₀ βhi D K xd) :
    P1ScoreFamily.AssNlRegularK_55i (2 * β₀) D K xd := by
  obtain ⟨h1, m, h2, h3, -, h5⟩ := h
  exact ⟨h1, m, h2, h3, h5⟩

namespace NlBetaFamily

variable {q r : ℕ} (P : NlBetaFamily q r d)
  (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (σ0sq : ℝ) (hσ : 0 < σ0sq)
  {Θ Θ' : Set (Fin q → ℝ)} {H H' : Set (P2Vec r)} {βlo βhi : ℝ} {γ : Fin q → ℝ} {γ' c C : ℝ}
  {D2ℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → Fin q → ((Fin q → ℝ) →L[ℝ] ℝ)}
  {Dηℓ : (Fin q → ℝ) → P2Vec r → EuclideanSpace ℝ (Fin d) → (P2Vec r →L[ℝ] ℝ)}

/-- **`thm:part2`(c), the minimax bound in the paper's coordinate, both design classes.** -/
theorem part2_c_lamMin_lin_design_55i (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    ∀ η ∈ H, LamMinimaxAt
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i η := fun _ hη =>
  P.nlbeta_lamMin_lin_55i L K xd σ0sq hσ h hLn hK
    (P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) hK) hd hD hQ.mem_55f hη

/-- The conclusion of `thm_part2_c_paper_55i` (same text), for the instances. -/
def Part2C_55i (Θ : Set (Fin q → ℝ)) (H : Set (P2Vec r)) (S : Set ℝ) (γ : Fin q → ℝ) : Prop :=
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    -- (a)(iii): the information about every jet term is as large as the model allows (`ass:infoeps`)
    (P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) ∧
      P.NlBetaA_55a L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ γ (P2Atoms.triv (q + 1) r K)) ∧
    -- (b): LAN, stability in the nuisance, eigenvalues of `Γₙ`
    ((∃ cE : ℝ, 0 < cE ∧ ∀ᶠ n in atTop, P2EigIn (M.Γn n P.η0) cE ((q + 1 : ℕ) : ℝ)) ∧
      ∀ η ∈ H, M.LAN η ∧ Tendsto (fun n => M.Γn n η - M.Γn n P.η0) atTop (𝓝 0) ∧
        TendstoInMeasure (M.QM P.η0) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0 ∧
        P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 P.η0) ∧
        TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0) ∧
    -- (b): no estimator does better than the bound, whatever the value of the nuisance; local parameter
    -- `Δₙ⁻¹(ϑ − ϑ₀)` with the noise variance `σ_ε²` itself
    (∀ η ∈ H, LamMinimaxAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i η) ∧
    -- (b): the one-step estimator, nuisance fixed at any `η* ∈ H`, attains it, whatever the value of the nuisance
    (∀ ηs ∈ H, ∀ vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1),
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt → P2OP (M.QM P.η0) vt → ∀ η ∈ H, P.EffAt_55a L K xd σ0sq hσ
        (P.oneStep_55a L K xd σ0sq hσ ηs vt (fun n ω => P.infoLin_55a L K xd σ0sq hσ ηs n (vt n ω))) η) ∧
    -- maximum likelihood over `Θ × H₁ × S`, `H₁ ⊆ H` nonempty (`H₁ = H` joint, `H₁ = {η*}` nuisance fixed)
    (∀ H₁ ⊆ H, H₁.Nonempty →
      (IsCompact H₁ → ∃ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh ∧
        (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh ∧ (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat eh) ∧
      ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh →
        P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) P.η0 ∧
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh → ∀ η ∈ H,
          P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) η)) ∧
    -- the far region: `Lₙ ≤ −cN_n^d(log Kₙ)^{-C}` on `{|β−β₀| ≥ C₀/Lₙ}` for every `C₀ ≥ 2`, w.p. → 1
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => M.QM P.η0
      {ω | ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ p ∈ P2far M (Fin.castSucc P.iβ) L C₀
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H n,
        -(c₁ * noiseFreq P.β0 (K n) ^ d * Real.log (K n) ^ (-C₁)) ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0))

/-- **Main-text `thm:part2`(c), general family, both design classes of `prop:nlbeta`**, every clause with the noise variance
`σ_ε²` itself as coordinate: `thm_part2_c_paper_55f` with the minimax bound for `linExper_55i`. -/
theorem thm_part2_c_paper_55i (h : P.NlBetaAssH2_53o Θ Θ' H H' βlo βhi γ γ' D2ℓ Dηℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG)
    {S : Set ℝ} (hSc : IsCompact S) (hSp : S ⊆ Ioi 0) (hS : S ∈ 𝓝 σ0sq)
    (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    -- (a)(iii): the information about every jet term is as large as the model allows (`ass:infoeps`)
    (P.NlBetaInfoEps_52u L K xd σ0sq (fun j => GaussianLean.R1.wP (γ j)) ∧
      P.NlBetaA_55a L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ γ (P2Atoms.triv (q + 1) r K)) ∧
    -- (b): LAN, stability in the nuisance, eigenvalues of `Γₙ`
    ((∃ cE : ℝ, 0 < cE ∧ ∀ᶠ n in atTop, P2EigIn (M.Γn n P.η0) cE ((q + 1 : ℕ) : ℝ)) ∧
      ∀ η ∈ H, M.LAN η ∧ Tendsto (fun n => M.Γn n η - M.Γn n P.η0) atTop (𝓝 0) ∧
        TendstoInMeasure (M.QM P.η0) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0 ∧
        P2MutContig (fun n => M.Pn n 0 η) (fun n => M.Pn n 0 P.η0) ∧
        TendstoInMeasure (M.QM η) (fun n ω => M.Z n η ω - M.Z n P.η0 ω) atTop 0) ∧
    -- (b): no estimator does better than the bound, whatever the value of the nuisance; local parameter
    -- `Δₙ⁻¹(ϑ − ϑ₀)` with the noise variance `σ_ε²` itself
    (∀ η ∈ H, LamMinimaxAt (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).linExper_55i η) ∧
    -- (b): the one-step estimator, nuisance fixed at any `η* ∈ H`, attains it, whatever the value of the nuisance
    (∀ ηs ∈ H, ∀ vt : ℕ → (∀ n, Fin (K n) → ℝ) → P2Vec (q + 1),
      (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat vt → P2OP (M.QM P.η0) vt → ∀ η ∈ H, P.EffAt_55a L K xd σ0sq hσ
        (P.oneStep_55a L K xd σ0sq hσ ηs vt (fun n ω => P.infoLin_55a L K xd σ0sq hσ ηs n (vt n ω))) η) ∧
    -- maximum likelihood over `Θ × H₁ × S`, `H₁ ⊆ H` nonempty (`H₁ = H` joint, `H₁ = {η*}` nuisance fixed)
    (∀ H₁ ⊆ H, H₁.Nonempty →
      (IsCompact H₁ → ∃ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh ∧
        (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh ∧ (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat eh) ∧
      ∀ uh eh, M.IsMax M.L (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H₁ uh eh →
        P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) P.η0 ∧
        ((P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss.IsStageStat uh → ∀ η ∈ H,
          P.EffAt_55a L K xd σ0sq hσ (fun n ω => linU_53p (P.natΔ L K xd σ0sq) σ0sq n (uh n ω)) η)) ∧
    -- the far region: `Lₙ ≤ −cN_n^d(log Kₙ)^{-C}` on `{|β−β₀| ≥ C₀/Lₙ}` for every `C₀ ≥ 2`, w.p. → 1
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧ Tendsto (fun n => M.QM P.η0
      {ω | ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∃ p ∈ P2far M (Fin.castSucc P.iβ) L C₀
          (P.noisyRawSet_52m L (P.natΔ L K xd σ0sq) σ0sq Θ S) H n,
        -(c₁ * noiseFreq P.β0 (K n) ^ d * Real.log (K n) ^ (-C₁)) ≤ M.L n p.1 p.2 ω}) atTop (𝓝 0)) := by
  intro M
  have h0 := P.thm_part2_c_paper_55f L K xd σ0sq hσ h hF3 hSc hSp hS hLn hK hd hD hQ
  exact ⟨h0.1, h0.2.1, P.part2_c_lamMin_lin_design_55i L K xd σ0sq hσ h.base hF3 hLn hK hd hD hQ, h0.2.2.2⟩

/-- **Interval coverage in `thm:part2`(c)** (`thm:efficiency`(b)): every efficient measurable estimator (one step, maximum
likelihood), every consistent estimate `Ĝₙ` of the normed information, every coordinate (centred jet or `σ_ε²`), every `η ∈ H`. -/
theorem part2_c_coverage_55i (h : P.NlBetaAss_52m Θ Θ' H H' βlo βhi γ γ' D2ℓ c C)
    {CG : ℝ} (hF3 : P.QuNearF3w Θ' γ CG) (hLn : ∀ n, L n = Lsc P.β0 (K n)) (hK : Tendsto K atTop atTop) (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D) (hQ : NlBetaDesign_55f P.β0 βhi D K xd) :
    let M := P.nlModel_55a L K xd σ0sq hσ (P2Atoms.triv (q + 1) r K)
    ∀ η ∈ H, ∀ T, P.EffAt_55a L K xd σ0sq hσ T η → (∀ n, AEMeasurable (T n) (M.QM η)) →
      ∀ (Gh : ℕ → (∀ n, Fin (K n) → ℝ) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (a : Fin (q + 1)),
      (∀ n, AEMeasurable (fun ω => Real.sqrt ((Gh n ω)⁻¹ a a)) (M.QM η)) →
      (∀ i j, TendstoInMeasure (M.QM η) (fun n ω => Gh n ω i j - M.Γn n P.η0 i j) atTop 0) →
      ∀ z : ℝ, Tendsto (fun n => M.QM η {ω | |T n ω a| ≤ z * Real.sqrt ((Gh n ω)⁻¹ a a)}) atTop
        (𝓝 (gaussianReal 0 1 (Icc (-z) z))) := by
  intro M η hη T hT hTm Gh a hGm hG z
  have hIE := P.nlbeta_infoEps_55f L K xd σ0sq h hF3 hσ hd hLn hD hQ.mem_55f (hQ.lpr_55f hd P.dim_lt hK) hK
  obtain ⟨⟨cE, hcE, hEig⟩, -⟩ := P.nlbeta_lan_stab_55a L K xd σ0sq hσ h hLn hK hIE (P2Atoms.triv (q + 1) r K) hd hD hQ.mem_55f
  have hGs : M.IsGaussian _ _ _ := (P2GaussCovData.isCovAt_toModel
    (P.noisyCov L K xd (P.natΔ L K xd σ0sq) (P.natΔ_pos L K xd σ0sq) σ0sq hσ).toGauss (P2Atoms.triv (q + 1) r K)).isGaussian
  refine coverage_of_effOn_55i M hT hTm (fun n => ?_) hcE hEig a hGm hG z
  rw [hGs.Γ_eq n]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, AsymptoticStats.gInfo, Matrix.of_apply]
  rw [Matrix.trace_mul_comm]

end NlBetaFamily

end MLEJets.NlBeta
