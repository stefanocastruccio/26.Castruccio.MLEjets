import MLEJets.Bridge.AdaptTrue_56a
import MLEJets.Bridge.OneStepKnown_56a
import MLEJets.Bridge.GridProjEtaML50f

/-!
# `cor:adaptive` (`supp/part3.tex`), all clauses

`S n u e` is the true covariance of the grid data at the local parameter `u` (`ϑ₀+Δ_hu`, centred coordinates if the
smoothness is unknown) and nuisance `e`; `Δ_h = Δ_h(η₀)`, `Γ` the limit of Assumption C, resp. G, at `η₀`.

* (a), (b), smoothness unknown: `adaptive_unknown_56a`; smoothness known: `P3FoldModelABH.adaptive_known_56a`.
  - (a) at every `η ∈ H`: the convolution theorem for regular estimators (`LocalMinimaxConv`: the limit law is
    `N(0,Γ⁻¹) ∗ M`) and the local asymptotic minimax bound for every estimator, with `N(0,Γ⁻¹)` whatever `η`;
  - (b) `T = Γ⁻¹Z_h(η*) + o_P(1)` under `P_{ϑ₀,η*}` for one `η* ∈ H` gives `T = Γ⁻¹Z_h(η) + o_P(1)` under
    `P_{ϑ₀,η}` for every `η ∈ H`, and (`T` measurable) `T - u ⇒ N(0,Γ⁻¹)` under `P_{ϑ₀+Δ_hu,η}` for every `u`
    (regular and efficient).
* (c) `P3FoldModelABH.adaptive_ml_56a`: smoothness known, Assumption J: every maximiser over `Θ` of the likelihood
  with the nuisance fixed at any `η* ∈ H` has the conclusion of (b).

No `sorry`, no `axiom`.
-/

noncomputable section

set_option autoImplicit false

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton
open GaussianLean.Poisson MLEJets.Partials19b AsymptoticStats GaussianLean.TaperGrid GaussianLean.L2Compression
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {p q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **The conclusions of `cor:adaptive`(a), (b)** for the covariances `S n u e` and the limit matrix `Γ`. -/
def AdaptConcl_56a {m : ℕ → ℕ} (S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (H : Set (P3Vec r)) : Prop :=
  -- (a)
  (∀ η ∈ H, LocalMinimaxConv (fun n => tLaw_56a S n 0 η) (fun (u : EuclideanSpace ℝ (Fin q)) n => tLaw_56a S n u η)
      (fun n y => tScore_56a S n 0 η y) Γ ∧
    ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → EuclideanSpace ℝ (Fin q), (∀ n, AEMeasurable (T n) (tLaw_56a S n 0 η)) →
      ∀ ℓ : EuclideanSpace ℝ (Fin q) → ℝ≥0∞, IsBowlShaped ℓ → LowerSemicontinuous ℓ →
        ∫⁻ x, ℓ x ∂(multivariateGaussian 0 Γ⁻¹) ≤
          ⨆ I : Finset (EuclideanSpace ℝ (Fin q)),
            liminf (fun n => I.sup fun u => ∫⁻ y, ℓ (T n y - u) ∂(tLaw_56a S n u η)) atTop) ∧
  -- (b)
  (∀ ηs ∈ H, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (m n)) → P3Vec q,
    ConvP (fun n => tLaw_56a S n 0 ηs) (fun n y => ‖T n y - P3act Γ⁻¹ (tScore_56a S n 0 ηs y)‖) →
    ∀ η ∈ H, ConvP (fun n => tLaw_56a S n 0 η) (fun n y => ‖T n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ∧
      ((∀ n, Measurable (T n)) → ∀ u : P3Vec q,
        TendstoInDistribution (fun n y => T n y - u) atTop id (fun n => tLaw_56a S n u η) (multivariateGaussian 0 Γ⁻¹)))

theorem adaptConcl_of_facts_56a {D : P3CovData q r} {A : P3Atoms q r D.N} {H : Set (P3Vec r)}
    {Γ : Matrix (Fin q) (Fin q) ℝ} {S : ∀ n, P3Vec q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (h : P3CovData.LocEq_56a D H S) (hF : D.NuisFacts_56a A H Γ) : AdaptConcl_56a S Γ H :=
  ⟨fun _ hη => P3CovData.adapt_a_true_56a h hF hη, fun _ hηs T hT => P3CovData.adapt_b_true_56a h hF hηs T hT⟩

section unknown

variable {L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ} {x₀ : Jet p} {U : Set (Jet p)} {γ : Fin p → ℝ}
    {H H' : Set (P3Vec r)} {η0 : P3Vec r} {γ' CN : ℝ}
    {dηL : P3Vec r → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηpd : P3Vec r → Jet p → Jet p → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- The covariance of the grid data at the centred local coordinate `u` and nuisance `e` (unknown smoothness). -/
def trueSigS_56a {N : ℕ → ℕ} (L : P3Vec r → Jet p → (Fin d → ℝ) → ℝ) (x₀ : Jet p) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (Δ : ℕ → Fin (p + 2) → ℝ) (n : ℕ) (u : P3Vec (p + 2)) (e : P3Vec r) :
    Matrix (Fin (N n)) (Fin (N n)) ℝ :=
  gridSig_56a h m (fun ω => Real.exp (L e (jetPt_56a x₀ h Δ n u) ω)) n

set_option maxHeartbeats 1600000 in
/-- The facts behind `cor:adaptive` and `lem:pc-norm`, smoothness unknown. -/
theorem unknown_facts_56a (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) :
    let D := (centNuisCov hH hU hUc hx₀ N (centDelta Dd (L η0) x₀ h) none h m
      (centDelta_pos (hH.F η0 hH.η0_mem) hd hh hh1 hDd0 hG) hh hh1 hm).toCovData
    P3CovData.LocEq_56a D H (trueSigS_56a L x₀ h m (centDelta Dd (L η0) x₀ h)) ∧
      ∃ A : P3Atoms (p + 2) r D.N, D.NuisFacts_56a A H Γ := by
  intro D0
  have hηs := hH.η0_mem
  set Δ := centDelta Dd (L η0) x₀ h with hΔd
  have hE := hH.E η0 hηs
  have hF := hH.F η0 hηs
  have hLS := hH.logScale η0 hηs
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hΔpos := centDelta_pos hF hd hh hh1 hDd0 hG
  set D := (centNuisCov hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm).toCovData with hD
  let A : P3Atoms (p + 2) r D.N := trivAtoms (p + 2) r D.N
  obtain ⟨-, -, -, -, -, hcondH⟩ := centNuisS_ingredients hH hU hUc hx₀ hd N none h m hh hh1 hm htend hDm
    hDd hDd0 hDf hgrid hηs hG hG2 hΓ A
  obtain ⟨CG, hCG⟩ := hG
  have hES := centEnv_gridEnvSys_of_assF hF hd hh hh1 htend hΔpos hcD (fun n a => rfl) hCG
  have hgrid' : ∀ n j, h n • zE (m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  obtain ⟨-, hcond⟩ := centNuis_conds hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm hDd hDd0 hgrid' hES A
  have hΔ0 := centDelta_tendsto_zero (fun n a => (hΔpos n a).le) hES
  have hΔlog := centDelta_log_tendsto_zero hh hh1 (fun n a => (hΔpos n a).le) hES
  have hopen : ∀ n, IsOpen {u : P3Vec (p + 2) | (ofJet x₀ + WithLp.toLp 2 fun b => Δ n b * u b) ∈
      cmTheta d x₀ U (h n)} := fun n =>
    ((centModel hE hF hU hUc hx₀ hLS N η0 Δ none h m hΔpos hh hh1 hm).isOpen n).preimage (by fun_prop)
  refine ⟨fun R => ?_, A,
    ⟨hΓ, hηs, fun η hη => (hcond η hη).1, fun η hη => (hcondH η hη).1, fun η hη => (hcondH η hη).2.1,
      fun η hη => (hcondH η hη).2.2.1, fun η hη => (hcondH η hη).2.2.2⟩⟩
  filter_upwards [centModel_ball_sub hE hF hU hUc hx₀ hLS N η0 Δ none h m hΔpos hh hh1 hm hΔ0 hΔlog R]
    with n hn u hu e he
  have hu' : WithLp.ofLp u ∈ Metric.closedBall (0 : Fin (p + 2) → ℝ) R :=
    mem_closedBall_zero_iff.2 ((norm_ofLp_le_euclid u).trans hu)
  filter_upwards [(hopen n).mem_nhds (hn hu').1] with u' hu'
  exact (centNuisCov_Sig_true_56a hH hU hUc hx₀ N Δ none h m hΔpos hh hh1 hm n hu' he).1

/-- **`cor:adaptive`(a), (b), smoothness unknown** (`ass:H`: `AssHS` with G at `η₀`; centred coordinates). -/
theorem adaptive_unknown_56a (hH : AssHS L x₀ U γ H H' η0 γ' CN dηL dηpd) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U) (hd : 1 ≤ d) (N : ℕ → ℕ) (h : ℕ → ℝ)
    (m : ∀ n, Fin (N n) → (Fin d → ℤ)) (hh : ∀ n, 0 < h n) (hh1 : ∀ n, h n ≤ 1)
    (hm : ∀ n, Function.Injective (m n)) (htend : Tendsto h atTop (𝓝 0))
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hgrid : ∀ n (k : Fin d → ℤ), h n • zE k ∈ Dd ↔ ∃ j, m n j = k)
    (hG : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (h n) 0, centEnv γ (h n) a ω ^ 2 ≤
      C * ((volume (closure Dd)).toReal / (2 * π) ^ d / 2 *
        ∫ ω in gridCube (d := d) (h n) 0, centSym (L η0) x₀ (h n) a ω * centSym (L η0) x₀ (h n) a ω))
    {Γ : Matrix (Fin (p + 2)) (Fin (p + 2)) ℝ}
    (hG2 : Tendsto (fun n => P3norm (fun a => centDelta Dd (L η0) x₀ h n a)
      (p3JmatS h (fun n a => centSym (L η0) x₀ (h n) a) ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ))
    (hΓ : Γ.PosDef) :
    AdaptConcl_56a (trueSigS_56a L x₀ h m (centDelta Dd (L η0) x₀ h)) Γ H := by
  obtain ⟨h1, A, h2⟩ := unknown_facts_56a hH hU hUc hx₀ hd N h m hh hh1 hm htend hDm hDd hDd0 hDf hgrid hG hG2 hΓ
  exact adaptConcl_of_facts_56a h1 h2

end unknown

namespace P3FoldModelABH

/-- The covariance of the grid data at `(ϑ₀+Δ_hu,e)`, `Δ_h = Δ_h(η₀)` (known smoothness). -/
def trueSig_56a (M : P3FoldModelABH q r d) (cD : ℝ) (n : ℕ) (u : P3Vec q) (e : P3Vec r) :
    Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ :=
  gridSig_56a M.h M.m (M.fθ (M.locPt_56a (M.toAB.withJNorm cD).Δ n u, e)) n

set_option maxHeartbeats 1600000 in
/-- The facts behind `cor:adaptive` for the paper's known-smoothness grid model. -/
theorem known_facts_56a (M : P3FoldModelABH q r d) (hq : 0 < q)
    (hN : ∀ n, 0 < M.N n) (hB : M.AssBC2H) (heven : M.EvenH) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {Aω : ℝ} (hAω : 0 ≤ Aω)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ)
    (hnoise : M.noise = none) :
    let D := (M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).toFoldCov.toCovData
    P3CovData.LocEq_56a D M.H (M.trueSig_56a ((volume (closure Dd)).toReal / (2 * π) ^ d)) ∧
      ∃ A : P3Atoms q r D.N, D.NuisFacts_56a A M.H Γ := by
  intro D
  set cD := (volume (closure Dd)).toReal / (2 * π) ^ d with hcDd
  have hcD : 0 < cD := div_pos hDd0 (pow_pos (by positivity) _)
  have hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η := heven _ ⟨M.ϑ0_mem, M.η0_mem⟩
  have hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η := fun a η => by
    have h1 := P3FoldModelAB.dθ_even (M := M.toAB) (toAB_even heven) M.toAB.mem0 a η
    have h2 : M.toAB.dθ (M.ϑ0, M.η0) = M.dθ (M.ϑ0, M.η0) := M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem
    rw [← h2]; exact h1
  let A0 : P3Atoms q r M.N := trivAtoms q r M.N
  set M' := M.toAB.withJNorm cD with hM'
  have η0m := M.η0_mem
  obtain ⟨-, -, -, hΓ0, -, hcondH⟩ := onestep_ingredients_nuis_H M hq hN A0 hB hd hDm hDd hDd0 hDf hgrid hAω
    (hfH _ η0m) (hfH' _ η0m) hfe hde hgω hgω' hh0 hγd hC1 hnoise (fun _ => 0) hC2 hΓ hJ hfH hfH' η0m
  have hE : ∀ η ∈ M.H, NuisCondEigen D.covData η := fun η hη =>
    grid_nuisCondEigen_H_56a M hq hN A0 hB hd hDm hDd hDd0 hDf hgrid hAω
      (hfH _ η0m) (hfH' _ η0m) hfe hde hgω hgω' hh0 hγd hC1 hnoise (fun _ => 0) hC2 hΓ hJ hfH hfH' hη
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M') hd hh0 hγd (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  refine ⟨fun R => ?_, _, ⟨hΓ, η0m, hE, fun η hη => (hcondH η hη).1, fun η hη => (hcondH η hη).2.1,
    fun η hη => (P3_thm_nuislan_paper_H M hq hN A0 hB hd hDm hDd hDd0 hDf hgrid hAω
      (hfH _ η0m) (hfH' _ η0m) hfe hde hgω hgω' hh0 hγd hC1 hnoise (fun _ => 0) hC2 hΓ hJ hfH hfH' hη).2.2.1,
    fun η hη => (hcondH η hη).2.2⟩⟩
  filter_upwards [P3FoldModelAB.ball_sub_Uc (M := M') (P3FoldModelAB.Δ_small (M := M') hES) R] with n hn u hu e he
  have h2 : WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M.U :=
    hn (mem_closedBall_zero_iff.2 ((norm_ofLp_le_euclid u).trans hu))
  rw [M'.toLp_p3Loc] at h2
  have hopen : IsOpen {u : P3Vec q | M.locPt_56a M'.Δ n u ∈ M.U} :=
    M.U_open.preimage (show Continuous (M.locPt_56a M'.Δ n) by unfold locPt_56a; fun_prop)
  exact mem_of_superset (hopen.mem_nhds h2) fun u' hu' => M.toAB_Sig_true_56a heven cD n hu' he

/-- The model without a noise coordinate (the noise index of `P3FoldModelABH` plays no role here). -/
def noNoise_56a (M : P3FoldModelABH q r d) : P3FoldModelABH q r d := { M with noise := none }

theorem noNoise_Hi_56a {M : P3FoldModelABH q r d} {H' : Set (P3Vec r)} {γ' CN : ℝ}
    {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    M.noNoise_56a.P3AssHi H' γ' CN dηfJ dηdJ :=
  ⟨hJ.isOpen, hJ.convex, hJ.γ'_gt, hJ.CN_nonneg, hJ.U_convex, hJ.H_compact, hJ.H_sub, hJ.pos, hJ.C2,
    hJ.hasDeriv_a, hJ.hasDeriv_fJ, hJ.hasDeriv_dJ, hJ.bd_fJ, hJ.bd_dJ⟩

/-- **`cor:adaptive`(a), (b), smoothness known**: Assumption H with Assumptions A–B on `Θ' × H`, (B2) at `(ϑ₀,e)`,
`e ∈ H` (`hfH`, `hfH'`; for `∂_af` at `(ϑ₀,η₀)`: `hgω`, `hgω'`), Assumption C at `η₀`. -/
theorem adaptive_known_56a (M : P3FoldModelABH q r d) (hq : 0 < q)
    (hN : ∀ n, 0 < M.N n) (hB : M.AssBC2H) (heven : M.EvenH) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {Aω : ℝ} (hAω : 0 ≤ Aω)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    {fH : P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hfH : ∀ e ∈ M.H, ∀ ω, HasFDerivAt (M.fθ (M.ϑ0, e)) (fH e ω) ω)
    (hfH' : ∀ e ∈ M.H, ∀ ω, ‖fH e ω‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 ω : E)‖)⁻¹ * M.fθ (M.ϑ0, e) ω)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    AdaptConcl_56a (M.trueSig_56a ((volume (closure Dd)).toReal / (2 * π) ^ d)) Γ M.H := by
  obtain ⟨h1, A, h2⟩ := known_facts_56a M.noNoise_56a hq hN hB heven hd hDm hDd hDd0 hDf hgrid hAω hgω hgω' hfH hfH'
    hh0 hγd hC1 hC2 hΓ (noNoise_Hi_56a hJ) rfl
  exact adaptConcl_of_facts_56a h1 h2

set_option maxHeartbeats 1600000 in
/-- **`cor:adaptive`(c)**: smoothness known, Assumption J: Assumptions A–B on `Θ' × H` ((B2) and evenness included),
`ass:H`(i) on `Θ' × H'`, `Θ = ∏[lo_b,hi_b]` a box with `ϑ₀` in its interior, `Θ ⊆ Θ'`, `H` convex, Assumptions C and D
at `η₀` (`hC1`, `hC2`, `Γ ≻ 0`; `hAssD`). For every `η* ∈ H`, every maximiser `T n y` (local coordinate
`Δ_h⁻¹(ϑ̂-ϑ₀)`) over `ϑ ∈ Θ` of the likelihood `ℓ_h(ϑ,η*)` of the grid data with the nuisance fixed at `η*`:
`T = Γ⁻¹Z_h(η) + o_P(1)` under `P_{ϑ₀,η}` for every `η ∈ H`, and (`T` measurable) `T - u ⇒ N(0,Γ⁻¹)` under
`P_{ϑ₀+Δ_hu,η}` for every `u`: regular and efficient at every `(ϑ₀,η)`. -/
theorem adaptive_ml_56a (M : P3FoldModelABH q r d) (hq : 0 < q)
    (hN : ∀ n, 0 < M.N n) (hB : M.AssBC2H) (heven : M.EvenH) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    {lo hi : Fin q → ℝ} (hlo : ∀ b, lo b < M.ϑ0.ofLp b) (hhi : ∀ b, M.ϑ0.ofLp b < hi b)
    (hΘ : ∀ ϑ, P3FoldModelAB.InBox lo hi ϑ → ϑ ∈ M.U)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ} (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ M.H) :
    let cD := (volume (closure Dd)).toReal / (2 * π) ^ d
    let Δ := (M.toAB.withJNorm cD).Δ
    let S := M.trueSig_56a cD
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u : P3Vec q, P3FoldModelAB.InBox lo hi (M.locPt_56a Δ n u) →
      c * ‖u‖ ^ 2 - C ≤ ∫ ω in (Ch (M.h n) : Set E),
        (foldE (M.h n) (M.fθ (M.locPt_56a Δ n u, M.η0)) ω / foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2) →
    ∀ ηs ∈ M.H, ∀ T : ∀ n, EuclideanSpace ℝ (Fin (M.N n)) → P3Vec q,
      (∀ n y, P3FoldModelAB.InBox lo hi (M.locPt_56a Δ n (T n y)) ∧
        ∀ u, P3FoldModelAB.InBox lo hi (M.locPt_56a Δ n u) →
          Real.log (Density.mvGaussianPDFReal (S n u ηs) y) ≤ Real.log (Density.mvGaussianPDFReal (S n (T n y) ηs) y)) →
      ∀ η ∈ M.H, ConvP (fun n => tLaw_56a S n 0 η) (fun n y => ‖T n y - P3act Γ⁻¹ (tScore_56a S n 0 η y)‖) ∧
        ((∀ n, Measurable (T n)) → ∀ u : P3Vec q,
          TendstoInDistribution (fun n y => T n y - u) atTop id (fun n => tLaw_56a S n u η)
            (multivariateGaussian 0 Γ⁻¹)) := by
  intro cD Δ S hAssD ηs hηs T hT
  have hm0 : (M.ϑ0, M.η0) ∈ M.U ×ˢ M.H := ⟨M.ϑ0_mem, M.η0_mem⟩
  set Mn := M.noNoise_56a with hMn
  have hB2n : Mn.P3AssB2OnH f' d' Aω := ⟨hB2.Aω_nonneg, hB2.hf, hB2.hf', hB2.hd, hB2.hd'⟩
  obtain ⟨h1, A, h2⟩ := known_facts_56a Mn hq hN hB heven hd hDm hDd hDd0 hDf hgrid hB2.Aω_nonneg
    (fun a η _ => hB2.hd _ hm0 a η) (fun a η _ => hB2.hd' _ hm0 a η)
    (fH := fun e ω => f' (M.ϑ0, e) ω) (fun e he ω => hB2.hf (M.ϑ0, e) ⟨M.ϑ0_mem, he⟩ ω)
    (fun e he ω => hB2.hf' (M.ϑ0, e) ⟨M.ϑ0_mem, he⟩ ω) hh0 hγd hC1 hC2 hΓ (noNoise_Hi_56a hJ) rfl
  have hml := (P3_thm_grid_b_paper_H_conv (M := Mn) hq hN (trivAtoms q r Mn.N) hB hd hDm hDd hDd0 hDf hgrid hB2n heven
    hlo hhi hΘ hh0 hγd hC1 rfl (fun _ => 0) hC2 hΓ hAssD (noNoise_Hi_56a hJ) hHv).1 ηs hηs
  set D := (Mn.toAB.withJNorm cD).toFoldCov.toCovData with hD
  have hS : ∀ n u, P3FoldModelAB.InBox lo hi (M.locPt_56a Δ n u) → S n u ηs = D.Sig n u ηs := fun n u hu =>
    Mn.toAB_Sig_true_56a heven cD n (hΘ _ hu) hηs
  have h3 := (hml (fun n (ω : D.Ω) => T n (WithLp.toLp 2 (ω n))) (fun _ _ => ηs) (fun n ω => by
    refine ⟨(hT n _).1, rfl, fun u hu e he => ?_⟩
    rw [mem_singleton_iff.1 he]
    have hu' : P3FoldModelAB.InBox lo hi (M.locPt_56a Δ n u) := hu
    have h4 := (hT n (WithLp.toLp 2 (ω n))).2 u hu'
    rw [hS n u hu', hS n _ (hT n _).1] at h4
    exact sub_le_sub_right h4 _) (fun n ω ω' h => by simp only [h]) ηs hηs).1
  exact P3CovData.adapt_b_true_56a h1 h2 hηs T ((h1.expand_iff h2 hηs T).2 h3)

end P3FoldModelABH

/-- **`cor:adaptive`**: (a)-(b) with the smoothness known and unknown, and (c); clause map in the file header. -/
theorem cor_adaptive_paper_56a : (type_of% @P3FoldModelABH.adaptive_known_56a) ∧ (type_of% @adaptive_unknown_56a) ∧
    (type_of% @P3FoldModelABH.adaptive_ml_56a) :=
  ⟨@P3FoldModelABH.adaptive_known_56a, @adaptive_unknown_56a, @P3FoldModelABH.adaptive_ml_56a⟩

end MLEJets.Bridge
