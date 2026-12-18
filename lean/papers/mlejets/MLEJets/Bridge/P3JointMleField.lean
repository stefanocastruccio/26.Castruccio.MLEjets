import MLEJets.Bridge.P3JointMleL2
import MLEJets.Bridge.P3FoldField
import MLEJets.Bridge.ComposeFieldL2

/-!
# Part 3: `thm:jointmle` on the `L²` route, on the field realization

`P3_thm_jointmle_ML_of_NJH` (round 38a) gives the expansion in (a) for the folded model with independent stages.
Part (b) and the independence in (a) concern the field on `D` and the log-likelihood ratio `L(η)` of the whole field,
which live on the space carrying the data at every stage; so here the folded model is realized by the stationary
field (`P3FoldModelAB.fieldModel`, `MLEJets.Bridge.P3FoldField`): `Ω = (E → ℝ)`, `P_{ϑ₀,η} = gaussianField(f_{ϑ₀,η})`,
data the field on the grid `hₙℤ^d ∩ D`. Every hypothesis of `sec:lk-hyp` and every input of `thm:lk-main`(d) is the
same proposition as for the model of 38a (`allHyp_toModelOn_iff`).

* `fieldDesignDense_grid`: grids are dense in `D` when `D` lies in the closure of its interior (the remark after
  `lem:proj`) and `h → 0`;
* `P3_thm_jointmle_field`: **`thm:jointmle`** (a) (expansion, `⇒ N(0,Γ⁻¹)`, and independence from the field on `D` in
  the sense of `thm:lk-field`(ii), for bounded `uₙ`, in particular `uₙ = Γₙ⁻¹t'`) and (b) (`sup_H|Lₙ - L| → 0`,
  `dist(η̂, M) → 0`), from the hypotheses of `P3_thm_jointmle_ML_of_NJH`, `D ⊆ closure(int D)`, and the named inputs
  `P3LkNuisLip` (E20: `η ↦ Lₙ(0,η)` Lipschitz on `H` with `O_P(1)` constant), a version `L` of the field
  log-likelihood with continuous paths on `H` (B7: `P3FieldVersion`, `FieldRegular`), and the equivalence of the laws
  of the field on `D` for `η ∈ H` (D18: `FieldEquiv`).

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator
open ProbabilityTheory

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `P3PaperHyp0L2` reads only `Nₙ`, `Δₙ` of the model: it transfers to any realization. -/
lemma P3CovData.paperHyp0L2_toModelOn {D : P3CovData q r} (R : D.Realization) (A : P3Atoms q r D.N)
    {Sig : ∀ n, P3Vec q → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {dSig : ∀ n, Fin q → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    {Em : ∀ n, (Fin q → ℝ) → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {Dm : ∀ n, Fin q → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    {Eη : ∀ n, P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    {Bm : ∀ n, Fin q → P3Vec r → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} {Hs : Set (P3Vec r)}
    {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (h : P3PaperHyp0L2 (D.toModel A) Sig dSig Em Dm Eη Bm Hs V) :
    P3PaperHyp0L2 (P3CovData.toModelOn R A) Sig dSig Em Dm Eη Bm Hs V :=
  ⟨h.whitens, h.rep, h.repD, h.deriv, h.concl⟩

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

/-- **Grids are dense in `D`** (`lem:proj`, remark after it): if `D ⊆ closure(int D)`, `hₙ → 0` and the design is
`hₙℤ^d ∩ D`, every point of `D` is a limit of design points. -/
theorem fieldDesignDense_grid (hN : ∀ n, 0 < M.N n) {Dd : Set E} (hDint : Dd ⊆ closure (interior Dd))
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k) :
    FieldDesignDense Dd (fun n => M.toFoldCov.x n) := by
  refine ⟨fun n i => (hgrid n _).2 ⟨i, rfl⟩, fun s hs => ?_⟩
  -- every `ε`-neighbourhood of `s` eventually contains a design point
  have key : ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ fieldDesign (M.toFoldCov.x n), dist y s < ε := by
    intro ε hε
    obtain ⟨s', hs'i, hs's⟩ := Metric.mem_closure_iff.1 (hDint hs) (ε / 2) (half_pos hε)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior s' hs'i
    set δ := min ρ (ε / 2) with hδ
    have hδ0 : 0 < δ := lt_min hρ (half_pos hε)
    have hev := (tendsto_order.1 hh0).2 (δ / (d + 1)) (by positivity)
    filter_upwards [hev] with n hn
    set h := M.h n
    have hh : 0 < h := M.hh n
    set k : Fin d → ℤ := fun i => round (WithLp.ofLp s' i / h)
    set y : E := h • zE k
    have hyd : dist y s' < δ := by
      rw [dist_eq_norm]
      refine (AsymptoticStats.norm_euclidean_le_sum_abs_fl _).trans_lt ?_
      have hi : ∀ i, |(y - s') i| ≤ h / 2 := by
        intro i
        have e : (y - s') i = h * ((round (WithLp.ofLp s' i / h) : ℝ) - WithLp.ofLp s' i / h) := by
          simp only [y, k, zE, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, zvec_apply]
          field_simp
        rw [e, abs_mul, abs_of_pos hh, abs_sub_comm]
        have := abs_sub_round (WithLp.ofLp s' i / h)
        nlinarith
      calc ∑ i, |(y - s') i| ≤ ∑ _i : Fin d, h / 2 := Finset.sum_le_sum fun i _ => hi i
        _ = d * (h / 2) := by simp
        _ < δ := by
          have h1 : h * (d + 1) < δ := (lt_div_iff₀ (by positivity)).1 hn
          nlinarith [hh]
    have hyD : y ∈ Dd := interior_subset (hball (lt_of_lt_of_le hyd (min_le_left _ _)))
    obtain ⟨j, hj⟩ := (hgrid n k).1 hyD
    refine ⟨y, ?_, ?_⟩
    · have : M.toFoldCov.x n j = y := by
        show M.h n • zE (M.m n j) = y
        rw [hj]
      rw [← this]; exact mem_fieldDesign _ j
    · calc dist y s ≤ dist y s' + dist s' s := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (lt_of_lt_of_le hyd (min_le_right _ _)) (by rwa [dist_comm])
        _ = ε := add_halves ε
  have hne : ∀ n, (fieldDesign (M.toFoldCov.x n)).Nonempty := fun n =>
    ⟨_, mem_fieldDesign _ ⟨0, hN n⟩⟩
  choose tn htn hmin using fun n => Finset.exists_min_image (fieldDesign (M.toFoldCov.x n)) (fun y => dist y s) (hne n)
  refine ⟨tn, Eventually.of_forall htn, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (key ε hε)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨y, hy, hys⟩ := hN0 n hn
  exact lt_of_le_of_lt (hmin n y hy) hys

/-- **`thm:jointmle` (known smoothness, `L²` route), on the field realization.** Hypotheses of
`P3_thm_jointmle_ML_of_NJH` (Assumptions A–D, Assumption (H)/(J) through `P3AssNJH` on `U' × H'`, `H` convex compact,
`H₁ ⊆ H` closed nonempty), with `D ⊆ closure(int D)` (stated in the paper after `lem:proj`). For the folded model
realized by the field (`PF`), the version `Lc` of the field log-likelihood `L(η) = log dP_{ϑ₀,η}|_{𝓕_D}/dP₀|_{𝓕_D}`,
and the named inputs: continuous paths of `Lc` on `H` (B7), `η ↦ Lₙ(0,η)` Lipschitz on `H` with an `O_P(1)` constant
(E20), equivalence of the field laws on `D` for `η ∈ H` (D18). Every maximiser `(uh, eh)` over `Uₙ × H₁` satisfies:
(a) `uh = Γₙ⁻¹Zₙ(η₀) + o_P(1)`, `⇒ N(0,Γ⁻¹)` when measurable, and `Zₙ` (hence `Γₙ⁻¹Zₙ`, with `uₙ = Γₙ⁻¹t'`) is
asymptotically independent of the field on `D` in the sense of `thm:lk-field`(ii); (b) `sup_H|Lₙ - L| → 0` in
probability and `dist(η̂, argmax_{H₁} L) → 0` in probability. -/
theorem P3_thm_jointmle_field (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    (hJ : P3AssNJH M M.Uθ H H' γ' CN dηfJ dηdJ) (hHv : Convex ℝ H)
    {H1 : Set (P3Vec r)} (hH1 : H1 ⊆ H) (hH1c : IsClosed H1) (hH1n : H1.Nonempty)
    (hDint : Dd ⊆ closure (interior Dd)) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let PF := M'.fieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
    ∀ (Lc : P3Vec r → PF.Ω → ℝ), P3FieldVersion (M'.fieldMeas M'.η0) PF (fun ω => ω) Dd Lc →
    FieldRegular Lc H →
    AsymptoticStats.LipInProb (Ω := fun _ => PF.Ω) (fun _ => PF.QM PF.η0) (fun n η ω => PF.L n 0 η ω) H →
    (∀ η ∈ H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (gaussianField (M'.fieldMeas η))) →
    ∀ (uh : ℕ → PF.Ω → P3Vec q) (eh : ℕ → PF.Ω → P3Vec r), PF.IsMax PF.L (M'.boxU lo hi) H1 uh eh →
      -- (a): expansion and asymptotic normality
      PF.Expand uh PF.η0 ∧ ((∀ n, AEMeasurable (uh n) (PF.QM PF.η0)) →
        TendstoInDistribution uh atTop id (fun _ => PF.QM PF.η0) (multivariateGaussian 0 Γ⁻¹)) ∧
      -- (a): independence from the field on `D`, in the sense of `thm:lk-field`(ii)
      (∀ (u : ℕ → P3Vec q), (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (V : PF.Ω → ℝ),
        p3FieldMeas PF (fun ω => ω) Dd V → (∃ B, ∀ ω, |V ω| ≤ B) →
        Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * s * inner ℝ (u n) (PF.Z n PF.η0 ω)) * V ω ∂(PF.QM PF.η0)) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (PF.Γn n PF.η0) (u n))) * ∫ ω, (V ω : ℂ) ∂(PF.QM PF.η0)) atTop (𝓝 0)) ∧
      -- (b)
      (∀ ε > 0, Tendsto (fun n => PF.QM PF.η0 {ω | ∃ η ∈ H, ε ≤ |PF.L n 0 η ω - Lc η ω|}) atTop (𝓝 0)) ∧
      TendstoInMeasure (PF.QM PF.η0) (fun n ω => Metric.infDist (eh n ω)
        {η | η ∈ H1 ∧ ∀ η' ∈ H1, Lc η' ω ≤ Lc η ω}) atTop 0 := by
  intro M' PF Lc hver hreg hlip hequiv uh eh hmax
  set P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  obtain ⟨hΓn0, -, -, -, -, -, -, hclt0⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H' A) hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => P3FoldModelAB.dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  have hJ' : P3AssNJH M' M'.Uθ H H' γ' CN dηfJ dηdJ := { hJ with }
  set Cs := max (max M'.CbAB 1) (M'.KN CN) with hCsdef
  have hCs : max M'.CbAB 1 ≤ Cs := le_max_left _ _
  have hCsN : M'.KN CN ≤ Cs := le_max_right _ _
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := hΓn0
  have hclt : TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := hclt0
  have hLM : (M'.l2RepN Cs).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' hCs hES) hΔs
  obtain ⟨C₀, h5R⟩ := l2RepN_hF5 (M := M') hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' Cs
  obtain ⟨hL, h5, -⟩ := P3CovData.l2Local_of_localM ((M'.nuisAtomsH M'.Uθ H' A).withL2Spec (M'.l2RepN Cs)) rfl
    hnoise (l2RepN_whitens _) hLM (l2RepN_reg _)
    (fun n a => (measurable_const.mul (measurable_const.mul (M'.measurable_l2Env M'.γ n a))).aestronglyMeasurable)
    h5R nobs hΓ hΓn
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) H H1 :=
    hypP_box_H (M := M') P rfl hconv hlo hhi hΘ hΔs hJ.H_compact hHv hJ.η0_memH hH1 hH1c hH1n
  -- (F1) on `𝒰ₙ × H`
  have hF1 : P.HypF1 M'.calUΘ H := hypF1_l2Spec_H (M := M') hN (M'.nuisAtomsH M'.Uθ H' A) _ d _ _ H
  -- (F2) on `H`
  have hF2 : P.HypF2 H := hypF2_l2AtomsH_H (M := M') hJ' hB hCs A hP.calU_ball hΔs
  -- (E) on `𝒰ₙ × H`
  have hE : P.HypE M'.calUΘ H := hypE_l2AtomsH_H (M := M') hJ' hB hCs A
  -- (N) on `𝒰ₙ × H`
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp) ∈ M'.Uθ := fun n u hu => by
    show (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ'
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  have hNh : P.HypN M'.calUΘ H := Eventually.of_forall fun n u hu η hη => by
    have h := nRegionH_of_mem hJ' (n := n) (u := u.ofLp) (hmem n u hu) hη
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  -- (B) at every `η ∈ H`
  have hbH : ∀ η ∈ H, P.baseB η := fun η hη =>
    baseB_paper (M := M') ((M'.nuisAtomsH M'.Uθ H' A).withL2Spec (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))))
      (M'.l2RepN (max (max M'.CbAB 1) (M'.KN CN))) d hB hDd hDd0 hgrid' hES (hJ.AB _ hJ.ϑ0_mem η hη) hB2.Aω_nonneg
      (hB2.hf _ (hJ.AB _ hJ.ϑ0_mem η hη)) (hB2.hf' _ (hJ.AB _ hJ.ϑ0_mem η hη))
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    ⟨hP, hF1, hF2, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, hbH⟩
  -- (d) on the `L²` route
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JH_full (M := M') hJ' hB hCs hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  -- transfer to the field realization
  have hcF := P3CovData.isCovModel_toModelOn M'.fieldRealization (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hAllF : PF.AllHyp nobs M'.calUΘ (M'.boxU lo hi) H H1 :=
    (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).2 hAll
  have tr : ∀ {calU U : ℕ → Set (P3Vec q)} {H₀ H₁ : Set (P3Vec r)}, PF.AllHyp nobs calU U H₀ H₁ →
      P.AllHyp nobs calU U H₀ H₁ := fun h => (P3CovData.allHyp_toModelOn_iff _ _ _ _ _ _ _).1 h
  have hsupF : P3LkSupMatWithin PF nobs hcF.cov := fun _ _ _ _ h => hsup _ _ _ _ (tr h)
  have hklF : P3LkKLMat PF nobs hcF.cov := fun _ _ _ _ h => hkl _ _ _ _ (tr h)
  have htailF : P3LkTailHS PF nobs hcF.cov := fun _ _ _ _ h => htail _ _ _ _ (tr h)
  have hcontig : ∀ η ∈ H1, P3Contig (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 η)).map WithLp.ofLp)
      (fun n => (multivariateGaussian 0 (hcF.cov.Sig n 0 hcF.cov.η₀)).map WithLp.ofLp) := fun η hη =>
    contig_l2AtomsH_H (M := M') hJ' hHv _ A h5 hNh (hH1 hη)
  have hmaxF := PF.isAsMax_of_max hmax
  have hexp := P3_expand_of_cov_HS nobs hcF.covLik hcF.likPath hAllF hcontig hsupF hklF htailF uh eh hmaxF
  -- the matrix conditions and the CLT on the field realization
  have h0 := p3PaperHyp0L2_paper (M := M') (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A) hB hDd hDd0
    hgrid' hB2.Aω_nonneg hfω hfω' hES
  have h0F := P3CovData.paperHyp0L2_toModelOn M'.fieldRealization _ h0
  have hg := p3GaussCond0_of_repMat hcF.toP3IsCovAt h0F
  have hΓnF : Tendsto (fun n => PF.Γn n PF.η0) atTop (𝓝 Γ) := hΓn
  have hcltF := PF.clt_of_LAN (hcF.toP3IsCovAt.lan hg) hΓnF
  -- the field
  have hF := M'.isFieldModel (M'.l2AtomsH M'.Uθ H' (max (max M'.CbAB 1) (M'.KN CN)) A)
  have hD : FieldDesignDense Dd (fun n => M'.toFoldCov.x n) := fieldDesignDense_grid (M := M') hN hDint hh0 hgrid
  have hequiv' : ∀ η ∈ H, AsymptoticStats.FieldEquiv (M'.fieldMeas M'.η0) Dd (p3FieldLaw PF (fun ω => ω) η) :=
    fun η hη => by rw [p3FieldLaw_fieldModel]; exact hequiv η hη
  refine ⟨hexp, fun hm => PF.asN_of_expand hexp hcltF hΓnF hΓ hm, ?_, ?_⟩
  · exact p3LkField_ii_seq_of_gc hF hcF.toP3IsCovAt hg (fun n => hD.subset n)
  · exact p3LkField_iv_of_inputs hcF.covLik hcF.likPath hAllF hcontig hsupF hklF htailF hF hD hver hlip hreg
      hequiv' hmaxF

end P3FoldModelAB

end MLEJets.Bridge
