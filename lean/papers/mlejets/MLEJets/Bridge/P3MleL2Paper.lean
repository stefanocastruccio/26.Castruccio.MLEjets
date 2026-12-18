import MLEJets.Bridge.P3MleSets
import MLEJets.Bridge.P3L2LanPaper
import MLEJets.DeriveP23Paper
import GaussianLean.Elementary.ContDiffTwoPartials

/-!
# Part 3: the maximum-likelihood part of `thm:mle` (known smoothness) on the `L²` route

* `P3FoldModelAB.dθ_even`: evenness of `ω ↦ ∂_af_θ(ω)` on `Θ'` from evenness of `f_θ` (Assumption A).
* `volume_ne_zero_of_closure`: `|D̄| > 0` and `|∂D| = 0` give `|D| > 0`.
* `P3FoldModelAB.P3_thm_mle_ML_of_NJH`: for the folded model with the paper's norming `Δ_h = diag(J_h)^{-1/2}` and
  atoms `l2AtomsH` read on `R = l2RepN (max C_b 1)`, every maximiser of the likelihood over `Uₙ = Δₙ⁻¹(Θ-θ₀)` satisfies
  `Δₙ⁻¹(θ̂-θ₀) = Γₙ⁻¹Zₙ + o_P(1)` and, if measurable, `⇒ N(0,Γ⁻¹)`; from Assumptions A–D, `Θ'` open convex,
  `Θ = ∏[lo_b,hi_b]` with `θ₀` interior and `Θ ⊆ Θ'`, the design, and the joint regularity `P3AssNJH` on
  `U' × H'` (`U' = {θ : (θ,η₀) ∈ Θ'}`), with `K_N C_N ≤ max(C_b,1)`. Assembly: (P) `hypP_box`, (F1) `hypF1_l2Spec`,
  (F2)–(F5), (B) from `P3_thm_lan_paper_AB` (`lem:pc-local` with `Γₙ → Γ` from `thm:info`), (E) `l2RepN_ept` on
  `𝒰ₙ`, (N) `nRegionH_of_mem`, (K) `P3_lem_pc_K_box`, (d) `l2RepN_lk_d_JH_full`, then `P3_expand_of_cov_HS`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.Bridge

open Real Set MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson

set_option linter.unusedSectionVars false

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `|D̄| > 0` and `|∂D| = 0` give `|D| ≠ 0`. -/
lemma volume_ne_zero_of_closure {Dd : Set E} (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) : volume Dd ≠ 0 := by
  intro h0
  have : volume (closure Dd) = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume (closure Dd) = volume (Dd ∪ frontier Dd) := by rw [closure_eq_self_union_frontier]
      _ ≤ volume Dd + volume (frontier Dd) := measure_union_le _ _
      _ = 0 := by rw [h0, hDf, add_zero]
  rw [this, ENNReal.toReal_zero] at hDd0
  exact lt_irrefl _ hDd0

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

set_option synthInstance.maxHeartbeats 200000 in
/-- Evenness of `ω ↦ ∂_af_θ(ω)` on `Θ'` from evenness of `f_θ` on the open `Θ'` (uniqueness of derivatives). -/
lemma dθ_even (heven : ∀ p ∈ M.Θ', ∀ η, M.fθ p (-η) = M.fθ p η) {p : P3Vec q × P3Vec r} (hp : p ∈ M.Θ')
    (a : Fin q) (η : Fin d → ℝ) : M.dθ p a (-η) = M.dθ p a η := by
  set e : P3Vec q × P3Vec r := ((EuclideanSpace.single a 1 : P3Vec q), (0 : P3Vec r))
  have hnhds : {τ : ℝ | p + τ • e ∈ M.Θ'} ∈ 𝓝 (0 : ℝ) := by
    have hc : Continuous fun τ : ℝ => p + τ • e := continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (by simpa using M.isOpen.mem_nhds hp)
  have h1 := M.hdiff p hp a (-η)
  have h2 := M.hdiff p hp a η
  have h3 : HasDerivAt (fun τ : ℝ => M.fθ (p + τ • e) η) (M.dθ p a (-η)) 0 :=
    h1.congr_of_eventuallyEq (Filter.mem_of_superset hnhds fun τ hτ => (heven _ hτ η).symm)
  exact h3.unique h2

/-- **`thm:mle`, maximum-likelihood part (known smoothness), `L²` route, given the joint regularity `P3AssNJH`.**
Folded model `M` (Assumptions A–B on `Θ'` open, with the `C²` clause `AssBC2`), `Θ'` convex, evenness of `f_θ` and
(B2) on `Θ'` (`P3AssB2On`), `Θ = ∏_b[lo_b,hi_b]` with `lo < θ₀ < hi` and `Θ × {η₀} ⊆ Θ'`, Assumption C (first part
`hC1`, `Δ_hJ_hΔ_h → Γ ≻ 0`), Assumption D on `Θ` (`hAssD`), the design `G_h = hℤ^d ∩ D`, `h → 0`, `γ_a ≤ d/2`, no
noise coordinate; norming `Δ_h = diag(J_h)^{-1/2}` (`M' = M.withJNorm c_D`); atoms `l2AtomsH` on `l2RepN (max C_b 1)`.
Every exact maximiser `uh` of the likelihood over `Uₙ = Δₙ⁻¹(Θ-θ₀)` (at `η = η₀`) satisfies
`uh = Γₙ⁻¹Zₙ + o_P(1)` and, when measurable, `uh ⇒ N(0,Γ⁻¹)`. -/
theorem P3_thm_mle_ML_of_NJH (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N) (hB : M.AssBC2)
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
    {H' : Set (P3Vec r)} {γ' CN : ℝ} {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
    (hJ : P3AssNJH M M.Uθ {M.η0} H' γ' CN dηfJ dηdJ) (hCsN : M.KN CN ≤ max M.CbAB 1) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ H' (max M'.CbAB 1) A)
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec r), P.IsMax P.L (M'.boxU lo hi) {P.η0} uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have hΔs := Δ_small (M := M') hES
  have hfω := fun η => hB2.hf _ M.mem0 η
  have hfω' := fun η => hB2.hf' _ M.mem0 η
  -- `thm:info` + `lem:pc-local`: `Γₙ → Γ`, (F2)–(F5), (B) at `η₀`, the CLT for `Zₙ`
  obtain ⟨hΓn, -, -, hL, h5, hb, -, hclt⟩ := P3_thm_lan_paper_AB M hq hN (M'.nuisAtomsH M'.Uθ H' A) hB hd hDm
    hDd hDd0 hDf hgrid hB2.Aω_nonneg hfω hfω' (heven _ M.mem0) (fun a η => dθ_even heven M.mem0 a η)
    (fun a η _ => hB2.hd _ M.mem0 a η) (fun a η _ => hB2.hd' _ M.mem0 a η) hh0 hγd hC1 hnoise nobs hC2 hΓ
  -- (P)
  have hP : P.HypP M'.calUΘ (M'.boxU lo hi) {P.η0} {P.η0} := hypP_box (M := M') P rfl hconv hlo hhi hΘ hΔs
  -- (F1)
  have hF1 : P.HypF1 M'.calUΘ {P.η0} := hypF1_l2Spec (M := M') hN (M'.nuisAtomsH M'.Uθ H' A) _ d _ _
  have hmem : ∀ n (u : P3Vec q), u ∈ M'.calUΘ n →
      (WithLp.toLp 2 (p3Loc M'.θc (M'.Δ n) u.ofLp), M'.η0) ∈ M'.Θ' := fun n u hu => by
    rw [← M'.pt_toLp, WithLp.toLp_ofLp]; exact hu
  -- (E) on `𝒰ₙ`
  have hE : P.HypE M'.calUΘ {P.η0} := Eventually.of_forall fun n u hu η hη => by
    rw [Set.mem_singleton_iff.1 hη]
    exact l2RepN_ept (M := M') hB le_rfl M'.mem0 (hmem n u hu)
  -- (N) on `𝒰ₙ`
  have hJ' : P3AssNJH M' M'.Uθ {M'.η0} H' γ' CN dηfJ dηdJ := { hJ with }
  have hNh : P.HypN M'.calUΘ {P.η0} := Eventually.of_forall fun n u hu η hη => by
    rw [Set.mem_singleton_iff.1 hη]
    have h := nRegionH_of_mem hJ' (n := n) (u := u.ofLp) (hmem n u hu) hJ'.η0_memH
    exact ⟨h, h⟩
  -- (K) on `Uₙ`
  have hK : P.HypK (M'.boxU lo hi) :=
    P3_lem_pc_K_box (M := M') (M'.l2AtomsH M'.Uθ H' (max M'.CbAB 1) A) { hB2 with } heven hΘ
      (fun b => ⟨(hlo b).le, (hhi b).le⟩) hDm hDd (volume_ne_zero_of_closure hDd0 hDf) hDf
      (fun n k hk => (hgrid n k).1 hk) hd hh0 hγd (withJNorm_Δ hcD hC1) hC1 hAssD
  have hAll : P.AllHyp nobs M'.calUΘ (M'.boxU lo hi) {P.η0} {P.η0} :=
    ⟨hP, hF1, hL.1, hL.2.1, hL.2.2.1, h5, hE, hNh, hK, fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact hb⟩
  -- (d) on the `L²` route
  have hLM : (M'.l2RepN (max M'.CbAB 1)).LocalM :=
    l2RepN_localM (M'.l2RepEnvC_localM hB hDd hDd0 hgrid' hB2.Aω_nonneg hfω hfω' le_rfl hES) hΔs
  obtain ⟨hsup, hkl, htail⟩ := l2RepN_lk_d_JH_full (M := M') hJ' hB le_rfl hCsN hLM A nobs
  have hc := M'.toFoldCov.toCovData.isCovModel_toModel (M'.l2AtomsH M'.Uθ H' (max M'.CbAB 1) A)
  intro uh eh hmax
  have hexp := P3_expand_of_cov_HS nobs hc.covLik hc.likPath hAll
    (fun η hη => by rw [Set.mem_singleton_iff.1 hη]; exact fun _ _ h => h) hsup hkl htail uh eh
    (P.isAsMax_of_max hmax)
  exact ⟨hexp, fun hm => P.asN_of_expand hexp hclt hΓn hΓ hm⟩

/-- On `P3Vec 0` all points coincide. -/
lemma p3Vec0_eq (e e' : P3Vec 0) : e = e' := by ext i; exact Fin.elim0 i

/-- **No nuisance: the joint regularity `P3AssNJH` from Assumptions A–B.** For `r = 0` (known smoothness, no
nuisance), `U' = {θ : (θ,η₀) ∈ Θ'}`, `H = {η₀}`, `H' = P3Vec 0`: `f > 0` (Assumption A), `C²` in `θ` from the `C²` clause
of Assumption B (`GaussianLean.contDiffOn_two_of_partials`), `U'` convex from `Θ'` convex; the `η`-derivative fields are
`0` (`C_N = 0`, `γ' = d`). -/
theorem P3AssNJH_noNuis (M : P3FoldModelAB q 0 d) (hB : M.AssBC2) (hconv : Convex ℝ M.Θ') (hd : 1 ≤ d) :
    P3AssNJH M M.Uθ {M.η0} Set.univ (d : ℝ) 0 (fun _ _ => 0) (fun _ _ _ => 0) where
  isOpen := isOpen_univ
  convex := convex_univ
  γ'_gt := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  CN_nonneg := le_rfl
  U_open := M.isOpen_Uθ
  U_convex := by
    intro x hx y hy a b ha hb hab
    have := hconv hx hy ha hb hab
    show (a • x + b • y, M.η0) ∈ M.Θ'
    convert this using 1
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.smul_snd, ← add_smul, hab, one_smul]
  ϑ0_mem := M.mem0
  H_compact := isCompact_singleton
  H_sub := Set.subset_univ _
  η0_memH := rfl
  pos θ hθ e _ ω := by
    rw [p3Vec0_eq e M.η0]
    exact lt_of_lt_of_le (by have := M.hAB.c_pos; positivity) (M.hAB.lo _ hθ ω)
  C2 ω := by
    have hg : ContDiffOn ℝ 2 (fun t => M.fc (t, M.η0) ω) {t | (t, M.η0) ∈ M.Θc} :=
      contDiffOn_two_of_partials (hB.open_slice M.η0) (g1 := fun t a => M.dc (t, M.η0) a ω)
        (g2 := fun t a b => M.d2c (t, M.η0) a b ω) (fun t ht => hB.d1 (t, M.η0) ht ω)
        (fun t ht a => hB.d2 (t, M.η0) ht a ω) (fun a b => hB.cont2 M.η0 a b ω)
    have hf : ContDiff ℝ 2 (fun p : P3Vec q × P3Vec 0 => WithLp.ofLp p.1) :=
      (PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst
    refine (hg.comp hf.contDiffOn fun p hp => ?_).congr fun p _ => ?_
    · show (WithLp.toLp 2 (WithLp.ofLp p.1), M.η0) ∈ M.Θ'
      rw [WithLp.toLp_ofLp]; exact hp.1
    · show M.fθ p ω = M.fθ (WithLp.toLp 2 (WithLp.ofLp p.1), M.η0) ω
      rw [WithLp.toLp_ofLp, p3Vec0_eq M.η0 p.2]
  hasDeriv_a θ hθ e _ a ω := by
    rw [p3Vec0_eq e M.η0]; exact M.hdiff _ hθ a ω
  hasDeriv_fJ θ _ e _ ω :=
    (hasFDerivAt_const (M.fθ (θ, e) ω) e).congr_of_eventuallyEq
      (Eventually.of_forall fun e' => by rw [p3Vec0_eq e' e])
  hasDeriv_dJ θ _ e _ a ω :=
    (hasFDerivAt_const (M.dθ (θ, e) a ω) e).congr_of_eventuallyEq
      (Eventually.of_forall fun e' => by rw [p3Vec0_eq e' e])
  bd_fJ _ _ _ _ _ := by simp
  bd_dJ _ _ _ _ _ _ := by simp
  AB θ hθ e he := by rw [Set.mem_singleton_iff.1 he]; exact hθ

/-- **`thm:mle`, maximum-likelihood part (known smoothness), `L²` route, from the paper's hypotheses.** As
`P3_thm_mle_ML_of_NJH` for the model without nuisance (`r = 0`), the joint regularity `P3AssNJH` discharged by
`P3AssNJH_noNuis`. Hypotheses: Assumption A (`M.hAB` lower/upper bounds, evenness `heven`, on `Θ'`), Assumption B on
`Θ'` (`M.hAB` (B1), the `C²` clause `hB`, (B2) `hB2`), Assumption C (`hC1`; `hC2`, `hΓ`), Assumption D on `Θ`
(`hAssD`), `Θ'` open (`M.isOpen`) and convex (`hconv`), `Θ = ∏[lo_b,hi_b] ⊆ Θ'` with `θ₀` interior, the design
`G_h = hℤ^d ∩ D` (`D` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`), `h → 0`, `γ_a ≤ d/2`; standing: `q ≥ 1`, `d ≥ 1`,
`Nₙ > 0`, no noise coordinate. Every maximiser `Δₙ⁻¹(θ̂-θ₀)` of the likelihood over `Θ` is `Γₙ⁻¹Zₙ + o_P(1)` and,
if measurable, converges in law to `N(0,Γ⁻¹)`. -/
theorem P3_thm_mle_ML_paper (M : P3FoldModelAB q 0 d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q 0 M.N) (hB : M.AssBC2)
    (hd : 1 ≤ d) (hconv : Convex ℝ M.Θ')
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec 0 → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec 0 → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2On f' d' Aω)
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
          foldE (M.h n) (M.fθ (M.ϑ0, M.η0)) ω - 1) ^ 2) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel (M'.l2AtomsH M'.Uθ Set.univ (max M'.CbAB 1) A)
    ∀ (uh : ℕ → P.Ω → P3Vec q) (eh : ℕ → P.Ω → P3Vec 0), P.IsMax P.L (M'.boxU lo hi) {P.η0} uh eh →
      P.Expand uh P.η0 ∧ ((∀ n, AEMeasurable (uh n) (P.QM P.η0)) →
        TendstoInDistribution uh atTop id (fun _ => P.QM P.η0) (ProbabilityTheory.multivariateGaussian 0 Γ⁻¹)) := by
  intro M' P
  exact P3_thm_mle_ML_of_NJH hq hN A hB hd hconv hDm hDd hDd0 hDf hgrid hB2 heven hlo hhi hΘ hh0 hγd hC1 hnoise
    nobs hC2 hΓ hAssD (P3AssNJH_noNuis M hB hconv hd)
    (by unfold KN; rw [zero_mul]; exact zero_le_one.trans (le_max_right _ _))

end P3FoldModelAB

end MLEJets.Bridge
