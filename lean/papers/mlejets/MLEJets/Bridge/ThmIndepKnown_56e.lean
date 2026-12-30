import MLEJets.Bridge.GridFieldLaw_56e
import MLEJets.Bridge.P3GridBPaperH
import MLEJets.Bridge.P3NuisLanPaperH
import MLEJets.Bridge.GridCentGlobalMLEFull

/-!
# `thm:indep` (asymptotic independence and the limit experiment), known smoothness

See `ThmIndepPaper_56e.lean` for the row. **`P3FoldModelABH.thm_indep_known_56e`**.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelABH

variable (M : P3FoldModelABH q r d)

/-- Every `f_{ϑ,η}`, `(ϑ,η) ∈ U × H`, is a spectral density (Assumption A). -/
lemma specDens_56e {p : P3Vec q × P3Vec r} (hp : p ∈ M.U ×ˢ M.H) : SpecDens_56e (M.fθ p) := by
  have h1 : p ∈ M.toAB.Θ' := hp.1
  have e := M.toAB_fθ (p := p) hp.2
  refine ⟨fun ξ => ?_, M.fθ_meas p hp, M.s, M.hAB.s_gt, M.C, fun ξ => ?_⟩
  · rw [← e]; exact M.toAB.f_nonneg h1 ξ
  · rw [← e]; exact (M.toAB.sup_bounds h1).2 ξ

variable {M} {H' : Set (P3Vec r)} {γ' CN : ℝ}
  {dηfJ : P3Vec q × P3Vec r → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}
  {dηdJ : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → P3Vec r →L[ℝ] ℝ}

/-- `|log f_{ϑ₀,η} - log f_{ϑ₀,η₀}| ≤ C_N‖η-η₀‖ w_{γ'}` (Assumption H(i), integrated along `[η₀,η] ⊆ H'`). -/
lemma log_sub_le_56e (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) {η : P3Vec r} (hη : η ∈ M.H) (ω : E) :
    |Real.log (M.fθ (M.ϑ0, η) (WithLp.ofLp ω)) - Real.log (M.fθ (M.ϑ0, M.η0) (WithLp.ofLp ω))| ≤
      CN * ‖η - M.η0‖ * (1 + ‖ω‖) ^ (-γ') := by
  have h := hJ.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun e => Real.log (M.fθ (M.ϑ0, e) (WithLp.ofLp ω)))
    (f' := fun e => (M.fθ (M.ϑ0, e) (WithLp.ofLp ω))⁻¹ • dηfJ (M.ϑ0, e) (WithLp.ofLp ω))
    (C := CN * (1 + ‖ω‖) ^ (-γ'))
    (fun e he => ((hJ.hasDeriv_fJ _ M.ϑ0_mem e he _).log (hJ.pos _ M.ϑ0_mem e he _).ne').hasFDerivWithinAt)
    (fun e he => ?_) (hJ.H_sub M.η0_mem) (hJ.H_sub hη)
  · rw [Real.norm_eq_abs] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  · have hp := hJ.pos _ M.ϑ0_mem e he (WithLp.ofLp ω)
    have hb := hJ.bd_fJ _ M.ϑ0_mem e he (WithLp.ofLp ω)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
    calc _ ≤ _ := hb
      _ = _ := by rw [WithLp.toLp_ofLp]; ring

set_option maxHeartbeats 1000000 in
/-- **`thm:indep`, known smoothness** (Assumption H with Assumptions A-C). `D`: the grid data model, `Δ_h =
diag(Ĩ_h(η₀))^{-1/2}`. Conjuncts: the data laws are those of the field with spectral density `f_{ϑ₀+Δ_hu,η}` on the grid
(`ϑ₀+Δ_hu ∈ U` for small `h`); `ΔₙIₙ(η₀)Δₙ → Γ`; (a), (b), (c) of the theorem (`FieldIndep_56e`). -/
theorem thm_indep_known_56e (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (hB : M.AssBC2H) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0) (hDint : Dd ⊆ closure (interior Dd))
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : P3Vec q × P3Vec r → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    {d' : P3Vec q × P3Vec r → Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hB2 : M.P3AssB2OnH f' d' Aω)
    (heven : M.EvenH)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.toAB.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef)
    (hJ : M.P3AssHi H' γ' CN dηfJ dηdJ) :
    let M' := M.toAB.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let D := M'.toFoldCov.toCovData
    let x : ∀ n, Fin (M.N n) → E := fun n j => M.h n • zE (M.m n j)
    let μ : P3Vec r → Measure E := fun η => specMeas_56e (M.fθ (M.ϑ0, M.ηH η))
    (∀ u : P3Vec q, ∀ᶠ n in atTop, M.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * u b) ∈ M.U ∧ ∀ η ∈ M.H,
      IsFieldDataLaw_56e (D.law n u η) (x n) (M.fθ (M.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * u b), η))) ∧
    Tendsto (fun n => P3norm (D.Δ n) (Matrix.of fun a b => D.infoU n 0 D.η0 a b / (D.Δ n a * D.Δ n b))) atTop (𝓝 Γ) ∧
    ∃ _ : ∀ η, IsFiniteMeasure (μ η), FieldIndep_56e D μ x Dd M.H id Γ := by
  intro M' D x μ
  have hm0 : (M.ϑ0, M.η0) ∈ M.U ×ˢ M.H := ⟨M.ϑ0_mem, M.η0_mem⟩
  have hmH : ∀ η, (M.ϑ0, M.ηH η) ∈ M.U ×ˢ M.H := fun η => ⟨M.ϑ0_mem, M.ηH_mem η⟩
  have hfin : ∀ η, IsFiniteMeasure (μ η) := fun η => (M.specDens_56e (hmH η)).isFiniteMeasure
  have hηs : ∀ η, M'.ηs η = η := fun η => ite_eq_left (show (M.ϑ0, η) ∈ M.toAB.Θ' from M.ϑ0_mem)
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hES := P3FoldModelAB.gridEnvSys_paper (M := M') hd hh0 hγd (P3FoldModelAB.withJNorm_Δ hcD hC1) hC1
  -- the folded densities
  have hF : ∀ (n : ℕ) (u : P3Vec q) (η : P3Vec r), M'.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * WithLp.ofLp u b) ∈ M.U →
      ∀ ω ∈ (Ch (M.h n) : Set E), M'.toFoldCov.F n u η ω = foldSum (M.h n)
        (M.fθ (M.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * u b), M.ηH η)) (WithLp.ofLp ω) := by
    intro n u η hu ω _
    have e : M'.ptS n u η = (M.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * u b), η) := by
      unfold P3FoldModelAB.ptS P3FoldModelAB.pt
      rw [hηs η]
      exact ite_eq_left hu
    show foldE (M.h n) (M'.fθ (M'.ptS n u η)) ω = _
    rw [e]; rfl
  have hu0 : ∀ n, M'.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * WithLp.ofLp (0 : P3Vec q) b) = M.ϑ0 := by
    intro n
    show M.ϑ0 + _ = _
    ext b; simp
  have hx : ∀ n i, ∃ k : Fin d → ℤ, M'.toFoldCov.x n i = M'.toFoldCov.h n • GaussianLean.Poisson.zE k :=
    fun n i => ⟨M.m n i, rfl⟩
  have hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j) := by
    intro n η i j
    refine sig_eq_spectralCov_56e M'.toFoldCov (M.hh n) (M.specDens_56e (hmH η)) (fun ω hω => ?_) (hx n) i j
    have h := hF n 0 η (by rw [hu0]; exact M.ϑ0_mem) ω hω
    rwa [show M.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * (0 : P3Vec q) b) = M.ϑ0 from hu0 n] at h
  refine ⟨fun u => ?_, ?_, hfin, ?_⟩
  · -- the data laws
    have hΔ0 : ∀ a, Tendsto (fun n => M'.Δ n a) atTop (𝓝 0) := by
      intro a
      refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans (M'.Δ_pos n a), fun b hb => ?_⟩
      filter_upwards [(hES a).e3b (b / 2) (by linarith)] with n hn
      have h1 := hn 0
      have h2 : (1 : ℝ) = mEnv (d := d) (M'.h n) (M'.γ a) 0 := by
        unfold mEnv
        rw [Metric.infDist_zero_of_mem (by
          refine ⟨0, ?_⟩; simp), add_zero, Real.one_rpow]
      rw [← h2] at h1
      linarith
    have hv : Tendsto (fun n => M.ϑ0 + WithLp.toLp 2 (fun b => M'.Δ n b * u b)) atTop (𝓝 M.ϑ0) := by
      have h1 : Tendsto (fun n => (fun b => M'.Δ n b * u b : Fin q → ℝ)) atTop (𝓝 0) :=
        tendsto_pi_nhds.2 fun b => by simpa using (hΔ0 b).mul_const (u b)
      have h2 := ((PiLp.continuous_toLp 2 fun _ : Fin q => ℝ).tendsto 0).comp h1
      simpa using h2.const_add M.ϑ0
    filter_upwards [hv.eventually (M.U_open.mem_nhds M.ϑ0_mem)] with n hn
    refine ⟨hn, fun η hη => ?_⟩
    have h := law_eq_field_56e M'.toFoldCov (M.hh n) (M.specDens_56e (p := (_, M.ηH η)) ⟨hn, M.ηH_mem η⟩)
      (hF n u η hn) (hx n)
    rwa [M.ηH_of_mem hη] at h
  all_goals
    set A : P3Atoms q r M.N := P3Atoms.triv q r M.N
    set A' := (A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d D.SigU with hA'
    obtain ⟨hΓ0, -, hH⟩ := nuis_transfer_H hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2 heven hh0 hγd hC1 hnoise
      (fun _ => 0) hC2 hΓ hJ A'
  · exact hΓ0
  · have hnl := fun η (hη : η ∈ M.H) => P3_thm_nuislan_paper_H M hq hN A hB hd hDm hDd hDd0 hDf hgrid hB2.Aω_nonneg
      (fun η => hB2.hf _ hm0 η) (fun η => hB2.hf' _ hm0 η) (heven _ hm0)
      (fun a η => by
        have h := P3FoldModelAB.dθ_even (M := M.toAB) (toAB_even heven) (p := (M.ϑ0, M.η0)) M.ϑ0_mem a η
        rwa [M.toAB_dθ (p := (M.ϑ0, M.η0)) M.η0_mem] at h)
      (fun a η _ => hB2.hd _ hm0 a η) (fun a η _ => hB2.hd' _ hm0 a η) hh0 hγd hC1 hnoise (fun _ => 0) hC2 hΓ hJ
      (fH := fun e ω => f' (M.ϑ0, e) ω) (fun e he ω => hB2.hf _ ⟨M.ϑ0_mem, he⟩ ω)
      (fun e he ω => hB2.hf' _ ⟨M.ϑ0_mem, he⟩ ω) hη
    have hB2' := toAB_B2 hB2
    have h0 := P3FoldModelAB.p3PaperHyp0L2_paper (M := M') A' (toAB_assBC2 hB) hDd hDd0 hgrid' hB2'.Aω_nonneg
      (fun η => hB2'.hf _ M.toAB.mem0 η) (fun η => hB2'.hf' _ M.toAB.mem0 η) hES
    have hg := p3GaussCond0_of_repMat (D.isCovAt_toModel A') h0
    have hDD : FieldDesignDense Dd x := P3FoldModelAB.fieldDesignDense_grid (M := M') hN hDint hh0 hgrid
    have hequiv : ∀ η ∈ M.H, AsymptoticStats.FieldEquiv (μ D.η0) Dd (gaussianField (μ η)) := by
      intro η hη
      have e0 : M.ηH M.η0 = M.η0 := M.ηH_of_mem M.η0_mem
      refine fieldEquiv_of_log_56e (M.specDens_56e (hmH M.η0)) (M.specDens_56e (hmH η)) (s := M.s) (γ' := γ')
        (K := CN * ‖η - M.η0‖) (C := M.C) (C' := M.C) M.hAB.c_pos M.hAB.c_pos ((Nat.cast_nonneg d).trans M.hAB.s_gt.le) hJ.γ'_gt
        (mul_nonneg hJ.CN_nonneg (norm_nonneg _)) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_) (fun ω => ?_)
        (fun ω => ?_) hDd
      · exact M.hAB.lo _ (hmH M.η0) (WithLp.ofLp ω)
      · exact M.hAB.hi _ (hmH M.η0) (WithLp.ofLp ω)
      · exact M.hAB.lo _ (hmH η) (WithLp.ofLp ω)
      · exact M.hAB.hi _ (hmH η) (WithLp.ofLp ω)
      · rw [M.ηH_of_mem hη, e0]; exact log_sub_le_56e hJ hη ω
    exact fieldIndep_of_lan_56e hcov A' hDD M.η0_mem tendsto_id hΓ hequiv hg hΓ0 (G := fun _ _ => Γ)
      (fun η hη => tendsto_const_nhds) (fun η hη => (hH η hη).1) (fun η hη => (hnl η hη).2.2.2.2.2)
      (fun η hη u => (hnl η hη).2.2.2.1 u)

end P3FoldModelABH

end MLEJets.Bridge

