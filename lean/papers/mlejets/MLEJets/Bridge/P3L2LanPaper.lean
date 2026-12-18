import MLEJets.Bridge.P3L2LocalFull
import MLEJets.Bridge.RepMatEntry
import MLEJets.Bridge.ConcreteP3Atoms
/-!
# Part 3: `thm:lan` on the folded model, `L²` route (known smoothness)

* `L2Rep.hasDerivAt_conj_entry`: `t ↦ (A f(t) B)ᵢₗ` has derivative `(A f'(t₀) B)ᵢₗ`.
* `L2Rep.aesm_Dr_of_dr`: `∂_u r` is measurable (as a `CLM`-valued map) when its coordinates are.
* `L2Rep.whiten_deriv_eq_D`, `L2Rep.repD_of_localM`: **derivative consistency** for an `L²` representation: if
  `W⁻¹Σ(u)W⁻ᵀ = I + E(u)` and `Σ'ₐ = ∂_{u_a}Σ(u)|₀`, then `W⁻¹Σ'ₐW⁻ᵀ = Dₙₐ` (from `hasFDerivAt_Eη_apply`, with the
  envelopes (E), first and second derivative, near `u = 0`); eventually in `n` under `LocalM` and `Reg`.
* `P3FoldModelAB.p3PaperHyp0L2_paper`: `P3PaperHyp0L2` (with `H = ∅`) for the concrete model of `P3FoldModelAB`,
  `V = sqrtW`, the matrices of `l2RepN C_s`, from Ass. A–B + `AssBC2`, the design, (A3') and `GridEnvSys`.
* `P3FoldModelAB.P3_thm_lan_paper_AB`: **`thm:lan`** (known smoothness) for the folded model with norming
  `Δ_h = diag(J_h)^{-1/2}` and the atoms of `P3_lem_pc_local_paper`: `Γₙ → Γ`, (P)/(F1)-free local hypotheses,
  (F5), (B) at `η₀`, the LAN expansion and the CLT, from Ass. A–C, `AssBC2`, (B2) at `θ₀`, evenness, the design
  `G_h = hℤ^d ∩ D` and no noise coordinate.
-/

namespace MLEJets.Bridge

open Real MeasureTheory Filter Topology Matrix GaussianLean GaussianLean.Skeleton GaussianLean.L2Compression
open GaussianLean.TaperGrid GaussianLean.Poisson
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace L2Rep

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X] (R : L2Rep q N m X)

/-- Entries of a two-sided product with constant matrices differentiate entrywise. -/
lemma hasDerivAt_conj_entry {k : ℕ} {f : ℝ → Matrix (Fin k) (Fin k) ℝ} {f' : Matrix (Fin k) (Fin k) ℝ} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (A B : Matrix (Fin k) (Fin k) ℝ) (i l : Fin k) :
    HasDerivAt (fun t => (A * f t * B) i l) ((A * f' * B) i l) t₀ := by
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Y => (A * Y * B) i l
      map_add' := fun Y Z => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t₀ hf

/-- `∂_u r_{u,η}` is a.e. strongly measurable when its coordinates `∂_{u_a} r_{u,η}` are. -/
lemma aesm_Dr_of_dr {n : ℕ} {u : Fin q → ℝ} {η : N} (h : ∀ a, AEStronglyMeasurable (R.dr n a u η) (R.ν n)) :
    AEStronglyMeasurable (R.Dr n u η) (R.ν n) := by
  have e : R.Dr n u η = fun x => ∑ a, R.dr n a u η x •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    rw [clm_apply_eq_sum]
    simp [L2Rep.dr, mul_comm]
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => (h a).smul aestronglyMeasurable_const

/-- **Derivative consistency** at `n`: if `W` whitens `Σ` with `R`, `Σ'` is the `u_a`-derivative of `Σ(·,η₀)` at
`0`, and (E) holds near `0` with bounded measurable envelopes, then `W⁻¹Σ'W⁻ᵀ = Dₙₐ`. -/
theorem whiten_deriv_eq_D {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov Sig W) {n : ℕ} {a : Fin q}
    {S' : Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hder : HasDerivAt (fun t : ℝ => Sig n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) R.η₀) S' 0)
    {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 0) (hE : ∀ u ∈ s, R.Ept n u R.η₀)
    (hrm : ∀ u ∈ s, AEStronglyMeasurable (R.r n u R.η₀) (R.ν n))
    (hdm : ∀ b, AEStronglyMeasurable (R.dr n b 0 R.η₀) (R.ν n)) {BM : ℝ}
    (hMb : ∀ b, BddSymb (R.ν n) (R.M n b) BM) :
    (W n)⁻¹ * S' * ((W n)⁻¹)ᵀ = R.D n a := by
  ext i l
  have h1 := hasDerivAt_conj_entry hder (W n)⁻¹ ((W n)⁻¹)ᵀ i l
  have hDm := R.aesm_Dr_of_dr hdm
  have hr0 : BddSymb (R.ν n) (R.r n 0 R.η₀) 0 :=
    ⟨hrm 0 (mem_of_mem_nhds hs), ae_of_all _ fun x => by simp [R.r_zero]⟩
  have hF := R.hasFDerivAt_Eη_apply hs hE hrm hr0 hDm hMb i l
  have hline : HasDerivAt (fun t : ℝ => t • (Pi.single a (1 : ℝ) : Fin q → ℝ))
      ((1 : ℝ) • (Pi.single a (1 : ℝ) : Fin q → ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const _
  have h2 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e : (fun t : ℝ => ((W n)⁻¹ * Sig n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) R.η₀ * ((W n)⁻¹)ᵀ) i l) =
      fun t => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) i l +
        R.Eη n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) R.η₀ i l := by
    funext t; rw [(hW n).2.2 _ _]; rfl
  have h3 := h2.const_add ((1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) i l)
  rw [e] at h1
  rw [h1.unique h3, one_smul]
  have hbd : ∀ᵐ x ∂R.ν n, ‖R.Dr n 0 R.η₀ x‖ ≤ q * BM := by
    filter_upwards [ae_all_iff.2 fun b => (hMb b).bound] with x hx
    refine (R.norm_Dr_le (hE 0 (mem_of_mem_nhds hs)) x).trans ?_
    refine (Finset.sum_le_sum fun b _ => (le_abs_self _).trans (hx b)).trans ?_
    simp
  have hint : Integrable (fun x => (R.φ n i x * R.φ n l x) • R.Dr n 0 R.η₀ x) (R.ν n) :=
    Integrable.smul_bdd (((R.ortho n).memLp i).integrable_mul ((R.ortho n).memLp l)) _ hDm hbd
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [L2Rep.D, l2Mat, of_apply, L2Rep.dr]
  congr 1; funext x; simp [mul_comm, mul_assoc, mul_left_comm]

/-- **Derivative consistency, eventually in `n`**: under `LocalM` and `Reg` (with measurable envelopes), the
`u_a`-derivative `Σ'ₙₐ` of a covariance whitened by `W` with `R` satisfies `W⁻¹Σ'ₙₐW⁻ᵀ = Dₙₐ` for all large `n`. -/
theorem repD_of_localM (hL : R.LocalM) (hR : R.Reg) (hMm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n))
    {Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : R.WhitensCov Sig W)
    {S' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hder : ∀ n a, HasDerivAt (fun t : ℝ => Sig n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) R.η₀) (S' n a) 0) :
    ∀ᶠ n in atTop, ∀ a, (W n)⁻¹ * S' n a * ((W n)⁻¹)ᵀ = R.D n a := by
  filter_upwards [hL.2.2 1, hR.2.2] with n hE hreg a
  choose B hB using fun b => (hreg b).1
  have hE0 : ∀ u ∈ Metric.closedBall (0 : Fin q → ℝ) 1, R.Ept n u R.η₀ := fun u hu =>
    hE u hu _ (Set.mem_singleton _)
  refine R.whiten_deriv_eq_D hW (hder n a) (Metric.closedBall_mem_nhds 0 one_pos) hE0
    (fun u _ => hR.1 n u) (hR.2.1 n) (BM := ∑ b, |B b|) fun b => ⟨hMm n b, ae_of_all _ fun x => ?_⟩
  have h0 : 0 ≤ R.M n b x :=
    (abs_nonneg _).trans ((hE0 0 (Metric.mem_closedBall_self zero_le_one) x).2.2.1 b)
  rw [abs_of_nonneg h0]
  exact (hB b x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun c _ => abs_nonneg (B c)) (Finset.mem_univ b)))

end L2Rep

variable {q r d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace P3FoldModelAB

variable {M : P3FoldModelAB q r d}

lemma l2RepN_M_meas (Cs : ℝ) (n : ℕ) (a : Fin q) :
    AEStronglyMeasurable ((M.l2RepN Cs).M n a) ((M.l2RepN Cs).ν n) :=
  (measurable_const.mul (measurable_const.mul (M.measurable_l2Env M.γ n a))).aestronglyMeasurable

/-- **`P3PaperHyp0L2` for the folded model** (`H = ∅`): `V = sqrtW` whitens `Σₙ(0)`, `V⁻¹Σₙ(u)V⁻ᵀ = I + Eₙ(u)` and,
eventually, `V⁻¹(Δₙₐ Σ'ₐ)V⁻ᵀ = Dₙₐ` for the matrices of the `L²(C_h)` representation, and `RepMatConcl` for these
matrices, from Ass. A–B + `AssBC2`, the design, (A3') and `GridEnvSys`. -/
theorem p3PaperHyp0L2_paper (A : P3Atoms q r M.N) (hB : M.AssBC2) {Dd : Set E} (hDd : Bornology.IsBounded Dd)
    (hDd0 : 0 < (volume (closure Dd)).toReal) (hgrid : ∀ n j, M.h n • zE (M.m n j) ∈ Dd)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η) {Aex : ℝ}
    (hES : ∀ a, GridEnvSys (d := d) (fun n => M.h n) (fun n => mEnv (M.h n) (M.γ a)) (fun n => M.Δ n a) Aex) :
    P3PaperHyp0L2 (M.toFoldCov.toCovData.toModel A) (fun n u => M.toFoldCov.toCovData.Sig n u M.η0)
      (fun n a => M.toFoldCov.toCovData.dSig n M.η0 a) (M.l2RepN (max M.CbAB 1)).E (M.l2RepN (max M.CbAB 1)).D
      (M.l2RepN (max M.CbAB 1)).Eeta (M.l2RepN (max M.CbAB 1)).Beta ∅ M.sqrtW := by
  have hL : (M.l2RepN (max M.CbAB 1)).LocalM :=
    l2RepN_localM (M.l2RepEnvC_localM hB hDd hDd0 hgrid hAω hfω hfω' le_rfl hES) (Δ_small hES)
  have hR := l2RepN_reg (M := M) (max M.CbAB 1)
  have hW := l2RepN_whitens (M := M) (max M.CbAB 1)
  refine ⟨fun n => ⟨M.sqrtW_unit n, M.sqrtW_mul n⟩, fun n u => (hW n).2.2 u M.η0, ?_,
    fun n a => M.toFoldCov.toCovData.toCovData_isDeriv n M.η0 a, ?_⟩
  · exact (M.l2RepN (max M.CbAB 1)).repD_of_localM hL hR (l2RepN_M_meas _) hW
      (fun n a => M.toFoldCov.toCovData.toCovData_isDeriv n M.η0 a)
  · exact L2Rep.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := d) _ hL hR fun η hη => absurd hη (Set.notMem_empty η)

/-- **`thm:lan` (known smoothness) for the folded model, `L²` route, no named input.** Assumptions A–B (the model
`M`, with the `C²` clause `AssBC2`, (A3') `hfω`/`hfω'`, (B2) at `θ₀` `hgω`/`hgω'`, evenness `hfe`/`hde`, `γ_a ≤ d/2`),
Assumption C (first part `hC1`; second part `Δ_hJ_hΔ_h → Γ ≻ 0`, `hC2`, `hΓ`), the design `G_h = hℤ^d ∩ D`
(`D` measurable, bounded, `|D̄| > 0`, `|∂D| = 0`), `h → 0`, no noise coordinate (setting of known smoothness), with the
paper's norming `Δ_h = diag(J_h)^{-1/2}` (`M' = M.withJNorm c_D`, `c_D = |D|/(2π)^d`) and the atoms read on
`R = M'.l2RepN (max C_b 1)`: `Γₙ → Γ`, (P) and (F1) on `𝒰_h`, the local hypotheses, (F5), (B) at `η₀`, and
`log dP_{u}/dP_0 = uᵀZₙ - ½uᵀΓu + o_P(1)`, `Zₙ ⇝ N(0,Γ)`. Standing: `q ≥ 1`, `Nₙ > 0`, `d ≥ 1`. -/
theorem P3_thm_lan_paper_AB (M : P3FoldModelAB q r d) (hq : 0 < q) (hN : ∀ n, 0 < M.N n) (A : P3Atoms q r M.N)
    (hB : M.AssBC2) (hd : 1 ≤ d)
    {Dd : Set E} (hDm : MeasurableSet Dd) (hDd : Bornology.IsBounded Dd) (hDd0 : 0 < (volume (closure Dd)).toReal)
    (hDf : volume (frontier Dd) = 0)
    (hgrid : ∀ n (k : Fin d → ℤ), M.h n • zE k ∈ Dd ↔ ∃ j, M.m n j = k)
    {f' : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ} {Aω : ℝ} (hAω : 0 ≤ Aω)
    (hfω : ∀ η, HasFDerivAt (M.fθ (M.ϑ0, M.η0)) (f' η) η)
    (hfω' : ∀ η, ‖f' η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hfe : ∀ η, M.fθ (M.ϑ0, M.η0) (-η) = M.fθ (M.ϑ0, M.η0) η)
    (hde : ∀ a η, M.dθ (M.ϑ0, M.η0) a (-η) = M.dθ (M.ϑ0, M.η0) a η)
    {g' : Fin q → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hgω : ∀ a η, η ≠ 0 → HasFDerivAt (M.dθ (M.ϑ0, M.η0) a) (g' a η) η)
    (hgω' : ∀ a η, η ≠ 0 → ‖g' a η‖ ≤ Aω * (1 + ‖(WithLp.toLp 2 η : E)‖) ^ (-M.γ a) *
      (1 + ‖(WithLp.toLp 2 η : E)‖)⁻¹ * M.fθ (M.ϑ0, M.η0) η)
    (hh0 : Tendsto M.h atTop (𝓝 0)) (hγd : ∀ a, 2 * M.γ a ≤ d)
    (hC1 : ∃ C, ∀ n a, ∫ ω in gridCube (d := d) (M.h n) 0, mEnv (M.h n) (M.γ a) ω ^ 2 ≤
      C * M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n a a)
    (hnoise : M.noise = none) (nobs : ℕ → ℝ) {Γ : Matrix (Fin q) (Fin q) ℝ}
    (hC2 : Tendsto (fun n => P3norm ((M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)).Δ n)
      (M.Jmat ((volume (closure Dd)).toReal / (2 * π) ^ d) n)) atTop (𝓝 Γ)) (hΓ : Γ.PosDef) :
    let M' := M.withJNorm ((volume (closure Dd)).toReal / (2 * π) ^ d)
    let P := M'.toFoldCov.toCovData.toModel ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local
      (M'.l2RepN (max M'.CbAB 1)) d M'.toFoldCov.toCovData.SigU)
    Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) ∧
    P.HypP (fun n => Metric.closedBall 0 (M'.Th n)) (fun n => Metric.closedBall 0 (M'.Th n - √(q : ℝ)))
        {P.η0} {P.η0} ∧
    P.HypF1 (fun n => Metric.closedBall 0 (M'.Th n)) {P.η0} ∧
    P.Local nobs ∧ P.HypF5 ∧ P.baseB P.η0 ∧
    (∀ u : P3Vec q, TendstoInMeasure (P.QM P.η0) (fun n ω => P.L n u P.η0 ω - P.L n 0 P.η0 ω -
      (inner ℝ u (P.Z n P.η0 ω) - (1 / 2) * P3qf Γ u)) atTop 0) ∧
    TendstoInDistribution (fun n => P.Z n P.η0) atTop id (fun _ => P.QM P.η0)
      (ProbabilityTheory.multivariateGaussian 0 Γ) := by
  intro M' P
  have hcD : 0 < (volume (closure Dd)).toReal / (2 * π) ^ d := div_pos hDd0 (pow_pos (by positivity) _)
  have hgrid' : ∀ n j, M.h n • zE (M.m n j) ∈ Dd := fun n j => (hgrid n _).2 ⟨j, rfl⟩
  have hI := P3_thm_info_AB_closed M hd hDm hDd hDd0 hDf hgrid
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) hAω hfω hfω' hfe hde hgω hgω' hh0 hγd hC1
  have hΓn : Tendsto (fun n => P.Γn n P.η0) atTop (𝓝 Γ) := P3_Gamma_tendsto _ _ _ Γ hI hC2
  obtain ⟨hP, hF1, hloc⟩ := M.P3_lem_pc_local_paper hq hN A hB hDd hDd0 hgrid' hAω hfω hfω' hd hh0 hγd hC1
    hnoise nobs hΓ
  obtain ⟨hL, h5, hb⟩ := hloc hΓn
  have hc := M'.toFoldCov.toCovData.isCovAt_toModel
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU)
  have hES := gridEnvSys_paper (M := M') hd hh0 hγd (withJNorm_Δ hcD hC1) hC1
  have h0 := p3PaperHyp0L2_paper (M := M')
    ((A.withL2Spec (M'.l2RepN (max M'.CbAB 1))).withL2Local (M'.l2RepN (max M'.CbAB 1)) d
      M'.toFoldCov.toCovData.SigU) hB hDd hDd0 hgrid' hAω hfω hfω' hES
  have hLAN := hc.lan (p3GaussCond0_of_repMat hc h0)
  exact ⟨hΓn, hP, hF1, hL, h5, hb, fun u => P.LAN_limit hLAN hΓn u, P.clt_of_LAN hLAN hΓn⟩

end P3FoldModelAB

end MLEJets.Bridge
