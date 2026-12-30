import MLEJets.Bridge.L2InfoUnifL4

/-!
# The score part of `thm:lk-main`(b) at `η*` with unbounded envelopes

`L2Rep.scoreUnifHS` (`MLEJets.Bridge.L2ScoreRep`) needs `L2Rep.Reg` (`Mₐ ≤ B` for each `n`), which fails for the log
envelope of the smoothness score. Here the same statement under `L2Rep.RegL4` (`sec:lk-hyp`, (V3)):

* `continuousOn_l2MatDer_int` (general): continuity of compression derivatives with an envelope `|Mb|Π ∈ L¹`;
* `L2Rep.hasFDerivAt_Bu_entry_L4`, `L2Rep.dirMat_l2MatDer_D2r_L4`, `L2Rep.tendsto_hs2_Bd_L4`,
  `L2Rep.scoreSeqHyp_L4`, `L2Rep.local_data_L4`;
* **`L2Rep.scoreMatRep_L4`**, **`L2Rep.scoreFieldsC1_L4`**, **`L2Rep.scoreUnifHS_L4`**.

No `sorry`, no `axiom`.
-/

namespace GaussianLean.L2Compression

open MeasureTheory Filter Topology Matrix

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {k : ℕ} {φ : Fin k → X → ℝ}

/-- `continuousOn_l2MatDer` with an envelope `Mb` such that only `|Mb|Π ∈ L¹`. -/
theorem continuousOn_l2MatDer_int {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (hφ : L2Ortho ν φ)
    {F' : P → X → (P →L[ℝ] ℝ)} {s : Set P}
    (hF'm : ∀ p ∈ s, AEStronglyMeasurable (F' p) ν) {Mb : X → ℝ} (hMbm : AEStronglyMeasurable Mb ν)
    (hMi : Integrable (fun x => |Mb x| * chrW φ x) ν)
    (hbound : ∀ x, ∀ p ∈ s, ‖F' p x‖ ≤ Mb x) (hc : ∀ x, ContinuousOn (fun p => F' p x) s) (i l : Fin k) :
    ContinuousOn (fun p => l2MatDer ν φ (F' p) i l) s := by
  have hp : AEStronglyMeasurable (fun x => φ i x * φ l x) ν :=
    (hφ.memLp i).aestronglyMeasurable.mul (hφ.memLp l).aestronglyMeasurable
  have hb : ∀ p ∈ s, ∀ᵐ x ∂ν, ‖(φ i x * φ l x) • F' p x‖ ≤ ‖Mb x * (φ i x * φ l x)‖ := fun p hp' =>
    ae_of_all _ fun x => by
      rw [norm_smul, norm_mul (Mb x), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hbound x p hp').trans (Real.le_norm_self _)) (norm_nonneg _)
  have hcts : ∀ᵐ x ∂ν, ContinuousOn (fun p => (φ i x * φ l x) • F' p x) s :=
    ae_of_all _ fun x => (continuous_const_smul (φ i x * φ l x) : Continuous fun T : P →L[ℝ] ℝ =>
      (φ i x * φ l x) • T).comp_continuousOn (hc x)
  have hm : ∀ p ∈ s, AEStronglyMeasurable (fun x => (φ i x * φ l x) • F' p x) ν := fun p hp' =>
    hp.smul (hF'm p hp')
  show ContinuousOn (fun p => ∫ x, (φ i x * φ l x) • F' p x ∂ν) s
  exact continuousOn_of_dominated hm hb (integrable_symb_mul_basis hφ hMbm hMi i l).norm hcts

end GaussianLean.L2Compression

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean GaussianLean.L2Compression
open GaussianLean.Skeleton.LK MLEJets.DeriveScoreHS
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ} {X : Type*} [MeasurableSpace X]

namespace L2Rep

variable {R : L2Rep q N m X}

/-- `|∑_b MₐM_b|Π ∈ L¹`. -/
lemma int_sumMM (n : ℕ) (hI : R.EnvInt n) (hM : ∀ b x, 0 ≤ R.M n b x) (a : Fin q) :
    Integrable (fun x => |∑ b, R.M n a x * R.M n b x| * chrW (R.φ n) x) (R.ν n) := by
  have hb : ∀ b, Integrable (fun x => R.M n b x ^ 2 * chrW (R.φ n) x) (R.ν n) := fun b => (hI.2 b).1
  have hm : AEStronglyMeasurable (fun x => ∑ b, R.M n a x * R.M n b x) (R.ν n) :=
    Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hI.1 a).mul (hI.1 b)
  refine ((integrable_finsetSum (Finset.univ : Finset (Fin q)) fun b _ =>
      ((hb a).add (hb b)).div_const 2)).mono'
    ((continuous_abs.comp_aestronglyMeasurable hm).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  have hc := chrW_nonneg (R.φ n) x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hc),
    abs_of_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hM a x) (hM b x)), Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [Pi.add_apply]
  have : R.M n a x * R.M n b x ≤ (R.M n a x ^ 2 + R.M n b x ^ 2) / 2 := by
    nlinarith [sq_nonneg (R.M n a x - R.M n b x)]
  calc R.M n a x * R.M n b x * chrW (R.φ n) x ≤ (R.M n a x ^ 2 + R.M n b x ^ 2) / 2 * chrW (R.φ n) x :=
        mul_le_mul_of_nonneg_right this hc
    _ = _ := by ring

/-- **Entries of `Bₐ(u)` are differentiable, unbounded envelopes.** -/
theorem hasFDerivAt_Bu_entry_L4 {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀) (hI : R.EnvInt n)
    (hM : ∀ b x, 0 ≤ R.M n b x) (a : Fin q) (i l : Fin (m n)) :
    HasFDerivAt (fun v => R.Bu n a v i l) (l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀) i l) u := by
  have hEu : R.Ept n u R.η₀ := hnb u (Metric.mem_ball_self one_pos)
  have hd0 : Integrable (fun x => |R.dr n a u R.η₀ x| * chrW (R.φ n) x) (R.ν n) :=
    integrable_abs_mul_chrW_of_sq (R.ortho n) (aesm_dr hrm hEu a)
      (R.int_sq_of_le_M hI (aesm_dr hrm hEu a) a (c := 1) fun x => by rw [one_mul]; exact (hEu x).2.2.1 a)
  exact hasFDerivAt_l2Mat_apply_int (R.ortho n) (F := fun v => R.dr n a v R.η₀) (F' := fun v => R.D2r n a v R.η₀)
    (Metric.ball_mem_nhds u one_pos) (fun v hv => aesm_dr hrm (hnb v hv) a) hd0
    (aesm_D2r hrm (Metric.ball_mem_nhds u one_pos) hnb a)
    (Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hI.1 a).mul (hI.1 b)) (R.int_sumMM n hI hM a)
    (fun x v hv => R.norm_D2r_le (hnb v hv) hM a x) (fun x v hv => (hnb v hv x).2.1 a) i l

/-- `dirMat (∫φᵢφₗ∂_u∂ₐr_u) eₖ = Ḃₐₖ(u)`, unbounded envelopes. -/
lemma dirMat_l2MatDer_D2r_L4 {n : ℕ} {u : Fin q → ℝ} (hrm : ∀ v, AEStronglyMeasurable (R.r n v R.η₀) (R.ν n))
    (hnb : ∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀) (hI : R.EnvInt n)
    (hM : ∀ b x, 0 ≤ R.M n b x) (a k : Fin q) :
    dirMat (l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀)) (Pi.single k 1) = R.Bd n a k u := by
  have hEu : R.Ept n u R.η₀ := hnb u (Metric.mem_ball_self one_pos)
  ext i l
  exact l2MatDer_apply_int (R.ortho n) (aesm_D2r hrm (Metric.ball_mem_nhds u one_pos) hnb a)
    (R.int_sumMM n hI hM a) (ae_of_all _ fun x => R.norm_D2r_le hEu hM a x) i l _

/-- **(3), unbounded envelopes**: `‖Ḃₐₖ(uₙ)‖²_HS → 0` for bounded `uₙ`. -/
theorem tendsto_hs2_Bd_L4 (hL : R.LocalM) (hR : R.RegL4) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T)
    (a k : Fin q) : Tendsto (fun n => hs2 (R.Bd n a k (u n))) atTop (𝓝 0) := by
  have h4 := hL.2.1
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ (R.tendsto_int_M4 h4 a k)
  filter_upwards [envInt_of_regL4 hR, hL.2.2 (T + 1)] with n hI hEn
  obtain ⟨-, hnb⟩ := R.ept_seg hEn (hu n)
  have hEu : R.Ept n (u n) R.η₀ := hnb _ (Metric.mem_ball_self one_pos)
  have hM0 : ∀ b x, 0 ≤ R.M n b x := fun b x => h4.1 n b x
  have hgm : AEStronglyMeasurable (R.d2r n a k (u n)) (R.ν n) :=
    R.aesm_D2r_apply (hR.1 n) (Metric.ball_mem_nhds _ one_pos) hnb a _
  have hint : Integrable (fun x => (R.M n a x ^ 4 + R.M n k x ^ 4) / 2 * chrW (R.φ n) x) (R.ν n) := by
    have := ((hI.2 a).2.add (hI.2 k).2).div_const 2
    exact this.congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring)
  have hpt : ∀ x, R.d2r n a k (u n) x ^ 2 * chrW (R.φ n) x ≤
      (R.M n a x ^ 4 + R.M n k x ^ 4) / 2 * chrW (R.φ n) x := fun x => by
    refine mul_le_mul_of_nonneg_right ?_ (chrW_nonneg _ x)
    have hb := (hEu x).2.2.2 a k
    have h1 : R.d2r n a k (u n) x ^ 2 ≤ (R.M n a x * R.M n k x) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (R.M n a x ^ 2 - R.M n k x ^ 2)]
  have hg2 : Integrable (fun x => R.d2r n a k (u n) x ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    hint.mono' ((hgm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))]; exact hpt x)
  rw [Bd, hs2_of_symm (l2Mat_transpose _ _)]
  refine (trace_sq_l2Mat_le_of_sq (R.ortho n) hgm hg2).trans ?_
  rw [← R.int_M4_eq (hI.2 a).2 (hI.2 k).2]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) hint
    (ae_of_all _ hpt)

/-- **`ScoreSeqHyp` for the `L²` representation, unbounded envelopes.** -/
theorem scoreSeqHyp_L4 (hL : R.LocalM) (hR : R.RegL4) (u : ℕ → Fin q → ℝ) {T : ℝ} (hu : ∀ n, ‖u n‖ ≤ T) :
    MLEJets.DeriveScoreHS.ScoreSeqHyp (fun n => R.E n (u n)) (fun n a => R.Bu n a (u n)) R.D
      (fun n a k => R.Bd n a k (u n)) u := by
  refine ⟨fun n => R.E_symm n (u n), R.H1_L4 hL hR u ⟨T, hu⟩, ?_, ⟨T, hu⟩, ?_,
    fun a => R.tendsto_hs2_Bu_sub_D_L4 hL hR u hu a, fun a => R.tendsto_norm_Bu hL u hu a,
    fun a k => R.tendsto_hs2_Bd_L4 hL hR u hu a k⟩
  · refine (R.H2_L4 hL hR u ⟨T, hu⟩).congr fun n => ?_
    have hs : (gRem R.E R.D n (u n))ᵀ = gRem R.E R.D n (u n) := by
      rw [gRem, Matrix.transpose_sub, R.E_symm, gLin_transpose R.D_symm]
    rw [← hs2_of_symm hs]; rfl
  · obtain ⟨C, hC⟩ := R.trace_D_sq_le_C_L4 hR hL.2.1 (hL.2.2 0)
    exact ⟨C, hC.mono fun n hn a => by rw [hs2_of_symm (R.D_symm n a)]; exact hn a⟩

/-- The local data at a point of the cube `[-T,T]^q`, eventually, unbounded envelopes. -/
lemma local_data_L4 (hL : R.LocalM) (hR : R.RegL4) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ u ∈ qcube q T, (∀ t ∈ Icc (0 : ℝ) 1, R.Ept n (t • u) R.η₀) ∧
      (∀ v ∈ Metric.ball u 1, R.Ept n v R.η₀) ∧ R.EnvInt n := by
  filter_upwards [hL.2.2 (|T| + 1), envInt_of_regL4 hR] with n hEn hI u hu
  obtain ⟨h1, h2⟩ := R.ept_seg hEn (mem_closedBall_zero_iff.1 (qcube_subset_ball T hu))
  exact ⟨h1, h2, hI⟩

variable {C : CovData m q N} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- **`ScoreMatRep` for the `L²` representation at `η* = R.η₀`, unbounded envelopes.** -/
theorem scoreMatRep_L4 (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.RegL4) :
    ScoreMatRep C R.η₀ V R.E R.D R.Bu R.Bd (R.DσL V) (R.SL C V) (R.AL C V) := by
  refine ⟨fun n => (hW n).1, fun n u => sig_eq_of_whitensAt hW n u, R.E_zero, fun n a u => rfl,
    fun T => ?_, fun T => ?_, ?_, fun u T hu => R.scoreSeqHyp_L4 hL hR u hu⟩
  · filter_upwards [local_data_L4 hL hR T] with n hn u hu k
    obtain ⟨-, hnb, hI⟩ := hn u hu
    exact (dirMat_cj_sum (qMat C V n) (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀)) (Pi.single k 1)).trans
      (by rw [dirMat_l2MatDer_Dr_L4 (hR.1 n) (hnb u (Metric.mem_ball_self one_pos)) hI])
  · filter_upwards [local_data_L4 hL hR T] with n hn u hu a k
    obtain ⟨-, hnb, hI⟩ := hn u hu
    exact (dirMat_cj_sum (qMat C V n) (l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀)) (Pi.single k 1)).trans
      (by rw [dirMat_l2MatDer_D2r_L4 (hR.1 n) hnb hI (hL.2.1.1 n) a k])
  · filter_upwards [local_data_L4 hL hR 0] with n hn b
    have h0 : (0 : Fin q → ℝ) ∈ qcube q 0 := fun i _ => ⟨le_rfl, le_rfl⟩
    obtain ⟨hseg, hnb, hI⟩ := hn 0 h0
    have h1 := hasDerivAt_cj_dir (V n) (fun v => C.Sig n v R.η₀) (R.E n) _ 0 b
      (fun v => sig_eq_of_whitensAt hW n v) (fun i l => hasFDerivAt_E_entry_L4 (hR.1 n) hseg hnb hI i l)
    simp only [zero_add] at h1
    rw [(hd n R.η₀ b).unique h1, dirMat_l2MatDer_Dr_L4 (hR.1 n) (hnb 0 (Metric.mem_ball_self one_pos)) hI,
      Bu_zero]

/-- **`ScoreFieldsC1` for the `L²` representation at `η* = R.η₀`, unbounded envelopes.** -/
theorem scoreFieldsC1_L4 (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.RegL4)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T)) :
    ScoreFieldsC1 C R.η₀ (R.DσL V) (R.SL C V) (R.AL C V) := by
  intro T
  filter_upwards [local_data_L4 hL hR T, hC2 |T|, envInt_of_regL4 hR] with n hn hc hI
  have hM := hL.2.1.1 n
  have hEc : ∀ u ∈ qcube q T, R.Ept n u R.η₀ := fun u hu => (hn u hu).2.1 u (Metric.mem_ball_self one_pos)
  have hdirE : ∀ u ∈ qcube q T, ∀ i l, HasFDerivAt (fun v => R.E n v i l)
      (l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀) i l) u := fun u hu i l =>
    hasFDerivAt_E_entry_L4 (hR.1 n) (hn u hu).1 (hn u hu).2.1 hI i l
  refine ⟨fun u hu a => ?_, fun u hu c d => ?_, fun a u hu c d => ?_, fun c d => ?_, fun a c d => ?_,
    fun u _ c d => ?_, fun a u _ c d => ?_⟩
  · have h1 := hasDerivAt_cj_dir (V n) (fun v => C.Sig n v R.η₀) (R.E n) _ u a
      (fun v => sig_eq_of_whitensAt hW n v) (hdirE u hu)
    rwa [dirMat_l2MatDer_Dr_L4 (hR.1 n) (hEc u hu) hI] at h1
  · have e : (fun v => C.St n v R.η₀ c d) = fun v => (qMat C V n * (1 + R.E n v) * (qMat C V n)ᵀ) c d :=
      funext fun v => by rw [St_eq_l2 hW]
    rw [e]
    exact (hasFDerivAt_cj_entry _ _ (hdirE u hu) c d).hasFDerivWithinAt
  · have e : (fun v => (C.wh n C.η₀ * R.DσL V n a v * (C.wh n C.η₀)ᵀ) c d) =
        fun v => (qMat C V n * (0 + R.Bu n a v) * (qMat C V n)ᵀ) c d := funext fun v => by rw [A_eq_l2]
    rw [e]
    exact (hasFDerivAt_cj_entry _ _ (fun i l => hasFDerivAt_Bu_entry_L4 (hR.1 n) (hn u hu).2.1 hI
      hM a i l) c d).hasFDerivWithinAt
  · show ContinuousOn (fun u => ∑ i, ∑ l, (qMat C V n c i * qMat C V n d l) •
      l2MatDer (R.ν n) (R.φ n) (R.Dr n u R.η₀) i l) (qcube q T)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ => ?_
    exact (continuousOn_l2MatDer_int (R.ortho n) (F' := fun p => R.Dr n p R.η₀) (s := qcube q T)
      (fun p hp => aesm_Dr (hR.1 n) (hEc p hp))
      (Finset.aestronglyMeasurable_fun_sum _ fun b _ => hI.1 b) (R.int_sumM n hI)
      (fun x p hp => R.norm_Dr_le (hEc p hp) x)
      (fun x => continuousOn_clm_of_basis fun a p hp =>
        ((hEc p hp x).2.1 a).continuousAt.continuousWithinAt) i l).const_smul
      (qMat C V n c i * qMat C V n d l)
  · show ContinuousOn (fun u => ∑ i, ∑ l, (qMat C V n c i * qMat C V n d l) •
      l2MatDer (R.ν n) (R.φ n) (R.D2r n a u R.η₀) i l) (qcube q T)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ => ?_
    exact (continuousOn_l2MatDer_int (R.ortho n) (F' := fun p => R.D2r n a p R.η₀) (s := qcube q T)
      (fun p hp => aesm_D2r (hR.1 n) (Metric.ball_mem_nhds p one_pos) (hn p hp).2.1 a)
      (Finset.aestronglyMeasurable_fun_sum _ fun b _ => (hI.1 a).mul (hI.1 b)) (R.int_sumMM n hI hM a)
      (fun x p hp => R.norm_D2r_le (hEc p hp) hM a x)
      (fun x => (hc a x).mono (qcube_subset_ball T)) i l).const_smul (qMat C V n c i * qMat C V n d l)
  · simp only [SL]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [l2MatDer_symm, mul_comm]
  · simp only [AL]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [l2MatDer_symm, mul_comm]

/-- **`ScoreUnifHS` at `η* = R.η₀` from the `L²` representation, unbounded envelopes** (`scoreUnifHS` with
`RegL4` for `Reg`). -/
theorem scoreUnifHS_L4 {Xp : Exper (fun n => EuclideanSpace ℝ (Fin (m n))) q N} (hX : IsCovExper Xp C)
    (hd : C.IsDeriv) (hW : R.WhitensAt C.Sig V) (hL : R.LocalM) (hR : R.RegL4)
    (hC2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T))
    (hη : NuisCondEigen C R.η₀)
    (hc1 : ∀ i j, Tendsto (fun n => C.info n R.η₀ i j - C.info n C.η₀ i j) atTop (𝓝 0)) :
    (whitened Xp C).ScoreUnifHS (fun n a => C.Dw n C.η₀ a) R.η₀ :=
  scoreUnifHS_of_C1 hX (scoreFieldsC1_L4 hW hL hR hC2) ((scoreMatRep_L4 hd hW hL hR).scoreHSBounds hη hc1)

end L2Rep

end MLEJets.Bridge
