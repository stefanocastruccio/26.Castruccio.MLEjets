import MLEJets.Bridge.ThmLkFieldPaper_56e
import MLEJets.Bridge.L2NuisCL4_51p
import MLEJets.Bridge.L2ScoreUnifL4

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge.RevR

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton Set
open MLEJets.Bridge GaussianLean.L2Compression
open AsymptoticStats (ConvP BddP AsymEquicontInProb MatC1On dirMat FieldEquiv scoreLikVec ExperimentsConverge_56e LipInProb)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator

section Hyps
variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- Local hypotheses, envelopes with `M²Π, M⁴Π ∈ L¹` only (no sup bound). -/
structure LkLocalU (D : P3CovData q r) (R : L2Rep q (P3Vec r) D.N X)
    (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) : Prop where
  whitens : R.WhitensCov D.covData.Sig V
  base : R.η₀ = D.η0
  localM : R.LocalM
  reg : R.RegL4
  eig : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P3EigIn (infoN_56e D n D.η0) c C

/-- `r_{u,η}` is differentiable in `u` near `0`, with an envelope integrable against `Π` (for each large `n`; no
uniformity, no comparison with `M_a`). -/
def DiffAt (D : P3CovData q r) (R : L2Rep q (P3Vec r) D.N X) (η : P3Vec r) : Prop :=
  ∀ᶠ n in atTop, ∃ s ∈ 𝓝 (0 : Fin q → ℝ), ∃ G : X → ℝ, AEStronglyMeasurable G (R.ν n) ∧
    Integrable (fun x => |G x| * chrW (R.φ n) x) (R.ν n) ∧
    ∀ u ∈ s, AEStronglyMeasurable (R.r n u η) (R.ν n) ∧
      ∀ x, HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧ ‖R.Dr n u η x‖ ≤ G x

structure LkNuisU (D : P3CovData q r) (R : L2Rep q (P3Vec r) D.N X) (η : P3Vec r) : Prop where
  main : ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ), R.RegC η ∧ R.HF5 C₀ d' ∧ R.HW w ∧ R.HSpec η ∧ R.HN1seg w η
  diffAt : DiffAt D R η
  baseB : ∃ (R' : L2Rep q (P3Vec r) D.N X) (V' : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ),
    (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = D.Sig n 0 η) ∧
    (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * D.Sig n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ = 1 + R'.E n u) ∧
    R'.LocalM ∧ R'.RegL4

variable {D : P3CovData q r} {R : L2Rep q (P3Vec r) D.N X} {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}

lemma regL4_of_reg {R : L2Rep q (P3Vec r) D.N X} (h : R.Reg) (hm : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n)) :
    R.RegL4 := ⟨h.1, h.2.1, hm, h.2.2.mono fun _ hn a => (hn a).2⟩

/-- The canonical hypotheses imply the weaker ones. -/
theorem LkLocalU.of (h : LkLocal_56e D R V) : LkLocalU D R V :=
  ⟨h.whitens, h.base, h.localM, regL4_of_reg h.reg h.envMeas, h.eig⟩

theorem LkNuisU.of (h : LkLocal_56e D R V) {η : P3Vec r} (hη : LkNuis_56e D R η) : LkNuisU D R η := by
  obtain ⟨w, C₀, d', hC⟩ := hη.main
  obtain ⟨R', V', h1, h2, h3, h4, h5⟩ := hη.baseB
  refine ⟨⟨w, C₀, d', hC.2.2⟩, ?_, R', V', h1, h2, h3, regL4_of_reg h4 h5⟩
  filter_upwards [hη.envAt, L2Rep.envInt_of_regL4 (regL4_of_reg h.reg h.envMeas)] with n hn hI
  obtain ⟨s, hs, hE⟩ := hn
  exact ⟨s, hs, fun x => ∑ b, R.M n b x, Finset.aestronglyMeasurable_fun_sum _ fun b _ => hI.1 b, R.int_sumM n hI,
    fun u hu => ⟨(hE u hu).2, fun x => ⟨((hE u hu).1 x).1, R.norm_Dr_le (hE u hu).1 x⟩⟩⟩

/-- Derivative link, integrable envelopes. -/
theorem deriv_link {n : ℕ} {a : Fin q} {η : P3Vec r} {Sg : (Fin q → ℝ) → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    {W : Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} (hrep : ∀ u, W⁻¹ * Sg u * W⁻¹ᵀ = 1 + R.Eη n u η)
    {S' : Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (hder : HasDerivAt (fun t : ℝ => Sg (t • (Pi.single a (1 : ℝ) : Fin q → ℝ))) S' 0)
    {s : Set (Fin q → ℝ)} (hs : s ∈ 𝓝 0) {G : X → ℝ} (hGm : AEStronglyMeasurable G (R.ν n))
    (hGi : Integrable (fun x => |G x| * chrW (R.φ n) x) (R.ν n))
    (hE : ∀ u ∈ s, AEStronglyMeasurable (R.r n u η) (R.ν n) ∧
      ∀ x, HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧ ‖R.Dr n u η x‖ ≤ G x)
    (hr0 : Integrable (fun x => |R.r n 0 η x| * chrW (R.φ n) x) (R.ν n))
    (hdm : ∀ b, AEStronglyMeasurable (R.dr n b 0 η) (R.ν n)) :
    W⁻¹ * S' * W⁻¹ᵀ = l2Mat (R.ν n) (R.φ n) (R.dr n a 0 η) := by
  ext i l
  have h1 := L2Rep.hasDerivAt_conj_entry hder W⁻¹ W⁻¹ᵀ i l
  have hDm := R.aesm_Dr_of_dr hdm
  have hF := hasFDerivAt_l2Mat_apply_int (R.ortho n) (F := fun v => R.r n v η) (F' := fun v => R.Dr n v η) hs
    (fun u hu => (hE u hu).1) hr0 hDm hGm hGi (fun x u hu => ((hE u hu).2 x).2) (fun x u hu => ((hE u hu).2 x).1) i l
  have hline : HasDerivAt (fun t : ℝ => t • (Pi.single a (1 : ℝ) : Fin q → ℝ))
      ((1 : ℝ) • (Pi.single a (1 : ℝ) : Fin q → ℝ)) 0 := (hasDerivAt_id (0 : ℝ)).smul_const _
  have h2 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e : (fun t : ℝ => (W⁻¹ * Sg (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) * W⁻¹ᵀ) i l) =
      fun t => (1 : Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) i l +
        R.Eη n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) η i l := by funext t; rw [hrep _]; rfl
  have h3 := h2.const_add ((1 : Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) i l)
  rw [e] at h1
  rw [h1.unique h3, one_smul]
  exact l2MatDer_apply_int (R.ortho n) hDm hGi (ae_of_all _ fun x => ((hE 0 (mem_of_mem_nhds hs)).2 x).2) i l _

/-- Derivative link at the base point. -/
theorem repD_L4 (hL : R.LocalM) (hR : R.RegL4) {Sg : ∀ n, (Fin q → ℝ) → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    {W : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ} (hW : ∀ n u, (W n)⁻¹ * Sg n u * ((W n)⁻¹)ᵀ = 1 + R.E n u)
    {S' : ∀ n, Fin q → Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}
    (hder : ∀ n a, HasDerivAt (fun t : ℝ => Sg n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ))) (S' n a) 0) :
    ∀ᶠ n in atTop, ∀ a, (W n)⁻¹ * S' n a * ((W n)⁻¹)ᵀ = R.D n a := by
  filter_upwards [hL.2.2 1, L2Rep.envInt_of_regL4 hR] with n hE hI a
  refine deriv_link (hW n) (hder n a) (Metric.closedBall_mem_nhds 0 one_pos)
    (Finset.aestronglyMeasurable_fun_sum _ fun b _ => hI.1 b) (R.int_sumM n hI)
    (fun u hu => ⟨hR.1 n u, fun x => ⟨(hE u hu _ (mem_singleton _) x).1, R.norm_Dr_le (hE u hu _ (mem_singleton _)) x⟩⟩)
    ?_ (hR.2.1 n)
  simp [R.r_zero]

variable (A : P3Atoms q r D.N)

theorem hypCL4 {η : P3Vec r} {w : ℝ → ℝ} {C₀ : ℝ} {d' : ℕ} (h4 : R.HF4)
    (h : R.RegC η ∧ R.HF5 C₀ d' ∧ R.HW w ∧ R.HSpec η ∧ R.HN1seg w η) :
    R.HypCL4 w C₀ d' η (fun n a => R.dr n a 0 η) (fun _ _ => 0) := by
  obtain ⟨hC, h5, hw, hS, hN⟩ := h
  obtain ⟨K, hK0, hK⟩ := R.nuis_integrated (fun x => (hw.1 x).1) hN
  refine ⟨hC.1, hC.2.1, hC.2.2, h5, hw, hS, fun _ => tendsto_const_nhds, fun _ _ => le_rfl,
    K + ‖η - R.η₀‖, by positivity, hK.mono fun n hn x => ⟨?_, fun a => ?_⟩⟩
  · exact (hn x).1.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (η - R.η₀)]) (hw.1 _).1)
  · refine ((hn x).2 a).trans ?_
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (h4.1 n a x) (hw.1 _).1)

theorem LkLocalU.repMat (h : LkLocalU D R V) {H : Set (P3Vec r)} {w : ℝ → ℝ} {C₀ : ℝ} {d' : ℕ}
    (hC : ∀ η ∈ H, R.RegC η ∧ R.HF5 C₀ d' ∧ R.HW w ∧ R.HSpec η ∧ R.HN1seg w η) :
    P3PaperHyp0L2 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) R.E R.D R.Eeta R.Beta H V := by
  have hW := h.whitens
  have hrep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * D.Sig n (WithLp.toLp 2 u) D.η0 * ((V n)⁻¹)ᵀ = 1 + R.E n u := fun n u => by
    have e : R.Eη n u D.η0 = R.E n u := by rw [← h.base]; rfl
    exact ((hW n).2.2 u D.η0).trans (congrArg (fun M => 1 + M) e)
  refine ⟨fun n => ⟨(hW n).1, ?_⟩, hrep,
    repD_L4 h.localM h.reg (Sg := fun n u => D.Sig n (WithLp.toLp 2 u) D.η0) hrep
      (fun n a => covData_isDeriv_56e (D := D) n D.η0 a),
    fun n a => covData_isDeriv_56e (D := D) n D.η0 a,
    R.repMatConcl_L4c (fun η n a => R.dr n a 0 η) (fun _ _ _ => 0) h.localM h.reg
      fun η hη => hypCL4 h.localM.2.1 (hC η hη)⟩
  have h2 := (hW n).2.1
  rw [h.base] at h2
  exact h2

theorem LkLocalU.gaussCond (h : LkLocalU D R V) :
    P3GaussCond0 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) :=
  p3GaussCond0_of_repMat (D.isCovModel_toModel A).toP3IsCovAt
    (h.repMat A (H := ∅) (w := fun _ => 0) (C₀ := 0) (d' := 0) fun _ he => absurd he (Set.notMem_empty _))

/-- (c1)-(c4) at `η`, unbounded envelopes. -/
theorem LkNuisU.conds (h : LkLocalU D R V) {η : P3Vec r} (hη : LkNuisU D R η) :
    Tendsto (fun n => (D.toModel A).Γn n η - (D.toModel A).Γn n D.η0) atTop (𝓝 0) ∧
    P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0) ∧
    TendstoInMeasure ((D.toModel A).QM D.η0)
      (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0 ∧ (D.toModel A).LAN η := by
  obtain ⟨w, C₀, d', hC⟩ := hη.main
  obtain ⟨R', V', hV', hrep', hL', hR'⟩ := hη.baseB
  have h0 := h.repMat A (H := {η}) (w := w) (C₀ := C₀) (d' := d') fun e he => by rw [mem_singleton_iff.1 he]; exact hC
  have hcm := D.isCovModel_toModel A
  have hc := hcm.toP3IsCovAt
  have hrepη : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * D.Sig n (WithLp.toLp 2 u) η * ((V n)⁻¹)ᵀ = 1 + R.Eη n u η :=
    fun n u => (h.whitens n).2.2 u η
  have hB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * (D.Δ n a • D.dSig n η a) * ((V n)⁻¹)ᵀ = R.Beta n a η := by
    obtain ⟨K, hK0, hK⟩ := R.nuis_integrated (fun x => (hC.2.2.1.1 x).1) hC.2.2.2.2
    filter_upwards [hη.diffAt, hK] with n hn hKn a
    obtain ⟨s, hs, G, hGm, hGi, hE⟩ := hn
    refine deriv_link (hrepη n) (covData_isDeriv_56e (D := D) n η a) hs hGm hGi hE ?_ (hC.1.2.2 n)
    refine ((integrable_chrW (R.ortho n)).const_mul K).mono' ((continuous_abs.comp_aestronglyMeasurable (hC.1.2.1 n)).mul
      (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hx := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hx)]
    exact mul_le_mul_of_nonneg_right ((hKn x).1.trans (mul_le_of_le_one_right hK0 (hC.2.2.1.1 _).2)) hx
  have hnu : P3PaperHypNuisL2 (D.toModel A) D.Sig (fun n η a => D.Δ n a • D.dSig n η a) R.Eeta R.Beta {η} V η := by
    have hrepD' := repD_L4 hL' hR' (Sg := fun n u => D.Sig n (WithLp.toLp 2 u) η) hrep'
      (fun n a => covData_isDeriv_56e (D := D) n η a)
    refine ⟨mem_singleton _, fun n => ?_, hB, fun n a => covData_isDeriv_56e (D := D) n η a,
      fun n => D.Sig_pd n 0 η, R'.E, R'.D, V', R'.Eeta, _, hV', hrep', hrepD',
      R'.repMatConcl_L4c (w := fun _ => 0) (C₀ := 0) (d := 0) (fun η n a => R'.dr n a 0 η) (fun _ _ _ => 0) hL' hR'
        fun e he => absurd he (Set.notMem_empty e)⟩
    have h2 := hrepη n 0
    rw [WithLp.toLp_zero] at h2
    exact h2
  have hG := hc.isGaussian.toModel
  have hg0 := p3GaussCond0_of_repMat hc h0
  obtain ⟨gg, W, E', D', hcc⟩ := p3GaussianNearEigen_of_repMat hc h0 hnu (hcm.identAt η)
  obtain ⟨S, Bm, hS, hBm, hΔi⟩ := hcc.hΔinv
  obtain ⟨CF, hCF⟩ := hcc.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hcc.hspec
  have hY := hcc.toIsGaussianAt
  exact ⟨hY.info_sub_tendsto_inv hG S Bm hS hBm hΔi hg0.lan.h3, hY.mutContig_of_eigen hG hc₁ hspec hCF,
    hY.score_sub_tendstoInMeasure_base hG hcc.htrM hcc.hshift, hY.lan hcc.h1 hcc.h2 hcc.hC hcc.hnormD⟩

theorem posDef_of_eig (h : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P3EigIn (infoN_56e D n D.η0) c C) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ)) : Γ.PosDef := by
  obtain ⟨c, C, hc, hev⟩ := h
  have hs : Γᵀ = Γ := tendsto_nhds_unique
    ((continuous_id.matrix_transpose.tendsto Γ).comp hΓ |>.congr fun i => infoN_symm_56e (φ i) D.η0) hΓ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  · have hcq : Continuous fun M : Matrix (Fin q) (Fin q) ℝ => P3qf M (WithLp.toLp 2 v) := by unfold P3qf; fun_prop
    have h1 : c * ‖(WithLp.toLp 2 v : P3Vec q)‖ ^ 2 ≤ P3qf Γ (WithLp.toLp 2 v) :=
      ge_of_tendsto ((hcq.tendsto Γ).comp hΓ) ((hφ.eventually hev).mono fun i hi => (hi _).1)
    have h2 : 0 < ‖(WithLp.toLp 2 v : P3Vec q)‖ := norm_pos_iff.2 fun h => hv (by simpa using h)
    have h3 : star v ⬝ᵥ (Γ *ᵥ v) = P3qf Γ (WithLp.toLp 2 v) := by simp [P3qf]
    rw [h3]
    exact lt_of_lt_of_le (by positivity) h1

end Hyps

section Main
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- (ii), (iii) with unbounded envelopes; (iv) from (d1) and (d3). -/
theorem lk_field_unbounded (D : P3CovData q r) (μ : P3Vec r → Measure E) [∀ η, IsFiniteMeasure (μ η)]
    (x : ∀ n, Fin (D.N n) → E) (hcov : ∀ n η i j, D.Sig n 0 η i j = spectralCov (μ η) (x n i - x n j))
    {Dd : Set E} (hD : FieldDesignDense Dd x) {H : Set (P3Vec r)} (h0H : D.η0 ∈ H)
    (hequiv : ∀ η ∈ H, FieldEquiv (μ D.η0) Dd (gaussianField (μ η)))
    (R : L2Rep q (P3Vec r) D.N X) (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) (h : LkLocalU D R V) :
    -- (ii)
    ((∀ u : ℕ → P3Vec q, (∃ B, ∀ n, ‖u n‖ ≤ B) → ∀ (s : ℝ) (W : (E → ℝ) → ℝ),
        Measurable[GaussianLean.fieldSigma Dd] W → (∃ B, ∀ y, |W y| ≤ B) →
        Tendsto (fun n =>
          (∫ y, Complex.exp (Complex.I * s * inner ℝ (u n) (dataZ_56e D n D.η0 (fieldEval (x n) y))) * W y
            ∂(gaussianField (μ D.η0))) -
          Complex.exp (-(s ^ 2 / 2 * P3qf (infoN_56e D n D.η0) (u n))) * ∫ y, (W y : ℂ) ∂(gaussianField (μ D.η0)))
          atTop (𝓝 0)) ∧
      ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), Tendsto φ atTop atTop →
        Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ) →
        ∀ (k : ℕ) (ηs : Fin k → P3Vec r), (∀ j, ηs j ∈ H) → TendstoInDistribution
          (fun i y => scoreLikVec (dataZ_56e D (φ i) D.η0 (fieldEval (x (φ i)) y)).ofLp
            (fun j => dataL_56e D (φ i) 0 (ηs j) (fieldEval (x (φ i)) y))) atTop
          (fun p => scoreLikVec p.2.ofLp fun j => limL_56e Dd (μ D.η0) (μ (ηs j)) fun t => p.1 t)
          (fun _ => gaussianField (μ D.η0)) ((gaussianField (μ D.η0)).prod (multivariateGaussian 0 Γ))) ∧
    -- (iii)
    ((∀ η ∈ H, LkNuisU D R η) → ∀ (φ : ℕ → ℕ) (Γ : Matrix (Fin q) (Fin q) ℝ), Tendsto φ atTop atTop →
        Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ) → Γ.PosDef ∧
        ExperimentsConverge_56e (I := P3Vec q × H) (fun i p => D.law (φ i) p.1 p.2)
          (fun p => (multivariateGaussian p.1 Γ⁻¹).prod (fieldOn_56e Dd (μ p.2)))) ∧
    -- (iv) from (d1), (d3)
    (IsCompact H → ∀ (H₁ : Set (P3Vec r)), IsClosed H₁ → H₁ ⊆ H → H₁.Nonempty →
      ∀ (U : ℕ → Set (P3Vec q)) (uh : ℕ → (E → ℝ) → P3Vec q) (eh : ℕ → (E → ℝ) → P3Vec r),
      Tendsto (fun n => gaussianField (μ D.η0) {y | ¬ (uh n y ∈ U n ∧ eh n y ∈ H₁ ∧ ∀ u ∈ U n, ∀ η ∈ H₁,
          dataL_56e D n u η (fieldEval (x n) y) ≤ dataL_56e D n (uh n y) (eh n y) (fieldEval (x n) y))})
          atTop (𝓝 0) →
      TendstoInMeasure (gaussianField (μ D.η0))
          (fun n y => uh n y - P3act (infoN_56e D n D.η0)⁻¹ (dataZ_56e D n D.η0 (fieldEval (x n) y))) atTop 0 →
      (∀ T ε : ℝ, 0 < ε → Tendsto (fun n => gaussianField (μ D.η0) {y | ∃ u : P3Vec q, ‖u‖ ≤ T ∧ ∃ η ∈ H₁,
          ε ≤ |dataL_56e D n u η (fieldEval (x n) y) - dataL_56e D n 0 η (fieldEval (x n) y) -
          (inner ℝ u (dataZ_56e D n D.η0 (fieldEval (x n) y)) - P3qf (infoN_56e D n D.η0) u / 2)|}) atTop (𝓝 0)) →
      LipInProb (Ω := fun _ => E → ℝ) (fun _ => gaussianField (μ D.η0))
        (fun n η y => dataL_56e D n 0 η (fieldEval (x n) y)) H →
      FieldArgmax_56e D μ x Dd H H₁ uh eh) := by
  set A := P3Atoms.triv q r D.N
  refine ⟨⟨fun u hu s W hW hB => mixing_56e hcov hD A (h.gaussCond A) u hu s W hW hB,
      fun φ Γ hφ hΓ k ηs hηs => joint_56e hcov A hD hφ (h.gaussCond A) hΓ ηs fun j => hequiv _ (hηs j)⟩,
    fun hη φ Γ hφ hΓ => ?_, fun hHc H₁ hc hs hn U uh eh hmax hd1 hd3 hL => ?_⟩
  · have hPD := posDef_of_eig h.eig hφ hΓ
    refine ⟨hPD, ?_⟩
    refine (fieldIndep_of_lan_56e hcov A hD h0H hφ hPD hequiv (h.gaussCond A) hΓ
      (G := fun n η => (D.toModel A).Γn n η) (fun η hηH => ?_)
      (fun η hηH => mutContig_law_56e hcov hD (hequiv η hηH)) (fun η hηH => ((hη η hηH).conds A h).2.2.1)
      (fun η hηH u => ((hη η hηH).conds A h).2.2.2.1 (fun _ => u) ⟨‖u‖, fun _ => le_rfl⟩)).expConv
    have h1 := (((hη η hηH).conds A h).1.comp hφ).add hΓ
    rw [zero_add] at h1
    refine h1.congr fun i => ?_
    show (D.toModel A).Γn (φ i) η - (D.toModel A).Γn (φ i) D.η0 + (D.toModel A).Γn (φ i) D.η0 = _
    abel
  · exact fieldArgmax_of_d_56e hcov hD hHc hc hs hn hequiv A (h.gaussCond A) h.eig hL.asymEquicontInProb hd3 hd1 hmax

end Main
end MLEJets.Bridge.RevR

