import MLEJets.Bridge.ChaosLip_57e
import MLEJets.Bridge.LkMainContr_57e
import AsymptoticStats.ArgmaxSet

/-!
# `thm:lk-main`(d3): `η ↦ Lₙ(η)` is Lipschitz on `H` with an `O_P(1)` constant

`LkFull_57e.lip`: `LipInProb` of `Lₙ(0,·)` on `H` under `P₀`, from (F1), (F5), and (N) with its second-order bound.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression GaussianLean.Density MLEJets.HSAnalysis MLEJets.NlBeta
open AsymptoticStats (LipInProb dirMat MatDerivWithin)
open scoped ENNReal Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
variable {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- `η ↦ 𝒦ₙ(0,η)` is Lipschitz on `H`, uniformly in large `n`. -/
theorem LkAll_56e.klM_lip (h : LkAll_56e C R V U 𝒰 H H₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ η ∈ H, ∀ η' ∈ H, |C.klM n 0 η - C.klM n 0 η'| ≤ K * ‖η - η'‖ := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  obtain ⟨Cg, hCg, hev⟩ := h.hs_lip
  obtain ⟨D, hD0, hD⟩ := h.diamH
  refine ⟨2 * (2 / c₁) ^ 2 * Real.sqrt (Cg * D ^ 2) * Real.sqrt Cg, by positivity, ?_⟩
  filter_upwards [hev, hF1, h.ball0] with n hn hFn h0n η hη η' hη'
  have hdiff : ∀ e ∈ H, ∀ e' ∈ H, hs2 (R.Eη n 0 e - R.Eη n 0 e') ≤ Cg * ‖e - e'‖ ^ 2 := fun e he e' he' => by
    have := (hn ((0 : Fin q → ℝ), e) ⟨h0n, he⟩ (0, e') ⟨h0n, he'⟩).2
    rwa [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at this
  have hSb : ∀ e ∈ H, hs2 (R.Eη n 0 e) ≤ Cg * D ^ 2 := fun e he => by
    have h1 := hdiff e he R.η₀ h.η0_mem
    have hE0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    rw [hE0, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD e he) 2) hCg)
  have hkl : ∀ e, C.klM n 0 e = klPart (R.Eη n 0 e) := fun e =>
    C.klM_eq_klPart_l2Mat h.loc.whitens h.loc.base n 0 e
  rw [hkl, hkl]
  refine (abs_klPart_sub_le (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η'))
    (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)) hc₁ (fun i => (hFn 0 h0n _ hη' i).1)
    (fun i => (hFn 0 h0n _ hη i).1) (hSb η' hη') (hSb η hη)).trans ?_
  have h2 : Real.sqrt (hs2 (l2Mat (R.ν n) (R.φ n) (R.r n 0 η) - l2Mat (R.ν n) (R.φ n) (R.r n 0 η'))) ≤
      Real.sqrt Cg * ‖η - η'‖ := by
    refine (Real.sqrt_le_sqrt (hdiff η hη η' hη')).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hCg, Real.sqrt_sq (norm_nonneg _)]
  calc _ ≤ 2 * (2 / c₁) ^ 2 * Real.sqrt (Cg * D ^ 2) * (Real.sqrt Cg * ‖η - η'‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- `Lₙ(0,η) = ½{(V⁻¹y)ᵀ(I - S⁻¹)(V⁻¹y) - tr(I - S⁻¹)} - 𝒦ₙ(0,η)`, `S = I + E_{0,η}`. -/
theorem logLik_white_57e {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hW : R.WhitensCov C.Sig V) (hη0 : R.η₀ = C.η₀) (n : ℕ)
    (u : Fin q → ℝ) (η : N)
    (hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ≤ C₁) (y : EuclideanSpace ℝ (Fin (m n))) :
    C.logLik n u η y = (1 / 2) * (quadForm (((V n)⁻¹)ᵀ * (1 - (1 + R.Eη n u η)⁻¹) * (V n)⁻¹) y -
      (1 - (1 + R.Eη n u η)⁻¹).trace) - C.klM n u η := by
  have hV0 : (V n)⁻¹ * C.Sig n 0 C.η₀ * ((V n)⁻¹)ᵀ = 1 := by
    have h1 := (hW n).2.2 0 R.η₀
    have hE0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    rwa [hE0, add_zero, hη0] at h1
  have hE : (V n)⁻¹ * C.Sig n u η * ((V n)⁻¹)ᵀ - 1 = R.Eη n u η := by rw [(hW n).2.2 u η]; abel
  have hu : IsUnit (1 + R.Eη n u η).det := isUnit_det_one_add (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)) hc₁
    fun i => (hsp i).1
  have hN : R.Eη n u η * (1 + R.Eη n u η)⁻¹ = 1 - (1 + R.Eη n u η)⁻¹ := by
    have h1 : (1 + R.Eη n u η) * (1 + R.Eη n u η)⁻¹ = 1 := mul_nonsing_inv _ hu
    rw [Matrix.add_mul, Matrix.one_mul] at h1
    rw [eq_sub_iff_add_eq, add_comm]; exact h1
  have h2 := log_mvGaussianPDFReal_ratio (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u η) hV0 y
  rw [hE] at h2
  rw [CovData.logLik, h2, C.klM_eq_klPart_l2Mat hW hη0 n u η, klPart, hN, quadForm, dotProduct_transpose_mul_mul]

variable [FiniteDimensional ℝ N]

set_option maxHeartbeats 1600000 in
/-- **`thm:lk-main`(d3), last clause**: `η ↦ Lₙ(0,η)` is Lipschitz on `H` with an `O_P(1)` constant. -/
theorem lip_57e (h : LkAll_56e C R V U 𝒰 H H₁) (h2 : NuisC2_57e R H) :
    LipInProb (Pb C.toExper C.toExper.η₀) (fun n η ω => C.toExper.L n 0 η ω) H := by
  classical
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  obtain ⟨w, C₀, d', g1, g2, Cn, h5, hw, hρ, hwm, hN⟩ := h2
  have hEI := L2Rep.envInt_of_regL4 h.loc.reg
  have hregE : R.RegEnvL4 w := ⟨hρ, hwm, h.loc.reg.2.2.1, hEI.mono fun n hn => hn.2⟩
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le_L4 h5 hw hregE
  obtain ⟨r, L, hL⟩ := exists_affParam h.sets.2.2.2.2.2.1 h.sets.2.2.2.2.1 h.sets.2.2.2.2.2.2.1
  obtain ⟨Kk, hKk0, hKk⟩ := h.klM_lip
  set P := EuclideanSpace ℝ (Fin r)
  set ψ : P → N := fun p => L p + C.η₀ with hψ
  set K : Set P := {p | L p + C.η₀ ∈ H} with hKdef
  set bE := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis with hbE
  set S : ∀ n, P → Matrix (Fin (m n)) (Fin (m n)) ℝ := fun n p => 1 + R.Eη n 0 (ψ p) with hSdef
  set F1' : ∀ n, P → X → (P →L[ℝ] ℝ) := fun n p x => (g1 n (ψ p) x).comp L with hF1'
  set F2' : ∀ n, Fin r → P → X → (P →L[ℝ] ℝ) := fun n i p x => ((g2 n (ψ p) x).flip (L (bE i))).comp L with hF2'
  set lb : ℝ := ‖L‖ * (∑ i, ‖L (bE i)‖ + 1) with hlb
  have hLi : ∀ i, ‖L (bE i)‖ ≤ ∑ i, ‖L (bE i)‖ + 1 := fun i =>
    (Finset.single_le_sum (f := fun i => ‖L (bE i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (by linarith)
  have hsum0 : 0 ≤ ∑ i, ‖L (bE i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Mb : ℕ → X → ℝ := fun n x => |Cn| * lb * w (R.ρ n x) with hMb
  have hlb0 : 0 ≤ lb := by positivity
  have hMbm : ∀ n, AEStronglyMeasurable (Mb n) (R.ν n) := fun n => (hwm n).const_mul _
  have hw0 : ∀ n x, 0 ≤ w (R.ρ n x) := fun n x => (hw.1 _).1
  have hMi : ∀ n, Integrable (fun x => |Mb n x| * chrW (R.φ n) x) (R.ν n) := fun n => by
    have hb : BddSymb (R.ν n) (fun x => |Mb n x|) (|Cn| * lb) :=
      ⟨continuous_abs.comp_aestronglyMeasurable (hMbm n), ae_of_all _ fun x => by
        rw [abs_abs, hMb, abs_of_nonneg (mul_nonneg (by positivity) (hw0 n x))]
        exact mul_le_of_le_one_right (by positivity) (hw.1 _).2⟩
    exact integrable_bdd_mul_chrW (R.ortho n) hb
  -- bounds on the symbols
  have hb1 : ∀ᶠ n in atTop, ∀ p ∈ K, ∀ x, ‖F1' n p x‖ ≤ Mb n x ∧ ∀ i, ‖F2' n i p x‖ ≤ Mb n x := by
    filter_upwards [hN] with n hn p hp x
    obtain ⟨-, -, b1, b2⟩ := hn.1 (ψ p) hp x
    have b1' := b1.trans (mul_le_mul_of_nonneg_right (le_abs_self Cn) (hw0 n x))
    have b2' := b2.trans (mul_le_mul_of_nonneg_right (le_abs_self Cn) (hw0 n x))
    have hc0 : 0 ≤ |Cn| * w (R.ρ n x) := mul_nonneg (abs_nonneg _) (hw0 n x)
    refine ⟨?_, fun i => ?_⟩
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ (|Cn| * w (R.ρ n x)) * ‖L‖ := mul_le_mul_of_nonneg_right b1' (norm_nonneg _)
        _ ≤ (|Cn| * w (R.ρ n x)) * lb := mul_le_mul_of_nonneg_left (by
            rw [hlb]; exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)) hc0
        _ = _ := by rw [hMb]; ring
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖(g2 n (ψ p) x).flip (L (bE i))‖ ≤ (|Cn| * w (R.ρ n x)) * (∑ i, ‖L (bE i)‖ + 1) :=
        ((g2 n (ψ p) x).flip.le_opNorm _).trans (by
          rw [ContinuousLinearMap.opNorm_flip]
          exact mul_le_mul b2' (hLi i) (norm_nonneg _) hc0)
      calc _ ≤ ((|Cn| * w (R.ρ n x)) * (∑ i, ‖L (bE i)‖ + 1)) * ‖L‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by rw [hMb, hlb]; ring
  have hm1 : ∀ᶠ n in atTop, ∀ p ∈ K, AEStronglyMeasurable (F1' n p) (R.ν n) ∧
      ∀ i, AEStronglyMeasurable (F2' n i p) (R.ν n) := by
    filter_upwards [hN] with n hn p hp
    obtain ⟨a1, a2⟩ := hn.2.2 (ψ p) hp
    refine ⟨(continuous_id.clm_comp continuous_const : Continuous fun T : N →L[ℝ] ℝ => T.comp L).comp_aestronglyMeasurable
      a1, fun i => ?_⟩
    have hc : Continuous fun T : N →L[ℝ] (N →L[ℝ] ℝ) => (T.flip (L (bE i))).comp L := by
      have h1 : Continuous fun T : N →L[ℝ] (N →L[ℝ] ℝ) => T.flip (L (bE i)) :=
        ((ContinuousLinearMap.flipₗᵢ ℝ N N ℝ).continuous).clm_apply continuous_const
      exact h1.clm_comp continuous_const
    exact hc.comp_aestronglyMeasurable a2
  have hψd : ∀ p, HasFDerivWithinAt ψ L K p := fun p => (L.hasFDerivAt.add_const C.η₀).hasFDerivWithinAt
  have hψm : MapsTo ψ K H := fun p hp => hp
  have hd1 : ∀ᶠ n in atTop, ∀ x, ∀ p ∈ K, HasFDerivWithinAt (fun p => R.r n 0 (ψ p) x) (F1' n p x) K p := by
    filter_upwards [hN] with n hn x p hp
    exact (hn.1 (ψ p) hp x).1.comp p (hψd p) hψm
  have hd2 : ∀ᶠ n in atTop, ∀ i x, ∀ p ∈ K, HasFDerivWithinAt (fun p => F1' n p x (bE i)) (F2' n i p x) K p := by
    filter_upwards [hN] with n hn i x p hp
    have h1 := (hn.1 (ψ p) hp x).2.1.comp p (hψd p) hψm
    have h3 := h1.clm_apply (hasFDerivWithinAt_const (L (bE i)) p K)
    refine h3.congr_fderiv ?_
    ext v
    simp [hF2', Function.comp]
  have hr0 : ∀ᶠ n in atTop, ∀ p ∈ K, Integrable (fun x => |R.r n 0 (ψ p) x| * chrW (R.φ n) x) (R.ν n) := by
    obtain ⟨Cg, -, hg⟩ := h.hs_lip
    filter_upwards [hg, h.ball0] with n hn h0 p hp
    refine integrable_abs_mul_chrW_of_sq (R.ortho n) (h.rmeas n 0 (ψ p))
      ((hn (0, ψ p) ⟨h0, hp⟩ (0, R.η₀) ⟨h0, h.η0_mem⟩).1.1.congr (ae_of_all _ fun x => ?_))
    simp [R.r_zero]
  have hdir1 : ∀ᶠ n in atTop, ∀ p ∈ K, ∀ v, dirMat (l2MatDer (R.ν n) (R.φ n) (F1' n p)) v =
      l2Mat (R.ν n) (R.φ n) (fun x => F1' n p x v) := by
    filter_upwards [hb1, hm1] with n hb hm p hp v
    ext i l
    exact l2MatDer_apply_int (R.ortho n) (hm p hp).1 (hMi n) (ae_of_all _ fun x => (hb p hp x).1) i l v
  have hdir2 : ∀ᶠ n in atTop, ∀ i, ∀ p ∈ K, ∀ v, dirMat (l2MatDer (R.ν n) (R.φ n) (F2' n i p)) v =
      l2Mat (R.ν n) (R.φ n) (fun x => F2' n i p x v) := by
    filter_upwards [hb1, hm1] with n hb hm i p hp v
    ext a l
    exact l2MatDer_apply_int (R.ortho n) ((hm p hp).2 i) (hMi n) (ae_of_all _ fun x => (hb p hp x).2 i) a l v
  -- Hilbert–Schmidt bounds
  set Bb : ℝ := ∑ i, ‖bE i‖ + 1 with hBb
  have hBi : ∀ i, ‖bE i‖ ≤ Bb := fun i =>
    (Finset.single_le_sum (f := fun i => ‖bE i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (by linarith)
  have hBb0 : 0 ≤ Bb := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_le_one
  set Ch : ℝ := (|Cn| * lb * Bb) ^ 2 * |Cw| with hCh
  have hhs : ∀ᶠ n in atTop, ∀ G : X → (P →L[ℝ] ℝ), AEStronglyMeasurable G (R.ν n) → (∀ x, ‖G x‖ ≤ Mb n x) →
      ∀ j, hs2 (l2Mat (R.ν n) (R.φ n) (fun x => G x (bE j))) ≤ Ch := by
    filter_upwards [hCw] with n hn G hG hGb j
    have hgm : AEStronglyMeasurable (fun x => G x (bE j)) (R.ν n) :=
      (ContinuousLinearMap.apply ℝ ℝ (bE j)).continuous.comp_aestronglyMeasurable hG
    have iw : Integrable (fun x => w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
      integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq_L4 hw hregE n)
    have hpt : ∀ x, G x (bE j) ^ 2 * chrW (R.φ n) x ≤ (|Cn| * lb * Bb) ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) := fun x => by
      have h1 : |G x (bE j)| ≤ |Cn| * lb * Bb * w (R.ρ n x) := by
        calc |G x (bE j)| ≤ ‖G x‖ * ‖bE j‖ := (G x).le_opNorm _
          _ ≤ Mb n x * Bb := mul_le_mul (hGb x) (hBi j) (norm_nonneg _) ((norm_nonneg _).trans (hGb x))
          _ = _ := by rw [hMb]; ring
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h3
      calc _ ≤ (|Cn| * lb * Bb * w (R.ρ n x)) ^ 2 * chrW (R.φ n) x := mul_le_mul_of_nonneg_right h3 (chrW_nonneg _ x)
        _ = _ := by ring
    have ig : Integrable (fun x => G x (bE j) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
      (iw.const_mul _).mono' ((hgm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg _ x))]; exact hpt x)
    refine (R.hs2_l2Mat_le_of_sq hgm ig).trans ((integral_mono ig (iw.const_mul _) hpt).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hn.trans (le_abs_self _)) (sq_nonneg _)
  have hwh : ∀ n, (V n)⁻¹ * C.Sig n 0 C.η₀ * ((V n)⁻¹)ᵀ = 1 := fun n => by
    have h1 := (h.loc.whitens n).2.2 0 R.η₀
    have hE0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    rwa [hE0, add_zero, h.loc.base] at h1
  have hlip := lipInProb_chaos_57e (P := Pb C.toExper C.toExper.η₀) (y := fun _ ω => ω) (fun n => aemeasurable_id)
    (Sg := fun n => C.Sig n 0 C.η₀) (B := fun n => (V n)⁻¹) (fun n => Measure.map_id)
    (fun n => (C.Sig_pd n 0 C.η₀).posSemidef) hwh volume bE hL.convex hL.compact hL.interior_nonempty
    (S := S) (S' := fun n p => l2MatDer (R.ν n) (R.φ n) (F1' n p))
    (A' := fun n i p => l2MatDer (R.ν n) (R.φ n) (F2' n i p)) (b := c₁⁻¹) (C := Ch)
    (by
      filter_upwards [hb1, hm1, hd1, hr0] with n a1 a2 a3 a4 p hp a c
      have := hasFDerivWithinAt_l2Mat_apply_convex_int (R.ortho n) (F := fun p x => R.r n 0 (ψ p) x) (F' := F1' n)
        hL.convex hp (fun p _ => h.rmeas n 0 (ψ p)) (a4 p hp) (a2 p hp).1 (hMbm n) (hMi n)
        (fun x p hp => (a1 p hp x).1) a3 a c
      exact this.const_add ((1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) a c))
    (by
      filter_upwards [hb1, hm1, hd2, hdir1] with n a1 a2 a3 a5 i p hp a c
      have hcm : ∀ p ∈ K, AEStronglyMeasurable (fun x => F1' n p x (bE i)) (R.ν n) := fun p hp =>
        (ContinuousLinearMap.apply ℝ ℝ (bE i)).continuous.comp_aestronglyMeasurable (a2 p hp).1
      have i0 : Integrable (fun x => |F1' n p x (bE i)| * chrW (R.φ n) x) (R.ν n) := by
        refine ((hMi n).const_mul ‖bE i‖).mono' ((continuous_abs.comp_aestronglyMeasurable (hcm p hp)).mul
          (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        have hx := chrW_nonneg (R.φ n) x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hx), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hx
        calc |F1' n p x (bE i)| ≤ ‖F1' n p x‖ * ‖bE i‖ := (F1' n p x).le_opNorm _
          _ ≤ |Mb n x| * ‖bE i‖ := mul_le_mul_of_nonneg_right ((a1 p hp x).1.trans (le_abs_self _)) (norm_nonneg _)
          _ = _ := mul_comm _ _
      have := hasFDerivWithinAt_l2Mat_apply_convex_int (R.ortho n) (F := fun p x => F1' n p x (bE i)) (F' := F2' n i)
        hL.convex hp hcm i0 ((a2 p hp).2 i) (hMbm n) (hMi n) (fun x p hp => (a1 p hp x).2 i) (a3 i) a c
      exact this.congr (fun p' hp' => by beta_reduce; rw [a5 p' hp']) (by beta_reduce; rw [a5 p hp]))
    (by
      filter_upwards [hb1, hm1, hN] with n a1 a2 a3 a c
      refine continuousOn_l2MatDer_int (R.ortho n) (fun p hp => (a2 p hp).1) (hMbm n) (hMi n)
        (fun x p hp => (a1 p hp x).1) (fun x => ?_) a c
      have hc : ContinuousOn (fun e => g1 n e x) H := fun e he => (a3.1 e he x).2.1.continuousWithinAt
      exact (hc.comp ((L.continuous.add continuous_const).continuousOn) hψm).clm_comp continuousOn_const)
    (by
      filter_upwards [hb1, hm1, hN] with n a1 a2 a3 i a c
      refine continuousOn_l2MatDer_int (R.ortho n) (fun p hp => (a2 p hp).2 i) (hMbm n) (hMi n)
        (fun x p hp => (a1 p hp x).2 i) (fun x => ?_) a c
      have h1 : ContinuousOn (fun p => g2 n (ψ p) x) K :=
        (a3.2.1 x).comp ((L.continuous.add continuous_const).continuousOn) hψm
      have h2 : ContinuousOn (fun p => (g2 n (ψ p) x).flip (L (bE i))) K :=
        (((ContinuousLinearMap.flipₗᵢ ℝ N N ℝ).continuous).comp_continuousOn h1).clm_apply continuousOn_const
      exact h2.clm_comp continuousOn_const)
    (Eventually.of_forall fun n p _ => by rw [hSdef]; simp only [transpose_add, transpose_one, R.Eη_symm])
    (Eventually.of_forall fun n p _ a c => l2MatDer_symm _ a c)
    (Eventually.of_forall fun n i p _ a c => l2MatDer_symm _ a c)
    (by
      filter_upwards [hF1, h.ball0] with n hn h0 p hp
      have hs := hn 0 h0 (ψ p) hp
      exact ⟨isUnit_det_one_add (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 (ψ p))) hc₁ fun i => (hs i).1,
        norm_inv_one_add_le (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 (ψ p))) hc₁ fun i => (hs i).1⟩)
    (by
      filter_upwards [hhs, hdir1, hb1, hm1] with n a1 a2 a3 a4 p hp i
      rw [a2 p hp]; exact a1 _ (a4 p hp).1 (fun x => (a3 p hp x).1) i)
    (by
      filter_upwards [hhs, hdir2, hb1, hm1] with n a1 a2 a3 a4 p hp i j
      rw [a2 i p hp]; exact a1 _ ((a4 p hp).2 i) (fun x => (a3 p hp x).2 i) j)
  -- back to `H`
  obtain ⟨Ka, hKa0, hKa⟩ : ∃ K : ℝ, 0 < K ∧ ∀ p p' : P, dist p p' ≤ K * dist (ψ p) (ψ p') := by
    obtain ⟨K, hK0, hK⟩ := (L : P →ₗ[ℝ] N).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL.inj)
    refine ⟨K, hK0, fun p p' => ?_⟩
    have := hK.le_mul_dist p p'
    simpa [hψ] using this
  intro γ hγ
  obtain ⟨T, hT⟩ := hlip γ hγ
  refine ⟨|T| * Ka + Kk, ?_⟩
  filter_upwards [hT, hF1, h.ball0, hKk] with n hn hFn h0 hkn
  refine le_trans (measure_mono ?_) hn
  rintro ω ⟨η, hη, η', hη', hlt⟩
  obtain ⟨p, hp⟩ := hL.onto η hη
  obtain ⟨p', hp'⟩ := hL.onto η' hη'
  subst hp; subst hp'
  refine ⟨p, hη, p', hη', ?_⟩
  have e1 := logLik_white_57e hc₁ h.loc.whitens h.loc.base n 0 (ψ p) (hFn 0 h0 _ hη) ω
  have e2 := logLik_white_57e hc₁ h.loc.whitens h.loc.base n 0 (ψ p') (hFn 0 h0 _ hη') ω
  have hk := hkn (ψ p) hη (ψ p') hη'
  rw [← dist_eq_norm] at hk
  have hlt' : (|T| * Ka + Kk) * dist (ψ p) (ψ p') < |C.logLik n 0 (ψ p) ω - C.logLik n 0 (ψ p') ω| := hlt
  rw [e1, e2] at hlt'
  set a1 := (1 / 2) * (quadForm (((V n)⁻¹)ᵀ * (1 - (1 + R.Eη n 0 (ψ p))⁻¹) * (V n)⁻¹) ω - (1 - (1 + R.Eη n 0 (ψ p))⁻¹).trace)
  set a2 := (1 / 2) * (quadForm (((V n)⁻¹)ᵀ * (1 - (1 + R.Eη n 0 (ψ p'))⁻¹) * (V n)⁻¹) ω - (1 - (1 + R.Eη n 0 (ψ p'))⁻¹).trace)
  show T * dist p p' < |a1 - a2|
  have h3 : |a1 - C.klM n 0 (ψ p) - (a2 - C.klM n 0 (ψ p'))| ≤ |a1 - a2| + |C.klM n 0 (ψ p) - C.klM n 0 (ψ p')| := by
    have := abs_sub (a1 - a2) (C.klM n 0 (ψ p) - C.klM n 0 (ψ p'))
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  have h4 : T * dist p p' ≤ |T| * Ka * dist (ψ p) (ψ p') := by
    calc T * dist p p' ≤ |T| * dist p p' := mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg
      _ ≤ |T| * (Ka * dist (ψ p) (ψ p')) := mul_le_mul_of_nonneg_left (hKa p p') (abs_nonneg _)
      _ = _ := by ring
  nlinarith

end MLEJets.Bridge
#print axioms MLEJets.Bridge.lip_57e
