import MLEJets.Bridge.LkMainHyps_56e
import MLEJets.Bridge.ChaosC1Within_56e
import MLEJets.Bridge.TailHSWithin_56e
import MLEJets.Bridge.L2D3L4
import MLEJets.Bridge.RemlAffKJointPt_53n
import MLEJets.Bridge.LkFieldD_56e
import MLEJets.Bridge.P1BvmL2
import MLEJets.NlBetaQuKEqui51o

/-!
# `thm:lk-main` on a general `L²` representation: the inputs of (d), (f)

From `LkAll_56e` (symbols and envelopes unbounded for fixed `n`):
* `LkAll_56e.symb_lip`: `|r_{u,η} - r_{u',η'}| ≤ gₙ ‖(u,η) - (u',η')‖` on `𝒰ₙ × H`, `gₙ = ∑Mₐ + |C|w'`, `∫gₙ²Π ≤ C`;
* `LkAll_56e.trace_sub`, `.klM_lower` (K at `η₀`, either direction, ⇒ `𝒦ₙ ≥ c|u|² - C` on `Uₙ × H`), `.klM_zero_le`;
* `LkAll_56e.chaosEqui`, `.kEqui`, `.nuisPt`, `.d3` (uniform expansion over `H`), `.tail`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.HSAnalysis MLEJets.NlBeta
open AsymptoticStats (UnifQuadApproxOn)
open scoped ENNReal Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]
variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
variable {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- **The symbols are Lipschitz on `𝒰ₙ × H`** with a square-integrable constant (mean value on the convex set). -/
theorem LkAll_56e.symb_lip (h : LkAll_56e C R V U 𝒰 H H₁) :
    ∃ (g : ℕ → X → ℝ) (Cg : ℝ), 0 ≤ Cg ∧ (∀ n, AEStronglyMeasurable (g n) (R.ν n)) ∧
      ∀ᶠ n in atTop, Integrable (fun x => g n x ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, g n x ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cg ∧ (∀ x, 0 ≤ g n x) ∧
        ∀ p ∈ 𝒰 n ×ˢ H, ∀ p' ∈ 𝒰 n ×ˢ H, ∀ x,
          |R.r n p.1 p.2 x - R.r n p'.1 p'.2 x| ≤ g n x * ‖p - p'‖ := by
  obtain ⟨w, C₀, d', Gη, Cn, h5, hw, hρ, hwm, hj, hGm, hGb, hDc, hGc, hmix⟩ := h.nuis
  have hMm := h.loc.reg.2.2.1
  have hEI := L2Rep.envInt_of_regL4 h.loc.reg
  have hregE : R.RegEnvL4 w := ⟨hρ, hwm, hMm, hEI.mono fun n hn => hn.2⟩
  obtain ⟨Qm, hQm0, hQm⟩ := R.int_sumM_sq_le_of h.loc.localM.2.1 hMm (hEI.mono fun n hn a => (hn.2 a).1)
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le_L4 h5 hw hregE
  refine ⟨fun n x => ∑ a, R.M n a x + |Cn| * w (R.ρ n x), 2 * Qm + 2 * Cn ^ 2 * |Cw|, by positivity, fun n =>
    (Finset.aestronglyMeasurable_fun_sum _ fun a _ => hMm n a).add ((hwm n).const_mul _), ?_⟩
  filter_upwards [hQm, hCw, hj, hGb, h.E] with n hQn hCn hjn hGn hEn
  have iw : Integrable (fun x => w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq_L4 hw hregE n)
  have hgm : AEStronglyMeasurable (fun x => ∑ a, R.M n a x + |Cn| * w (R.ρ n x)) (R.ν n) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun a _ => hMm n a).add ((hwm n).const_mul _)
  have iB : Integrable (fun x => 2 * ((∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) +
      2 * Cn ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x)) (R.ν n) := (hQn.1.const_mul 2).add (iw.const_mul _)
  have hpt : ∀ x, (∑ a, R.M n a x + |Cn| * w (R.ρ n x)) ^ 2 * chrW (R.φ n) x ≤
      2 * ((∑ a, R.M n a x) ^ 2 * chrW (R.φ n) x) + 2 * Cn ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) := fun x => by
    have hx := chrW_nonneg (R.φ n) x
    have h1 : (∑ a, R.M n a x + |Cn| * w (R.ρ n x)) ^ 2 ≤
        2 * (∑ a, R.M n a x) ^ 2 + 2 * Cn ^ 2 * w (R.ρ n x) ^ 2 := by
      nlinarith [sq_nonneg (∑ a, R.M n a x - |Cn| * w (R.ρ n x)), sq_abs Cn]
    calc _ ≤ (2 * (∑ a, R.M n a x) ^ 2 + 2 * Cn ^ 2 * w (R.ρ n x) ^ 2) * chrW (R.φ n) x :=
          mul_le_mul_of_nonneg_right h1 hx
      _ = _ := by ring
  have hM0 : ∀ a x, 0 ≤ R.M n a x := fun a x => h.loc.localM.2.1.1 n a x
  have hnn : ∀ x, 0 ≤ ∑ a, R.M n a x + |Cn| * w (R.ρ n x) := fun x =>
    add_nonneg (Finset.sum_nonneg fun a _ => hM0 a x) (mul_nonneg (abs_nonneg _) (hw.1 _).1)
  have iG : Integrable (fun x => (∑ a, R.M n a x + |Cn| * w (R.ρ n x)) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
    iB.mono' ((hgm.pow 2).mul (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg (R.φ n) x))]; exact hpt x)
  refine ⟨iG, ?_, hnn, ?_⟩
  · refine (integral_mono iG iB hpt).trans ?_
    rw [integral_add (hQn.1.const_mul 2) (iw.const_mul _), integral_const_mul, integral_const_mul]
    refine add_le_add (by linarith [hQn.2]) (mul_le_mul_of_nonneg_left (hCn.trans (le_abs_self _)) (by positivity))
  · intro p hp p' hp' x
    have hcv : Convex ℝ (𝒰 n ×ˢ H) := (h.sets.1 n).prod h.sets.2.2.2.2.2.1
    have := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (s := 𝒰 n ×ˢ H)
      (f' := fun z => (R.Dr n z.1 z.2 x).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) N) +
        (Gη n z.1 z.2 x).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N))
      (f := fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x) (C := ∑ a, R.M n a x + |Cn| * w (R.ρ n x))
      (fun z hz => hjn z.1 hz.1 z.2 hz.2 x) (fun z hz => ?_) hp' hp
    · rwa [Real.norm_eq_abs] at this
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans ?_
        exact R.norm_Dr_le (hEn z.1 hz.1 z.2 hz.2) x
      · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans ?_
        exact (hGn z.1 hz.1 z.2 hz.2 x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hw.1 _).1)

theorem LkAll_56e.ball0 (h : LkAll_56e C R V U 𝒰 H H₁) : ∀ᶠ n in atTop, (0 : Fin q → ℝ) ∈ 𝒰 n :=
  (h.sets.2.1 1).mono fun _ hn => hn (Metric.mem_closedBall_self zero_le_one)

theorem LkAll_56e.η0_mem (h : LkAll_56e C R V U 𝒰 H H₁) : R.η₀ ∈ H := h.loc.base ▸ h.sets.2.2.2.2.2.2.1

/-- **`‖E_{u,η} - E_{u',η'}‖²_HS ≤ C ‖(u,η) - (u',η')‖²`** on `𝒰ₙ × H`. -/
theorem LkAll_56e.hs_lip (h : LkAll_56e C R V U 𝒰 H H₁) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ᶠ n in atTop, ∀ p ∈ 𝒰 n ×ˢ H, ∀ p' ∈ 𝒰 n ×ˢ H,
      (Integrable (fun x => (R.r n p.1 p.2 x - R.r n p'.1 p'.2 x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, (R.r n p.1 p.2 x - R.r n p'.1 p'.2 x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cg * ‖p - p'‖ ^ 2) ∧
      hs2 (R.Eη n p.1 p.2 - R.Eη n p'.1 p'.2) ≤ Cg * ‖p - p'‖ ^ 2 := by
  obtain ⟨g, Cg, hCg, hgm, hev⟩ := h.symb_lip
  refine ⟨Cg, hCg, ?_⟩
  filter_upwards [hev, h.ball0] with n hn h0n
  obtain ⟨iG, hGi, hg0, hlip⟩ := hn
  have key : ∀ p ∈ 𝒰 n ×ˢ H, ∀ p' ∈ 𝒰 n ×ˢ H,
      Integrable (fun x => (R.r n p.1 p.2 x - R.r n p'.1 p'.2 x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, (R.r n p.1 p.2 x - R.r n p'.1 p'.2 x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cg * ‖p - p'‖ ^ 2 := by
    intro p hp p' hp'
    have hpt : ∀ x, (R.r n p.1 p.2 x - R.r n p'.1 p'.2 x) ^ 2 * chrW (R.φ n) x ≤
        ‖p - p'‖ ^ 2 * (g n x ^ 2 * chrW (R.φ n) x) := fun x => by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlip p hp p' hp' x) 2
      rw [sq_abs] at h1
      calc _ ≤ (g n x * ‖p - p'‖) ^ 2 * chrW (R.φ n) x := mul_le_mul_of_nonneg_right h1 (chrW_nonneg _ x)
        _ = _ := by ring
    have hi : Integrable (fun x => (R.r n p.1 p.2 x - R.r n p'.1 p'.2 x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
      (iG.const_mul (‖p - p'‖ ^ 2)).mono' ((((h.rmeas n _ _).sub (h.rmeas n _ _)).pow 2).mul
        (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (chrW_nonneg (R.φ n) x))]; exact hpt x)
    refine ⟨hi, (integral_mono hi (iG.const_mul _) hpt).trans ?_⟩
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hGi (sq_nonneg _)
  have h00 : ((0 : Fin q → ℝ), R.η₀) ∈ 𝒰 n ×ˢ H := ⟨h0n, h.η0_mem⟩
  have hint : ∀ p ∈ 𝒰 n ×ˢ H, Integrable (fun x => |R.r n p.1 p.2 x| * chrW (R.φ n) x) (R.ν n) := fun p hp => by
    refine integrable_abs_mul_chrW_of_sq (R.ortho n) (h.rmeas n _ _) ((key p hp _ h00).1.congr (ae_of_all _ fun x => ?_))
    simp [R.r_zero]
  intro p hp p' hp'
  refine ⟨key p hp p' hp', ?_⟩
  have e : R.Eη n p.1 p.2 - R.Eη n p'.1 p'.2 =
      l2Mat (R.ν n) (R.φ n) (fun x => R.r n p.1 p.2 x - R.r n p'.1 p'.2 x) := by
    ext i l
    simp only [L2Rep.Eη, l2Mat, Matrix.sub_apply, of_apply, sub_mul]
    exact (integral_sub (integrable_symb_mul_basis (R.ortho n) (h.rmeas n _ _) (hint p hp) i l)
      (integrable_symb_mul_basis (R.ortho n) (h.rmeas n _ _) (hint p' hp') i l)).symm
  rw [e]
  exact (R.hs2_l2Mat_le_of_sq ((h.rmeas n _ _).sub (h.rmeas n _ _)) (key p hp p' hp').1).trans (key p hp p' hp').2

theorem LkAll_56e.diamH (h : LkAll_56e C R V U 𝒰 H H₁) : ∃ D : ℝ, 0 ≤ D ∧ ∀ η ∈ H, ‖η - R.η₀‖ ≤ D := by
  obtain ⟨Db, hDb⟩ := isBounded_iff_forall_norm_le.1 h.sets.2.2.2.2.1.isBounded
  have h0 := h.η0_mem
  exact ⟨Db + ‖R.η₀‖, by linarith [norm_nonneg R.η₀, hDb _ h0], fun η hη => (norm_sub_le _ _).trans (by linarith [hDb η hη])⟩

/-- `∫(r_{u,η} - r_{u,η₀})²Π ≤ C` and `tr((E_{u,η} - E_{u,η₀})²) ≤ C` on `𝒰ₙ × H` (`lem:lk-bounds`(iv)). -/
theorem LkAll_56e.trace_sub (h : LkAll_56e C R V U 𝒰 H H₁) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H,
      (Integrable (fun x => (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x) (R.ν n) ∧
        ∫ x, (R.r n u η x - R.r n u R.η₀ x) ^ 2 * chrW (R.φ n) x ∂R.ν n ≤ Cd) ∧
      ((R.Eη n u η - R.Eη n u R.η₀) * (R.Eη n u η - R.Eη n u R.η₀)).trace ≤ Cd := by
  obtain ⟨Cg, hCg, hev⟩ := h.hs_lip
  obtain ⟨D, hD0, hD⟩ := h.diamH
  refine ⟨Cg * D ^ 2, by positivity, hev.mono fun n hn u hu η hη => ?_⟩
  have hk := hn (u, η) ⟨hu, hη⟩ (u, R.η₀) ⟨hu, h.η0_mem⟩
  have hd : ‖((u, η) : (Fin q → ℝ) × N) - (u, R.η₀)‖ ≤ D := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact hD η hη
  have hd2 : Cg * ‖((u, η) : (Fin q → ℝ) × N) - (u, R.η₀)‖ ^ 2 ≤ Cg * D ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hCg
  refine ⟨⟨hk.1.1, hk.1.2.trans hd2⟩, ?_⟩
  have hs : (R.Eη n u η - R.Eη n u R.η₀)ᵀ = R.Eη n u η - R.Eη n u R.η₀ := by
    rw [transpose_sub, L2Rep.Eη, L2Rep.Eη, l2Mat_transpose, l2Mat_transpose]
  rw [← hs2_of_symm hs]
  exact hk.2.trans hd2

/-- **Step 1 of (d)**: (K) at `η₀` in one of the two directions gives `𝒦ₙ(u,η) ≥ c|u|² - C` on `Uₙ × H`. -/
theorem LkAll_56e.klM_lower (h : LkAll_56e C R V U 𝒰 H H₁) :
    ∃ c C₀ : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, c * ‖u‖ ^ 2 - C₀ ≤ C.klM n u η := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  obtain ⟨c, CK, hc, hK⟩ := h.K
  obtain ⟨Cd, hCd0, hCd⟩ := h.trace_sub
  have h0H := h.η0_mem
  have hηC := h.loc.base
  have hW := h.loc.whitens
  have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := h.sets.2.2.2.1.mono fun n hn => (subset_cubeHull _).trans hn
  set b := max C₁ c₁
  have hb0 : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set kl := 1 / (2 * (b ^ 2 * (Real.sqrt c₁⁻¹ + 1) ^ 2)) with hkl
  have hkl0 : 0 < kl := by positivity
  have hsp0 : ∀ᶠ n in atTop, ∀ u ∈ U n, ∀ η ∈ H, ∀ i,
      c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ∧
        1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)).eigenvalues i ≤ b := by
    filter_upwards [hU, hF1] with n hUn hFn u hu η hη i
    exact ⟨(hFn u (hUn hu) _ hη i).1, (hFn u (hUn hu) _ hη i).2.trans (le_max_left _ _)⟩
  -- both divergences are at most `const · tr(E²)`
  have hT : ∃ c' CK' : ℝ, 0 < c' ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
      c' * ‖u‖ ^ 2 - CK' ≤ (R.Eη n u R.η₀ * R.Eη n u R.η₀).trace := by
    set ku := 2 * (c₁ ^ 2 * b⁻¹) with hku
    have hku0 : 0 < ku := by positivity
    set a := min (2 * c₁) ku with ha
    have ha0 : 0 < a := lt_min (by positivity) hku0
    refine ⟨a * c, a * |CK|, by positivity, ?_⟩
    filter_upwards [hsp0, hK] with n hspn hKn u hu
    have hsp := hspn u hu _ h0H
    obtain ⟨hQ, hEf⟩ := C.Ef_eq_cj_l2 hW hηC n u R.η₀
    have hup := klPart_le_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)) hc₁ hsp
    have e1 : C.klM n u C.η₀ = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := by
      rw [← hηC]; exact C.klM_eq_klPart_l2Mat hW hηC n u R.η₀
    have hEe : C.Ef n u C.η₀ = cj (C.wh n C.η₀ * V n) (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)) := by
      have h2 := hEf
      rw [show C.Ef n u R.η₀ = C.Ef n u C.η₀ by rw [hηC]] at h2
      exact h2
    have hEh : (C.Ef n u C.η₀).IsHermitian := by
      have := (C.posDef_one_add_Ew n C.η₀ u).isHermitian
      have e : C.Ef n u C.η₀ = (1 + C.Ef n u C.η₀) - 1 := by abel
      rw [e]; exact this.sub isHermitian_one
    have hfw := (C.toReal_klDiv_forward_bounds n u hEh hc₁ (b := b) (by
      revert hEh; rw [hEe]; intro hEh
      exact fun i => eigen_one_add_cj hQ (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u R.η₀)) hEh hsp i)).2
    have htr : (C.Ef n u C.η₀ * C.Ef n u C.η₀).trace =
        (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)).trace := by
      rw [hEe, cj_mul hQ, trace_cj hQ]
    show _ ≤ (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)).trace
    set T := (l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀) * l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)).trace
    have hT0 : 0 ≤ T := trace_sq_nonneg_56e (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n u R.η₀))
    rw [htr] at hfw
    rw [← e1] at hup
    have hmain : a * (c * ‖u‖ ^ 2 - CK) ≤ T := by
      rcases le_total 0 (c * ‖u‖ ^ 2 - CK) with hp | hp
      · rcases hKn u hu with h1 | h1
        · have hfin := AsymptoticStats.klDiv_multivariateGaussian_ne_top _ _ (C.Sig_pd n 0 C.η₀) (C.Sig_pd n u C.η₀)
          have h3 := (le_toReal_of_ofReal_le hfin h1).trans hfw
          have h4 : 2 * c₁ * (c * ‖u‖ ^ 2 - CK) ≤ T := by
            calc 2 * c₁ * (c * ‖u‖ ^ 2 - CK) ≤ 2 * c₁ * (1 / 2 * T / c₁) := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = T := by field_simp
          exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans h4
        · have hfin := AsymptoticStats.klDiv_multivariateGaussian_ne_top _ _ (C.Sig_pd n u C.η₀) (C.Sig_pd n 0 C.η₀)
          have h2 := le_toReal_of_ofReal_le hfin h1
          rw [C.toReal_klDiv_eq_klM n u] at h2
          have h4 := (le_div_iff₀ hku0).1 (h2.trans hup)
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans (by linarith)
      · exact (mul_nonpos_of_nonneg_of_nonpos ha0.le hp).trans hT0
    have := mul_le_mul_of_nonneg_left (le_abs_self CK) ha0.le
    linarith
  obtain ⟨c', CK', hc', hT⟩ := hT
  refine ⟨kl * c' / 2, kl * CK' / 2 + kl * Cd, by positivity, ?_⟩
  filter_upwards [hU, hsp0, hT, hCd] with n hUn hspn hTn hCdn u hu η hη
  have hlow := klPart_ge_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n u η)) hc₁ (hspn u hu η hη)
  have e1 : C.klM n u η = klPart (l2Mat (R.ν n) (R.φ n) (R.r n u η)) := C.klM_eq_klPart_l2Mat hW hηC n u η
  rw [← e1] at hlow
  have hdiff := trace_sq_ge_half_sub (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n u η))
    (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n u R.η₀))
  have hCdu := (hCdn u (hUn hu) η hη).2
  have hTu := hTn u hu
  simp only [L2Rep.Eη] at hCdu hTu
  set S := l2Mat (R.ν n) (R.φ n) (R.r n u η)
  set S₀ := l2Mat (R.ν n) (R.φ n) (R.r n u R.η₀)
  have hlow' : kl * (S * S).trace ≤ C.klM n u η := by rw [hkl, one_div, inv_mul_eq_div]; exact hlow
  have h1 : kl * ((c' * ‖u‖ ^ 2 - CK') / 2 - Cd) ≤ kl * (S * S).trace :=
    mul_le_mul_of_nonneg_left (by linarith) hkl0.le
  nlinarith

/-- `sup_{η∈H} 𝒦ₙ(0,η) ≤ K`. -/
theorem LkAll_56e.klM_zero_le (h : LkAll_56e C R V U 𝒰 H H₁) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ η ∈ H, |C.klM n 0 η| ≤ K := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  obtain ⟨Cd, hCd0, hCd⟩ := h.trace_sub
  set b := max C₁ c₁
  have hb0 : 0 < b := lt_of_lt_of_le hc₁ (le_max_right _ _)
  set ku := 2 * (c₁ ^ 2 * b⁻¹) with hku
  have hku0 : 0 < ku := by positivity
  refine ⟨Cd / ku, ?_⟩
  filter_upwards [h.ball0, hF1, hCd] with n h0n hF1n hCdn η hη
  have hsp : ∀ i, c₁ ≤ 1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i ∧
      1 + (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)).eigenvalues i ≤ b := fun i =>
    ⟨(hF1n 0 h0n η hη i).1, (hF1n 0 h0n η hη i).2.trans (le_max_left _ _)⟩
  have hlow := klPart_ge_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)) hc₁ hsp
  have hup := klPart_le_of_eigen (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n 0 η)) hc₁ hsp
  have e1 : C.klM n 0 η = klPart (l2Mat (R.ν n) (R.φ n) (R.r n 0 η)) :=
    C.klM_eq_klPart_l2Mat h.loc.whitens h.loc.base n 0 η
  rw [← e1] at hlow hup
  have hE0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
  have hT := (hCdn 0 h0n η hη).2
  rw [hE0, sub_zero] at hT
  have hT0 := trace_sq_nonneg_56e (l2Mat_transpose (ν := R.ν n) (R.φ n) (R.r n 0 η))
  rw [abs_of_nonneg ((div_nonneg hT0 (by positivity)).trans hlow)]
  exact hup.trans (div_le_div_of_nonneg_right hT hku0.le)

set_option maxHeartbeats 1600000 in
/-- **Uniform equicontinuity of `𝒦ₙ`** on `{|u| ≤ T} × H`. -/
theorem LkAll_56e.kEqui (h : LkAll_56e C R V U 𝒰 H H₁) : CovKEqui C H := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  obtain ⟨Cg, hCg, hev⟩ := h.hs_lip
  obtain ⟨D, hD0, hD⟩ := h.diamH
  intro T t ht
  set B := |T| + D with hB
  have hB0 : 0 ≤ B := by positivity
  set S := Cg * B ^ 2 with hS
  set K := 2 * (2 / c₁) ^ 2 * Real.sqrt S * Real.sqrt Cg with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨t / (K + 1), by positivity, ?_⟩
  filter_upwards [hev, hF1, h.sets.2.1 T, h.ball0] with n hn hFn hbn h0n p hp p' hp' hd
  have hmem : ∀ z ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, z ∈ 𝒰 n ×ˢ H := fun z hz => ⟨hbn hz.1, hz.2⟩
  have h00 : ((0 : Fin q → ℝ), R.η₀) ∈ 𝒰 n ×ˢ H := ⟨h0n, h.η0_mem⟩
  have hSb : ∀ z ∈ Metric.closedBall (0 : Fin q → ℝ) T ×ˢ H, hs2 (R.Eη n z.1 z.2) ≤ S := fun z hz => by
    have h1 := (hn z (hmem z hz) _ h00).2
    have hE0 : R.Eη n 0 R.η₀ = 0 := R.E_zero n
    simp only [hE0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hCg)
    have hz1 : ‖z.1‖ ≤ |T| := (mem_closedBall_zero_iff.1 hz.1).trans (le_abs_self T)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simp only [Prod.fst_sub, sub_zero]; linarith
    · simp only [Prod.snd_sub]; linarith [hD z.2 hz.2, abs_nonneg T]
  have hkl : ∀ z : (Fin q → ℝ) × N, C.klM n z.1 z.2 = klPart (R.Eη n z.1 z.2) := fun z =>
    C.klM_eq_klPart_l2Mat h.loc.whitens h.loc.base n z.1 z.2
  rw [hkl p, hkl p']
  have hq := abs_klPart_sub_le (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n p'.1 p'.2))
    (l2Mat_isHermitian (ν := R.ν n) (R.φ n) (R.r n p.1 p.2)) hc₁
    (fun i => (hFn _ (hmem p' hp').1 _ hp'.2 i).1) (fun i => (hFn _ (hmem p hp).1 _ hp.2 i).1)
    (hSb p' hp') (hSb p hp)
  refine lt_of_le_of_lt hq ?_
  have h2 : Real.sqrt (hs2 (l2Mat (R.ν n) (R.φ n) (R.r n p.1 p.2) - l2Mat (R.ν n) (R.φ n) (R.r n p'.1 p'.2))) ≤
      Real.sqrt Cg * ‖p - p'‖ := by
    refine (Real.sqrt_le_sqrt (hn p (hmem p hp) p' (hmem p' hp')).2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hCg, Real.sqrt_sq (norm_nonneg _)]
  rw [dist_eq_norm] at hd
  calc _ ≤ 2 * (2 / c₁) ^ 2 * Real.sqrt S * (Real.sqrt Cg * ‖p - p'‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = K * ‖p - p'‖ := by rw [hK]; ring
    _ ≤ (K + 1) * ‖p - p'‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (t / (K + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
    _ = t := by field_simp

section FD
variable [FiniteDimensional ℝ N]

/-- **Uniform equicontinuity of the chaos field** on `{|u| ≤ T} × H` in `P₀`-probability. -/
theorem LkAll_56e.chaosEqui (h : LkAll_56e C R V U 𝒰 H H₁) : CovChaosEqui C H := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  obtain ⟨w, C₀, d', Gη, Cn, h5, hw, hρ, hwm, hj, hGm, hGb, hDc, hGc, hmix⟩ := h.nuis
  have hEI := L2Rep.envInt_of_regL4 h.loc.reg
  have hregE : R.RegEnvL4 w := ⟨hρ, hwm, h.loc.reg.2.2.1, hEI.mono fun n hn => hn.2⟩
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le_L4 h5 hw hregE
  obtain ⟨Cd, -, hCd⟩ := h.trace_sub
  exact chaosEqui_of_C1 h.sets.2.1 (L2Rep.chaosC1_nuis_within_56e h.loc.whitens h.loc.base h.sets.1 h.sets.2.1
    h.sets.2.2.2.2.2.1 h.sets.2.2.2.2.1 h.sets.2.2.2.2.2.2.1 hc₁ hF1 h.loc.localM.2.1 h.loc.reg.2.2.1 hEI h.rmeas h.E
    Gη (fun n x => Cn * w (R.ρ n x)) hj hGm hGb (fun n => (hwm n).const_mul _)
    ⟨Cn ^ 2 * |Cw|, hCw.mono fun n hn => by
      have iw : Integrable (fun x => w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
        integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq_L4 hw hregE n)
      have e : (fun x => (Cn * w (R.ρ n x)) ^ 2 * chrW (R.φ n) x) =
          fun x => Cn ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) := by funext x; ring
      rw [e, integral_const_mul]
      exact ⟨iw.const_mul _, mul_le_mul_of_nonneg_left (hn.trans (le_abs_self _)) (sq_nonneg _)⟩⟩
    hDc hGc ⟨Cd, hCd.mono fun n hn u hu η hη => (hn u hu η hη).1⟩)

/-- **The growth form of Step 2** over any `U'` with `U'⁺ ⊆ 𝒰` and any `H₁' ⊆ H`. -/
theorem LkAll_56e.tail (h : LkAll_56e C R V U 𝒰 H H₁) {U' : ℕ → Set (Fin q → ℝ)} {H' : Set N}
    (hU' : ∀ᶠ n in atTop, cubeHull (U' n) ⊆ 𝒰 n) (hH' : H' ⊆ H) : TailHSBody C U' H' := by
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  obtain ⟨w, C₀, d', Gη, Cn, h5, hw, hρ, hwm, hj, hGm, hGb, hDc, hGc, hmix⟩ := h.nuis
  have hEI := L2Rep.envInt_of_regL4 h.loc.reg
  have hregE : R.RegEnvL4 w := ⟨hρ, hwm, h.loc.reg.2.2.1, hEI.mono fun n hn => hn.2⟩
  obtain ⟨Cw, hCw⟩ := R.int_wsq_le_L4 h5 hw hregE
  obtain ⟨Cd, -, hCd⟩ := h.trace_sub
  exact L2Rep.tailHSBody_nuis_within_56e h.loc.whitens h.loc.base h.sets.1 h.sets.2.1 hU'
    h.sets.2.2.2.2.2.1 h.sets.2.2.2.2.1 h.sets.2.2.2.2.2.2.1 hH' hc₁ hF1 h.loc.localM.2.1 h.loc.reg.2.2.1 hEI
    h.rmeas h.E Gη (fun n x => Cn * w (R.ρ n x)) hj hGm hGb (fun n => (hwm n).const_mul _)
    ⟨Cn ^ 2 * |Cw|, hCw.mono fun n hn => by
      have iw : Integrable (fun x => w (R.ρ n x) ^ 2 * chrW (R.φ n) x) (R.ν n) :=
        integrable_bdd_mul_chrW (R.ortho n) (R.bdd_wsq_L4 hw hregE n)
      have e : (fun x => (Cn * w (R.ρ n x)) ^ 2 * chrW (R.φ n) x) =
          fun x => Cn ^ 2 * (w (R.ρ n x) ^ 2 * chrW (R.φ n) x) := by funext x; ring
      rw [e, integral_const_mul]
      exact ⟨iw.const_mul _, mul_le_mul_of_nonneg_left (hn.trans (le_abs_self _)) (sq_nonneg _)⟩⟩
    hDc hGc ⟨Cd, hCd.mono fun n hn u hu η hη => (hn u hu η hη).1⟩

end FD

end MLEJets.Bridge
