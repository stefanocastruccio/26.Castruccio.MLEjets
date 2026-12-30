import MLEJets.Bridge.ThmLkMain_56e
import MLEJets.Bridge.ContrD3L4_51v
import MLEJets.Bridge.ContrKL51v
import MLEJets.Bridge.RemlOpCondL4_51v
import MLEJets.Bridge.DprL4_51v
import MLEJets.Bridge.MeanBvmReml

/-!
# `thm:lk-main`(e), restricted part of (f): the contrasts satisfy all the hypotheses

Data `y = Mₙξ + Y`, contrasts `Aₙᵀy`, `AᵀM = 0` (`MeanData D`). With `Q = (AᵀΣ₀A)^{-1/2}AᵀV` (`QQᵀ = I`) the contrasts are
represented by the compressed orthonormal family `Qφ` with the same symbols and envelopes (`L2Rep.contr`).

* `LkFull_57e`: `LkAll_56e` with (F2) on `H`, the integrability implicit in the representation identity and in (F5), and
  the second-order bound of (N) (used for the Lipschitz constant in (d3) only);
* **`LkFull_57e.contr`**: `LkAll_56e` for the contrasts.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression MLEJets.HSAnalysis MLEJets.MeanE GaussianLean.Skeleton
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

/-- (B) at `η` (`LkBase_56e`) with integrable `r'_{u,η}φₐφ_b` (the representation identity presupposes it). -/
def LkBaseInt_57e (X : Type*) [MeasurableSpace X] (C : CovData m q N) (η : N) : Prop :=
  ∃ (R' : L2Rep q N m X) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), R'.η₀ = η ∧ R'.WhitensAt C.Sig V' ∧
    R'.LocalM ∧ R'.RegL4 ∧
    (∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R'.D2r n a u R'.η₀ x) (Metric.closedBall 0 T)) ∧
    ∀ n u, R'.IntSymb n (R'.r n u R'.η₀)

/-- **(N) at `u = 0`, with the second-order bound**: `η ↦ r_{0,η}` is `C²` on `H` (derivatives `g1`, `g2` within `H`),
`|∂_η r| ≤ C w'`, `|∂²_η r| ≤ C w'`, `w' = w(ρ)` a nuisance envelope with (F5) and `∫_{|ω|>A}w'² → 0`. -/
def NuisC2_57e (R : L2Rep q N m X) (H : Set N) : Prop :=
  ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ) (g1 : ℕ → N → X → (N →L[ℝ] ℝ)) (g2 : ℕ → N → X → (N →L[ℝ] (N →L[ℝ] ℝ))) (Cn : ℝ),
    R.HF5 C₀ d' ∧ R.HW w ∧ (∀ n, Measurable (R.ρ n)) ∧ (∀ n, AEStronglyMeasurable (fun x => w (R.ρ n x)) (R.ν n)) ∧
    ∀ᶠ n in atTop, (∀ η ∈ H, ∀ x, HasFDerivWithinAt (fun e => R.r n 0 e x) (g1 n η x) H η ∧
        HasFDerivWithinAt (fun e => g1 n e x) (g2 n η x) H η ∧
        ‖g1 n η x‖ ≤ Cn * w (R.ρ n x) ∧ ‖g2 n η x‖ ≤ Cn * w (R.ρ n x)) ∧
      (∀ x, ContinuousOn (fun e => g2 n e x) H) ∧
      ∀ η ∈ H, AEStronglyMeasurable (g1 n η) (R.ν n) ∧ AEStronglyMeasurable (g2 n η) (R.ν n)

/-- **All the hypotheses of `sec:lk-hyp`** ((P), (F1)-(F5), (E), (N), (K), (B)) on `Uₙ`, `𝒰ₙ × H`: `LkAll_56e`, and
* `F2`: (F2) on `H` (`sup{σ(∂_{u_a}R_{u,η}) : |u| ≤ T, η ∈ H} → 0`);
* `int`, `baseInt`: `r_{u,η}φₐφ_b` integrable, so that `E_{u,η} = ΠR_{u,η}Π` is an honest matrix of integrals;
* `F5int`: in (F5), `∫_{|ω|>A}g²dμ` is finite when `∫_{|ω|>A}g²dω` is;
* `drm`: `∂_{u_a}r_{u,η}` measurable;
* `N2`: `NuisC2_57e`, the second-order bound of (N) at `u = 0` (used for the Lipschitz constant in (d3) only). -/
structure LkFull_57e (C : CovData m q N) (R : L2Rep q N m X) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N) : Prop where
  all : LkAll_56e C R V U 𝒰 H H₁
  F2 : R.HF2 H
  int : ∀ n u η, R.IntSymb n (R.r n u η)
  drm : ∀ n a u η, AEStronglyMeasurable (R.dr n a u η) (R.ν n)
  F5int : ∀ᶠ n in atTop, ∀ A : ℝ, 1 ≤ A → ∀ g : X → ℝ,
    Integrable (fun x => g x ^ 2) ((R.ν n).restrict {x | A < R.ρ n x}) →
      Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) ((R.ν n).restrict {x | A < R.ρ n x})
  baseInt : ∀ η ∈ H, LkBaseInt_57e X C η
  N2 : NuisC2_57e R H

namespace L2Rep

variable {k : ℕ → ℕ} (R : L2Rep q N m X) {Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ} {hQ : ∀ n, Q n * (Q n)ᵀ = 1}

/-- (F5) for the compression, unbounded `Π`. -/
theorem hF5_contr_57e {C₀ : ℝ} {d : ℕ} (h5 : R.HF5 C₀ d) (hρ : ∀ n, Measurable (R.ρ n))
    (hi5 : ∀ᶠ n in atTop, ∀ A : ℝ, 1 ≤ A → ∀ g : X → ℝ,
      Integrable (fun x => g x ^ 2) ((R.ν n).restrict {x | A < R.ρ n x}) →
        Integrable (fun x => g x ^ 2 * chrW (R.φ n) x) ((R.ν n).restrict {x | A < R.ρ n x})) :
    (R.contr Q hQ).HF5 C₀ d := by
  refine ⟨h5.1, ?_⟩
  filter_upwards [h5.2, hi5] with n hn hi A hA
  obtain ⟨hlo, hhi⟩ := hn A hA
  have hS : MeasurableSet {x | R.ρ n x ≤ A} := measurableSet_le (hρ n) measurable_const
  have hint := integrable_chrW (R.ortho n)
  refine ⟨fun g B hB hg => ?_, fun g hg => ?_⟩
  · have h1 := hlo (fun _ => B) B hB fun x _ => by rw [abs_of_nonneg hB]
    refine le_trans ?_ h1
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (chrW_nonneg _ x))
      (hint.restrict.const_mul |B|) ((ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => ?_))
    rw [abs_of_nonneg hB]
    exact mul_le_mul (hg x hx) (R.contr_chrW_le n x) (chrW_nonneg _ x) hB
  · refine le_trans ?_ (hhi g hg)
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (chrW_nonneg _ x)) (hi A hA g hg)
      (ae_of_all _ fun x => mul_le_mul_of_nonneg_left (R.contr_chrW_le n x) (sq_nonneg _))

/-- `LocalM` for the compression (measurability of `∂r` derived on balls). -/
theorem localM_contr_57e (hL : R.LocalM) (hR : R.RegL4) : (R.contr Q hQ).LocalM := by
  have hI : ∀ᶠ n in atTop, R.EnvInt n := envInt_of_regL4 hR
  refine ⟨R.hF2_contr_int hL.1 fun T => ?_, R.hF4_contr_L4 (Q := Q) (hQ := hQ) hL.2.1 hI, fun T => hL.2.2 T⟩
  filter_upwards [hL.2.2 T, hI] with n hEn hIn u hu a i j
  have hM0 : ∀ b x, 0 ≤ R.M n b x := hL.2.1.1 n
  have hEu := hEn u (mem_closedBall_zero_iff.2 hu) R.η₀ rfl
  refine (R.int_sumM n hIn).mono' ((aesm_dr (hR.1 n) hEu a).mul (((R.ortho n).memLp i).aestronglyMeasurable.mul
    ((R.ortho n).memLp j).aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
  have hle : |R.dr n a u R.η₀ x| ≤ |∑ b, R.M n b x| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun b _ => hM0 b x)]
    exact ((hEu x).2.2.1 a).trans
      (Finset.single_le_sum (f := fun b => R.M n b x) (fun b _ => hM0 b x) (Finset.mem_univ a))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hle (abs_mul_le_chrW _ i j x) (abs_nonneg _) (abs_nonneg _)

end L2Rep

/-- **(B) for the contrasts.** -/
theorem LkBaseInt_57e.contr {C : CovData m q N} {k : ℕ → ℕ} (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ)
    (hA : ∀ n, Function.Injective (A n).mulVec) {η : N} (h : LkBaseInt_57e X C η) :
    LkBase_56e X (contrCov C A hA) η := by
  obtain ⟨R', V', rfl, hW, hL, hR, hC2, hint⟩ := h
  set G : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ := fun n => (contrCov C A hA).Sig n 0 R'.η₀ with hGdef
  have hG : ∀ n, (G n).PosDef := fun n => (contrCov C A hA).Sig_pd n 0 R'.η₀
  set Q : ∀ n, Matrix (Fin (k n)) (Fin (m n)) ℝ := fun n => invSqrt (G n) * (A n)ᵀ * V' n with hQdef
  have hQ : ∀ n, Q n * (Q n)ᵀ = 1 := fun n => by
    have e : Q n * (Q n)ᵀ = invSqrt (G n) * ((A n)ᵀ * (V' n * (V' n)ᵀ) * A n) * (invSqrt (G n))ᵀ := by
      simp only [hQdef, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [e, (hW n).2.1]
    exact invSqrt_whiten (hG n)
  refine ⟨R'.contr Q hQ, fun n => CFC.sqrt (G n), rfl, fun n => ⟨isUnit_det_sqrt (hG n), ?_, fun u => ?_⟩,
    R'.localM_contr_57e hL hR, R'.regL4_contr hR hL.2.1.1, hC2⟩
  · show CFC.sqrt (G n) * (CFC.sqrt (G n))ᵀ = G n
    rw [transpose_sqrt, cfcSqrt_mul_cfcSqrt (hG n)]
  · show (CFC.sqrt (G n))⁻¹ * ((A n)ᵀ * C.Sig n u R'.η₀ * A n) * ((CFC.sqrt (G n))⁻¹)ᵀ =
      1 + l2Mat ((R'.contr Q hQ).ν n) ((R'.contr Q hQ).φ n) (R'.r n u R'.η₀)
    rw [R'.contr_l2Mat (hint n u), L2Rep.sig_eq_of_whitensAt hW n u]
    calc _ = Q n * (1 + R'.E n u) * (Q n)ᵀ := by
          simp only [hQdef, invSqrt, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQ n]; rfl

variable {r₀ : ℕ} (D : MeanData m q N r₀) {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
  {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

theorem LkLoc_56e.opCond (h : LkLoc_56e D.C R V) : MLEJets.RemlFin.RemlOpCond D.C :=
  remlOpCond_of_l2_L4 h.whitens h.base h.deriv h.localM h.reg

/-- **The contrasts satisfy all the hypotheses** of the known-mean theorem, with the same symbols and envelopes. -/
theorem LkFull_57e.contr (h : LkFull_57e D.C R V U 𝒰 H H₁) :
    LkAll_56e D.contrastCov (R.contr (contrQ D.C D.A D.A_inj V)
      (contrQ_mul_transpose_l2 D.C D.A D.A_inj h.all.loc.whitens h.all.loc.base)) (contrW D.C D.A D.A_inj) U 𝒰 H H₁ := by
  have hl := h.all.loc
  have hW := hl.whitens
  have hη := hl.base
  have hW' := R.whitens_contr D.C D.A D.A_inj hW hη h.int
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.all.F1
  have hU : ∀ᶠ n in atTop, U n ⊆ 𝒰 n := h.all.sets.2.2.2.1.mono fun n hn => (subset_cubeHull _).trans hn
  refine
    { loc := ⟨hW', hη, contrCov_isDeriv D.C D.A D.A_inj hl.deriv, R.localM_contr_57e hl.localM hl.reg,
        R.regL4_contr hl.reg hl.localM.2.1.1, hl.c2, ?_⟩
      sets := h.all.sets
      F1 := ⟨c₁, C₁, hc₁, R.specOn_contr h.int hF1⟩
      E := h.all.E
      rmeas := h.all.rmeas
      drmeas := h.all.drmeas
      nuis := ?_
      K := ?_
      B := fun η hη => (h.baseInt η hη).contr D.A D.A_inj }
  · exact eigBdd_of_tendsto_sub hl.eig fun i j =>
      MLEJets.RemlFin.contrInfo_sub_tendsto D.C D.A_inj D.card (hl.opCond D) i j
  · obtain ⟨w, C₀, d', Gη, Cn, h5, hw, hρ, hrest⟩ := h.all.nuis
    exact ⟨w, C₀, d', Gη, Cn, R.hF5_contr_57e h5 hρ h.F5int, hw, hρ, hrest⟩
  · obtain ⟨c, CK, hc, hk⟩ := klM_contr_lower D.A D.A_inj hW hη h.int D.card hc₁ hF1 hU h.all.klM_lower
    refine ⟨c, CK, hc, hk.mono fun n hn u hu => Or.inr ?_⟩
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [D.contrastCov.toReal_klDiv_eq_klM n u]
    exact hn u hu _ h.all.sets.2.2.2.2.2.2.1

end MLEJets.Bridge
#print axioms MLEJets.Bridge.LkFull_57e.contr
