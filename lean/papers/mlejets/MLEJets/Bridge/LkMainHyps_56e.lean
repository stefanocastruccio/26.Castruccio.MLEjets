import MLEJets.Bridge.L2NuisCL4_51p
import MLEJets.Bridge.L2ScoreUnifL4
import MLEJets.Bridge.L2ResSymbL4
import MLEJets.Bridge.P1L2Lik
import MLEJets.Bridge.P3L2NuisLink
import MLEJets.Bridge.ConcreteLinks

/-!
# `thm:lk-main` on a general `L²` representation: the hypotheses

`C : CovData m q N`: the covariance matrices `Σₙ(u,η)` in local coordinates, `Σ'` their `u`-derivatives at `0`.
`R : L2Rep q N m X`: a representation `Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ = I + ΠR_{u,η}Π` on `L²(X, νₙ)` with symbols `r_{u,η}`,
envelopes `Mₐ`, and `Π(x,x) = chrW (φ n) x`. No boundedness of symbols or envelopes for fixed `n` is asked: only
`∫Mₐ²Π`, `∫Mₐ⁴Π` finite ((F4)), and measurability.

* `LkLoc_56e`: the local hypotheses (a); `LkBase_56e η`: (B) at `η`; `LkNuis_C_56e η`: the hypotheses of (c) at `η`;
* `LkAll_56e`: all the hypotheses; `LkAll_56e.nuis_at`: they imply those of (c) at every `η ∈ H`;
* `LkLoc_56e.gaussCond0`, `LkNuis_C_56e.condEigen`: the matrix conditions behind (a), (c).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean.Skeleton.LK GaussianLean Set
open GaussianLean.L2Compression
open scoped ENNReal Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {X : Type*} [MeasurableSpace X]

/-- **The local hypotheses** (`thm:lk-main`(a)): the representation in the coordinates `Vₙ` of the truth, `Σ'` the
derivative of `Σ`; (F2), (F4) (envelopes), (E) at `η₀` on every ball ((F3) holds for every `L²` representation);
`∫Mₐ²Π`, `∫Mₐ⁴Π` finite and measurable symbols (`RegL4`); `r_{u,η₀}` of class `C²` in `u`; the eigenvalues of `Γₙ` in
`[c,C]`. -/
structure LkLoc_56e (C : CovData m q N) (R : L2Rep q N m X) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) : Prop where
  whitens : R.WhitensCov C.Sig V
  base : R.η₀ = C.η₀
  deriv : C.IsDeriv
  localM : R.LocalM
  reg : R.RegL4
  c2 : ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R.D2r n a u R.η₀ x) (Metric.closedBall 0 T)
  eig : EigBdd (fun n => C.info n C.η₀)

/-- **(B) at `η`**: a representation at the base point `(ϑ₀,η)` with (F2)-(F4) (without the eigenvalue condition) and
(E). -/
def LkBase_56e (X : Type*) [MeasurableSpace X] (C : CovData m q N) (η : N) : Prop :=
  ∃ (R' : L2Rep q N m X) (V' : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ), R'.η₀ = η ∧ R'.WhitensAt C.Sig V' ∧
    R'.LocalM ∧ R'.RegL4 ∧
    ∀ T : ℝ, ∀ᶠ n in atTop, ∀ a x, ContinuousOn (fun u => R'.D2r n a u R'.η₀ x) (Metric.closedBall 0 T)

/-- **The hypotheses of `thm:lk-main`(c) at `η`** beyond the local ones: (F5), the nuisance envelope `w'`
(`∫_{|ω|>A}w'² → 0`), the spectrum of `I + E_{0,η}` in a compact subset of `(0,∞)`, the first-order bounds of (N) on
`[η₀,η]`; `r_{u,η}` differentiable in `u` near `0` with some envelope integrable against `Π` (so that `∂_{u_a}r_{0,η}`
in (N) is its derivative; no uniformity in `n`); and (B) at `η`. -/
structure LkNuis_C_56e (C : CovData m q N) (R : L2Rep q N m X) (η : N) : Prop where
  main : ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ), R.RegC η ∧ R.HF5 C₀ d' ∧ R.HW w ∧ R.HSpec η ∧ R.HN1seg w η
  diffAt : ∀ᶠ n in atTop, ∃ s ∈ 𝓝 (0 : Fin q → ℝ), ∃ G : X → ℝ, AEStronglyMeasurable G (R.ν n) ∧
    Integrable (fun x => |G x| * chrW (R.φ n) x) (R.ν n) ∧
    ∀ u ∈ s, AEStronglyMeasurable (R.r n u η) (R.ν n) ∧
      ∀ x, HasFDerivAt (fun v => R.r n v η x) (R.Dr n u η x) u ∧ ‖R.Dr n u η x‖ ≤ G x
  baseB : LkBase_56e X C η

/-- **All the hypotheses** of `sec:lk-hyp`: (P) (`HypP`); the local ones; (F1) on `𝒰ₙ × H`; (E) on `𝒰ₙ × H`; (F5) and
the nuisance envelope; `r` jointly `C¹` on `𝒰ₙ × H`, with the derivative in `η` taken **within `H`** (`Gη`), and the
first-order bounds of (N), `|∂_η r| ≤ C w'`, `|∂_{u_a}∂_η r| ≤ M_a w'` (the latter at `u = 0`); (K): the divergence of
`P_{u,η₀}` and `P₀`, in one of the two directions, is at least `c|u|² - C` on `Uₙ`; (B) at every `η ∈ H`. (F2) off
`η₀`, the bound on `∂²_η r` and the mixed bound at `u ≠ 0` are not needed. -/
structure LkAll_56e (C : CovData m q N) (R : L2Rep q N m X) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (U 𝒰 : ℕ → Set (Fin q → ℝ)) (H H₁ : Set N) : Prop where
  loc : LkLoc_56e C R V
  sets : HypP U 𝒰 H H₁ C.η₀
  F1 : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ R.SpecOn 𝒰 H c₁ C₁
  E : R.HE 𝒰 H
  rmeas : ∀ n u η, AEStronglyMeasurable (R.r n u η) (R.ν n)
  drmeas : ∀ n a η, AEStronglyMeasurable (R.dr n a 0 η) (R.ν n)
  nuis : ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ) (Gη : ℕ → (Fin q → ℝ) → N → X → (N →L[ℝ] ℝ)) (Cn : ℝ),
    R.HF5 C₀ d' ∧ R.HW w ∧ (∀ n, Measurable (R.ρ n)) ∧ (∀ n, AEStronglyMeasurable (fun x => w (R.ρ n x)) (R.ν n)) ∧
    (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x,
      HasFDerivWithinAt (fun w : (Fin q → ℝ) × N => R.r n w.1 w.2 x)
        ((R.Dr n u η x).comp (ContinuousLinearMap.fst ℝ (Fin q → ℝ) N) +
          (Gη n u η x).comp (ContinuousLinearMap.snd ℝ (Fin q → ℝ) N)) (𝒰 n ×ˢ H) (u, η)) ∧
    (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, AEStronglyMeasurable (Gη n u η) (R.ν n)) ∧
    (∀ᶠ n in atTop, ∀ u ∈ 𝒰 n, ∀ η ∈ H, ∀ x, ‖Gη n u η x‖ ≤ Cn * w (R.ρ n x)) ∧
    (∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => R.Dr n w.1 w.2 x) (𝒰 n ×ˢ H)) ∧
    (∀ᶠ n in atTop, ∀ x, ContinuousOn (fun w : (Fin q → ℝ) × N => Gη n w.1 w.2 x) (𝒰 n ×ˢ H)) ∧
    ∀ᶠ n in atTop, ∀ η ∈ H, ∀ x a, ∃ Lm : N →L[ℝ] ℝ, HasFDerivWithinAt (fun e => R.dr n a 0 e x) Lm H η ∧
      ‖Lm‖ ≤ R.M n a x * w (R.ρ n x)
  K : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
    ENNReal.ofReal (c * ‖u‖ ^ 2 - CK) ≤ InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n u C.η₀))
        (multivariateGaussian 0 (C.Sig n 0 C.η₀)) ∨
      ENNReal.ofReal (c * ‖u‖ ^ 2 - CK) ≤ InformationTheory.klDiv (multivariateGaussian 0 (C.Sig n 0 C.η₀))
        (multivariateGaussian 0 (C.Sig n u C.η₀))
  B : ∀ η ∈ H, LkBase_56e X C η

variable {C : CovData m q N} {R : L2Rep q N m X} {V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}

/-- `∂_u` of the whitened covariance is the compression of `∂_u r` (envelopes integrable against `Π`). -/
theorem deriv_link_56e {n : ℕ} {a : Fin q} {η : N} {Sg : (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hrep : ∀ u, W⁻¹ * Sg u * W⁻¹ᵀ = 1 + R.Eη n u η)
    {S' : Matrix (Fin (m n)) (Fin (m n)) ℝ}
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
      fun t => (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) i l +
        R.Eη n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ)) η i l := by funext t; rw [hrep _]; rfl
  have h3 := h2.const_add ((1 : Matrix (Fin (m n)) (Fin (m n)) ℝ) i l)
  rw [e] at h1
  rw [h1.unique h3, one_smul]
  exact l2MatDer_apply_int (R.ortho n) hDm hGi (ae_of_all _ fun x => ((hE 0 (mem_of_mem_nhds hs)).2 x).2) i l _

theorem repD_L4_56e (hL : R.LocalM) (hR : R.RegL4) {Sg : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ} (hW : ∀ n u, (W n)⁻¹ * Sg n u * ((W n)⁻¹)ᵀ = 1 + R.E n u)
    {S' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hder : ∀ n a, HasDerivAt (fun t : ℝ => Sg n (t • (Pi.single a (1 : ℝ) : Fin q → ℝ))) (S' n a) 0) :
    ∀ᶠ n in atTop, ∀ a, (W n)⁻¹ * S' n a * ((W n)⁻¹)ᵀ = R.D n a := by
  filter_upwards [hL.2.2 1, L2Rep.envInt_of_regL4 hR] with n hE hI a
  refine deriv_link_56e (hW n) (hder n a) (Metric.closedBall_mem_nhds 0 one_pos)
    (Finset.aestronglyMeasurable_fun_sum _ fun b _ => hI.1 b) (R.int_sumM n hI)
    (fun u hu => ⟨hR.1 n u, fun x => ⟨(hE u hu _ (mem_singleton _) x).1, R.norm_Dr_le (hE u hu _ (mem_singleton _)) x⟩⟩)
    ?_ (hR.2.1 n)
  simp [R.r_zero]

theorem hypCL4_56e {η : N} {w : ℝ → ℝ} {C₀ : ℝ} {d' : ℕ} (h4 : R.HF4)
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

theorem LkLoc_56e.repMat (h : LkLoc_56e C R V) {H : Set N} {w : ℝ → ℝ} {C₀ : ℝ} {d' : ℕ}
    (hC : ∀ η ∈ H, R.RegC η ∧ R.HF5 C₀ d' ∧ R.HW w ∧ R.HSpec η ∧ R.HN1seg w η) :
    P1PaperHyp0L2 C V R.E R.D R.Eeta R.Beta H := by
  have hW := h.whitens
  have hrep : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * C.Sig n u C.η₀ * ((V n)⁻¹)ᵀ = 1 + R.E n u := fun n u => by
    have h2 := (hW n).2.2 u R.η₀
    rw [← h.base]
    exact h2
  refine ⟨fun n => ⟨(hW n).1, by have h2 := (hW n).2.1; rwa [h.base] at h2⟩, hrep,
    repD_L4_56e h.localM h.reg (Sg := fun n u => C.Sig n u C.η₀) hrep (fun n a => h.deriv n C.η₀ a),
    R.repMatConcl_L4c (fun η n a => R.dr n a 0 η) (fun _ _ _ => 0) h.localM h.reg
      fun η hη => hypCL4_56e h.localM.2.1 (hC η hη)⟩

theorem LkLoc_56e.gaussCond0 (h : LkLoc_56e C R V) : GaussCond0 C :=
  gaussCond0_of_repMatL2
    (h.repMat (H := ∅) (w := fun _ => 0) (C₀ := 0) (d' := 0) fun _ he => absurd he (Set.notMem_empty _))

/-- **The matrix conditions of (c) at `η`.** -/
theorem LkNuis_C_56e.condEigen (h : LkLoc_56e C R V) {η : N} (hη : LkNuis_C_56e C R η) : NuisCondEigen C η := by
  obtain ⟨w, C₀, d', hC⟩ := hη.main
  obtain ⟨R', V', hη', hW', hL', hR', -⟩ := hη.baseB
  subst hη'
  have h0 := h.repMat (H := {R'.η₀}) (w := w) (C₀ := C₀) (d' := d') fun e he => by rw [mem_singleton_iff.1 he]; exact hC
  have hrepη : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * C.Sig n u R'.η₀ * ((V n)⁻¹)ᵀ = 1 + R.Eη n u R'.η₀ :=
    fun n u => (h.whitens n).2.2 u R'.η₀
  have hB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * C.dSig n R'.η₀ a * ((V n)⁻¹)ᵀ = R.Beta n a R'.η₀ := by
    obtain ⟨K, hK0, hK⟩ := R.nuis_integrated (fun x => (hC.2.2.1.1 x).1) hC.2.2.2.2
    filter_upwards [hη.diffAt, hK] with n hn hKn a
    obtain ⟨s, hs, G, hGm, hGi, hE⟩ := hn
    refine deriv_link_56e (hrepη n) (h.deriv n R'.η₀ a) hs hGm hGi hE ?_ (hC.1.2.2 n)
    refine ((integrable_chrW (R.ortho n)).const_mul K).mono' ((continuous_abs.comp_aestronglyMeasurable (hC.1.2.1 n)).mul
      (integrable_chrW (R.ortho n)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    have hx := chrW_nonneg (R.φ n) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hx)]
    exact mul_le_mul_of_nonneg_right ((hKn x).1.trans (mul_le_of_le_one_right hK0 (hC.2.2.1.1 _).2)) hx
  refine nuisCondEigen_of_repMatL2 h0 (η := R'.η₀) ⟨mem_singleton _, fun n => hrepη n 0, hB, R'.E, R'.D, V', R'.Eeta, _,
    fun n => ⟨(hW' n).1, (hW' n).2.1⟩, fun n u => (hW' n).2.2 u,
    repD_L4_56e hL' hR' (Sg := fun n u => C.Sig n u R'.η₀) (fun n u => (hW' n).2.2 u) (fun n a => h.deriv n R'.η₀ a),
    R'.repMatConcl_L4c (w := fun _ => 0) (C₀ := 0) (d := 0) (fun η n a => R'.dr n a 0 η) (fun _ _ _ => 0) hL' hR'
      fun e he => absurd he (Set.notMem_empty e)⟩

variable {U 𝒰 : ℕ → Set (Fin q → ℝ)} {H H₁ : Set N}

/-- **All the hypotheses imply those of (c) at every `η ∈ H`** (`H` convex, `0 ∈ 𝒰ₙ`). -/
theorem LkAll_56e.nuis_at (h : LkAll_56e C R V U 𝒰 H H₁) {η : N} (hη : η ∈ H) : LkNuis_C_56e C R η := by
  obtain ⟨w, C₀, d', Gη, Cn, h5, hw, hρ, hwm, hj, hGm, hGb, hDc, hGc, hmix⟩ := h.nuis
  obtain ⟨c₁, C₁, hc₁, hF1⟩ := h.F1
  have h0H : R.η₀ ∈ H := h.loc.base ▸ h.sets.2.2.2.2.2.2.1
  have hseg : segment ℝ R.η₀ η ⊆ H := h.sets.2.2.2.2.2.1.segment_subset h0H hη
  have hb := h.sets.2.1 1
  refine ⟨⟨w, C₀, d', ⟨hρ, fun n => h.rmeas n 0 η, fun n a => h.drmeas n a η⟩, h5, hw, ⟨c₁, C₁, hc₁, ?_⟩, Cn, ?_⟩,
    ?_, h.B η hη⟩
  · filter_upwards [hF1, hb] with n hn hbn using hn 0 (hbn (Metric.mem_closedBall_self zero_le_one)) η hη
  · filter_upwards [hj, hGb, hmix, hb] with n hjn hGn hmn hbn x
    have h0 : (0 : Fin q → ℝ) ∈ 𝒰 n := hbn (Metric.mem_closedBall_self zero_le_one)
    refine ⟨⟨fun e => Gη n 0 e x, fun e he => ⟨?_, hGn 0 h0 e (hseg he) x⟩⟩, fun a => ?_⟩
    · have hg : HasFDerivWithinAt (fun e : N => ((0 : Fin q → ℝ), e))
          ((0 : N →L[ℝ] (Fin q → ℝ)).prod (ContinuousLinearMap.id ℝ N)) (segment ℝ R.η₀ η) e :=
        ((hasFDerivAt_const (0 : Fin q → ℝ) e).prodMk (hasFDerivAt_id e)).hasFDerivWithinAt
      have hmp : MapsTo (fun e : N => ((0 : Fin q → ℝ), e)) (segment ℝ R.η₀ η) (𝒰 n ×ˢ H) := fun e he => ⟨h0, hseg he⟩
      refine ((hjn 0 h0 e (hseg he) x).comp e hg hmp).congr_fderiv ?_
      ext v; simp
    · choose! Lm hLm using fun e (he : e ∈ H) => hmn e he x a
      exact ⟨Lm, fun e he => ⟨(hLm e (hseg he)).1.mono hseg, (hLm e (hseg he)).2⟩⟩
  · filter_upwards [h.E, hb, L2Rep.envInt_of_regL4 h.loc.reg] with n hEn hbn hI
    exact ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 one_pos, fun x => ∑ b, R.M n b x,
      Finset.aestronglyMeasurable_fun_sum _ fun b _ => hI.1 b, R.int_sumM n hI, fun u hu => ⟨h.rmeas n u η,
        fun x => ⟨(hEn u (hbn hu) η hη x).1, R.norm_Dr_le (hEn u (hbn hu) η hη) x⟩⟩⟩

end MLEJets.Bridge
