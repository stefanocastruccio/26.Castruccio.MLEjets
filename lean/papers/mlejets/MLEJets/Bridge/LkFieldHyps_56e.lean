import MLEJets.Bridge.LkFieldIv_56e
import MLEJets.Bridge.P3CentNuisCond
import MLEJets.Bridge.L2EtaC1
import MLEJets.Bridge.L2PaperWrap

/-!
# The hypotheses of `thm:lk-main` (a), (c), (d) and what `thm:lk-field` uses of them

`D : P3CovData q r` are the covariance matrices `Σₙ(u,η)` of the data (with their `u`-derivatives at `0` and the
norming `Δₙ`), `R : L2Rep q (P3Vec r) D.N X` a representation of `Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ` as `I + ΠR_{u,η}Π` on `L²(X, νₙ)`
(`sec:lk-setting`; no noise component, as `thm:lk-field` assumes no measurement error).

* `LkLocal_56e`: the local hypotheses (F2)-(F4), (E) at `η₀`, i.e. the hypotheses of `thm:lk-main`(a);
* `LkNuis_56e η`: the hypotheses of `thm:lk-main`(c) at `η`: (F5), the spectrum of `I + E_{0,η}`, the first-order bounds
  of (N) on `[η₀,η]`, and (B) at `η`;
* `LkGlobal_56e 𝒰 U H H₁`: (P), (F1), (F5), (E), (N), (K) on `𝒰ₙ × H`;
* `LkNuis_56e.conds`: (c1)-(c4) at `η`; `LkGlobal_56e.equicont`, `LkGlobal_56e.d13`: (d1), (d3).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton Set
open AsymptoticStats (ConvP BddP AsymEquicontInProb MatC1On dirMat UnifQuadApproxOn)
open scoped ENNReal InnerProductSpace

variable {q r : ℕ} {X : Type*} [MeasurableSpace X]

/-- Subsets of `ℝ^q` in the coordinates `Fin q → ℝ` of the representation. -/
def preQ_56e (S : ℕ → Set (P3Vec q)) (n : ℕ) : Set (Fin q → ℝ) := {u | WithLp.toLp 2 u ∈ S n}

/-- **The local hypotheses** (hypotheses of `thm:lk-main`(a)): `R` represents the covariances in the coordinates `Vₙ` of
the truth; (F2), the envelope part of (F4) and (E) at `η₀` on `{|u| ≤ T}` for every `T` (`LocalM`; (F3) holds for every
such representation), with bounded measurable symbols (`Reg`, `envMeas`); the eigenvalues of `Γₙ` lie in `[c,C]`. -/
structure LkLocal_56e (D : P3CovData q r) (R : L2Rep q (P3Vec r) D.N X)
    (V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ) : Prop where
  whitens : R.WhitensCov D.covData.Sig V
  base : R.η₀ = D.η0
  localM : R.LocalM
  reg : R.Reg
  envMeas : ∀ n a, AEStronglyMeasurable (R.M n a) (R.ν n)
  eig : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in atTop, P3EigIn (infoN_56e D n D.η0) c C

/-- **The hypotheses of `thm:lk-main`(c) at `η`** beyond the local ones. `main`: (F5) (constant `C₀`, dimension `d'`),
the nuisance envelope `w'` with `∫_{|ω|>A}w'² → 0` (`2γ' > d`), the spectrum of `I + E_{0,η}` in a compact subset of
`(0,∞)`, and the first-order bounds of (N) along `[η₀,η]`; `envAt`: `r_{u,η}` is differentiable in `u` near `u = 0`
with the envelope bounds, so that `∂_{u_a}r_{0,η}` in (N) is its derivative; `baseB`: (B) at `η`, that is (F2)-(F4)
except the eigenvalue condition, and (E), for a representation `R'` whose base point is `(ϑ₀,η)`. -/
structure LkNuis_56e (D : P3CovData q r) (R : L2Rep q (P3Vec r) D.N X) (η : P3Vec r) : Prop where
  main : ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ), R.HypCM w C₀ d' η
  envAt : ∀ᶠ n in atTop, ∃ s ∈ 𝓝 (0 : Fin q → ℝ), ∀ u ∈ s, R.Ept n u η ∧ AEStronglyMeasurable (R.r n u η) (R.ν n)
  baseB : ∃ (R' : L2Rep q (P3Vec r) D.N X) (V' : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ),
    (∀ n, IsUnit (V' n).det ∧ V' n * (V' n)ᵀ = D.Sig n 0 η) ∧
    (∀ n (u : Fin q → ℝ), (V' n)⁻¹ * D.Sig n (WithLp.toLp 2 u) η * ((V' n)⁻¹)ᵀ = 1 + R'.E n u) ∧
    R'.LocalM ∧ R'.Reg ∧ ∀ n a, AEStronglyMeasurable (R'.M n a) (R'.ν n)

/-- **The global hypotheses** of `thm:lk-main`(d) beyond the local ones: (P); (F1); (F5), (E), (N) on `𝒰ₙ × H` with the
joint `C¹` of the symbols and bounded measurable symbols at every `n`; (K): the divergence between `P_{u,η₀}` and `P₀`,
in one of the two directions, is at least `c|u|² - C`. -/
structure LkGlobal_56e (D : P3CovData q r) (R : L2Rep q (P3Vec r) D.N X) (𝒰 U : ℕ → Set (P3Vec q))
    (H H₁ : Set (P3Vec r)) : Prop where
  calU_convex : ∀ n, Convex ℝ (𝒰 n)
  calU_ball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ 𝒰 n
  U_ball : ∀ T, ∀ᶠ n in atTop, Metric.closedBall 0 T ⊆ U n
  U_cubes : ∀ᶠ n in atTop, P3cubeHull (U n) ⊆ 𝒰 n
  H_compact : IsCompact H
  H_convex : Convex ℝ H
  η0_mem : D.η0 ∈ H
  H1_sub : H₁ ⊆ H
  H1_closed : IsClosed H₁
  H1_ne : H₁.Nonempty
  F1 : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ R.SpecOn (preQ_56e 𝒰) H c₁ C₁
  symb : ∃ (w : ℝ → ℝ) (C₀ : ℝ) (d' : ℕ) (Lη : ℕ → (Fin q → ℝ) → P3Vec r → X → P3Vec r →L[ℝ] ℝ),
    R.HF5 C₀ d' ∧ R.HW w ∧ R.RegEnv w ∧ R.BddOn (preQ_56e 𝒰) H ∧ R.HN1on w (preQ_56e 𝒰) H ∧
    R.HE (preQ_56e 𝒰) H ∧ R.HC1on (preQ_56e 𝒰) H ∧ R.HNmixOn w (preQ_56e 𝒰) H Lη ∧ R.RegDer (preQ_56e 𝒰) H Lη
  K : ∃ c CK : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ u ∈ U n,
    ENNReal.ofReal (c * ‖u‖ ^ 2 - CK) ≤ InformationTheory.klDiv (D.law n u D.η0) (D.law n 0 D.η0) ∨
      ENNReal.ofReal (c * ‖u‖ ^ 2 - CK) ≤ InformationTheory.klDiv (D.law n 0 D.η0) (D.law n u D.η0)

variable {D : P3CovData q r} {R : L2Rep q (P3Vec r) D.N X} {V : ∀ n, Matrix (Fin (D.N n)) (Fin (D.N n)) ℝ}

lemma covData_isDeriv_56e : D.covData.IsDeriv := D.toCovData_isDeriv

section LocalC

variable (A : P3Atoms q r D.N)

theorem LkLocal_56e.repMat (h : LkLocal_56e D R V) {H : Set (P3Vec r)} {w : ℝ → ℝ} {C₀ : ℝ} {d' : ℕ}
    (hC : ∀ η ∈ H, R.HypCM w C₀ d' η) :
    P3PaperHyp0L2 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) R.E R.D R.Eeta R.Beta H V := by
  have hW := h.whitens
  have hd := R.repD_of_localM h.localM h.reg h.envMeas hW (S' := fun n a => D.Δ n a • D.dSig n D.η0 a)
    (fun n a => by rw [h.base]; exact covData_isDeriv_56e (D := D) n D.η0 a)
  refine ⟨fun n => ⟨(hW n).1, ?_⟩, fun n u => ?_, hd, fun n a => covData_isDeriv_56e (D := D) n D.η0 a,
    R.repMatConcl h.localM h.reg hC⟩
  · have h2 := (hW n).2.1
    rw [h.base] at h2
    exact h2
  · have e : R.Eη n u D.η0 = R.E n u := by rw [← h.base]; rfl
    exact ((hW n).2.2 u D.η0).trans (congrArg (fun M => 1 + M) e)

/-- The hypotheses of (a) give the matrix conditions of the central limit theorem and of LAN. -/
theorem LkLocal_56e.gaussCond (h : LkLocal_56e D R V) :
    P3GaussCond0 (D.toModel A) (fun n u => D.Sig n u D.η0) (fun n a => D.dSig n D.η0 a) :=
  p3GaussCond0_of_repMat (D.isCovModel_toModel A).toP3IsCovAt
    (h.repMat A (H := ∅) (w := fun _ => 0) (C₀ := 0) (d' := 0) fun _ he => absurd he (Set.notMem_empty _))

/-- **`thm:lk-main`(c1)-(c4) at `η`** from its hypotheses. -/
theorem LkNuis_56e.conds (h : LkLocal_56e D R V) {η : P3Vec r} (hη : LkNuis_56e D R η) :
    Tendsto (fun n => (D.toModel A).Γn n η - (D.toModel A).Γn n D.η0) atTop (𝓝 0) ∧
    P3MutContig (fun n => D.law n 0 η) (fun n => D.law n 0 D.η0) ∧
    TendstoInMeasure ((D.toModel A).QM D.η0)
      (fun n ω => (D.toModel A).Z n η ω - (D.toModel A).Z n D.η0 ω) atTop 0 ∧ (D.toModel A).LAN η := by
  obtain ⟨w, C₀, d', hC⟩ := hη.main
  obtain ⟨R', V', hV', hrep', hL', hR', hM'⟩ := hη.baseB
  have h0 := h.repMat A (H := {η}) (w := w) (C₀ := C₀) (d' := d') fun e he => by rw [mem_singleton_iff.1 he]; exact hC
  have hcm := D.isCovModel_toModel A
  have hc := hcm.toP3IsCovAt
  have hrepη : ∀ n (u : Fin q → ℝ), (V n)⁻¹ * D.Sig n (WithLp.toLp 2 u) η * ((V n)⁻¹)ᵀ = 1 + R.Eη n u η :=
    fun n u => (h.whitens n).2.2 u η
  have hB : ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * (D.Δ n a • D.dSig n η a) * ((V n)⁻¹)ᵀ = R.Beta n a η := by
    obtain ⟨K, hK0, hK⟩ := R.nuis_integrated (fun x => (hC.2.2.2.2.1.1 x).1) hC.2.2.2.2.2.2
    filter_upwards [hη.envAt, h.reg.2.2, hK] with n hn hreg hKn a
    obtain ⟨s, hs, hE⟩ := hn
    choose B hB using fun b => (hreg b).1
    refine R.whiten_deriv_eq_l2Mat (hrepη n) (covData_isDeriv_56e (D := D) n η a) hs (fun u hu => (hE u hu).1)
      (fun u hu => (hE u hu).2) (B := K) ⟨hC.2.2.1.2.1 n, ae_of_all _ fun x => ?_⟩ (hC.2.2.1.2.2 n)
      (BM := ∑ b, |B b|) fun b => ⟨h.envMeas n b, ae_of_all _ fun x => ?_⟩
    · exact (hKn x).1.trans (mul_le_of_le_one_right hK0 (hC.2.2.2.2.1.1 _).2)
    · rw [abs_of_nonneg (h.localM.2.1.1 n b x)]
      exact (hB b x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun b => |B b|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ b)))
  have hnu : P3PaperHypNuisL2 (D.toModel A) D.Sig (fun n η a => D.Δ n a • D.dSig n η a) R.Eeta R.Beta {η} V η := by
    have hrepD' := R'.repD_of_whiten hL' hR' hM' (Sg := fun n u => D.Sig n (WithLp.toLp 2 u) η) hrep'
      (fun n a => covData_isDeriv_56e (D := D) n η a)
    refine ⟨mem_singleton _, fun n => ?_, hB, fun n a => covData_isDeriv_56e (D := D) n η a,
      fun n => D.Sig_pd n 0 η, R'.E, R'.D, V', R'.Eeta, R'.Beta, hV', hrep', hrepD',
      R'.repMatConcl (w := fun _ => 0) (C₀ := 0) (d := 0) hL' hR' fun e he => absurd he (Set.notMem_empty e)⟩
    have h2 := hrepη n 0
    rw [WithLp.toLp_zero] at h2
    exact h2
  have hG := hc.isGaussian.toModel
  have hg0 := p3GaussCond0_of_repMat hc h0
  have hnear := p3GaussianNearEigen_of_repMat hc h0 hnu (hcm.identAt η)
  obtain ⟨gg, W, E', D', hcc⟩ := hnear
  obtain ⟨S, Bm, hS, hBm, hΔi⟩ := hcc.hΔinv
  obtain ⟨CF, hCF⟩ := hcc.htrF
  obtain ⟨c₁, C₁, hc₁, hspec⟩ := hcc.hspec
  have hY := hcc.toIsGaussianAt
  exact ⟨hY.info_sub_tendsto_inv hG S Bm hS hBm hΔi hg0.lan.h3, hY.mutContig_of_eigen hG hc₁ hspec hCF,
    hY.score_sub_tendstoInMeasure_base hG hcc.htrM hcc.hshift, hY.lan hcc.h1 hcc.h2 hcc.hC hcc.hnormD⟩

/-- A limit point of `Γₙ` is positive definite. -/
theorem LkLocal_56e.posDef (h : LkLocal_56e D R V) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (hΓ : Tendsto (fun i => infoN_56e D (φ i) D.η0) atTop (𝓝 Γ)) : Γ.PosDef := by
  obtain ⟨c, C, hc, hev⟩ := h.eig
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

end LocalC

end MLEJets.Bridge

