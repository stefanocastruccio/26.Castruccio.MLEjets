import MLEJets.Bridge.IdentifyExper
import AsymptoticStats.ContrastTraces
import AsymptoticStats.Profile
import AsymptoticStats.QuadFormCLT
import GaussianLean.Traces.TraceRepresentation

/-!
# `lem:remlfin` for Gaussian covariance data: REML information and score versus the full ones

`lem:remlfin` of `source/tool_lik.tex` (proof of `thm:lk-main`(e), `sec:lk-proofe`): passing from the data `y` (`m`
coordinates) to `k = m - r₀` contrasts `Aᵀy` removes a rank-`r₀` piece of the projection, so traces change by
`O(r₀)` times products of operator norms of the whitened derivatives `Dₐ = Σ^{-1/2} Σ'ₐ Σ^{-1/2}`. Here `Σ^{-1/2}` is
any factor: `Σ = BᵀB`, `Dₐ = B⁻ᵀ Σ'ₐ B⁻¹` (the operator norm does not depend on the choice of `B`).

## Main results

* the matrix lemmas (`posSemidef_of_opNorm_le`, `opNorm_proj_le_one`, `abs_trace_sub_proj_le`, `trace_inv_whiten`,
  `trace_contrast_whiten`, …, `convP_quadForm_sub_cov`) are general and live in `AsymptoticStats.ContrastTraces`;
* `abs_contrInfo_sub_le`: `|Γᴬₐᵦ - Γₐᵦ| ≤ r₀ ‖Dₐ‖‖Dᵦ‖` (`lem:remlfin` with `S = Σ'ₐ`, `S' = Σ'ᵦ`);
* `RemlOpCond`: the matrix condition `‖Dₐ‖_op ≤ εₙ → 0` ((F2) of the paper, in matrix form);
* `contrInfo_sub_tendsto`: `Γᴬₙ - Γₙ → 0` under `RemlOpCond`;
* `convP_contrScore_sub`: `Zᴬₙ(Aᵀy) - Zₙ(y) = o_P(1)` under `N(0, Σₙ)` and `RemlOpCond` (a centred Gaussian quadratic
  form of variance `½ tr(N²) ≤ 2 r₀ εₙ²`, Chebyshev);
* `contrInfo_isSymm`.

No `sorry`, no `axiom`.
-/

namespace MLEJets.RemlFin

open Matrix MeasureTheory Filter Topology GaussianLean ProbabilityTheory
open scoped Matrix.Norms.L2Operator
open AsymptoticStats.Contrast

set_option linter.unusedSectionVars false

section Cov

open MLEJets.Bridge

variable {m k : ℕ → ℕ} {q : ℕ} {N : Type*}

/-- **REML (contrast) information** `Γᴬₙ(η)ₐᵦ = ½ tr(G AᵀΣ'ₐA G AᵀΣ'ᵦA)`, `G = (AᵀΣₙ(0,η)A)⁻¹` (the information of the
contrast data `Aᵀy`; definitionally that of `MLEJets.MeanE.MeanData.contrastCov`). -/
noncomputable def contrInfo (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (n : ℕ) (η : N) :
    Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun a b => (((A n)ᵀ * C.Sig n 0 η * A n)⁻¹ * ((A n)ᵀ * C.dSig n η a * A n) *
    ((A n)ᵀ * C.Sig n 0 η * A n)⁻¹ * ((A n)ᵀ * C.dSig n η b * A n)).trace / 2

/-- **REML (contrast) score** of the data `y` (through its contrasts `w = Aᵀy`):
`Zᴬₙ(η)(y)ₐ = ½(wᵀ G AᵀΣ'ₐA G w - tr(G AᵀΣ'ₐA))` (definitionally that of `MeanData.contrastCov` at `w`). -/
noncomputable def contrScore (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (n : ℕ) (η : N)
    (y : EuclideanSpace ℝ (Fin (m n))) : Fin q → ℝ := fun a =>
  (quadForm (((A n)ᵀ * C.Sig n 0 η * A n)⁻¹ * ((A n)ᵀ * C.dSig n η a * A n) * ((A n)ᵀ * C.Sig n 0 η * A n)⁻¹)
    (AsymptoticStats.matCLM (A n)ᵀ y) -
    (((A n)ᵀ * C.Sig n 0 η * A n)⁻¹ * ((A n)ᵀ * C.dSig n η a * A n)).trace) / 2

/-- **The matrix condition of `lem:remlfin`** ((F2) in matrix form, `σ(∂_{u_a}R) → 0`): eventually there is a factor
`Σₙ(0,η₀) = BᵀB` (e.g. `B = Σ^{1/2}`) with whitened derivatives `‖B⁻ᵀ Σ'ₐ B⁻¹‖_op ≤ εₙ` for all `a`, `εₙ → 0`. -/
def RemlOpCond (C : CovData m q N) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∃ B : Matrix (Fin (m n)) (Fin (m n)) ℝ,
    IsUnit B.det ∧ C.Sig n 0 C.η₀ = Bᵀ * B ∧ ∀ a, ‖whiten B (C.dSig n C.η₀ a)‖ ≤ ε n

lemma isUnit_gram (C : CovData m q N) {A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ}
    (hA : ∀ n, Function.Injective (A n).mulVec) (n : ℕ) (η : N) :
    IsUnit ((A n)ᵀ * C.Sig n 0 η * A n).det :=
  isUnit_iff_ne_zero.2 (AsymptoticStats.posDef_AtSA (C.Sig_pd n 0 η) (hA n)).det_pos.ne'

/-- `Γᴬ` is symmetric. -/
lemma contrInfo_isSymm (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (n : ℕ) (η : N) :
    (contrInfo C A n η).IsSymm :=
  Matrix.IsSymm.ext fun a b => by
    simp only [contrInfo, of_apply]
    rw [show ∀ G X Y : Matrix (Fin (k n)) (Fin (k n)) ℝ, (G * X * G * Y).trace = (G * Y * G * X).trace from
      fun G X Y => by
        rw [show G * X * G * Y = (G * X) * (G * Y) by simp only [Matrix.mul_assoc], trace_mul_comm]
        simp only [Matrix.mul_assoc]]

/-- **`lem:remlfin` for the information**: `|Γᴬₙₐᵦ - Γₙₐᵦ| ≤ r₀ ‖Dₐ‖‖Dᵦ‖` for any factor `Σₙ(0,η) = BᵀB`,
`r₀ = mₙ - kₙ`. -/
theorem abs_contrInfo_sub_le (C : CovData m q N) {A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ} {r₀ : ℕ}
    (hA : ∀ n, Function.Injective (A n).mulVec) (hk : ∀ n, k n + r₀ = m n) (n : ℕ) (η : N)
    {B : Matrix (Fin (m n)) (Fin (m n)) ℝ} (hB : IsUnit B.det) (hS : C.Sig n 0 η = Bᵀ * B) (a b : Fin q) :
    |contrInfo C A n η a b - C.info n η a b| ≤
      r₀ * (‖whiten B (C.dSig n η a)‖ * ‖whiten B (C.dSig n η b)‖) := by
  have h := abs_trace_contrast_sub_le (A := A n) hB hS (isUnit_gram C hA n η) (C.dSig n η a) (C.dSig n η b)
  have hr : ((m n : ℕ) : ℝ) - (k n : ℕ) = r₀ := by
    rw [← hk n]; push_cast; ring
  rw [hr] at h
  simp only [contrInfo, CovData.info, of_apply]
  rw [← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
  linarith

/-- **`Γᴬₙ - Γₙ → 0`** under the matrix condition `RemlOpCond` (`lem:remlfin` and (F2)). -/
theorem contrInfo_sub_tendsto (C : CovData m q N) {A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ} {r₀ : ℕ}
    (hA : ∀ n, Function.Injective (A n).mulVec) (hk : ∀ n, k n + r₀ = m n) (hop : RemlOpCond C) (a b : Fin q) :
    Tendsto (fun n => contrInfo C A n C.η₀ a b - C.info n C.η₀ a b) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hev⟩ := hop
  have hlim : Tendsto (fun n => (r₀ : ℝ) * (ε n * ε n)) atTop (𝓝 0) := by
    simpa using (hε.mul hε).const_mul (r₀ : ℝ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hev] with n ⟨B, hB, hS, hD⟩
  rw [Real.norm_eq_abs]
  refine (abs_contrInfo_sub_le C hA hk n C.η₀ hB hS a b).trans ?_
  gcongr
  · exact (norm_nonneg _).trans (hD a)
  · exact hD a
  · exact hD b

/-- The score difference matrix `Kₐ = A G AᵀΣ'ₐA G Aᵀ - Σ⁻¹Σ'ₐΣ⁻¹`. -/
noncomputable def scoreMat (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (n : ℕ) (η : N)
    (a : Fin q) : Matrix (Fin (m n)) (Fin (m n)) ℝ :=
  A n * ((A n)ᵀ * C.Sig n 0 η * A n)⁻¹ * ((A n)ᵀ * C.dSig n η a * A n) * ((A n)ᵀ * C.Sig n 0 η * A n)⁻¹ *
    (A n)ᵀ - (C.Sig n 0 η)⁻¹ * C.dSig n η a * (C.Sig n 0 η)⁻¹

lemma scoreMat_transpose (C : CovData m q N) (A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ) (n : ℕ) (η : N)
    (a : Fin q) : (scoreMat C A n η a)ᵀ = scoreMat C A n η a := by
  have hSt : (C.Sig n 0 η)ᵀ = C.Sig n 0 η := by
    simpa [conjTranspose_eq_transpose_of_trivial] using (C.Sig_pd n 0 η).1.eq
  have hG : (((A n)ᵀ * (C.Sig n 0 η * A n))⁻¹)ᵀ = ((A n)ᵀ * (C.Sig n 0 η * A n))⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hSt, Matrix.mul_assoc]
  have hi : ((C.Sig n 0 η)⁻¹)ᵀ = (C.Sig n 0 η)⁻¹ := by rw [transpose_nonsing_inv, hSt]
  simp only [scoreMat, transpose_sub, transpose_mul, transpose_transpose, hG, hi, C.dSig_symm, Matrix.mul_assoc]

/-- The contrast score minus the full score is a centred quadratic form:
`Zᴬₐ(y) - Zₐ(y) = ½(yᵀKₐy - tr(KₐΣ))`. -/
lemma contrScore_sub_score (C : CovData m q N) {A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ}
    (hA : ∀ n, Function.Injective (A n).mulVec) (n : ℕ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) (a : Fin q) :
    contrScore C A n η y a - C.score n η y a =
      (quadForm (scoreMat C A n η a) y - (scoreMat C A n η a * C.Sig n 0 η).trace) / 2 := by
  simp only [contrScore, CovData.score, scoreMat]
  set Sg := C.Sig n 0 η
  set G := ((A n)ᵀ * Sg * A n)⁻¹
  set X := (A n)ᵀ * C.dSig n η a * A n
  have hGi : G * ((A n)ᵀ * Sg * A n) = 1 := nonsing_inv_mul _ (isUnit_gram C hA n η)
  have hSi : Sg⁻¹ * Sg = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (C.Sig_pd n 0 η).det_pos.ne')
  have hq : quadForm (G * X * G) (AsymptoticStats.matCLM (A n)ᵀ y) =
      quadForm (A n * G * X * G * (A n)ᵀ) y := by
    rw [show A n * G * X * G * (A n)ᵀ = A n * (G * X * G) * (A n)ᵀ by simp only [Matrix.mul_assoc]]
    simp only [quadForm, AsymptoticStats.matCLM_ofLp]
    conv_rhs => rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have ht1 : (A n * G * X * G * (A n)ᵀ * Sg).trace = (G * X).trace := by
    rw [show A n * G * X * G * (A n)ᵀ * Sg = A n * (G * X * G * (A n)ᵀ * Sg) by simp only [Matrix.mul_assoc],
      trace_mul_comm, show G * X * G * (A n)ᵀ * Sg * A n = G * X * (G * ((A n)ᵀ * Sg * A n)) by
        simp only [Matrix.mul_assoc], hGi, Matrix.mul_one]
  have ht2 : (Sg⁻¹ * C.dSig n η a * Sg⁻¹ * Sg).trace = (Sg⁻¹ * C.dSig n η a).trace := by
    rw [Matrix.mul_assoc, hSi, Matrix.mul_one]
  have hqs : ∀ (M₁ M₂ : Matrix (Fin (m n)) (Fin (m n)) ℝ), quadForm (M₁ - M₂) y = quadForm M₁ y - quadForm M₂ y :=
    fun M₁ M₂ => by simp only [quadForm, sub_mulVec, dotProduct_sub]
  rw [hq, Matrix.sub_mul, trace_sub, ht1, ht2, hqs]
  ring

/-- **`lem:remlfin` for the score**: under `N(0, Σₙ(0,η₀))` and the matrix condition `RemlOpCond`,
`Zᴬₙ(y) - Zₙ(y) = o_P(1)` (a centred Gaussian quadratic form of variance `½ tr(KΣKΣ) ≤ 2 r₀ εₙ²`). -/
theorem convP_contrScore_sub (C : CovData m q N) {A : ∀ n, Matrix (Fin (m n)) (Fin (k n)) ℝ} {r₀ : ℕ}
    (hA : ∀ n, Function.Injective (A n).mulVec) (hk : ∀ n, k n + r₀ = m n) (hop : RemlOpCond C) :
    AsymptoticStats.ConvP (fun n => multivariateGaussian 0 (C.Sig n 0 C.η₀))
      (fun n y => ‖contrScore C A n C.η₀ y - C.score n C.η₀ y‖) := by
  obtain ⟨ε, hε, hev⟩ := hop
  refine AsymptoticStats.convP_norm_iff.2 fun a => ?_
  have hlim : Tendsto (fun n => 4 * ε n ^ 2 * (r₀ : ℝ)) atTop (𝓝 0) := by
    simpa using ((hε.pow 2).const_mul 4).mul_const (r₀ : ℝ)
  have htr : Tendsto (fun n => (scoreMat C A n C.η₀ a * C.Sig n 0 C.η₀ * scoreMat C A n C.η₀ a *
      C.Sig n 0 C.η₀).trace) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hev] with n ⟨B, hB, hS, hD⟩
    rw [Real.norm_eq_abs]
    have h := abs_trace_scoreMat_le (A := A n) hB hS (isUnit_gram C hA n C.η₀) (C.dSig n C.η₀ a)
    have hr : ((m n : ℕ) : ℝ) - (k n : ℕ) = r₀ := by
      rw [← hk n]; push_cast; ring
    rw [hr] at h
    refine h.trans ?_
    gcongr
    exact hD a
  have h := (convP_quadForm_sub_cov (fun n => (C.Sig_pd n 0 C.η₀).posSemidef)
    (fun n => scoreMat_transpose C A n C.η₀ a) htr).const_mul (1 / 2)
  refine h.of_abs_le fun n y => le_of_eq ?_
  simp only [Pi.sub_apply]
  rw [contrScore_sub_score C hA]
  ring_nf

end Cov

end MLEJets.RemlFin
