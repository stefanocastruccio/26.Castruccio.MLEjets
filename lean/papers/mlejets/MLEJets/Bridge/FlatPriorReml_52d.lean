import MLEJets.Bridge.P1BvmRemlF2
import GaussianLean.Densities.GaussianAffinity

/-!
# `thm:bvm` (i): a flat prior on the mean coefficients `ξ` gives the restricted (REML) posterior

`supp/remlbvm.tex`, `thm:bvm`: "The same holds with an unknown mean, for the restricted likelihood **or a flat prior on
`ξ`**"; `prop:bvm`: "the posterior based on the restricted likelihood, which is also the marginal posterior under a flat
prior on the mean coefficients". This file proves that identity, which earlier docstrings only asserted.

* `lintegral_exp_quad_shift`: `∫ exp(-½(ξ-c)ᵀG(ξ-c)) dξ = (2π)^{r/2} (det G)^{-1/2}` for `G ≻ 0` (Lebesgue measure on
  `ℝ^r`; from the normalisation of the Gaussian density, `lintegral_mvGaussianPDF`).
* **`lintegral_exp_meanLogLik`** (Gaussian integral over the mean, Harville): for `AᵀM = 0`, `A`, `M` injective,
  `#κ + #ι = #n`,
  `∫ exp ℓ(S, ξ; x) dξ = exp(ℓᴬ(S; x) + ½(log det AᵀA - log det MᵀM)) (2π)^{r/2}`,
  `ℓ` the log-likelihood with mean `Mξ` (`AsymptoticStats.meanLogLik`), `ℓᴬ` the REML one (`remlLogLik`).
  It is finite because `M` has full column rank (`MᵀS⁻¹M ≻ 0`), and the factor in front of `exp ℓᴬ` does not depend on
  `S`.
* `MeanData.flatLik`: the marginal likelihood of the data under the flat prior `dξ` on `ℝ^{r₀}`,
  `∫ φ_{Σₙ(u,η)}(y - Mₙξ) dξ`; **`MeanData.flatLik_eq`**: it equals `cₙ φ_{AᵀΣₙ(u,η)A}(Aᵀy)`,
  `cₙ = (det AᵀA / det MᵀM)^{1/2}` independent of `(u,η)`; finite and positive.
* `MeanData.LFlat`: the log marginal-likelihood ratio under the flat prior; **`MeanData.LFlat_eq_LA`**: it equals the
  REML log-likelihood ratio `LA` everywhere, so the flat-prior marginal posterior `margPost LFlat` **is** the REML
  posterior `margPost LA` (`margPost_LFlat_eq`), and it is the joint posterior of `(u, η, ξ)` under
  `p(u) π_H(dη) dξ`, integrated over `(η, ξ)` (`margPost_LFlat_eq_joint`, Tonelli), up to a factor depending only on
  the data.
* `MeanData.bvmLik_LFlat_iff`: `BvMLik` for the flat-prior posterior is equivalent to `BvMLik` for the REML posterior.
* **`thm_bvm_flat_paper_F2`**: `thm:bvm`, flat prior on `ξ` clause, fixed design, from the paper's assumptions only
  (from `thm_bvm_reml_paper_F2`).

No `sorry`, no `axiom`.
-/

namespace MLEJets.Bridge.FlatPrior52d

open MeasureTheory Matrix Real WithLp GaussianLean.Density
open scoped ENNReal

section Generic

variable {n κ ι : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- `exp(-½ xᵀGx) = (2π)^{r/2} (det G)^{-1/2} φ_{G⁻¹}(x)` for `G ≻ 0`. -/
lemma exp_quad_eq_pdf {G : Matrix ι ι ℝ} (hG : G.PosDef) (x : EuclideanSpace ℝ ι) :
    Real.exp (-(1 / 2) * (x.ofLp ⬝ᵥ G *ᵥ x.ofLp)) =
      ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * G.det ^ (-(1 : ℝ) / 2)) * mvGaussianPDFReal G⁻¹ x := by
  have hd := hG.det_pos
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hd.ne'
  have h2π : 0 < 2 * π := by positivity
  unfold mvGaussianPDFReal
  rw [nonsing_inv_nonsing_inv G hu, det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hd.le]
  have e1 : (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← rpow_add h2π, show (Fintype.card ι : ℝ) / 2 + -(Fintype.card ι : ℝ) / 2 = 0 by ring, rpow_zero]
  have e2 : G.det ^ (-(1 : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos hd _).ne'
  calc Real.exp (-(1 / 2) * (x.ofLp ⬝ᵥ G *ᵥ x.ofLp))
      = ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (G.det ^ (-(1 : ℝ) / 2) * (G.det ^ (-(1 : ℝ) / 2))⁻¹) *
          Real.exp (-(x.ofLp ⬝ᵥ G *ᵥ x.ofLp) / 2) := by
        rw [e1, mul_inv_cancel₀ e2]; ring_nf
    _ = _ := by ring

/-- **Gaussian integral**: `∫ exp(-½(ξ-c)ᵀG(ξ-c)) dξ = (2π)^{r/2} (det G)^{-1/2}` (Lebesgue measure on `ι → ℝ`). -/
theorem lintegral_exp_quad_shift {G : Matrix ι ι ℝ} (hG : G.PosDef) (c : ι → ℝ) :
    ∫⁻ ξ : ι → ℝ, ENNReal.ofReal (Real.exp (-(1 / 2) * ((ξ - c) ⬝ᵥ G *ᵥ (ξ - c)))) =
      ENNReal.ofReal ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * G.det ^ (-(1 : ℝ) / 2)) := by
  have hmeas : Measurable fun ξ : ι → ℝ => ENNReal.ofReal (Real.exp (-(1 / 2) * ((ξ - c) ⬝ᵥ G *ᵥ (ξ - c)))) := by
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    fun_prop
  rw [← (PiLp.volume_preserving_ofLp ι).lintegral_comp hmeas]
  have hK : 0 ≤ (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * G.det ^ (-(1 : ℝ) / 2) := by
    have := hG.det_pos; positivity
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      ENNReal.ofReal (Real.exp (-(1 / 2) * ((x.ofLp - c) ⬝ᵥ G *ᵥ (x.ofLp - c)))) =
        ENNReal.ofReal ((2 * π) ^ ((Fintype.card ι : ℝ) / 2) * G.det ^ (-(1 : ℝ) / 2)) *
          mvGaussianPDF G⁻¹ (x - toLp 2 c) := by
    intro x
    have h := exp_quad_eq_pdf hG (x - toLp 2 c)
    simp only [WithLp.ofLp_sub] at h
    rw [h, ENNReal.ofReal_mul hK, mvGaussianPDF]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sub_right_eq_self (fun x => mvGaussianPDF G⁻¹ x) (toLp 2 c), lintegral_mvGaussianPDF hG.inv,
    mul_one]

/-- **The flat-prior integral of the Gaussian likelihood over the mean** (Gaussian integral and Harville's identity):
for `S ≻ 0`, `AᵀM = 0`, `A`, `M` injective and `#κ + #ι = #n`,
`∫ exp ℓ(S, ξ; x) dξ = exp(ℓᴬ(S; x) + ½(log det AᵀA - log det MᵀM)) (2π)^{r/2}`, with `ℓ = meanLogLik`,
`ℓᴬ = remlLogLik`. Finite since `MᵀS⁻¹M ≻ 0` (`M` of full column rank). -/
theorem lintegral_exp_meanLogLik {S : Matrix n n ℝ} (hS : S.PosDef) {A : Matrix n κ ℝ} {M : Matrix n ι ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ι = Fintype.card n) (x : n → ℝ) :
    ∫⁻ ξ : ι → ℝ, ENNReal.ofReal (Real.exp (AsymptoticStats.meanLogLik S M x ξ)) =
      ENNReal.ofReal (Real.exp (AsymptoticStats.remlLogLik S A x +
        (1 / 2) * (Real.log (Aᵀ * A).det - Real.log (Mᵀ * M).det)) *
          (2 * π) ^ ((Fintype.card ι : ℝ) / 2)) := by
  set G := Mᵀ * S⁻¹ * M with hGdef
  have hG : G.PosDef := AsymptoticStats.posDef_AtSA hS.inv hM
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  have hGs : Gᵀ = G := by
    rw [hGdef, transpose_mul, transpose_mul, transpose_transpose, AsymptoticStats.transpose_inv_of_posDef hS,
      Matrix.mul_assoc]
  set c := G⁻¹ *ᵥ (Mᵀ *ᵥ (S⁻¹ *ᵥ x)) with hc
  set a := -(1 / 2) * Real.log S.det - (1 / 2) * ((Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ * S * A)⁻¹ *ᵥ (Aᵀ *ᵥ x)) with ha
  have hq : ∀ v : n → ℝ, v ⬝ᵥ (A * (Aᵀ * S * A)⁻¹ * Aᵀ) *ᵥ v = (Aᵀ *ᵥ v) ⬝ᵥ (Aᵀ * S * A)⁻¹ *ᵥ (Aᵀ *ᵥ v) := by
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hpt : ∀ ξ : ι → ℝ, AsymptoticStats.meanLogLik S M x ξ = a + -(1 / 2) * ((ξ - c) ⬝ᵥ G *ᵥ (ξ - c)) := by
    intro ξ
    have hGc : G *ᵥ c = Mᵀ *ᵥ (S⁻¹ *ᵥ x) := by
      rw [hc, mulVec_mulVec, mul_nonsing_inv _ hGu, one_mulVec]
    have hw : Mᵀ *ᵥ (S⁻¹ *ᵥ (x - M *ᵥ ξ)) = -(G *ᵥ (ξ - c)) := by
      rw [mulVec_sub G, hGc, mulVec_sub, mulVec_sub, hGdef]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      abel
    have hquad : (-(G *ᵥ (ξ - c))) ⬝ᵥ G⁻¹ *ᵥ (-(G *ᵥ (ξ - c))) = (ξ - c) ⬝ᵥ G *ᵥ (ξ - c) := by
      rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul _ hGu,
        one_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hGs]
    rw [AsymptoticStats.meanLogLik, AsymptoticStats.gls_quad hS hAM hA hM hcard, hw, hquad, hq, ha]
    ring
  simp_rw [hpt, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_quad_shift hG c,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hH := AsymptoticStats.harville_logDet hS hAM hA hM hcard
  have hGd : G.det ^ (-(1 : ℝ) / 2) = Real.exp (-(1 / 2) * Real.log G.det) := by
    rw [Real.rpow_def_of_pos hG.det_pos]; ring_nf
  rw [hGd]
  have : a + -(1 / 2) * Real.log G.det = AsymptoticStats.remlLogLik S A x +
      (1 / 2) * (Real.log (Aᵀ * A).det - Real.log (Mᵀ * M).det) := by
    rw [ha, AsymptoticStats.remlLogLik, hH]; ring
  rw [← Real.exp_add, ← this, Real.exp_add]
  ring

end Generic

end MLEJets.Bridge.FlatPrior52d

namespace MLEJets.MeanE.MeanData

open MeasureTheory Matrix Real WithLp GaussianLean.Density MLEJets.Bridge.FlatPrior52d
open scoped ENNReal

/-! ### The flat-prior marginal likelihood of Gaussian data with an unknown mean -/

section MeanDataFlat

open GaussianLean.Skeleton.LK

variable {m : ℕ → ℕ} {q : ℕ} {N : Type*} {r₀ : ℕ} (D : MeanData m q N r₀)

/-- **The marginal likelihood under the flat prior `dξ`** (Lebesgue measure on `ℝ^{r₀}`): `∫ φ_{Σₙ(u,η)}(y - Mₙξ) dξ`. -/
noncomputable def flatLik (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : ℝ≥0∞ :=
  ∫⁻ ξ : Fin r₀ → ℝ, ENNReal.ofReal (mvGaussianPDFReal (D.C.Sig n u η) (y - D.meanVec n ξ))

/-- The constant `cₙ = (det AₙᵀAₙ / det MₙᵀMₙ)^{1/2}` (it depends on the design only). -/
noncomputable def flatConst (n : ℕ) : ℝ :=
  Real.exp ((1 / 2) * (Real.log ((D.A n)ᵀ * D.A n).det - Real.log ((D.Mx n)ᵀ * D.Mx n).det))

lemma flatConst_pos (n : ℕ) : 0 < D.flatConst n := Real.exp_pos _

/-- `φ_S(x) = (2π)^{-#ι/2} exp(-½ log det S - ½ xᵀS⁻¹x)`. -/
lemma mvGaussianPDFReal_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ ι) :
    mvGaussianPDFReal S x = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-(1 / 2) * Real.log S.det - (1 / 2) * (x.ofLp ⬝ᵥ S⁻¹ *ᵥ x.ofLp)) := by
  have hc : 0 < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by have := Real.pi_pos; positivity
  conv_lhs => rw [← Real.exp_log (mvGaussianPDFReal_pos hS x), log_mvGaussianPDFReal hS]
  conv_rhs => rw [← Real.exp_log hc]
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Flat prior on `ξ` = restricted likelihood** (Gaussian integral over the mean and Harville's identity):
`∫ φ_{Σₙ(u,η)}(y - Mₙξ) dξ = cₙ φ_{AᵀΣₙ(u,η)A}(Aᵀy)`, `cₙ = (det AᵀA / det MᵀM)^{1/2}` independent of `(u,η)`.
In particular the flat-prior marginal likelihood is finite (`M` has full column rank). -/
theorem flatLik_eq (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.flatLik n u η y =
      ENNReal.ofReal (mvGaussianPDFReal (D.contrastCov.Sig n u η) (D.contr n y) * D.flatConst n) := by
  have hS := D.C.Sig_pd n u η
  have hSA := D.contrastCov.Sig_pd n u η
  have hpt : ∀ ξ : Fin r₀ → ℝ, mvGaussianPDFReal (D.C.Sig n u η) (y - D.meanVec n ξ) =
      (2 * π) ^ (-(m n : ℝ) / 2) * Real.exp (AsymptoticStats.meanLogLik (D.C.Sig n u η) (D.Mx n) y.ofLp ξ) := by
    intro ξ
    rw [mvGaussianPDFReal_eq_exp hS, Fintype.card_fin, AsymptoticStats.meanLogLik]
    simp [MeanData.meanVec]
  have h2π : 0 < 2 * π := by positivity
  have hc : 0 ≤ (2 * π) ^ (-(m n : ℝ) / 2) := by positivity
  simp_rw [flatLik, hpt, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_exp_meanLogLik hS (D.AM n) (D.A_inj n) (D.M_inj n) (D.card' n), ← ENNReal.ofReal_mul hc]
  congr 1
  rw [mvGaussianPDFReal_eq_exp hSA, Fintype.card_fin, Fintype.card_fin, flatConst]
  have hk : (D.k n : ℝ) = (m n : ℝ) - r₀ := by
    rw [← D.card n]; push_cast; ring
  have hpow : (2 * π) ^ (-(m n : ℝ) / 2) * (2 * π) ^ ((r₀ : ℝ) / 2) = (2 * π) ^ (-(D.k n : ℝ) / 2) := by
    rw [← rpow_add h2π, hk]; ring_nf
  have hc' : (D.contr n y).ofLp = (D.A n)ᵀ *ᵥ y.ofLp := AsymptoticStats.matCLM_ofLp _ _
  rw [hc', ← hpow, AsymptoticStats.remlLogLik, Real.exp_add]
  simp only [MeanData.contrastCov]
  ring

lemma flatLik_ne_top (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.flatLik n u η y ≠ ∞ := by
  rw [flatLik_eq]; exact ENNReal.ofReal_ne_top

lemma flatLik_toReal (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    (D.flatLik n u η y).toReal = mvGaussianPDFReal (D.contrastCov.Sig n u η) (D.contr n y) * D.flatConst n := by
  rw [flatLik_eq, ENNReal.toReal_ofReal]
  exact (mul_pos (mvGaussianPDFReal_pos (D.contrastCov.Sig_pd n u η) _) (D.flatConst_pos n)).le

lemma flatLik_toReal_pos (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    0 < (D.flatLik n u η y).toReal := by
  rw [flatLik_toReal]
  exact mul_pos (mvGaussianPDFReal_pos (D.contrastCov.Sig_pd n u η) _) (D.flatConst_pos n)

lemma flatLik_ne_zero (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.flatLik n u η y ≠ 0 := fun h => by
  have := D.flatLik_toReal_pos n u η y
  rw [h, ENNReal.toReal_zero] at this
  exact lt_irrefl _ this

/-- **The log marginal-likelihood ratio under the flat prior on `ξ`**, relative to the truth:
`log(∫ φ_{Σₙ(u,η)}(y - Mξ) dξ / ∫ φ_{Σₙ(0,η₀)}(y - Mξ) dξ)`. -/
noncomputable def LFlat (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) : ℝ :=
  Real.log ((D.flatLik n u η y).toReal / (D.flatLik n 0 D.C.η₀ y).toReal)

/-- **The flat-prior log marginal-likelihood ratio is the REML log-likelihood ratio**, everywhere. -/
theorem LFlat_eq_LA : D.LFlat = D.LA := by
  funext n u η y
  rw [LFlat, flatLik_toReal, flatLik_toReal, MeanData.LA, MLEJets.Bridge.CovData.logLik,
    mul_div_mul_right _ _ (D.flatConst_pos n).ne']
  rfl

/-- The flat-prior marginal posterior of the local parameter is the REML posterior (any priors `p`, `π_H`). -/
theorem margPost_LFlat_eq [MeasurableSpace N] (p : ℕ → (Fin q → ℝ) → ℝ) (πH : Measure N) :
    margPost D.LFlat p πH = margPost D.LA p πH := by
  rw [LFlat_eq_LA]

/-- **The flat-prior marginal posterior is the posterior of `(u, η, ξ)` under `p(u) π_H(dη) dξ`, integrated over
`(η, ξ)`**: `margPost LFlat p π_H = p(u) ∫∫ φ_{Σₙ(u,η)}(y - Mξ) dξ π_H(dη) / ∫ φ_{Σₙ(0,η₀)}(y - Mξ) dξ`, the
denominator depending on the data only (it cancels on normalising). -/
theorem margPost_LFlat_eq_joint [MeasurableSpace N] (p : ℕ → (Fin q → ℝ) → ℝ) (πH : Measure N) (n : ℕ)
    (u : Fin q → ℝ) (y : EuclideanSpace ℝ (Fin (m n))) :
    margPost D.LFlat p πH n u y = p n u *
      ((∫⁻ η, (∫⁻ ξ : Fin r₀ → ℝ, ENNReal.ofReal (mvGaussianPDFReal (D.C.Sig n u η) (y - D.meanVec n ξ))) ∂πH).toReal /
        (D.flatLik n 0 D.C.η₀ y).toReal) := by
  simp only [margPost]
  congr 1
  have hpt : ∀ η, ENNReal.ofReal (Real.exp (D.LFlat n u η y)) =
      D.flatLik n u η y * (D.flatLik n 0 D.C.η₀ y)⁻¹ := by
    intro η
    rw [LFlat, Real.exp_log (div_pos (D.flatLik_toReal_pos n u η y) (D.flatLik_toReal_pos n 0 D.C.η₀ y)),
      ENNReal.ofReal_div_of_pos (D.flatLik_toReal_pos n 0 D.C.η₀ y), ENNReal.ofReal_toReal (D.flatLik_ne_top _ _ _ _),
      ENNReal.ofReal_toReal (D.flatLik_ne_top _ _ _ _), div_eq_mul_inv]
  simp_rw [hpt]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (D.flatLik_ne_zero _ _ _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv]
  rfl

/-- `BvMLik` for the flat-prior marginal posterior is `BvMLik` for the REML posterior. -/
theorem bvmLik_LFlat_iff [MeasurableSpace N] (P : ∀ n, Measure (EuclideanSpace ℝ (Fin (m n))))
    (Z : ∀ n, EuclideanSpace ℝ (Fin (m n)) → (Fin q → ℝ)) (Γ : ℕ → Matrix (Fin q) (Fin q) ℝ)
    (U : ℕ → Set (Fin q → ℝ)) (H₁ : Set N) :
    BvMLik P D.LFlat Z Γ U H₁ ↔ BvMLik P D.LA Z Γ U H₁ := by
  rw [LFlat_eq_LA]

end MeanDataFlat

end MLEJets.MeanE.MeanData

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Real GaussianLean GaussianLean.Skeleton.LK Matrix
open ProbabilityTheory MLEJets.MeanE

set_option linter.unusedSectionVars false

/-! ### `thm:bvm`, flat prior on `ξ`, from the paper's assumptions -/

section BvmFlatF2

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {d : ℕ}
  [Nontrivial (EuclideanSpace ℝ (Fin d))] (P : P1ScoreLocal' q N d) {R : ℝ} (hR : 0 < R) {K : ℕ → ℕ}
  {x : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)} (hx : ∀ n, Function.Injective (x n))
  {Dset : Set (EuclideanSpace ℝ (Fin d))} {Θ : Set (Fin q → ℝ)} (hΘc : IsCompact Θ) (hΘcv : Convex ℝ Θ)
  (hΘU : Θ ⊆ P.U) (hΘ : Θ ∈ 𝓝 P.θ0)

local notation "Pe" => P1ScoreLocal.RetData.extend
  (P1ScoreLocal.retΘ (P1ScoreLocal'.toLocal P) hΘc hΘcv hΘU (mem_of_mem_nhds hΘ)) R hR

local notation "𝓜" => P1ScoreFamily.model (Pe) K x hx Θ Dset (P1ScoreFamily.fieldO (Pe) K x hx Dset)
  (P1ScoreFamily.trG (Pe) K x hx) (P1ScoreFamily.klG (Pe) K x hx) (P1ScoreFamily.klM' (Pe) K x hx)

/-- **`thm:bvm`, "flat prior on `ξ`" clause, fixed design, from the paper's assumptions only** (hypotheses those of
`thm_bvm_reml_paper_F2`): for every `ξ` and nuisance prior a point mass at `η* ∈ H` or any probability on `H`, the
marginal posterior of `Δₙ⁻¹(ϑ-ϑ₀)` under the prior `p(u) π_H(dη) dξ` (flat, improper prior on the mean coefficients,
integrated out: `MeanData.LFlat`, `MeanData.margPost_LFlat_eq_joint`) is asymptotically `N(Γₙ⁻¹Zₙ(η₀)(y - Mξ), Γₙ⁻¹)`
in total variation in `Pξ`-probability, with posterior mean `Γₙ⁻¹Zₙ + o_P(1)` (`BvMLik`). Proof: the flat-prior
marginal likelihood is a design constant times the restricted likelihood (`MeanData.LFlat_eq_LA`). -/
theorem thm_bvm_flat_paper_F2 (hC2 : P.ScoreC2) (hD : Bornology.IsBounded Dset) (hxD : ∀ n j, x n j ∈ Dset)
    (hK : ∀ n, 1 ≤ K n) (hKt : Tendsto K atTop atTop) (hγd : ∀ a, 2 * P.γ a ≤ d) [FiniteDimensional ℝ N]
    [MeasurableSpace N] [BorelSpace N] (hinfo : InfoAss (𝓜))
    {r₀ : ℕ} (D : MeanData K q N r₀)
    (hDC : D.C = ((Pe).cov K x (𝓜).Δ).toCovData hx (fun _ _ _ _ => Real.exp_pos _) ((Pe).DrE (𝓜).Δ))
    {H : Set N} (hid : IdentAss (𝓜) H) (hH : H ⊆ P.H') (hHR : H ⊆ Metric.ball P.η0 R)
    {ηs : N} (hηs : ηs ∈ H) :
    ∀ H₁ ∈ ({{ηs}, H} : Set (Set N)), ∀ ξ : Fin r₀ → ℝ,
      BvMLik (fun n => D.meanExt.Pξ n ξ) D.LFlat
        (fun n ω => (𝓜).E.Z n (𝓜).E.η₀ (D.meanExt.noise n ξ ω)) (fun n => (𝓜).E.Γ n (𝓜).E.η₀) (𝓜).Uθ H₁ := by
  intro H₁ hH₁ ξ
  rw [D.bvmLik_LFlat_iff]
  exact thm_bvm_reml_paper_F2 P hR hx hΘc hΘcv hΘU hΘ hC2 hD hxD hK hKt hγd hinfo D hDC hid hH hHR hηs H₁ hH₁ ξ

end BvmFlatF2

end MLEJets.Bridge
