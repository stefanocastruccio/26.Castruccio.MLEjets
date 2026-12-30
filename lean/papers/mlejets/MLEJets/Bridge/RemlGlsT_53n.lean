import MLEJets.Bridge.MeanDprL2
import MLEJets.Bridge.ContrNuisRem51y
import GaussianLean.Traces.LoewnerHS
import GaussianLean.Matrices.L2CompressionUnbdd
import AsymptoticStats.ContrastTraces

/-!
# the GLS quadratic form `T` of the REML/full decomposition, pointwise and in probability

The contrast (REML) log-likelihood differs from the full Gaussian log-likelihood by the profile correction
(`Dpr`) and by **half the GLS quadratic form** `T(S,y) = wᵀ(MᵀS⁻¹M)⁻¹w`, `w = MᵀS⁻¹y` (Harville's identity and the
GLS decomposition):

* `R53n.remlLogLik_eq_53n`: `remlLogLik S A x = -½log det S - ½xᵀS⁻¹x - ½log det(MᵀS⁻¹M) + ½T(S,x) - const`;
* `R53n.LA_eq_53n`: `LA(u,η) = L(u,η) - Dpr(u,η) + ½(T(Σ(u,η)) - T(Σ₀))` for any `MeanData`;
* `R53n.contr_nuisRem_eq_53n`: the nuisance remainder of the contrast experiment at `Aᵀy` is the full-data nuisance
  remainder minus the mixed difference of `Dpr` plus half the mixed difference of `T`.

The rank-`r₀` form `T` is controlled without any Hilbert–Schmidt information:

* `R53n.glsT_sub_le_53n` (deterministic, variational form of `T` and completion of the square):
  `T(R₂) - T(R₁) ≤ (λ+ρ')T(R₂) + λ⁻¹Q`, `Q = (MᵀΔx)ᵀG₂⁻¹(MᵀΔx)`, when `|vᵀΔv| ≤ ρ'vᵀR₂v`, `Δ = R₁ - R₂`;
* `R53n.prob_glsT_sub_ge_le_53n` (Markov and `E yᵀBy = tr(BΣ₀)`): under `N(0,Σ₀)`,
  `P(ε ≤ T(R₂) - T(R₁)) ≤ ((λ+ρ')κr₀ + λ⁻¹ρr₀)/ε` when `R₂Σ₀R₂ ⪯ κR₂` and `ΔΣ₀Δ ⪯ ρR₂`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace MLEJets.Bridge.R53n

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory GaussianLean GaussianLean.Skeleton.LK
open scoped ENNReal

section Algebra

variable {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-- The GLS quadratic form with weight `R` (`R = S⁻¹`): `T = (MᵀRx)ᵀ(MᵀRM)⁻¹(MᵀRx)`. -/
def glsT_53n (R : Matrix ι ι ℝ) (M : Matrix ι κ ℝ) (x : ι → ℝ) : ℝ :=
  (Mᵀ *ᵥ (R *ᵥ x)) ⬝ᵥ (Mᵀ * R * M)⁻¹ *ᵥ (Mᵀ *ᵥ (R *ᵥ x))

/-- `(Kᵀx)ᵀP(Kᵀx) = xᵀ(KPKᵀ)x`. -/
lemma dot_conj_53n (K : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) (x : ι → ℝ) :
    (Kᵀ *ᵥ x) ⬝ᵥ P *ᵥ (Kᵀ *ᵥ x) = x ⬝ᵥ (K * P * Kᵀ) *ᵥ x := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x K, ← mulVec_transpose]

/-- Symmetric bilinear forms. -/
lemma dot_sym_53n {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (x y : ι → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

/-- `(G⁻¹)ᵀ = G⁻¹` for `G ≻ 0`. -/
lemma inv_transpose_53n {G : Matrix ι ι ℝ} (hG : G.PosDef) : (G⁻¹)ᵀ = G⁻¹ :=
  AsymptoticStats.transpose_inv_of_posDef hG

/-- `Gᵀ = G` for `G ≻ 0`. -/
lemma transpose_53n {G : Matrix ι ι ℝ} (hG : G.PosDef) : Gᵀ = G := by
  have := hG.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- Quadratic forms of positive semidefinite matrices are nonnegative. -/
lemma quad_nonneg_53n {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (x : ι → ℝ) : 0 ≤ x ⬝ᵥ G *ᵥ x := by
  have := hG.dotProduct_mulVec_nonneg x
  simpa using this

/-- **Variational form of `wᵀG⁻¹w`**: `2ξᵀw - ξᵀGξ ≤ wᵀG⁻¹w` for `G ≻ 0`. -/
lemma var_ge_53n {G : Matrix ι ι ℝ} (hG : G.PosDef) (w ξ : ι → ℝ) :
    2 * (ξ ⬝ᵥ w) - ξ ⬝ᵥ G *ᵥ ξ ≤ w ⬝ᵥ G⁻¹ *ᵥ w := by
  have hGs := transpose_53n hG
  have hGi := inv_transpose_53n hG
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG.det_pos.ne'
  set s := G⁻¹ *ᵥ w
  have hGs' : G *ᵥ s = w := by simp only [s, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h0 := quad_nonneg_53n hG.posSemidef (ξ - s)
  have e : (ξ - s) ⬝ᵥ G *ᵥ (ξ - s) = ξ ⬝ᵥ G *ᵥ ξ - 2 * (ξ ⬝ᵥ w) + w ⬝ᵥ G⁻¹ *ᵥ w := by
    have e1 : s ⬝ᵥ G *ᵥ ξ = ξ ⬝ᵥ w := by rw [dot_sym_53n hGs, hGs']
    have e2 : s ⬝ᵥ w = w ⬝ᵥ G⁻¹ *ᵥ w := dotProduct_comm _ _
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hGs', e1, e2]
    ring
  linarith

/-- **Completion of the square**: `|2ξᵀa| ≤ λξᵀGξ + λ⁻¹aᵀG⁻¹a` for `G ≻ 0`, `λ > 0`. -/
lemma amgm_53n {G : Matrix ι ι ℝ} (hG : G.PosDef) (ξ a : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    |2 * (ξ ⬝ᵥ a)| ≤ l * (ξ ⬝ᵥ G *ᵥ ξ) + l⁻¹ * (a ⬝ᵥ G⁻¹ *ᵥ a) := by
  have h1 := var_ge_53n hG a (l • ξ)
  have h2 := var_ge_53n hG a ((-l) • ξ)
  simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h1 h2
  have hq := quad_nonneg_53n hG.posSemidef ξ
  rw [abs_le]
  have hl' : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
  constructor
  · have : -(2 * (ξ ⬝ᵥ a)) * l ≤ l * l * (ξ ⬝ᵥ G *ᵥ ξ) + a ⬝ᵥ G⁻¹ *ᵥ a := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hl.le)
    have e : l⁻¹ * (-(2 * (ξ ⬝ᵥ a)) * l) = -(2 * (ξ ⬝ᵥ a)) := by field_simp
    have e' : l⁻¹ * (l * l * (ξ ⬝ᵥ G *ᵥ ξ) + a ⬝ᵥ G⁻¹ *ᵥ a) =
        l * (ξ ⬝ᵥ G *ᵥ ξ) + l⁻¹ * (a ⬝ᵥ G⁻¹ *ᵥ a) := by field_simp
    linarith
  · have : (2 * (ξ ⬝ᵥ a)) * l ≤ l * l * (ξ ⬝ᵥ G *ᵥ ξ) + a ⬝ᵥ G⁻¹ *ᵥ a := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hl.le)
    have e : l⁻¹ * ((2 * (ξ ⬝ᵥ a)) * l) = 2 * (ξ ⬝ᵥ a) := by field_simp
    have e' : l⁻¹ * (l * l * (ξ ⬝ᵥ G *ᵥ ξ) + a ⬝ᵥ G⁻¹ *ᵥ a) =
        l * (ξ ⬝ᵥ G *ᵥ ξ) + l⁻¹ * (a ⬝ᵥ G⁻¹ *ᵥ a) := by field_simp
    linarith

/-- **One-sided pointwise bound for the GLS form**: with `Δ = R₁ - R₂`, `|vᵀΔv| ≤ ρ'vᵀR₂v` and `λ > 0`,
`T(R₂) - T(R₁) ≤ (λ+ρ')T(R₂) + λ⁻¹(MᵀΔx)ᵀ(MᵀR₂M)⁻¹(MᵀΔx)`. -/
theorem glsT_sub_le_53n {R₁ R₂ : Matrix ι ι ℝ} {M : Matrix ι κ ℝ} (hG₁ : (Mᵀ * R₁ * M).PosDef)
    (hG₂ : (Mᵀ * R₂ * M).PosDef) {ρ' : ℝ}
    (h3 : ∀ v : ι → ℝ, |v ⬝ᵥ (R₁ - R₂) *ᵥ v| ≤ ρ' * (v ⬝ᵥ R₂ *ᵥ v)) {l : ℝ} (hl : 0 < l) (x : ι → ℝ) :
    glsT_53n R₂ M x - glsT_53n R₁ M x ≤ (l + ρ') * glsT_53n R₂ M x +
      l⁻¹ * ((Mᵀ *ᵥ ((R₁ - R₂) *ᵥ x)) ⬝ᵥ (Mᵀ * R₂ * M)⁻¹ *ᵥ (Mᵀ *ᵥ ((R₁ - R₂) *ᵥ x))) := by
  set G₁ := Mᵀ * R₁ * M
  set G₂ := Mᵀ * R₂ * M
  set w₁ := Mᵀ *ᵥ (R₁ *ᵥ x)
  set w₂ := Mᵀ *ᵥ (R₂ *ᵥ x)
  set a := Mᵀ *ᵥ ((R₁ - R₂) *ᵥ x)
  have hu : IsUnit G₂.det := isUnit_iff_ne_zero.2 hG₂.det_pos.ne'
  set ξ := G₂⁻¹ *ᵥ w₂
  have hGξ : G₂ *ᵥ ξ = w₂ := by simp only [ξ, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hT2 : glsT_53n R₂ M x = ξ ⬝ᵥ w₂ := by
    show w₂ ⬝ᵥ G₂⁻¹ *ᵥ w₂ = ξ ⬝ᵥ w₂; rw [dotProduct_comm]
  have hT2' : ξ ⬝ᵥ G₂ *ᵥ ξ = glsT_53n R₂ M x := by rw [hGξ, hT2]
  have hv := var_ge_53n hG₁ w₁ ξ
  have hw : w₁ = w₂ + a := by simp only [w₁, w₂, a, sub_mulVec, mulVec_sub]; abel
  have hG : ξ ⬝ᵥ G₁ *ᵥ ξ = ξ ⬝ᵥ G₂ *ᵥ ξ + (M *ᵥ ξ) ⬝ᵥ (R₁ - R₂) *ᵥ (M *ᵥ ξ) := by
    have e : ∀ R : Matrix ι ι ℝ, ξ ⬝ᵥ (Mᵀ * R * M) *ᵥ ξ = (M *ᵥ ξ) ⬝ᵥ R *ᵥ (M *ᵥ ξ) := fun R => by
      have := dot_conj_53n Mᵀ R ξ
      rw [transpose_transpose] at this
      exact this.symm
    simp only [G₁, G₂, e]
    rw [sub_mulVec, dotProduct_sub]; ring
  have hd := h3 (M *ᵥ ξ)
  have hR2 : (M *ᵥ ξ) ⬝ᵥ R₂ *ᵥ (M *ᵥ ξ) = glsT_53n R₂ M x := by
    rw [← hT2']
    have := dot_conj_53n Mᵀ R₂ ξ
    rw [transpose_transpose] at this
    exact this
  rw [hR2] at hd
  have ham := amgm_53n hG₂ ξ a hl
  rw [hT2'] at ham
  have hT1 : glsT_53n R₁ M x = w₁ ⬝ᵥ G₁⁻¹ *ᵥ w₁ := rfl
  rw [hw, dotProduct_add] at hv
  rw [hT1, hw]
  have hξw : ξ ⬝ᵥ w₂ = glsT_53n R₂ M x := hT2.symm
  rw [hξw, hG, hT2'] at hv
  rw [abs_le] at hd ham
  nlinarith [hd.1, hd.2, ham.1, ham.2]

/-- `tr(G⁻¹X) ≤ tr(G⁻¹Y)` when `G ≻ 0` and `X ⪯ Y`. -/
lemma trace_inv_mul_le_53n {G X Y : Matrix κ κ ℝ} (hG : G.PosDef) (hXY : (Y - X).PosSemidef) :
    (G⁻¹ * X).trace ≤ (G⁻¹ * Y).trace := by
  have h := trace_mul_nonneg_of_posSemidef hG.inv.posSemidef hXY
  rw [Matrix.mul_sub, trace_sub] at h
  linarith

/-- `MᵀR x`-form of the GLS quadratic form: `T(R,x) = xᵀ(RMG⁻¹MᵀR)x` for symmetric `R`. -/
lemma glsT_eq_quad_53n {R : Matrix ι ι ℝ} (hR : Rᵀ = R) (M : Matrix ι κ ℝ) (x : ι → ℝ) :
    glsT_53n R M x = x ⬝ᵥ (R * M * (Mᵀ * R * M)⁻¹ * Mᵀ * R) *ᵥ x := by
  have e1 : Mᵀ *ᵥ (R *ᵥ x) = (R * M)ᵀ *ᵥ x := by rw [transpose_mul, hR, mulVec_mulVec]
  rw [glsT_53n, e1, dot_conj_53n, transpose_mul, hR]
  simp only [Matrix.mul_assoc]

/-- The quadratic form `(MᵀΔx)ᵀG⁻¹(MᵀΔx) = xᵀ(ΔMG⁻¹MᵀΔ)x` for symmetric `Δ`. -/
lemma quadQ_eq_53n {Δ : Matrix ι ι ℝ} (hΔ : Δᵀ = Δ) (M : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (x : ι → ℝ) :
    (Mᵀ *ᵥ (Δ *ᵥ x)) ⬝ᵥ G *ᵥ (Mᵀ *ᵥ (Δ *ᵥ x)) = x ⬝ᵥ (Δ * M * G * Mᵀ * Δ) *ᵥ x := by
  have e1 : Mᵀ *ᵥ (Δ *ᵥ x) = (Δ * M)ᵀ *ᵥ x := by rw [transpose_mul, hΔ, mulVec_mulVec]
  rw [e1, dot_conj_53n, transpose_mul, hΔ]
  simp only [Matrix.mul_assoc]

end Algebra

section Prob

variable {m r : ℕ}

/-- Quadratic forms are integrable under a centred Gaussian. -/
lemma integrable_quad_53n {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (B : Matrix (Fin m) (Fin m) ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin m) => y.ofLp ⬝ᵥ B *ᵥ y.ofLp) (multivariateGaussian 0 S) := by
  have hint : ∀ i j, Integrable (fun y : EuclideanSpace ℝ (Fin m) => y i * y j) (multivariateGaussian 0 S) :=
    fun i j => (GaussianLean.Density.memLp_eval_multivariateGaussian hS i).integrable_mul
      (GaussianLean.Density.memLp_eval_multivariateGaussian hS j)
  have hexp : (fun y : EuclideanSpace ℝ (Fin m) => y.ofLp ⬝ᵥ B *ᵥ y.ofLp) =
      fun y => ∑ i, ∑ j, B i j * (y i * y j) := by
    funext y
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _

/-- **Markov for a nonnegative Gaussian quadratic form**: `P(ε ≤ yᵀBy) ≤ tr(BS)/ε` under `N(0,S)`. -/
lemma prob_quad_ge_le_53n {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef) (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ y : Fin m → ℝ, 0 ≤ y ⬝ᵥ B *ᵥ y) {ε : ℝ} (hε : 0 < ε) :
    multivariateGaussian 0 S {y : EuclideanSpace ℝ (Fin m) | ε ≤ y.ofLp ⬝ᵥ B *ᵥ y.ofLp} ≤
      ENNReal.ofReal ((B * S).trace / ε) := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y : EuclideanSpace ℝ (Fin m) => hB y.ofLp)
    (integrable_quad_53n hS B) ε
  rw [GaussianLean.Density.integral_quadForm_multivariateGaussian hS] at h
  have h' : (multivariateGaussian 0 S).real {y : EuclideanSpace ℝ (Fin m) | ε ≤ y.ofLp ⬝ᵥ B *ᵥ y.ofLp} ≤
      (B * S).trace / ε := by
    rw [le_div_iff₀ hε]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h'

/-- **One-sided probability bound for the GLS form** under `N(0,Σ₀)`: with `Δ = R₁ - R₂`,
`R₂Σ₀R₂ ⪯ κR₂`, `ΔΣ₀Δ ⪯ ρR₂`, `|vᵀΔv| ≤ ρ'vᵀR₂v`, `λ > 0`:
`P(ε ≤ T(R₂) - T(R₁)) ≤ ((λ+ρ')κr + λ⁻¹ρr)/ε`. -/
theorem prob_glsT_sub_ge_le_53n {S₀ R₁ R₂ : Matrix (Fin m) (Fin m) ℝ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hS₀ : S₀.PosSemidef) (hR₁ : R₁ᵀ = R₁) (hR₂ : R₂ᵀ = R₂) (hG₁ : (Mᵀ * R₁ * M).PosDef)
    (hG₂ : (Mᵀ * R₂ * M).PosDef) {κ ρ ρ' : ℝ} (h1 : (κ • R₂ - R₂ * S₀ * R₂).PosSemidef)
    (h2 : (ρ • R₂ - (R₁ - R₂) * S₀ * (R₁ - R₂)).PosSemidef)
    (h3 : ∀ v : Fin m → ℝ, |v ⬝ᵥ (R₁ - R₂) *ᵥ v| ≤ ρ' * (v ⬝ᵥ R₂ *ᵥ v)) {l : ℝ} (hl : 0 < l)
    (hlρ : 0 ≤ l + ρ') {ε : ℝ} (hε : 0 < ε) :
    multivariateGaussian 0 S₀ {y : EuclideanSpace ℝ (Fin m) | ε ≤ glsT_53n R₂ M y.ofLp - glsT_53n R₁ M y.ofLp} ≤
      ENNReal.ofReal (((l + ρ') * (κ * r) + l⁻¹ * (ρ * r)) / ε) := by
  set G := Mᵀ * R₂ * M
  set Δ := R₁ - R₂
  have hΔ : Δᵀ = Δ := by simp [Δ, transpose_sub, hR₁, hR₂]
  set B1 := R₂ * M * G⁻¹ * Mᵀ * R₂
  set B2 := Δ * M * G⁻¹ * Mᵀ * Δ
  set B := (l + ρ') • B1 + l⁻¹ • B2
  have hGi := hG₂.inv.posSemidef
  have hq : ∀ y : Fin m → ℝ, y ⬝ᵥ B *ᵥ y = (l + ρ') * glsT_53n R₂ M y +
      l⁻¹ * ((Mᵀ *ᵥ (Δ *ᵥ y)) ⬝ᵥ G⁻¹ *ᵥ (Mᵀ *ᵥ (Δ *ᵥ y))) := fun y => by
    rw [glsT_eq_quad_53n hR₂, quadQ_eq_53n hΔ]
    simp only [B, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rfl
  have hB : ∀ y : Fin m → ℝ, 0 ≤ y ⬝ᵥ B *ᵥ y := fun y => by
    rw [hq]
    have t1 : 0 ≤ glsT_53n R₂ M y := quad_nonneg_53n hGi _
    have t2 := quad_nonneg_53n hGi (Mᵀ *ᵥ (Δ *ᵥ y))
    positivity
  have hsub : {y : EuclideanSpace ℝ (Fin m) | ε ≤ glsT_53n R₂ M y.ofLp - glsT_53n R₁ M y.ofLp} ⊆
      {y : EuclideanSpace ℝ (Fin m) | ε ≤ y.ofLp ⬝ᵥ B *ᵥ y.ofLp} := fun y hy => by
    simp only [mem_ofPred_eq] at hy ⊢
    rw [hq]
    exact hy.trans (glsT_sub_le_53n hG₁ hG₂ h3 hl y.ofLp)
  refine (measure_mono hsub).trans ((prob_quad_ge_le_53n hS₀ B hB hε).trans (ENNReal.ofReal_le_ofReal ?_))
  have hMt : Mᴴ = Mᵀ := conjTranspose_eq_transpose_of_trivial M
  have hc1 : (B1 * S₀).trace ≤ κ * r := by
    have e : (B1 * S₀).trace = (G⁻¹ * (Mᵀ * (R₂ * S₀ * R₂) * M)).trace := by
      rw [show B1 * S₀ = (R₂ * M) * (G⁻¹ * Mᵀ * R₂ * S₀) by simp only [B1, Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hle := trace_inv_mul_le_53n (X := Mᵀ * (R₂ * S₀ * R₂) * M) (Y := κ • G) hG₂ (by
      have := h1.conjTranspose_mul_mul_same M
      rw [hMt] at this
      simpa [G, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this)
    rw [e]
    refine hle.trans (le_of_eq ?_)
    rw [Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG₂.det_pos.ne'), trace_smul, trace_one]
    simp [Fintype.card_fin]
  have hc2 : (B2 * S₀).trace ≤ ρ * r := by
    have e : (B2 * S₀).trace = (G⁻¹ * (Mᵀ * (Δ * S₀ * Δ) * M)).trace := by
      rw [show B2 * S₀ = (Δ * M) * (G⁻¹ * Mᵀ * Δ * S₀) by simp only [B2, Matrix.mul_assoc], trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hle := trace_inv_mul_le_53n (X := Mᵀ * (Δ * S₀ * Δ) * M) (Y := ρ • G) hG₂ (by
      have := h2.conjTranspose_mul_mul_same M
      rw [hMt] at this
      simpa [G, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using this)
    rw [e]
    refine hle.trans (le_of_eq ?_)
    rw [Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG₂.det_pos.ne'), trace_smul, trace_one]
    simp [Fintype.card_fin]
  have etr : (B * S₀).trace = (l + ρ') * (B1 * S₀).trace + l⁻¹ * (B2 * S₀).trace := by
    simp only [B, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  rw [etr]
  have hli : 0 ≤ l⁻¹ := inv_nonneg.2 hl.le
  gcongr

end Prob

section Identity

variable {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-- **REML = full log-likelihood − profile term + ½ GLS form** (Harville's identity and the GLS decomposition at
`ξ = 0`). -/
theorem remlLogLik_eq_53n {S : Matrix ι ι ℝ} (hS : S.PosDef) {A : Matrix ι κ ℝ} {M : Matrix ι ρ ℝ}
    (hAM : Aᵀ * M = 0) (hA : Function.Injective A.mulVec) (hM : Function.Injective M.mulVec)
    (hcard : Fintype.card κ + Fintype.card ρ = Fintype.card ι) (x : ι → ℝ) :
    AsymptoticStats.remlLogLik S A x = -(1 / 2) * Real.log S.det - (1 / 2) * (x ⬝ᵥ S⁻¹ *ᵥ x) -
      (1 / 2) * Real.log (Mᵀ * S⁻¹ * M).det + (1 / 2) * glsT_53n S⁻¹ M x -
      (1 / 2) * (Real.log (Aᵀ * A).det - Real.log (Mᵀ * M).det) := by
  have hq := AsymptoticStats.gls_quad hS hAM hA hM hcard x 0
  simp only [mulVec_zero, sub_zero] at hq
  have e := dot_conj_53n A (Aᵀ * S * A)⁻¹ x
  rw [AsymptoticStats.remlLogLik, AsymptoticStats.harville_logDet hS hAM hA hM hcard, e]
  unfold glsT_53n
  linarith

end Identity

section MeanD

open MLEJets.MeanE

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ} {r₀ : ℕ}

/-- **`LA = L − Dpr + ½(T(Σ(u,η)) − T(Σ₀))`** for any regressors/contrasts data. -/
theorem LA_eq_53n (D : MeanData m q N r₀) (n : ℕ) (u : Fin q → ℝ) (η : N) (y : EuclideanSpace ℝ (Fin (m n))) :
    D.LA n u η y = D.C.logLik n u η y - D.Dpr n u η +
      (1 / 2) * (glsT_53n (D.C.Sig n u η)⁻¹ (D.Mx n) y.ofLp - glsT_53n (D.C.Sig n 0 D.C.η₀)⁻¹ (D.Mx n) y.ofLp) := by
  have h1 := D.C.Sig_pd n u η
  have h0 := D.C.Sig_pd n 0 D.C.η₀
  rw [D.LA_eq, remlLogLik_eq_53n h1 (D.AM n) (D.A_inj n) (D.M_inj n) (D.card' n),
    remlLogLik_eq_53n h0 (D.AM n) (D.A_inj n) (D.M_inj n) (D.card' n)]
  unfold CovData.logLik
  rw [Real.log_div (GaussianLean.Density.mvGaussianPDFReal_pos h1 _).ne'
      (GaussianLean.Density.mvGaussianPDFReal_pos h0 _).ne',
    GaussianLean.Density.log_mvGaussianPDFReal h1, GaussianLean.Density.log_mvGaussianPDFReal h0]
  unfold MeanData.Dpr
  ring

/-- **The contrast nuisance remainder at `Aᵀy`**: full-data remainder − mixed `Dpr` + ½ mixed `T`. -/
theorem contr_nuisRem_eq_53n (D : MeanData m q N r₀) (n : ℕ) (u : Fin q → ℝ) (η : N)
    (y : EuclideanSpace ℝ (Fin (m n))) :
    nuisRem (contrCov D.C D.A D.A_inj).toExper n u η (AsymptoticStats.matCLM (D.A n)ᵀ y) =
      nuisRem D.C.toExper n u η y -
        (D.Dpr n u η - D.Dpr n 0 η - (D.Dpr n u D.C.η₀ - D.Dpr n 0 D.C.η₀)) +
        (1 / 2) * (glsT_53n (D.C.Sig n u η)⁻¹ (D.Mx n) y.ofLp - glsT_53n (D.C.Sig n 0 η)⁻¹ (D.Mx n) y.ofLp -
          (glsT_53n (D.C.Sig n u D.C.η₀)⁻¹ (D.Mx n) y.ofLp -
            glsT_53n (D.C.Sig n 0 D.C.η₀)⁻¹ (D.Mx n) y.ofLp)) := by
  have hL : ∀ u' η', (contrCov D.C D.A D.A_inj).toExper.L n u' η' (AsymptoticStats.matCLM (D.A n)ᵀ y) =
      D.LA n u' η' y := fun _ _ => rfl
  have hη : (contrCov D.C D.A D.A_inj).toExper.η₀ = D.C.η₀ := rfl
  have hη' : D.C.toExper.η₀ = D.C.η₀ := rfl
  have hL' : ∀ u' η' y', D.C.toExper.L n u' η' y' = D.C.logLik n u' η' y' := fun _ _ _ => rfl
  simp only [nuisRem, hL, hη, hη', hL', LA_eq_53n]
  ring

end MeanD

end MLEJets.Bridge.R53n
