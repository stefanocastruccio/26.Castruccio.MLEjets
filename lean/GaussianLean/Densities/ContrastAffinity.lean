import GaussianLean.Eigenvalues.SubPencilSum
import GaussianLean.Elementary.LogCoshBounds
import GaussianLean.Eigenvalues.PencilBounds
import GaussianLean.Densities.GaussDensAffinity
import GaussianLean.Matrices.RankRows

/-!
# Affinity of contrasts (`lem:far-contrast`, general part)

Moved from the MLE-jets paper folder at the merge of round 27 (`MLEJets/FarContrast.lean` and the general part of
`MLEJets/FarContrastAffinity.lean`); no paper objects.

* `far_contrast_step` (eigenvalue step): for a pencil of size `m` (eigenvalues `μ`), a principal sub-pencil of size
  `m' ≥ m - r₀` (eigenvalues `μ'`) and a pencil of size `m'` (eigenvalues `μ̃`) whose matrices differ from those of the
  sub-pencil by rank `≤ 2r₀`, with `φ(x) = min{ζ(log x), 1}`: `½∑φ(μ̃) ≥ ½∑φ(μ) - 5r₀` (`lem:lk-pencil`(i)–(iii));
* `contrast_affinity_le` (data processing for contrasts): for contrasts `Z = CY ∈ ℝ^{n'}` (`n'` independent rows,
  `r₀ = n - n'`) and a block statistic `WY` (independent rows, pencil `(WΣ₀Wᵀ, WΣ₁Wᵀ)` with eigenvalues `μ`),
  `𝒜(N(0,CΣ₀Cᵀ), N(0,CΣ₁Cᵀ)) ≤ exp{-(½∑min{ζ(log μᵢ),1} - 5r₀)}`: project the rows of `W` onto `range Cᵀ`, the
  covariances change by rank `≤ 2r₀` (`rank_proj_cov_sub_le`), keep `rank ≥ m - r₀` independent rows
  (`exists_sel_vecMul_injective`), then `far_contrast_step`, `lintegral_sqrt_gaussDens_le`, `affinityDet_le_exp_Phi`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Matrix Real Finset Module Submodule GaussianLean.Density
open scoped ENNReal

variable {n n' : ℕ}

/-- **`lem:far-contrast`, eigenvalue step.** `Φ̃ ≥ Φ - 5 r₀`, with `Φ = ½ ∑ min{ζ(log μᵢ), 1}` for the pencil of `𝐗` (size `m`),
`Φ̃` for the pencil of the contrast statistic `𝐗̃'` (size `m' ≥ m - r₀`), whose matrices differ from those of the principal
sub-pencil `𝐗'` of `𝐗` by matrices of rank `≤ 2 r₀`. -/
theorem far_contrast_step {m m' r₀ : ℕ} (hm : m' ≤ m) (hr : m - m' ≤ r₀)
    (A₀ Ag B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B) (mu : Fin m → ℝ)
    (h₀ : B * A₀ * Bᵀ = 1) (hg : B * Ag * Bᵀ = diagonal mu)
    (e : Fin m' → Fin m) (he : Function.Injective e)
    (B' : Matrix (Fin m') (Fin m') ℝ) (hB' : IsUnit B') (mu' : Fin m' → ℝ)
    (h₀' : B' * (selMatrix e * A₀ * (selMatrix e)ᵀ) * B'ᵀ = 1)
    (hg' : B' * (selMatrix e * Ag * (selMatrix e)ᵀ) * B'ᵀ = diagonal mu') (hpos' : ∀ i, 0 < mu' i)
    (At₀ Atg Bt : Matrix (Fin m') (Fin m') ℝ) (hBt : IsUnit Bt) (mt : Fin m' → ℝ)
    (ht₀ : Bt * At₀ * Btᵀ = 1) (htg : Bt * Atg * Btᵀ = diagonal mt) (hpost : ∀ i, 0 < mt i)
    (hrk₀ : (At₀ - selMatrix e * A₀ * (selMatrix e)ᵀ).rank ≤ 2 * r₀)
    (hrkg : (Atg - selMatrix e * Ag * (selMatrix e)ᵀ).rank ≤ 2 * r₀) :
    (1 / 2) * ∑ i, phiZeta (mu i) - 5 * r₀ ≤ (1 / 2) * ∑ i, phiZeta (mt i) := by
  -- (ii)+(iii): dropping coordinates
  have s1 := subpencil_sum_phi hm A₀ Ag B hB mu h₀ hg e he B' hB' mu' h₀' hg' hpos' phiZeta phiZeta_nonneg
    phiZeta_le_one phiZeta_antitoneOn phiZeta_monotoneOn
  -- (i)+(iii): finite-rank change
  set K := LinearMap.ker (At₀ - selMatrix e * A₀ * (selMatrix e)ᵀ).mulVecLin ⊓
    LinearMap.ker (Atg - selMatrix e * Ag * (selMatrix e)ᵀ).mulVecLin
  have hK := finrank_ker_inf _ _ (2 * r₀) hrk₀ hrkg
  have hK₀ : ∀ x ∈ K, At₀ *ᵥ x = (selMatrix e * A₀ * (selMatrix e)ᵀ) *ᵥ x := by
    intro x hx
    have := (Submodule.mem_inf.mp hx).1
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at this
    exact this
  have hKg : ∀ x ∈ K, Atg *ᵥ x = (selMatrix e * Ag * (selMatrix e)ᵀ) *ᵥ x := by
    intro x hx
    have := (Submodule.mem_inf.mp hx).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at this
    exact this
  have s2 := pencil_sum_phi (selMatrix e * A₀ * (selMatrix e)ᵀ) (selMatrix e * Ag * (selMatrix e)ᵀ) At₀ Atg B' Bt
    hB' hBt mu' mt h₀' hg' ht₀ htg K (2 * (2 * r₀)) hK hK₀ hKg hpost phiZeta phiZeta_nonneg phiZeta_le_one
    phiZeta_antitoneOn phiZeta_monotoneOn
  have hr' : ((m - m' : ℕ) : ℝ) ≤ r₀ := by exact_mod_cast hr
  push_cast at s2
  linarith

/-- **Data processing for contrasts.** `𝒜̃ ≤ exp{-(Φ - 5r₀)}`, `Φ = ½∑min{ζ(log μᵢ),1}` for the pencil of the block `WY`,
`r₀ = n - n'`. -/
theorem contrast_affinity_le {m : ℕ} {S₀ S₁ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef)
    (C : Matrix (Fin n') (Fin n) ℝ) (hC : Function.Injective C.vecMul)
    (W : Matrix (Fin m) (Fin n) ℝ) (hW : Function.Injective W.vecMul)
    (B : Matrix (Fin m) (Fin m) ℝ) (hB : IsUnit B) (mu : Fin m → ℝ)
    (h₀ : B * (W * S₀ * Wᵀ) * Bᵀ = 1) (h₁ : B * (W * S₁ * Wᵀ) * Bᵀ = diagonal mu) :
    ∫⁻ z, (ENNReal.ofReal (gaussDens (C * S₀ * Cᵀ) z) * ENNReal.ofReal (gaussDens (C * S₁ * Cᵀ) z)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (exp (-((1 / 2) * ∑ i, min (zeta (Real.log (mu i))) 1 - 5 * ((n - n' : ℕ) : ℝ)))) := by
  set r₀ := n - n'
  -- the projection onto `range Cᵀ`
  have hCC : (C * Cᵀ).PosDef := by simpa using posDef_mul_mul_transpose (PosDef.one (n := Fin n)) hC
  set G := (C * Cᵀ)⁻¹ with hG
  have hGC : G * (C * Cᵀ) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hCC.det_pos.ne')
  set Q : Matrix (Fin n) (Fin n) ℝ := 1 - Cᵀ * G * C with hQ
  have hQC : Q * Cᵀ = 0 := by
    have e : Cᵀ * G * C * Cᵀ = Cᵀ * (G * (C * Cᵀ)) := by simp only [Matrix.mul_assoc]
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, e, hGC, Matrix.mul_one, sub_self]
  have hrQ : Q.rank ≤ r₀ := rank_le_of_mul_transpose_eq_zero Q C hC hQC
  set Bc := W * Cᵀ * G with hBc
  have hBC : Bc * C = W * (1 - Q) := by
    rw [hQ, sub_sub_cancel, hBc]; simp only [Matrix.mul_assoc]
  -- `rank Bc ≥ m - r₀`
  have hrW := rank_eq_of_vecMul_injective hW
  have hrB : m - r₀ ≤ Bc.rank := by
    have e : W = W * (1 - Q) + W * Q := by rw [Matrix.mul_sub, Matrix.mul_one, sub_add_cancel]
    have h1 := rank_add_le' (W * (1 - Q)) (W * Q)
    rw [← e, hrW, ← hBC] at h1
    have h2 := Matrix.rank_mul_le_left Bc C
    have h3 := Matrix.rank_mul_le_right W Q
    omega
  obtain ⟨m', e, he, hm'eq, hinj⟩ := exists_sel_vecMul_injective Bc
  have hm : m' ≤ m := by simpa using Fintype.card_le_of_injective e he
  have hr : m - m' ≤ r₀ := by
    have := Matrix.rank_le_height Bc
    omega
  set B' := selMatrix e * Bc with hB'
  -- the principal sub-pencil of the block
  have hselW : Function.Injective (selMatrix e * W).vecMul := by
    intro u v huv
    have h : (u ᵥ* selMatrix e) ᵥ* W = (v ᵥ* selMatrix e) ᵥ* W := by
      simpa only [Matrix.vecMul_vecMul] using huv
    have h' := hW h
    have : (selMatrix e)ᵀ *ᵥ u = (selMatrix e)ᵀ *ᵥ v := by
      rw [Matrix.mulVec_transpose, Matrix.mulVec_transpose]; exact h'
    exact selMatrix_transpose_injective e he this
  have esub : ∀ S : Matrix (Fin n) (Fin n) ℝ, selMatrix e * (W * S * Wᵀ) * (selMatrix e)ᵀ =
      (selMatrix e * W) * S * (selMatrix e * W)ᵀ := fun S => by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  obtain ⟨B₂, hB₂, h₀', mu', hmu', hg'⟩ := exists_simultaneous_diag
    (selMatrix e * (W * S₀ * Wᵀ) * (selMatrix e)ᵀ) (selMatrix e * (W * S₁ * Wᵀ) * (selMatrix e)ᵀ)
    (by rw [esub]; exact posDef_mul_mul_transpose hS₀ hselW) (by rw [esub]; exact posDef_mul_mul_transpose hS₁ hselW)
  -- the contrast pencil
  have hCS₀ : (C * S₀ * Cᵀ).PosDef := posDef_mul_mul_transpose hS₀ hC
  have hCS₁ : (C * S₁ * Cᵀ).PosDef := posDef_mul_mul_transpose hS₁ hC
  obtain ⟨Bt, hBt, ht₀, mt, hmt, htg⟩ := exists_simultaneous_diag _ _
    (posDef_mul_mul_transpose hCS₀ hinj) (posDef_mul_mul_transpose hCS₁ hinj)
  -- the covariance changes have rank `≤ 2r₀`
  have hrk : ∀ S : Matrix (Fin n) (Fin n) ℝ,
      (B' * (C * S * Cᵀ) * B'ᵀ - selMatrix e * (W * S * Wᵀ) * (selMatrix e)ᵀ).rank ≤ 2 * r₀ := by
    intro S
    have e1 : B' * (C * S * Cᵀ) * B'ᵀ - selMatrix e * (W * S * Wᵀ) * (selMatrix e)ᵀ =
        selMatrix e * ((W * (1 - Q)) * S * (W * (1 - Q))ᵀ - W * S * Wᵀ) * (selMatrix e)ᵀ := by
      rw [← hBC, hB', Matrix.transpose_mul (selMatrix e) Bc, Matrix.transpose_mul Bc C, Matrix.mul_sub,
        Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [e1]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    exact (rank_proj_cov_sub_le W S Q).trans (by omega)
  have step := far_contrast_step hm hr (W * S₀ * Wᵀ) (W * S₁ * Wᵀ) B hB mu h₀ h₁ e he B₂ hB₂ mu' h₀' hg' hmu'
    _ _ Bt hBt mt ht₀ htg hmt (hrk S₀) (hrk S₁)
  -- the affinity of the contrasts is at most that of `B'Z`
  have hA := lintegral_sqrt_gaussDens_le hCS₀ hCS₁ B' hinj
  have hA' := affinityDet_le_exp_Phi _ _ Bt (posDef_mul_mul_transpose hCS₀ hinj)
    (posDef_mul_mul_transpose hCS₁ hinj) mt hmt ht₀ htg
  refine hA.trans (ENNReal.ofReal_le_ofReal (hA'.trans (exp_le_exp.2 ?_)))
  simp only [phiZeta] at step
  linarith

end GaussianLean
