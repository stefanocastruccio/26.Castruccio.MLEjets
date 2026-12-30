import MLEJets.Bridge.P1CorVerifyPeriodicPoisson
import MLEJets.Bridge.P1CorVerifyPeriodicFibre

/-!
# `cor:verify`(b), periodic designs, part 14: Poisson summation over `h(x_r + Λ)`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-467), "Poisson summation over `hΛ`".

General (namespace `GaussianLean.Poisson`):
* `matCLE M`: `y ↦ My` on `EuclideanSpace ℝ (Fin d)` as a continuous linear equivalence (`det M ≠ 0`);
  `det_matCLE`, `inner_matCLE_symm` (`⟨M⁻¹w, ξ⟩ = ⟨w, M^{-⊤}ξ⟩`);
* **`hasSum_poisson_matrix`**: `|det M|Σ_mg(a + Mm)e^{-i⟨ω,Mm⟩} = Σ_ne^{-i⟨a,ξ_n⟩}𝓕g(ξ_n)`,
  `ξ_n = M^{-⊤}(-2πn) - ω`.

Pattern-level (namespace `MLEJets.Periodic.PerPattern`):
* **`hasSum_poisson_sublattice`**: for the sublattice `h(x_r + Λ)`, `M = hB`, `a = hx_r`:
  `h^d|det B|Σ_λg(h(x_r + Bλ))e^{-i⟨ω,hBλ⟩} = Σ_qe^{i⟨hx_r,ω_q⟩}𝓕g(-ω_q)`, `ω_q = ω + (2π/h)B^{-⊤}q`
  (the aliases of the Voronoi-cell representation).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Poisson

open MeasureTheory Complex Set GaussianLean.Taper Matrix
open scoped Real RealInnerProductSpace

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `y ↦ My` on `E` as a linear map. -/
def matLin (M : Matrix (Fin d) (Fin d) ℝ) : E →ₗ[ℝ] E :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm : (Fin d → ℝ) →ₗ[ℝ] E) ∘ₗ M.mulVecLin ∘ₗ
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) : E →ₗ[ℝ] (Fin d → ℝ))

lemma matLin_apply (M : Matrix (Fin d) (Fin d) ℝ) (y : E) : matLin M y = WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) := rfl

/-- `y ↦ My` as a continuous linear equivalence, `det M ≠ 0`. -/
def matCLE (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) : E ≃L[ℝ] E :=
  (LinearEquiv.ofLinearMap (matLin M) (matLin M⁻¹)
    (by ext y : 1; simp only [LinearMap.comp_apply, matLin_apply, WithLp.ofLp_toLp, mulVec_mulVec,
      mul_nonsing_inv M hM, one_mulVec, LinearMap.id_apply])
    (by ext y : 1; simp only [LinearMap.comp_apply, matLin_apply, WithLp.ofLp_toLp, mulVec_mulVec,
      nonsing_inv_mul M hM, one_mulVec, LinearMap.id_apply])).toContinuousLinearEquiv

lemma matCLE_apply (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) (y : E) :
    matCLE M hM y = WithLp.toLp 2 (M *ᵥ WithLp.ofLp y) := rfl

lemma matCLE_symm_apply (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) (y : E) :
    (matCLE M hM).symm y = WithLp.toLp 2 (M⁻¹ *ᵥ WithLp.ofLp y) := rfl

lemma det_matCLE (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) :
    LinearMap.det ((matCLE M hM : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = M.det := by
  have : ((matCLE M hM : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = matLin M := rfl
  have hc := LinearMap.det_conj M.mulVecLin (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  rw [LinearEquiv.symm_symm] at hc
  rw [this, matLin, hc, Matrix.det_mulVecLin]

lemma isUnit_det_inv_transpose (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) : IsUnit (M⁻¹)ᵀ.det := by
  rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
  exact isUnit_iff_ne_zero.2 (inv_ne_zero hM.ne_zero)

lemma inner_matCLE_symm (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) (w ξ : E) :
    ⟪(matCLE M hM).symm w, ξ⟫ = ⟪w, matCLE (M⁻¹)ᵀ (isUnit_det_inv_transpose M hM) ξ⟫ := by
  rw [matCLE_symm_apply, matCLE_apply]
  have e : ∀ u v : Fin d → ℝ, ⟪(WithLp.toLp 2 u : E), WithLp.toLp 2 v⟫ = u ⬝ᵥ v := fun u v => by
    simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [show ξ = WithLp.toLp 2 (WithLp.ofLp ξ) from rfl, show w = WithLp.toLp 2 (WithLp.ofLp w) from rfl, e, e,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  simp only [WithLp.ofLp_toLp]
  exact dotProduct_comm _ _

/-- **Poisson summation over `a + Mℤ^d`** (angular convention): `|det M|Σ_mg(a + Mm)e^{-i⟨ω,Mm⟩} =
Σ_ne^{-i⟨a,ξ_n⟩}𝓕g(ξ_n)`, `ξ_n = M^{-⊤}(-2πn) - ω`, for continuous `g` with `g`, `𝓕g` decaying with exponent `N > d`. -/
theorem hasSum_poisson_matrix {g : E → ℂ} (hc : Continuous g) {N : ℝ} (hN : (d : ℝ) < N) (hg : Decay g N)
    (hF : Decay (angFT g) N) (M : Matrix (Fin d) (Fin d) ℝ) (hM : IsUnit M.det) (a ω : E) :
    HasSum (fun n : Fin d → ℤ =>
        Complex.exp (-(((⟪a, WithLp.toLp 2 ((M⁻¹)ᵀ *ᵥ (-(2 * π) • GaussianLean.intVec n)) - ω⟫ : ℝ) : ℂ) * I)) *
        angFT g (WithLp.toLp 2 ((M⁻¹)ᵀ *ᵥ (-(2 * π) • GaussianLean.intVec n)) - ω))
      ((|M.det| : ℝ) * ∑' m : Fin d → ℤ, g (a + WithLp.toLp 2 (M *ᵥ GaussianLean.intVec m)) *
        Complex.exp (-(((⟪ω, WithLp.toLp 2 (M *ᵥ GaussianLean.intVec m)⟫ : ℝ) : ℂ) * I))) := by
  have h := hasSum_poisson_affine hc (by simpa using hN) hg hF (matCLE M hM)
    (matCLE (M⁻¹)ᵀ (isUnit_det_inv_transpose M hM)) (inner_matCLE_symm M hM) a ω
  rw [det_matCLE] at h
  exact h

end GaussianLean.Poisson

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

lemma inv_hB {h : ℝ} (hh : h ≠ 0) : (h • P.B)⁻¹ = h⁻¹ • P.B⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hh, one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 P.B_det)]

lemma isUnit_det_hB {h : ℝ} (hh : h ≠ 0) : IsUnit (h • P.B).det := by
  rw [det_smul]; exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hh) P.B_det)

/-- The Poisson frequencies of the sublattice are the negated aliases: `(hB)^{-⊤}(-2πq) - ω = -ω_q`. -/
lemma xi_eq {h : ℝ} (hh : h ≠ 0) (ω : Fin d → ℝ) (n : Fin d → ℤ) :
    (WithLp.toLp 2 (((h • P.B)⁻¹)ᵀ *ᵥ (-(2 * π) • GaussianLean.intVec n)) - WithLp.toLp 2 ω : E) =
      -WithLp.toLp 2 (P.als h ω n) := by
  rw [P.inv_hB hh, transpose_smul, transpose_nonsing_inv, ← WithLp.toLp_sub, ← WithLp.toLp_neg]
  congr 1
  simp only [als, dual, smul_mulVec, mulVec_smul, smul_smul]
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **Poisson summation over the sublattice `h(x_r + Λ)`**: for continuous `g` with `g`, `𝓕g` decaying with exponent
`N > d`, `h > 0`,
`h^d|det B|Σ_λg(h(x_r + Bλ))e^{-i⟨ω,hBλ⟩} = Σ_qe^{i⟨hx_r,ω_q⟩}𝓕g(-ω_q)`, `ω_q = ω + (2π/h)B^{-⊤}q`. -/
theorem hasSum_poisson_sublattice {h : ℝ} (hh : 0 < h) (r : Fin p) {g : E → ℂ} (hc : Continuous g) {N : ℝ}
    (hN : (d : ℝ) < N) (hg : Decay g N) (hF : Decay (angFT g) N) (ω : Fin d → ℝ) :
    HasSum (fun k : Fin d → ℤ =>
        Complex.exp (-(((⟪(WithLp.toLp 2 (h • P.x r) : E), -WithLp.toLp 2 (P.als h ω k)⟫ : ℝ) : ℂ) * I)) *
        angFT g (-WithLp.toLp 2 (P.als h ω k)))
      ((h ^ d * |P.B.det| : ℝ) * ∑' m : Fin d → ℤ, g (WithLp.toLp 2 (P.tpt h r m)) *
        Complex.exp (-(((⟪(WithLp.toLp 2 ω : E), WithLp.toLp 2 (h • (P.B *ᵥ GaussianLean.intVec m))⟫ : ℝ) : ℂ) * I))) := by
  have h1 := hasSum_poisson_matrix hc hN hg hF (h • P.B) (P.isUnit_det_hB hh.ne') (WithLp.toLp 2 (h • P.x r))
    (WithLp.toLp 2 ω)
  simp only [P.xi_eq hh.ne'] at h1
  convert h1 using 2
  · rw [det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos hh]
  · refine tsum_congr fun m => ?_
    rw [smul_mulVec, ← WithLp.toLp_add]
    simp only [tpt, smul_add]

end MLEJets.Periodic.PerPattern
