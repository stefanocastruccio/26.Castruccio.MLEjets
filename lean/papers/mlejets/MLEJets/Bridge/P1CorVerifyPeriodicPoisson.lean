import GaussianLean.Poisson.Grid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `cor:verify`(b), periodic designs, part 13: Poisson summation over a linear image of `ℤ^d`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-467): "By Poisson summation over `hΛ`, the
Gram matrix of `{u_{k,r}}_r` is asymptotically proportional to `G'_h(k)`". The sublattice `h(x_r + Λ)` is the image of
`ℤ^d` under the affine map `y ↦ a + Ty` (`a = hx_r`, `T = hB`).

General (namespace `GaussianLean.Poisson`, `V = EuclideanSpace ℝ ι`):
* `Decay.comp_clm`: decay is preserved by a continuous linear equivalence;
* `integral_comp_clm`: `∫ψ(Ty)dy = |det T|⁻¹∫ψ` (`map_linearMap_addHaar_eq_smul_addHaar`);
* **`angFT_affine_mod`**: `𝓕[g(a + T·)e^{-i⟨ω,T·⟩}](ξ) = |det T|⁻¹e^{-i⟨a,Uξ-ω⟩}𝓕g(Uξ - ω)` for `U = T^{-*}`
  (`⟨T⁻¹w, ξ⟩ = ⟨w, Uξ⟩`);
* **`hasSum_poisson_affine`**: `|det T|Σ_mg(a + Tm)e^{-i⟨ω,Tm⟩} = Σ_ne^{-i⟨a,ξ_n⟩}𝓕g(ξ_n)`,
  `ξ_n = -2πUn - ω` (Poisson summation over the lattice `a + Tℤ^d`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean.Poisson

open MeasureTheory Complex Set GaussianLean.Taper
open scoped Real RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι

/-- Decay is preserved by a continuous linear equivalence. -/
theorem Decay.comp_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : W → ℂ} {N : ℝ}
    (hG : Decay G N) (hN : 0 ≤ N) (T : W ≃L[ℝ] W) : Decay (fun x => G (T x)) N := by
  obtain ⟨C, hC0, hC⟩ := hG
  set c := ‖(T.symm : W →L[ℝ] W)‖
  set a := (1 + c)⁻¹
  have hc : 0 ≤ c := norm_nonneg _
  have ha : 0 < a := inv_pos.2 (by linarith)
  refine ⟨C * a ^ (-N), by positivity, fun x => ?_⟩
  refine (hC _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have hx := one_add_norm_pos' x
  have hxT : ‖x‖ ≤ c * ‖T x‖ := by
    have := (T.symm : W →L[ℝ] W).le_opNorm (T x)
    simpa using this
  have h1 : a * (1 + ‖x‖) ≤ 1 + ‖T x‖ := by
    rw [inv_mul_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (T x)]
  calc (1 + ‖T x‖) ^ (-N) ≤ (a * (1 + ‖x‖)) ^ (-N) := decay_rpow_mono (by positivity) h1 hN
    _ = a ^ (-N) * (1 + ‖x‖) ^ (-N) := Real.mul_rpow ha.le hx.le

/-- `∫ψ(Ty)dy = |det T|⁻¹∫ψ`. -/
theorem integral_comp_clm (T : V ≃L[ℝ] V) (ψ : V → ℂ) :
    ∫ y, ψ (T y) = ((|LinearMap.det (T : V →ₗ[ℝ] V)|⁻¹ : ℝ) : ℂ) * ∫ z, ψ z := by
  have hdet : LinearMap.det (T : V →ₗ[ℝ] V) ≠ 0 := by
    have := LinearEquiv.isUnit_det' T.toLinearEquiv
    exact this.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure V)) hdet
  have hme : MeasurableEmbedding (T : V → V) := T.toHomeomorph.measurableEmbedding
  rw [← hme.integral_map]
  have e : Measure.map (T : V → V) volume = Measure.map ((T : V →ₗ[ℝ] V) : V → V) volume := rfl
  rw [e, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Complex.real_smul]

/-- **Affine change of variables and modulation**:
`𝓕[g(a + T·)e^{-i⟨ω,T·⟩}](ξ) = |det T|⁻¹e^{-i⟨a,Uξ-ω⟩}𝓕g(Uξ - ω)` for `U` with `⟨T⁻¹w, ξ⟩ = ⟨w, Uξ⟩`. -/
theorem angFT_affine_mod (g : V → ℂ) (T : V ≃L[ℝ] V) (U : V →L[ℝ] V)
    (hU : ∀ w ξ : V, ⟪T.symm w, ξ⟫ = ⟪w, U ξ⟫) (a ω ξ : V) :
    angFT (fun y => g (a + T y) * Complex.exp (-(((⟪ω, T y⟫ : ℝ) : ℂ) * I))) ξ =
      ((|LinearMap.det (T : V →ₗ[ℝ] V)|⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(((⟪a, U ξ - ω⟫ : ℝ) : ℂ) * I)) * angFT g (U ξ - ω)) := by
  set φ : V → ℂ := fun z => Complex.exp (((⟪T.symm (z - a), ξ⟫ : ℝ) : ℂ) * I) *
    (g z * Complex.exp (-(((⟪ω, z - a⟫ : ℝ) : ℂ) * I)))
  have hpt : ∀ y, Complex.exp (((⟪y, ξ⟫ : ℝ) : ℂ) * I) *
      (g (a + T y) * Complex.exp (-(((⟪ω, T y⟫ : ℝ) : ℂ) * I))) = (fun w => φ (a + w)) (T y) := by
    intro y
    simp only [φ, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  unfold angFT
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_comp_clm T (fun w => φ (a + w)),
    integral_add_left_eq_self (fun z => φ z) a]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [φ]
  rw [hU, mul_left_comm, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  simp only [inner_sub_left, inner_sub_right, real_inner_comm ω z, real_inner_comm ω a]
  push_cast; ring

/-- **Poisson summation over the lattice `a + Tℤ^d`** (angular convention): for continuous `g` with `g`, `𝓕g`
decaying with exponent `N > d`, `T` invertible and `U = T^{-*}`,
`|det T|Σ_mg(a + Tm)e^{-i⟨ω,Tm⟩} = Σ_ne^{-i⟨a,ξ_n⟩}𝓕g(ξ_n)`, `ξ_n = U(-2πn) - ω`. -/
theorem hasSum_poisson_affine {g : V → ℂ} (hc : Continuous g) {N : ℝ} (hN : (Fintype.card ι : ℝ) < N)
    (hg : Decay g N) (hF : Decay (angFT g) N) (T : V ≃L[ℝ] V) (U : V ≃L[ℝ] V)
    (hU : ∀ w ξ : V, ⟪T.symm w, ξ⟫ = ⟪w, U ξ⟫) (a ω : V) :
    HasSum (fun n : ι → ℤ => Complex.exp (-(((⟪a, U (-(2 * π) • zE n) - ω⟫ : ℝ) : ℂ) * I)) *
        angFT g (U (-(2 * π) • zE n) - ω))
      ((|LinearMap.det (T : V →ₗ[ℝ] V)| : ℝ) * ∑' m : ι → ℤ, g (a + T (zE m)) *
        Complex.exp (-(((⟪ω, T (zE m)⟫ : ℝ) : ℂ) * I))) := by
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN.le
  have hdet : LinearMap.det (T : V →ₗ[ℝ] V) ≠ 0 := (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hD : 0 < |LinearMap.det (T : V →ₗ[ℝ] V)| := abs_pos.2 hdet
  set G : V → ℂ := fun y => g (a + T y) * Complex.exp (-(((⟪ω, T y⟫ : ℝ) : ℂ) * I))
  have hGc : Continuous G := by
    have h1 : Continuous fun y : V => ⟪ω, T y⟫ := continuous_const.inner T.continuous
    have h2 : Continuous fun y : V => g (a + T y) := hc.comp (continuous_const.add T.continuous)
    exact h2.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h1).mul continuous_const).neg)
  have hGd : Decay G N := by
    have h1 : Decay (fun y => g (y + a)) N := hg.comp_add hN0 a
    have h2 := h1.comp_clm hN0 T
    have h3 := h2.mul_bdd (u := fun y => Complex.exp (-(((⟪ω, T y⟫ : ℝ) : ℂ) * I))) zero_le_one
      (fun x => by rw [Complex.norm_exp]; simp)
    simpa [G, add_comm] using h3
  have hFT : angFT G = fun ξ => ((|LinearMap.det (T : V →ₗ[ℝ] V)|⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-(((⟪a, U ξ - ω⟫ : ℝ) : ℂ) * I)) * angFT g (U ξ - ω)) := by
    funext ξ; exact angFT_affine_mod g T U hU a ω ξ
  have hFd : Decay (angFT G) N := by
    rw [hFT]
    refine Decay.const_mul ?_ _
    have h1 : Decay (fun η => angFT g (η + -ω)) N := hF.comp_add hN0 (-ω)
    have h2 := h1.comp_clm hN0 U
    have h3 := h2.mul_bdd (u := fun ξ => Complex.exp (-(((⟪a, U ξ - ω⟫ : ℝ) : ℂ) * I))) zero_le_one
      (fun x => by rw [Complex.norm_exp]; simp)
    simpa [sub_eq_add_neg, mul_comm] using h3
  have hP := hasSum_poisson_euclid hGc hN hGd hFd 0
  simp only [zero_add, inner_zero_right, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one] at hP
  rw [hFT] at hP
  have hP2 := hP.mul_left ((|LinearMap.det (T : V →ₗ[ℝ] V)| : ℝ) : ℂ)
  convert hP2 using 1
  funext n
  simp only
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hD.ne', Complex.ofReal_one, one_mul]

end GaussianLean.Poisson
