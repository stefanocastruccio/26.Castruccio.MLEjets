import MLEJets.Bridge.P1CorVerifyPeriodicCfChrist

/-!
# `cor:verify`(b), periodic designs, part 8: the upper half, split at `|ω| = ρ`

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *upper bound* (l.458-466).

General (namespace `MLEJets.Periodic`):
* `cs_form`: Cauchy–Schwarz `|u^*Gy|² ≤ u^*Gu·y^*Gy` for `G ⪰ 0` (from Mathlib's `Matrix.toInnerProductSpace`);
* **`bil_MGM_le`**: `Re(u^*MG⁻¹Mu) ≤ Re tr{(G⁻¹M)²}·Re(u^*Gu)` (`trace_le_of_loewner` with `K = uu^*`);
* `bil_MGM_nonneg`, **`abs_bil_MGM_le`**: `|Re(u^*MG⁻¹Mv)| ≤ Re tr{(G⁻¹M)²}(Re u^*Gu + Re v^*Gv)/2`
  (the domination used for the integrability input `hiX` of `trace_le_integral_fibreKer`);
* **`trace_le_split`**: the Bessel step combined with the pointwise Christoffel bounds, with constant `C₀` on a set
  `A` (the ball `|ω| < ρ`) and `C₁` off it: `tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ C₀∫_A tr{(G⁻¹M)²} + C₁∫_{Aᶜ} tr{(G⁻¹M)²}`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Filter Topology Matrix Set GaussianLean
open scoped ComplexOrder

section General

variable {p n : ℕ}

/-- **Cauchy–Schwarz for a positive semidefinite Hermitian form**: `|u^*Gy|² ≤ Re(u^*Gu)·Re(y^*Gy)`. -/
lemma cs_form {G : Matrix (Fin p) (Fin p) ℂ} (hG : G.PosSemidef) (u y : Fin p → ℂ) :
    ‖star u ⬝ᵥ (G *ᵥ y)‖ ^ 2 ≤ (star u ⬝ᵥ (G *ᵥ u)).re * (star y ⬝ᵥ (G *ᵥ y)).re := by
  letI := G.toSeminormedAddCommGroup hG
  letI := G.toInnerProductSpace hG
  have h := inner_mul_inner_self_le (𝕜 := ℂ) u y
  have e : ∀ a b : Fin p → ℂ, (inner ℂ a b : ℂ) = star a ⬝ᵥ (G *ᵥ b) := fun a b => dotProduct_comm _ _
  rw [e, e, e, e] at h
  have h2 : ‖star y ⬝ᵥ (G *ᵥ u)‖ = ‖star u ⬝ᵥ (G *ᵥ y)‖ := by
    rw [← conj_form hG.isHermitian, Complex.norm_conj]
  rw [h2] at h
  simpa [sq] using h

/-- `Re(u^*MG⁻¹Mu) ≤ Re tr{(G⁻¹M)²}·Re(u^*Gu)`. -/
lemma bil_MGM_le {G M : Matrix (Fin p) (Fin p) ℂ} (hG : G.PosDef) (hM : M.IsHermitian) (u : Fin p → ℂ) :
    bil (M * G⁻¹ * M) u u ≤ (G⁻¹ * M * G⁻¹ * M).trace.re * bil G u u := by
  have hK : ∀ x : Fin p → ℂ, (star x ⬝ᵥ (fibreKer (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => u) *ᵥ x)).re ≤
      bil G u u * (star x ⬝ᵥ (G⁻¹ *ᵥ x)).re := by
    refine loewner_of_quad hG fun y => ?_
    rw [quad_fibreKer]
    have e : star (fun _ : Fin 1 => star u ⬝ᵥ (G *ᵥ y)) ⬝ᵥ
        ((1 : Matrix (Fin 1) (Fin 1) ℝ).map (↑) *ᵥ fun _ : Fin 1 => star u ⬝ᵥ (G *ᵥ y)) =
        ((‖star u ⬝ᵥ (G *ᵥ y)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_one, map_apply, one_apply_eq, Complex.ofReal_one, one_mul,
        Pi.star_apply, RCLike.star_def]
      rw [Complex.conj_mul']
      push_cast; ring
    rw [e, Complex.ofReal_re]
    exact cs_form hG.posSemidef u y
  have := trace_le_of_loewner hG hM hK
  rw [trace_fibreKer] at this
  simpa [mul_comm] using this

lemma bil_MGM_nonneg {G M : Matrix (Fin p) (Fin p) ℂ} (hG : G.PosDef) (hM : M.IsHermitian) (u : Fin p → ℂ) :
    0 ≤ bil (M * G⁻¹ * M) u u := by
  have := block_integrand_nonneg hG hM 0 u
  simpa [bil] using this

lemma bil_add_add (X : Matrix (Fin p) (Fin p) ℂ) (u v : Fin p → ℂ) :
    bil X (u + v) (u + v) = bil X u u + bil X u v + bil X v u + bil X v v := by
  simp only [bil, star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re]; ring

lemma bil_sub_sub (X : Matrix (Fin p) (Fin p) ℂ) (u v : Fin p → ℂ) :
    bil X (u - v) (u - v) = bil X u u - bil X u v - bil X v u + bil X v v := by
  simp only [bil, star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]; ring

/-- **`|Re(u^*MG⁻¹Mv)| ≤ Re tr{(G⁻¹M)²}(Re u^*Gu + Re v^*Gv)/2`** (polarization of `bil_MGM_le`). -/
lemma abs_bil_MGM_le {G M : Matrix (Fin p) (Fin p) ℂ} (hG : G.PosDef) (hM : M.IsHermitian) (u v : Fin p → ℂ) :
    |bil (M * G⁻¹ * M) u v| ≤ (G⁻¹ * M * G⁻¹ * M).trace.re * (bil G u u + bil G v v) / 2 := by
  have hXh : (M * G⁻¹ * M).IsHermitian := by
    have := isHermitian_mul_mul_conjTranspose M hG.isHermitian.inv
    rwa [hM.eq] at this
  set T := (G⁻¹ * M * G⁻¹ * M).trace.re
  have hT : 0 ≤ T := trace_GinvM_sq_nonneg hG hM
  have a1 := bil_MGM_le hG hM (u + v)
  have a2 := bil_MGM_le hG hM (u - v)
  have b1 := bil_MGM_nonneg hG hM (u + v)
  have b2 := bil_MGM_nonneg hG hM (u - v)
  simp only [bil_add_add, bil_sub_sub, bil_symm hXh v u, bil_symm hG.isHermitian v u] at a1 b1 a2 b2
  rw [abs_le]
  constructor <;> nlinarith

variable {α : Type*} [MeasurableSpace α]

/-- **The upper half of `thm:gdperiodic`, split at `|ω| = ρ`**: the Bessel step `trace_le_integral_fibreKer`
combined with the pointwise Christoffel bound `trace_fibreKer_le`, with constant `C₀` on `A` and `C₁` off `A`:
`tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ C₀∫_A Re tr{(G⁻¹M)²} + C₁∫_{Aᶜ} Re tr{(G⁻¹M)²}`. -/
theorem trace_le_split (ν : Measure α) (G M : α → Matrix (Fin p) (Fin p) ℂ)
    (c : Fin n → α → Fin p → ℂ) (S Sd : Matrix (Fin n) (Fin n) ℝ)
    (hGh : ∀ ω, (G ω).IsHermitian) (hG : ∀ᵐ ω ∂ν, (G ω).PosDef) (hM : ∀ ω, (M ω).IsHermitian)
    (hS : ∀ j k, S j k = ∫ ω, bil (G ω) (c j ω) (c k ω) ∂ν)
    (hSd : ∀ j k, Sd j k = ∫ ω, bil (M ω) (c j ω) (c k ω) ∂ν) (hSpsd : S.PosSemidef)
    (hSu : IsUnit S.det) (hST : Sᵀ = S)
    (hiG : ∀ j k, Integrable (fun ω => bil (G ω) (c j ω) (c k ω)) ν)
    (hiM : ∀ j k, Integrable (fun ω => bil (M ω) (c j ω) (c k ω)) ν)
    (hiX : ∀ j k, Integrable (fun ω => bil (M ω * (G ω)⁻¹ * M ω) (c j ω) (c k ω)) ν)
    (hT : Integrable (fun ω => ((G ω)⁻¹ * M ω * (G ω)⁻¹ * M ω).trace.re) ν)
    {A : Set α} (hA : MeasurableSet A) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hchr0 : ∀ᵐ ω ∂ν, ω ∈ A → ∀ (y : Fin p → ℂ) (u : Fin n → ℂ),
      ‖star y ⬝ᵥ (G ω *ᵥ ∑ j, u j • c j ω)‖ ^ 2 ≤
        C₀ * (star y ⬝ᵥ (G ω *ᵥ y)).re * (star u ⬝ᵥ (S.map (↑) *ᵥ u)).re)
    (hchr1 : ∀ᵐ ω ∂ν, ω ∉ A → ∀ (y : Fin p → ℂ) (u : Fin n → ℂ),
      ‖star y ⬝ᵥ (G ω *ᵥ ∑ j, u j • c j ω)‖ ^ 2 ≤
        C₁ * (star y ⬝ᵥ (G ω *ᵥ y)).re * (star u ⬝ᵥ (S.map (↑) *ᵥ u)).re) :
    (S⁻¹ * Sd * S⁻¹ * Sd).trace ≤
      C₀ * ∫ ω in A, ((G ω)⁻¹ * M ω * (G ω)⁻¹ * M ω).trace.re ∂ν +
        C₁ * ∫ ω in Aᶜ, ((G ω)⁻¹ * M ω * (G ω)⁻¹ * M ω).trace.re ∂ν := by
  refine (trace_le_integral_fibreKer ν G M c S Sd hGh hG hM hS hSd hSpsd hiG hiM hiX).trans ?_
  set T := fun ω => ((G ω)⁻¹ * M ω * (G ω)⁻¹ * M ω).trace.re
  have hXi : Integrable (fun ω => (M ω * (G ω)⁻¹ * M ω * fibreKer S⁻¹ (fun j => c j ω)).trace.re) ν := by
    simp only [trace_fibreKer]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hiX k j).const_mul _
  have i0 : Integrable (A.indicator fun ω => C₀ * T ω) ν := (hT.const_mul C₀).indicator hA
  have i1 : Integrable (Aᶜ.indicator fun ω => C₁ * T ω) ν := (hT.const_mul C₁).indicator hA.compl
  calc _ ≤ ∫ ω, (A.indicator (fun ω => C₀ * T ω) ω + Aᶜ.indicator (fun ω => C₁ * T ω) ω) ∂ν := by
        refine integral_mono_ae hXi (i0.add i1) ?_
        filter_upwards [hG, hchr0, hchr1] with ω hGω h0 h1
        by_cases hω : ω ∈ A
        · simp only [indicator_of_mem hω, indicator_of_notMem (notMem_compl_iff.2 hω), add_zero]
          exact trace_fibreKer_le hGω (hM ω) hSu hST (fun j => c j ω) hC₀ (h0 hω)
        · simp only [indicator_of_notMem hω, indicator_of_mem (mem_compl hω), zero_add]
          exact trace_fibreKer_le hGω (hM ω) hSu hST (fun j => c j ω) hC₁ (h1 hω)
    _ = _ := by
        rw [integral_add i0 i1, integral_indicator hA, integral_indicator hA.compl, integral_const_mul,
          integral_const_mul]

end General

end MLEJets.Periodic
