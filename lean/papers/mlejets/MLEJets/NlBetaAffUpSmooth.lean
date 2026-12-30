import MLEJets.NlSparseRowsBandUnif
import MLEJets.MaternTiltClass
import MLEJets.NlBetaAffFR2Parts
import AsymptoticStats.MatrixExpansions
import GaussianLean.Matrices.QuadFormBounds
import MLEJets.Bridge.P3PcKGrid

/-!
# FR2 (iii) at the smoothed upper bracket `f̃⁺_p = f_p e^{C₄ρX̃}`, `X̃ = 2 + ½log(1+|ω|²)`

General:
* `DensityRatio.mono`, `LogGrad.mono`: the class constants can be enlarged.
* `nrmDiag_nomOn_const_mul`, `specCov_const_mul`, **`normalized_const_mul`**: the normalized matrix
  `Δ(c_N g(F·)) W Σ[g] Wᵀ Δ(c_N g(F·))` is invariant under `g ↦ cg`, `c > 0`.

Paper-specific:
* `affFplusS`: the smoothed bracket; `affFplusS_eq`: `f̃⁺_p = e^{τ₀+p₀+2Lp₁+2C₄ρ}(a+|ω|²)^{-(β₀+p₁)}(1+|ω|²)^{C₄ρ/2}`;
  `affFplus_le_affFplusS` (`X ≤ X̃`).
* **`affFplusS_up`**: FR2 (iii) at `f̃⁺_p`: `‖Δ W Σ[f̃⁺_p] Wᵀ Δ - I‖ ≤ C𝓛^{-κ₂}` for the rows of `lem:nlsparse`(a) on
  an LPR sub-design, uniformly over `p` with `β₀ + p₁ ∈ [ν₁, ν₂]` and `ρ` with `0 ≤ C₄ρ ≤ 2γ₂`,
  `(1 + K^f)^{C₄ρ} ≤ D` (`d < 2(ν₁ − γ₂)`, `2ν₂ < 2m + 2 + d`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace GaussianLean.Taper

open MeasureTheory Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

theorem DensityRatio.mono {f : V → ℝ} {Cf Mf Cf' Mf' : ℝ} (hf : DensityRatio f Cf Mf) (hC : Cf ≤ Cf')
    (hM : Mf ≤ Mf') : DensityRatio f Cf' Mf' where
  pos := hf.pos
  meas := hf.meas
  Mf_nonneg := hf.Mf_nonneg.trans hM
  ratio ω η := by
    have h1 : (1 : ℝ) ≤ 1 + ‖ω - η‖ := by have := norm_nonneg (ω - η); linarith
    have hp := (hf.pos η).le
    refine (hf.ratio ω η).trans ?_
    have hC0 : 0 ≤ Cf := le_trans zero_le_one hf.one_le_Cf
    have hr := Real.rpow_le_rpow_of_exponent_le h1 hM
    have hr0 : 0 ≤ (1 + ‖ω - η‖) ^ Mf := by positivity
    calc Cf * (1 + ‖ω - η‖) ^ Mf * f η ≤ Cf' * (1 + ‖ω - η‖) ^ Mf' * f η := by
          gcongr
          linarith

theorem LogGrad.mono {f : V → ℝ} {Cg Cg' : ℝ} (hf : LogGrad f Cg) (hC : Cg ≤ Cg') : LogGrad f Cg' where
  diff := hf.diff
  grad ω := (hf.grad ω).trans (mul_le_mul_of_nonneg_right hC (by positivity))

end GaussianLean.Taper

namespace GaussianLean

open MeasureTheory Matrix
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem nrmDiag_const_mul {ι : Type*} [DecidableEq ι] (D : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    nrmDiag (fun i => c * D i) = (Real.sqrt c)⁻¹ • nrmDiag D := by
  unfold nrmDiag
  rw [← diagonal_smul]
  congr 1; ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul hc, mul_inv]

/-- **Scale invariance of the normalized matrix**: `g ↦ cg`, `c > 0`. -/
theorem normalized_const_mul {κ' : Type*} [DecidableEq κ'] (S : Finset κ') {n : ℕ}
    (W : Matrix (S ⊕ S) (Fin n) ℝ) (μ : Measure V) (x : Fin n → V) (g : V → ℝ) (F : κ' → V) (c0 : ℝ)
    {c : ℝ} (hc : 0 < c) :
    nrmDiag (nomOn (fun k => c0 * (c * g (F k))) S) * (W * specCov μ x (fun ω => c * g ω) * Wᵀ) *
        nrmDiag (nomOn (fun k => c0 * (c * g (F k))) S) =
      nrmDiag (nomOn (fun k => c0 * g (F k)) S) * (W * specCov μ x g * Wᵀ) *
        nrmDiag (nomOn (fun k => c0 * g (F k)) S) := by
  have e : nomOn (fun k => c0 * (c * g (F k))) S = fun i => c * nomOn (fun k => c0 * g (F k)) S i := by
    ext i; rcases i with i | i <;> simp [nomOn] <;> ring
  rw [e, nrmDiag_const_mul _ hc.le, specCov_const_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hcc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  have : (Real.sqrt c)⁻¹ * (c * (Real.sqrt c)⁻¹) = 1 := by
    calc (Real.sqrt c)⁻¹ * (c * (Real.sqrt c)⁻¹) = c / (Real.sqrt c * Real.sqrt c) := by ring
      _ = 1 := by rw [hcc, div_self hc.ne']
  rw [this, one_smul]

end GaussianLean

namespace GaussianLean

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `eigenvalues_one_add_mem_of_quad` on any finite index type. -/
theorem eigenvalues_one_add_mem_of_quad' {E : Matrix ι ι ℝ} (hE : E.IsHermitian) {c C : ℝ}
    (h : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + E) *ᵥ x) ∧ x ⬝ᵥ ((1 + E) *ᵥ x) ≤ C * (x ⬝ᵥ x)) (i : ι) :
    c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C := by
  set v : ι → ℝ := ⇑(hE.eigenvectorBasis i)
  have hv : (1 + E) *ᵥ v = (1 + hE.eigenvalues i) • v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hE.mulVec_eigenvectorBasis, add_smul, one_smul]
  have hvv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hE.eigenvectorBasis i‖ = 1 := hE.eigenvectorBasis.orthonormal.1 i
    have h2 := real_inner_self_eq_norm_sq (hE.eigenvectorBasis i)
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [v] using h2
  obtain ⟨h1, h2⟩ := h v
  rw [hv, dotProduct_smul, hvv, smul_eq_mul, mul_one, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- **Operator norm from the quadratic form** on any finite index type (`norm_le_of_quad`). -/
theorem norm_le_of_quad' {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : ι → ℝ, |c ⬝ᵥ (A *ᵥ c)| ≤ B * (c ⬝ᵥ c)) : ‖A‖ ≤ B := by
  rw [← AsymptoticStats.specFun_id hA, AsymptoticStats.norm_specFun]
  refine (pi_norm_le_iff_of_nonneg hB).2 fun i => ?_
  have hq : ∀ c : ι → ℝ, (1 - B) * (c ⬝ᵥ c) ≤ c ⬝ᵥ ((1 + A) *ᵥ c) ∧
      c ⬝ᵥ ((1 + A) *ᵥ c) ≤ (1 + B) * (c ⬝ᵥ c) := fun c => by
    rw [add_mulVec, one_mulVec, dotProduct_add]
    have := abs_le.1 (h c)
    constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := eigenvalues_one_add_mem_of_quad' hA hq i
  rw [Real.norm_eq_abs, id, abs_le]; constructor <;> linarith

lemma dot_nrmDiag_sandwich (D : ι → ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((nrmDiag D * M * nrmDiag D) *ᵥ x) =
      (fun i => (Real.sqrt (D i))⁻¹ * x i) ⬝ᵥ (M *ᵥ fun i => (Real.sqrt (D i))⁻¹ * x i) := by
  unfold nrmDiag
  have e1 : (diagonal fun i => (Real.sqrt (D i))⁻¹) *ᵥ x = fun i => (Real.sqrt (D i))⁻¹ * x i := by
    ext i; simp [mulVec_diagonal]
  have e2 : x ᵥ* (diagonal fun i => (Real.sqrt (D i))⁻¹) = fun i => (Real.sqrt (D i))⁻¹ * x i := by
    ext i; simp [vecMul_diagonal, mul_comm]
  rw [← mulVec_mulVec, ← mulVec_mulVec, e1, dotProduct_mulVec, e2]

/-- **Perturbation of the normalized matrix**: if `D ≤ D' ≤ e^tD` and `Σ ≤ Σ' ≤ e^tΣ` (quadratic forms), `t ≥ 0`,
and `‖Δ(D')Σ'Δ(D') - I‖ ≤ ε ≤ 1`, then `‖Δ(D)ΣΔ(D) - I‖ ≤ e^t(1+ε) - 1`. -/
theorem norm_nrm_sub_one_le_of_bracket {M M' : Matrix ι ι ℝ} (hM : M.IsHermitian) {D D' : ι → ℝ}
    (hD : ∀ i, 0 < D i) {t ε : ℝ} (ht : 0 ≤ t) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hDD : ∀ i, D i ≤ D' i) (hD' : ∀ i, D' i ≤ Real.exp t * D i)
    (hq1 : ∀ y, y ⬝ᵥ (M *ᵥ y) ≤ y ⬝ᵥ (M' *ᵥ y)) (hq2 : ∀ y, y ⬝ᵥ (M' *ᵥ y) ≤ Real.exp t * (y ⬝ᵥ (M *ᵥ y)))
    (hN : ‖nrmDiag D' * M' * nrmDiag D' - 1‖ ≤ ε) :
    ‖nrmDiag D * M * nrmDiag D - 1‖ ≤ Real.exp t * (1 + ε) - 1 := by
  have ha : 1 ≤ Real.exp t := Real.one_le_exp ht
  set a := Real.exp t
  have hHerm : (nrmDiag D * M * nrmDiag D - 1).IsHermitian := by
    refine IsHermitian.sub ?_ isHermitian_one
    have hMt : Mᵀ = M := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hM.eq
    show (nrmDiag D * M * nrmDiag D)ᴴ = nrmDiag D * M * nrmDiag D
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, hMt]
    unfold nrmDiag
    rw [diagonal_transpose, Matrix.mul_assoc]
  refine norm_le_of_quad' hHerm (by nlinarith) fun x => ?_
  have hD'0 : ∀ i, 0 < D' i := fun i => (hD i).trans_le (hDD i)
  set y : ι → ℝ := fun i => (Real.sqrt (D i))⁻¹ * x i
  set z : ι → ℝ := fun i => Real.sqrt (D' i) * y i
  have hzy : (fun i => (Real.sqrt (D' i))⁻¹ * z i) = y := by
    ext i; simp only [z]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (hD'0 i)).ne', one_mul]
  have hxx : x ⬝ᵥ x ≤ z ⬝ᵥ z ∧ z ⬝ᵥ z ≤ a * (x ⬝ᵥ x) := by
    have hzi : ∀ i, z i * z i = D' i / D i * (x i * x i) := fun i => by
      simp only [z, y]
      have h1 := Real.mul_self_sqrt (hD'0 i).le
      have h2 := Real.mul_self_sqrt (hD i).le
      calc Real.sqrt (D' i) * ((Real.sqrt (D i))⁻¹ * x i) * (Real.sqrt (D' i) * ((Real.sqrt (D i))⁻¹ * x i))
          = (Real.sqrt (D' i) * Real.sqrt (D' i)) * (Real.sqrt (D i) * Real.sqrt (D i))⁻¹ * (x i * x i) := by
            rw [mul_inv]; ring
        _ = D' i / D i * (x i * x i) := by rw [h1, h2, div_eq_mul_inv]
    simp only [dotProduct, hzi]
    rw [Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun i _ => ?_
      have : 1 ≤ D' i / D i := (one_le_div (hD i)).2 (hDD i)
      nlinarith [mul_self_nonneg (x i)]
    · refine Finset.sum_le_sum fun i _ => ?_
      have : D' i / D i ≤ a := (div_le_iff₀ (hD i)).2 (hD' i)
      nlinarith [mul_self_nonneg (x i)]
  have hNq := abs_dotProduct_mulVec_le_opNorm (nrmDiag D' * M' * nrmDiag D' - 1) z
  rw [sub_mulVec, one_mulVec, dotProduct_sub, dot_nrmDiag_sandwich, hzy] at hNq
  have hNq' := abs_le.1 (hNq.trans (mul_le_mul_of_nonneg_right hN (dotProduct_self_star_nonneg z)))
  rw [sub_mulVec, one_mulVec, dotProduct_sub, dot_nrmDiag_sandwich]
  have hx0 : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
  have u1 := hq1 y
  have u2 := hq2 y
  obtain ⟨hz1, hz2⟩ := hxx
  rw [abs_le]
  constructor
  · -- lower: `a·yMy ≥ yM'y ≥ (1-ε)|z|² ≥ (1-ε)|x|²`
    have hlow : (1 - ε) * (x ⬝ᵥ x) ≤ a * (y ⬝ᵥ (M *ᵥ y)) := by nlinarith
    have ha2 : 0 ≤ a ^ 2 - 1 := by nlinarith
    have hfin : (x ⬝ᵥ x) * (a - 1 + ε) ≤ (a * (1 + ε) - 1) * (x ⬝ᵥ x) * a := by
      nlinarith [mul_nonneg hx0 (sq_nonneg (a - 1)), mul_nonneg hx0 (mul_nonneg hε0 ha2)]
    nlinarith
  · nlinarith

end GaussianLean

namespace MLEJets.NlBeta

open MeasureTheory Filter Topology Set GaussianLean GaussianLean.Taper GaussianLean.Skeleton MLEJets.Bridge
  MLEJets.FarBlocks
open scoped Matrix Matrix.Norms.L2Operator

variable {d : ℕ} {r : ℕ} (a : P2Vec r → ℝ) {βm β0 : ℝ} (ha : ∀ η, 0 < a η) (hdm : (d : ℝ) < 2 * βm)
  (hmβ : βm < β0) (τ0 : ℝ) (η0 : P2Vec r)

/-- The smoothed upper bracket `f̃⁺_p = f_p e^{C₄ρX̃}`, `X̃(ω) = 2 + ½log(1+|ω|²)`. -/
def affFplusS (L : ℕ → ℝ) (n : ℕ) (ρ : ℝ) (p : Fin 3 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  expFam (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω *
    Real.exp (affC4 a η0 L n * ρ * (2 + Real.log (1 + ‖ω‖ ^ 2) / 2))

/-- `f⁺_p ≤ f̃⁺_p` for `ρ ≥ 0` (`X ≤ X̃`). -/
theorem affFplus_le_affFplusS (L : ℕ → ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Fin 3 → ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    affFplus a ha hdm hmβ τ0 η0 L n ρ p ω ≤ affFplusS a ha hdm hmβ τ0 η0 L n ρ p ω := by
  unfold affFplus affFplusS
  have h0 : 0 ≤ expFam (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω := by
    unfold expFam
    rw [linkNlBeta_f0]
    have := Part1Lower.maternDens_pos (d := d) (ha η0) β0 ω
    positivity
  have hC : 0 ≤ affC4 a η0 L n := by unfold affC4; positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
  exact mul_le_mul_of_nonneg_left (X_le_Xs (norm_nonneg ω)) (by positivity)

/-- **`f̃⁺_p` is a scaled tilted Matérn density**:
`f̃⁺_p = e^{τ₀+p₀+2Lp₁+2C₄ρ}(a+|ω|²)^{-(β₀+p₁)}(1+|ω|²)^{C₄ρ/2}`. -/
theorem affFplusS_eq (L : ℕ → ℝ) (n : ℕ) (ρ : ℝ) (p : Fin 3 → ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    affFplusS a ha hdm hmβ τ0 η0 L n ρ p ω =
      Real.exp (τ0 + p 0 + 2 * L n * p 1 + 2 * (affC4 a η0 L n * ρ)) *
        (Part1Lower.maternDens (a η0) (β0 + p 1) ω *
          Part1Lower.maternDens 1 (-(affC4 a η0 L n * ρ / 2)) ω) := by
  unfold affFplusS expFam
  rw [linkNlBeta_f0, Fin.sum_univ_three]
  have hP : 0 < a η0 + ‖ω‖ ^ 2 := by have := ha η0; positivity
  have hQ : 0 < 1 + ‖ω‖ ^ 2 := by positivity
  simp only [affPsi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Part1Lower.maternDens]
  rw [Real.rpow_def_of_pos hP, Real.rpow_def_of_pos hP, Real.rpow_def_of_pos hQ]
  simp only [← Real.exp_add]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
/-- **FR2 (iii) at the smoothed upper bracket `f̃⁺_p`**: there are `C, n₀` such that at every `n` with `K_n ≥ n₀`, for
LPR weights `u` on an injective sub-design `x ∘ e` (`h ≤ C_hK_n^{-1/d}𝓛^{p_h}`), every `R ≥ 𝓛`, half-space `H`,
`S ⊆ 𝒦 = bandIdx d (2πR/L_χ) K^f H`, and every `p, ρ` with `β₀ + p₁ ∈ [ν₁, ν₂]`, `0 ≤ C₄ρ ≤ 2γ₂` and
`(1 + K^f)^{C₄ρ} ≤ D`: `‖Δ(c_N f̃⁺_p(s·)) W_S Σ[f̃⁺_p] W_Sᵀ Δ(c_N f̃⁺_p(s·)) - I‖ ≤ C𝓛^{-κ₂}`.
`lem:nlsparse`(a) uniform over `β ∈ [ν₁ − γ₂, ν₂]` (`nlsparse_rows_band_tilt`) applied to the normalized
`(a+|ω|²)^{-ν}(1+|ω|²)^{γ}` (`tilt_class`, `γ = C₄ρ/2`), and scale invariance (`normalized_const_mul`). -/
theorem affFplusS_up (hd : 1 ≤ d) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) {ν₁ ν₂ γ₂ D : ℝ} (hγ₂ : 0 ≤ γ₂) (hν₁ : (d : ℝ) < 2 * (ν₁ - γ₂))
    (hν₂ : 2 * ν₂ < 2 * (m : ℝ) + 2 + d) (hD : 0 < D) {κ₂ κ₁ Ch ph : ℝ} (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0))) :
    ∃ C n₀ : ℝ, 0 ≤ C ∧ ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
      (ρ : ℝ) (p : Fin 3 → ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights (fun i => xd n (e i)) u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → h ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc β0 (K n) ^ ph →
      ν₁ ≤ β0 + p 1 → β0 + p 1 ≤ ν₂ → 0 ≤ affC4 a η0 L n * ρ → affC4 a η0 L n * ρ ≤ 2 * γ₂ →
      (1 + nlK β0 κ₁ (K n)) ^ (affC4 a η0 L n * ρ) ≤ D →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β0 (K n) ≤ R →
      ∀ (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 *
            affFplusS a ha hdm hmβ τ0 η0 L n ρ p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplusS a ha hdm hmβ τ0 η0 L n ρ p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 *
            affFplusS a ha hdm hmβ τ0 η0 L n ρ p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          C * nlLsc β0 (K n) ^ (-κ₂) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 < β0 := by linarith
  have haη := ha η0
  set A := a η0 with hA
  set Cr : ℝ := (2 * max 1 (1 / A)) ^ ν₂ * (2 * max 1 (1 / 1)) ^ γ₂
  set Mr : ℝ := 2 * ν₂ + 2 * γ₂
  set Cg : ℝ := 2 * ν₂ * (3 / 2 + 1 / (2 * A)) + 2 * γ₂ * (3 / 2 + 1 / (2 * 1))
  set cf : ℝ := (max A 1) ^ (-ν₂)
  set Cf : ℝ := (2 / min A 1) ^ ν₂
  have hb1 : (1 : ℝ) ≤ 2 * max 1 (1 / A) := by have := le_max_left (1 : ℝ) (1 / A); linarith
  have hb2 : (1 : ℝ) ≤ 2 * max 1 (1 / 1) := by norm_num
  have hb3 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  have hmin0 : 0 < min A 1 := lt_min haη one_pos
  have hb4 : (1 : ℝ) ≤ 2 / min A 1 := by
    rw [le_div_iff₀ hmin0]; have := min_le_right A 1; linarith
  have hCr : 0 < Cr := by positivity
  have hcf : 0 < cf := by positivity
  obtain ⟨C, n₀, hC, HN⟩ := nlsparse_rows_band_tilt (d := d) hχ hne hd a0 hLχ h1 hsupp (Cr := Cr) (Mr := Mr)
    (Cg := Cg) (cf := cf) (Cf := Cf) (a := Mr) (N := d + 2 * ν₂) (b₁ := ν₁ - γ₂) (b₂ := ν₂) hCr le_rfl CW m
    hν₁ hν₂ le_rfl hcf hD (bm := ν₁ - γ₂) (by linarith) le_rfl hκ hβ0 hCh hm (κ₁ := κ₁) (ph := ph)
  refine ⟨C, n₀, hC, fun L K xd n ρ p k e u K₁ h κ hW hχK hn hh hp1 hp2 hρ0 hρ2 hDn R hR hRL H v hH S hS => ?_⟩
  set ν := β0 + p 1 with hν
  set γ := affC4 a η0 L n * ρ / 2 with hγ
  have hν0 : 0 ≤ ν := by linarith
  have hγ0 : 0 ≤ γ := by rw [hγ]; linarith
  have hγ2 : γ ≤ γ₂ := by rw [hγ]; linarith
  obtain ⟨hDR, hLG, hev, hlo, hup⟩ := tilt_class (d := d) haη one_pos hν0 hγ0
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun ω => 1 * Part1Lower.maternDens A ν ω *
    Part1Lower.maternDens 1 (-γ) ω with hg
  set c : ℝ := Real.exp (τ0 + p 0 + 2 * L n * p 1 + 2 * (affC4 a η0 L n * ρ)) with hc
  have hfun : affFplusS a ha hdm hmβ τ0 η0 L n ρ p = fun ω => c * g ω := by
    funext ω; rw [affFplusS_eq]; simp only [g, c, ν, γ, A]; ring
  rw [rowsOn_extRows_specCov, hfun]
  rw [normalized_const_mul S _ volume _ g (fun k => lcPt d (2 * Real.pi * R / Lχ) k) (tN2 χ / 2) (Real.exp_pos _)]
  have hDR' : DensityRatio g Cr Mr := by
    refine hDR.mono ?_ (by simp only [Mr]; linarith)
    simp only [Cr]
    have e1 := Real.rpow_le_rpow_of_exponent_le hb1 hp2
    have e2 := Real.rpow_le_rpow_of_exponent_le hb2 hγ2
    have : 0 ≤ (2 * max 1 (1 / A)) ^ ν := by positivity
    have : 0 ≤ (2 * max 1 ((1 : ℝ) / 1)) ^ γ := by positivity
    exact mul_le_mul e1 e2 (by positivity) (by positivity)
  have hLG' : LogGrad g Cg := by
    refine hLG.mono ?_
    simp only [Cg]
    have : 0 ≤ 3 / 2 + 1 / (2 * A) := by positivity
    nlinarith
  have hlo' : ∀ ω, cf * (1 + ‖ω‖) ^ (-(2 * ((ν - γ) + γ))) ≤ g ω := by
    intro ω
    rw [show (ν - γ) + γ = ν by ring]
    refine le_trans ?_ (hlo ω)
    have : cf ≤ (max A 1) ^ (-ν) := Real.rpow_le_rpow_of_exponent_le hb3 (by linarith)
    have : 0 ≤ (1 + ‖ω‖) ^ (-(2 * ν)) := by positivity
    rw [one_mul]; gcongr
  have hup' : ∀ ω, g ω ≤ Cf * (1 + ‖ω‖) ^ (-(2 * (ν - γ))) := by
    intro ω
    refine (hup ω).trans ?_
    rw [show -(2 * (ν - γ)) = -(2 * ν) + 2 * γ by ring, one_mul]
    have : (2 / min A 1) ^ ν ≤ Cf := Real.rpow_le_rpow_of_exponent_le hb4 hp2
    have : 0 ≤ (1 + ‖ω‖) ^ (-(2 * ν) + 2 * γ) := by positivity
    gcongr
  have hd2 : (d : ℝ) < 2 * (ν - γ) := by linarith
  have hgi : Integrable g :=
    integrable_of_power_le hDR'.meas (fun ω => (hDR'.pos ω).le) hd2 hup'
  have hDn' : (1 + nlK β0 κ₁ (K n)) ^ (2 * γ) ≤ D := by
    rw [show 2 * γ = affC4 a η0 L n * ρ by rw [hγ]; ring]; exact hDn
  exact HN (ν - γ) γ (by linarith) (by linarith) hγ0 g hDR' hLG' hev hlo' hup' hDR'.meas hgi
    (fun ω => (hDR'.pos ω).le) (fun i => xd n (e i)) u K₁ h κ hW hχK (K n) hn hh hDn' R hR hRL H v hH S hS

/-- `X̃ ≤ X + 1`: `2 + ½log(1+r²) ≤ 2 + log(1+r)`. -/
theorem Xs_le_X_add_one {r : ℝ} (hr : 0 ≤ r) : 2 + Real.log (1 + r ^ 2) / 2 ≤ (1 + Real.log (1 + r)) + 1 := by
  have h : Real.log (1 + r ^ 2) ≤ 2 * Real.log (1 + r) := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (1 + r) ^ (2 : ℝ) = (1 + r) ^ 2 by norm_cast]
    nlinarith
  linarith

/-- `f̃⁺_p ≤ e^{C₄ρ} f⁺_p` for `ρ ≥ 0`. -/
theorem affFplusS_le_exp (L : ℕ → ℝ) (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : Fin 3 → ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    affFplusS a ha hdm hmβ τ0 η0 L n ρ p ω ≤
      Real.exp (affC4 a η0 L n * ρ) * affFplus a ha hdm hmβ τ0 η0 L n ρ p ω := by
  unfold affFplus affFplusS
  have h0 : 0 ≤ expFam (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 (affPsi a η0 L n) p ω := by
    unfold expFam
    rw [linkNlBeta_f0]
    have := Part1Lower.maternDens_pos (d := d) (ha η0) β0 ω
    positivity
  have hC : 0 ≤ affC4 a η0 L n * ρ := mul_nonneg (by unfold affC4; positivity) hρ
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
  have := mul_le_mul_of_nonneg_left (Xs_le_X_add_one (norm_nonneg ω)) hC
  linarith

theorem affFplusS_integrable (L : ℕ → ℝ) (n : ℕ) (ρ : ℝ) (p : Fin 3 → ℝ) (hρ : 0 ≤ affC4 a η0 L n * ρ)
    (hν : (d : ℝ) < 2 * ((β0 + p 1) - affC4 a η0 L n * ρ / 2)) :
    Integrable (affFplusS a ha hdm hmβ τ0 η0 L n ρ p) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨hDR, -, -, -, hup⟩ := tilt_class (d := d) (ha η0) one_pos (ν := β0 + p 1) (γ := affC4 a η0 L n * ρ / 2)
    (by linarith) (by linarith)
  have hgi := integrable_of_power_le hDR.meas (fun ω => (hDR.pos ω).le) hν
    (C := 1 * (2 / min (a η0) 1) ^ (β0 + p 1)) (fun ω => (hup ω).trans_eq (by ring_nf))
  have : affFplusS a ha hdm hmβ τ0 η0 L n ρ p = fun ω => Real.exp (τ0 + p 0 + 2 * L n * p 1 +
      2 * (affC4 a η0 L n * ρ)) * (1 * Part1Lower.maternDens (a η0) (β0 + p 1) ω *
        Part1Lower.maternDens 1 (-(affC4 a η0 L n * ρ / 2)) ω) := by
    funext ω; rw [affFplusS_eq]; ring
  rw [this]; exact hgi.const_mul _

theorem affFplus_measurable (L : ℕ → ℝ) (n : ℕ) (ρ : ℝ) (p : Fin 3 → ℝ) :
    Measurable (affFplus a ha hdm hmβ τ0 η0 L n ρ p : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hf : (linkNlBeta a (affLinkData hmβ) ha hdm hmβ τ0 η0).f0 =
      fun ω : EuclideanSpace ℝ (Fin d) => Real.exp τ0 * Part1Lower.maternDens (a η0) β0 ω :=
    funext fun ω => linkNlBeta_f0 a _ ha hdm hmβ τ0 η0 ω
  have mA : Measurable fun ω : EuclideanSpace ℝ (Fin d) => a η0 + ‖ω‖ ^ 2 :=
    (measurable_norm.pow_const 2).const_add _
  have mψ : ∀ i, Measurable (affPsi a η0 L n i : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro i
    fin_cases i
    · exact measurable_const
    · exact measurable_const.sub mA.log
    · exact measurable_const
  have mS : Measurable fun ω : EuclideanSpace ℝ (Fin d) => ∑ i, p i * affPsi a η0 L n i ω :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (mψ i)
  have mX : Measurable fun ω : EuclideanSpace ℝ (Fin d) =>
      affC4 a η0 L n * ρ * (1 + Real.log (1 + ‖ω‖)) :=
    measurable_const.mul (measurable_const.add (measurable_norm.const_add 1).log)
  unfold affFplus expFam
  rw [hf]
  unfold Part1Lower.maternDens
  exact ((measurable_const.mul (mA.pow_const _)).mul (Real.measurable_exp.comp mS)).mul
    (Real.measurable_exp.comp mX)

set_option maxHeartbeats 4000000 in
/-- **FR2 (iii) at the upper bracket `f⁺_p` itself** (the form of `AffFR2` / `hUp`): from `affFplusS_up` and
`f⁺_p ≤ f̃⁺_p ≤ e^{C₄ρ}f⁺_p` (`norm_nrm_sub_one_le_of_bracket`):
`‖Δ(c_Nf⁺_p(s·)) W_S Σ[f⁺_p] W_Sᵀ Δ(c_Nf⁺_p(s·)) - I‖ ≤ e^{C₄ρ}(1 + C𝓛^{-κ₂}) - 1` whenever `C𝓛^{-κ₂} ≤ 1`. -/
theorem affFplus_up (hd : 1 ≤ d) {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : IsTaper χ) (hne : ∃ x, χ x ≠ 0)
    (a0 : Fin d → ℝ) {Lχ : ℝ} (hLχ : 0 < Lχ) (h1 : ∀ x, |χ x| ≤ 1) (hsupp : Function.support χ ⊆ cube a0 Lχ)
    (CW : ℝ) (m : ℕ) {ν₁ ν₂ γ₂ D : ℝ} (hγ₂ : 0 ≤ γ₂) (hν₁ : (d : ℝ) < 2 * (ν₁ - γ₂))
    (hν₂ : 2 * ν₂ < 2 * (m : ℝ) + 2 + d) (hD : 0 < D) {κ₂ κ₁ Ch ph : ℝ} (hκ : 0 < κ₂) (hCh : 0 < Ch)
    (hm : (d : ℝ) / (2 * β0) < (m + 1) * (1 / d - 1 / (2 * β0))) :
    ∃ C n₀ : ℝ, 0 ≤ C ∧ ∀ (L : ℕ → ℝ) (K : ℕ → ℕ) (xd : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
      (ρ : ℝ) (p : Fin 3 → ℝ) {k : ℕ} (e : Fin k → Fin (K n))
      (u : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) (K₁ : Set (EuclideanSpace ℝ (Fin d))) (h κ : ℝ),
      IsLPRWeights (fun i => xd n (e i)) u K₁ h CW κ m → (∀ x, x ∉ K₁ → χ x = 0) →
      n₀ ≤ (K n : ℝ) → h ≤ Ch * (K n : ℝ) ^ (-(1 / (d : ℝ))) * nlLsc β0 (K n) ^ ph →
      ν₁ ≤ β0 + p 1 → β0 + p 1 ≤ ν₂ → 0 ≤ ρ → affC4 a η0 L n * ρ ≤ 2 * γ₂ →
      (1 + nlK β0 κ₁ (K n)) ^ (affC4 a η0 L n * ρ) ≤ D → C * nlLsc β0 (K n) ^ (-κ₂) ≤ 1 →
      ∀ (R : ℕ) (hR : 0 < R), nlLsc β0 (K n) ≤ R →
      ∀ (H : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)), HalfSpaceLike H v →
      ∀ S ⊆ bandIdx d (2 * Real.pi * R / Lχ) (nlK β0 κ₁ (K n)) H,
        ‖nrmDiag (nomOn (fun k => tN2 χ / 2 *
            affFplus a ha hdm hmβ τ0 η0 L n ρ p (lcPt d (2 * Real.pi * R / Lχ) k)) S) *
          (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S *
            specCov volume (xd n) (affFplus a ha hdm hmβ τ0 η0 L n ρ p) *
            (rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S)ᵀ) *
          nrmDiag (nomOn (fun k => tN2 χ / 2 *
            affFplus a ha hdm hmβ τ0 η0 L n ρ p (lcPt d (2 * Real.pi * R / Lχ) k)) S) - 1‖ ≤
          Real.exp (affC4 a η0 L n * ρ) * (1 + C * nlLsc β0 (K n) ^ (-κ₂)) - 1 := by
  obtain ⟨C, n₀, hC, HN⟩ := affFplusS_up a ha hdm hmβ τ0 η0 hd hχ hne a0 hLχ h1 hsupp CW m hγ₂ hν₁ hν₂ hD hκ hCh hm
    (κ₁ := κ₁) (ph := ph)
  refine ⟨C, max n₀ 1, hC, fun L K xd n ρ p k e u K₁ h κ hW hχK hn hh hp1 hp2 hρ hρ2 hDn hε1 R hR hRL H v hH S hS =>
    ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hβ0 : 0 < β0 := by linarith
  have hC4 : 0 ≤ affC4 a η0 L n := by unfold affC4; positivity
  have ht : 0 ≤ affC4 a η0 L n * ρ := mul_nonneg hC4 hρ
  have hL0 : 0 ≤ nlLsc β0 (K n) := by
    unfold nlLsc
    exact div_nonneg (Real.log_nonneg (le_of_max_le_right hn)) (by positivity)
  have hε0 : 0 ≤ C * nlLsc β0 (K n) ^ (-κ₂) := mul_nonneg hC (Real.rpow_nonneg hL0 _)
  have hS' := HN L K xd n ρ p e u K₁ h κ hW hχK (le_of_max_le_left hn) hh hp1 hp2 ht hρ2 hDn R hR hRL H v hH S hS
  set W := rowsOn (extRows e fun k => nlRows χ u (lcPt d (2 * Real.pi * R / Lχ) k)) S
  set fp := affFplus a ha hdm hmβ τ0 η0 L n ρ p
  set fs := affFplusS a ha hdm hmβ τ0 η0 L n ρ p
  have hfs : Integrable fs := affFplusS_integrable a ha hdm hmβ τ0 η0 L n ρ p ht (by linarith)
  have hf0 : ∀ ω, 0 < fp ω := fun ω => by
    simp only [fp, affFplus, expFam]
    rw [linkNlBeta_f0]
    have := Part1Lower.maternDens_pos (d := d) (ha η0) β0 ω
    positivity
  have hle : ∀ ω, fp ω ≤ fs ω := affFplus_le_affFplusS a ha hdm hmβ τ0 η0 L n hρ p
  have hle' : ∀ ω, fs ω ≤ Real.exp (affC4 a η0 L n * ρ) * fp ω := affFplusS_le_exp a ha hdm hmβ τ0 η0 L n hρ p
  have hfp : Integrable fp := hfs.mono' (affFplus_measurable a ha hdm hmβ τ0 η0 L n ρ p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hf0 ω).le]; exact hle ω)
  have htN : 0 < tN2 χ := tN2_pos hχ hne
  have hquad : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ) (y : S ⊕ S → ℝ),
      y ⬝ᵥ ((W * specCov volume (xd n) g * Wᵀ) *ᵥ y) =
        (Wᵀ *ᵥ y) ⬝ᵥ (specCov volume (xd n) g *ᵥ (Wᵀ *ᵥ y)) := by
    intro g y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  refine norm_nrm_sub_one_le_of_bracket ?_ ?_ ht hε0 hε1 ?_ ?_ ?_ ?_ hS'
  · show (W * specCov volume (xd n) fp * Wᵀ)ᴴ = W * specCov volume (xd n) fp * Wᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, specCov_symm, Matrix.mul_assoc]
  · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
      exact mul_pos (by positivity) (hf0 _)
  · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
      exact mul_le_mul_of_nonneg_left (hle _) (by positivity)
  · intro i; rcases i with i | i <;> simp only [nomOn, Sum.elim_inl, Sum.elim_inr] <;>
      nlinarith [hle' (lcPt d (2 * Real.pi * R / Lχ) (i : Fin d → ℤ)), htN]
  · intro y
    rw [hquad, hquad]
    have := (specCov_bracket_of_ratio (xd n) hfp hfs (c := 0) (C := 1) (fun ω => by simp [(hf0 ω).le])
      (fun ω => by simpa using hle ω) (Wᵀ *ᵥ y)).2
    linarith
  · intro y
    rw [hquad, hquad]
    exact (specCov_bracket_of_ratio (xd n) hfs hfp (c := 0) (fun ω => by
      simpa using (hf0 ω).le.trans (hle ω)) hle' (Wᵀ *ᵥ y)).2

end MLEJets.NlBeta
