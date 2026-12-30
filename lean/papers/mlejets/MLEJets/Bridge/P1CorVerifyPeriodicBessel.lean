import MLEJets.Bridge.P1CorVerifyPeriodicAlias

/-!
# `cor:verify`(b), periodic designs, part 5: the Bessel step in fibre coordinates

Paper: `supp/part1.tex`, proof of `thm:gdperiodic` (l.452-462), *fibre representation* and *upper bound*.

General (namespace `MLEJets.Periodic`, any measure `ν`; in the paper `ν` is Lebesgue measure on the cell
`C_{h,Λ}`):
* `bil X u v = Re(u^*Xv)`, `bil_symm`, `bil_sum` (bilinearity over real coefficients);
* `dot_mulVec_of_integral`: if `R_{jk} = ∫ Re(c_j^*Yc_k)`, then `aᵀRb = ∫ Re(A^*YB)`, `A = Σa_jc_j`;
* `block_integrand_nonneg`: `Re(A^*GA) + 2Re(A^*MB) + Re(B^*MG⁻¹MB) = Re(Z^*GZ) ≥ 0`, `Z = A + G⁻¹MB`;
* `fibreKer W c = Σ_{jk}W_{jk}c_jc_k^*` and `trace_fibreKer`: `Re tr(X·fibreKer W c) = Σ_{jk}W_{jk}Re(c_k^*Xc_j)`;
* **`trace_le_integral_fibreKer`**: **the Bessel step of the upper bound**. If the design Gram matrices are
  periodised, `Σ_{jk} = ∫ Re(c_j^*G c_k)` and `Σ̇_{jk} = ∫ Re(c_j^*M c_k)` (`c_j` the fibre of `e_{t_j}`), with
  `G ≻ 0` a.e. and `M` Hermitian, then
  `tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≤ ∫ Re tr(MG⁻¹M K_T)`, `K_T = Σ_{jk}(Σ⁻¹)_{jk}c_jc_k^*`.
  This is `tr(ΠS̃ΠS̃) ≤ tr(ΠS̃²Π) = ∫ tr(M_hG_h⁻¹M_hK_T)` of the paper, proved through the matrix Bessel inequality
  `trace_inv_mul_le_of_block` with `Q_{jk} = ∫ Re(c_j^*MG⁻¹Mc_k)` (the Gram matrix of `S̃e_t`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Filter Topology Matrix Set GaussianLean
open scoped ComplexOrder

section Bessel

variable {p n : ℕ}

/-- `Re(u^*Xv)`. -/
def bil (X : Matrix (Fin p) (Fin p) ℂ) (u v : Fin p → ℂ) : ℝ := (star u ⬝ᵥ (X *ᵥ v)).re

lemma bil_symm {X : Matrix (Fin p) (Fin p) ℂ} (hX : X.IsHermitian) (u v : Fin p → ℂ) :
    bil X u v = bil X v u := by
  unfold bil; rw [← conj_form hX u v, Complex.conj_re]

lemma form_sum (X : Matrix (Fin p) (Fin p) ℂ) (c : Fin n → Fin p → ℂ) (a b : Fin n → ℝ) :
    star (∑ j, (a j : ℂ) • c j) ⬝ᵥ (X *ᵥ ∑ k, (b k : ℂ) • c k) =
      ∑ j, ∑ k, ((a j * b k : ℝ) : ℂ) * (star (c j) ⬝ᵥ (X *ᵥ c k)) := by
  simp only [star_sum, star_smul, mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  push_cast; ring

lemma bil_sum (X : Matrix (Fin p) (Fin p) ℂ) (c : Fin n → Fin p → ℂ) (a b : Fin n → ℝ) :
    bil X (∑ j, (a j : ℂ) • c j) (∑ k, (b k : ℂ) • c k) = ∑ j, ∑ k, a j * b k * bil X (c j) (c k) := by
  unfold bil
  rw [form_sum]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]

variable {α : Type*} [MeasurableSpace α]

/-- `aᵀRb = ∫ Re(A^*YB)` for `R_{jk} = ∫ Re(c_j^*Yc_k)`. -/
lemma dot_mulVec_of_integral (ν : Measure α) (R : Matrix (Fin n) (Fin n) ℝ) (Y : α → Matrix (Fin p) (Fin p) ℂ)
    (c : Fin n → α → Fin p → ℂ) (hR : ∀ j k, R j k = ∫ ω, bil (Y ω) (c j ω) (c k ω) ∂ν)
    (hint : ∀ j k, Integrable (fun ω => bil (Y ω) (c j ω) (c k ω)) ν) (a b : Fin n → ℝ) :
    a ⬝ᵥ (R *ᵥ b) = ∫ ω, bil (Y ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (b k : ℂ) • c k ω) ∂ν := by
  simp only [bil_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hint j k).const_mul _]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (hint j k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, hR]; ring

/-- **The block integrand is a square**: `Re(A^*GA) + 2Re(A^*MB) + Re(B^*MG⁻¹MB) = Re(Z^*GZ) ≥ 0`. -/
lemma block_integrand_nonneg {G M : Matrix (Fin p) (Fin p) ℂ} (hG : G.PosDef) (hM : M.IsHermitian)
    (A B : Fin p → ℂ) : 0 ≤ bil G A A + 2 * bil M A B + bil (M * G⁻¹ * M) B B := by
  have hGh : G.IsHermitian := hG.1
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit
  set Y := G⁻¹ *ᵥ (M *ᵥ B)
  have hGY : G *ᵥ Y = M *ᵥ B := by
    rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have e : bil G (A + Y) (A + Y) = bil G A A + 2 * bil M A B + bil (M * G⁻¹ * M) B B := by
    have h1 : bil G A Y = bil M A B := by simp only [bil, hGY]
    have h2 : bil G Y A = bil M A B := by rw [bil_symm hGh, h1]
    have h3 : bil G Y Y = bil (M * G⁻¹ * M) B B := by
      have : bil G Y Y = bil M Y B := by simp only [bil, hGY]
      rw [this, bil_symm hM]
      simp only [bil, Y, mulVec_mulVec, Matrix.mul_assoc]
    have hexp : bil G (A + Y) (A + Y) = bil G A A + bil G A Y + bil G Y A + bil G Y Y := by
      simp only [bil, star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re]; ring
    rw [hexp, h1, h2, h3]; ring
  rw [← e]
  exact (Complex.nonneg_iff.1 (hG.posSemidef.dotProduct_mulVec_nonneg (A + Y))).1

/-- The fibre kernel `Σ_{jk}W_{jk}c_jc_k^*`. -/
def fibreKer (W : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → Fin p → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r s => ∑ j, ∑ k, (W j k : ℂ) * (c j r * (starRingEnd ℂ) (c k s))

lemma sum4_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (t : ι → ι → κ → κ → ℂ) :
    ∑ i, ∑ s, ∑ j, ∑ k, t i s j k = ∑ j, ∑ k, ∑ i, ∑ s, t i s j k := by
  calc _ = ∑ i, ∑ j, ∑ k, ∑ s, t i s j k := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ s, t i s j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

lemma trace_fibreKer (X : Matrix (Fin p) (Fin p) ℂ) (W : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → Fin p → ℂ) :
    (X * fibreKer W c).trace.re = ∑ j, ∑ k, W j k * bil X (c k) (c j) := by
  have : (X * fibreKer W c).trace = ∑ j, ∑ k, (W j k : ℂ) * (star (c k) ⬝ᵥ (X *ᵥ c j)) := by
    calc (X * fibreKer W c).trace
        = ∑ i, ∑ s, ∑ j, ∑ k, X i s * ((W j k : ℂ) * (c j s * (starRingEnd ℂ) (c k i))) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, fibreKer, Matrix.of_apply, Finset.mul_sum]
      _ = ∑ j, ∑ k, ∑ i, ∑ s, X i s * ((W j k : ℂ) * (c j s * (starRingEnd ℂ) (c k i))) := sum4_comm _
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
          ring
  rw [this]
  simp only [Complex.re_sum, Complex.re_ofReal_mul, bil]

/-- **The Bessel step of the upper half of `thm:gdperiodic`** (in fibre coordinates). -/
theorem trace_le_integral_fibreKer (ν : Measure α) (G M : α → Matrix (Fin p) (Fin p) ℂ)
    (c : Fin n → α → Fin p → ℂ) (S Sd : Matrix (Fin n) (Fin n) ℝ)
    (hGh : ∀ ω, (G ω).IsHermitian) (hG : ∀ᵐ ω ∂ν, (G ω).PosDef) (hM : ∀ ω, (M ω).IsHermitian)
    (hS : ∀ j k, S j k = ∫ ω, bil (G ω) (c j ω) (c k ω) ∂ν)
    (hSd : ∀ j k, Sd j k = ∫ ω, bil (M ω) (c j ω) (c k ω) ∂ν) (hSpsd : S.PosSemidef)
    (hiG : ∀ j k, Integrable (fun ω => bil (G ω) (c j ω) (c k ω)) ν)
    (hiM : ∀ j k, Integrable (fun ω => bil (M ω) (c j ω) (c k ω)) ν)
    (hiX : ∀ j k, Integrable (fun ω => bil (M ω * (G ω)⁻¹ * M ω) (c j ω) (c k ω)) ν) :
    (S⁻¹ * Sd * S⁻¹ * Sd).trace ≤
      ∫ ω, (M ω * (G ω)⁻¹ * M ω * fibreKer S⁻¹ (fun j => c j ω)).trace.re ∂ν := by
  have hXh : ∀ ω, (M ω * (G ω)⁻¹ * M ω).IsHermitian := fun ω => by
    have := isHermitian_mul_mul_conjTranspose (M ω) (hGh ω).inv
    rwa [(hM ω).eq] at this
  set Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k => ∫ ω, bil (M ω * (G ω)⁻¹ * M ω) (c j ω) (c k ω) ∂ν
  have hSdT : Sdᵀ = Sd := by
    ext j k; simp only [transpose_apply, hSd]
    exact integral_congr_ae (Eventually.of_forall fun ω => bil_symm (hM ω) _ _)
  have hQT : Qᵀ = Q := by
    ext j k; simp only [Q, transpose_apply, of_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω => bil_symm (hXh ω) _ _)
  have hblock : ∀ a b : Fin n → ℝ, 0 ≤ a ⬝ᵥ (S *ᵥ a) + 2 * (a ⬝ᵥ (Sd *ᵥ b)) + b ⬝ᵥ (Q *ᵥ b) := by
    intro a b
    rw [dot_mulVec_of_integral ν S G c hS hiG, dot_mulVec_of_integral ν Sd M c hSd hiM,
      dot_mulVec_of_integral ν Q (fun ω => M ω * (G ω)⁻¹ * M ω) c (fun j k => rfl) hiX]
    have i1 : Integrable (fun ω => bil (G ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (a k : ℂ) • c k ω)) ν := by
      simp only [bil_sum]
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hiG j k).const_mul _
    have i2 : Integrable (fun ω => bil (M ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (b k : ℂ) • c k ω)) ν := by
      simp only [bil_sum]
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hiM j k).const_mul _
    have i3 : Integrable (fun ω => bil (M ω * (G ω)⁻¹ * M ω) (∑ j, (b j : ℂ) • c j ω)
        (∑ k, (b k : ℂ) • c k ω)) ν := by
      simp only [bil_sum]
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hiX j k).const_mul _
    have key : ∫ ω, (bil (G ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (a k : ℂ) • c k ω) +
        2 * bil (M ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (b k : ℂ) • c k ω) +
        bil (M ω * (G ω)⁻¹ * M ω) (∑ j, (b j : ℂ) • c j ω) (∑ k, (b k : ℂ) • c k ω)) ∂ν =
        ∫ ω, bil (G ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (a k : ℂ) • c k ω) ∂ν +
        2 * ∫ ω, bil (M ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (b k : ℂ) • c k ω) ∂ν +
        ∫ ω, bil (M ω * (G ω)⁻¹ * M ω) (∑ j, (b j : ℂ) • c j ω) (∑ k, (b k : ℂ) • c k ω) ∂ν := by
      have i12 : Integrable (fun ω => bil (G ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (a k : ℂ) • c k ω) +
          2 * bil (M ω) (∑ j, (a j : ℂ) • c j ω) (∑ k, (b k : ℂ) • c k ω)) ν := i1.add (i2.const_mul 2)
      rw [integral_add i12 i3, integral_add i1 (i2.const_mul 2), integral_const_mul]
    rw [← key]
    refine integral_nonneg_of_ae (hG.mono fun ω hω => ?_)
    exact block_integrand_nonneg hω (hM ω) _ _
  have hB := trace_inv_mul_le_of_block S Sd Q hSpsd hSdT hQT hblock
  refine hB.trans (le_of_eq ?_)
  have hQ : ∀ j k, Q j k = ∫ ω, bil (M ω * (G ω)⁻¹ * M ω) (c j ω) (c k ω) ∂ν := fun j k => rfl
  simp only [trace_fibreKer]
  have h1 : ∀ j, ∫ ω, ∑ k, S⁻¹ j k * bil (M ω * (G ω)⁻¹ * M ω) (c k ω) (c j ω) ∂ν =
      ∑ k, S⁻¹ j k * ∫ ω, bil (M ω * (G ω)⁻¹ * M ω) (c k ω) (c j ω) ∂ν := fun j => by
    refine (integral_finsetSum _ fun k _ => (hiX k j).const_mul (S⁻¹ j k)).trans ?_
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have h0 : ∫ ω, ∑ j, ∑ k, S⁻¹ j k * bil (M ω * (G ω)⁻¹ * M ω) (c k ω) (c j ω) ∂ν =
      ∑ j, ∫ ω, ∑ k, S⁻¹ j k * bil (M ω * (G ω)⁻¹ * M ω) (c k ω) (c j ω) ∂ν :=
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hiX k j).const_mul (S⁻¹ j k)
  rw [h0]
  simp only [h1, Matrix.trace, Matrix.diag, Matrix.mul_apply, hQ]

/-! ### `K_T ≤ C G⁻¹` from the Christoffel bound on fibres -/

lemma quad_fibreKer (W : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → Fin p → ℂ) (x : Fin p → ℂ) :
    star x ⬝ᵥ (fibreKer W c *ᵥ x) =
      star (fun j => star (c j) ⬝ᵥ x) ⬝ᵥ (W.map (↑) *ᵥ fun j => star (c j) ⬝ᵥ x) := by
  calc star x ⬝ᵥ (fibreKer W c *ᵥ x)
      = ∑ r, ∑ s, ∑ j, ∑ k, (starRingEnd ℂ) (x r) * ((W j k : ℂ) * (c j r * (starRingEnd ℂ) (c k s)) * x s) := by
        simp only [dotProduct, mulVec, fibreKer, of_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
          Finset.sum_mul]
    _ = ∑ j, ∑ k, ∑ r, ∑ s, (starRingEnd ℂ) (x r) * ((W j k : ℂ) * (c j r * (starRingEnd ℂ) (c k s)) * x s) :=
        sum4_comm _
    _ = _ := by
        simp only [dotProduct, mulVec, map_apply, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
          Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        ring

/-- **`(Gy)^*K_T(Gy) ≤ C y^*Gy`** from the Christoffel bound `|y^*Gφ|² ≤ C y^*Gy ‖φ‖²` for the fibres
`φ = Σ_ju_jc_j` (`‖φ‖² = u^*Σu`), `K_T = Σ_{jk}(Σ⁻¹)_{jk}c_jc_k^*`: the extremal `u = Σ⁻¹v`, `v_j = c_j^*Gy`. -/
theorem fibreKer_quad_le {G : Matrix (Fin p) (Fin p) ℂ} (hGh : G.IsHermitian) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsUnit S.det) (hSsym : Sᵀ = S) (c : Fin n → Fin p → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hGy : ∀ y : Fin p → ℂ, 0 ≤ (star y ⬝ᵥ (G *ᵥ y)).re)
    (hchr : ∀ (y : Fin p → ℂ) (u : Fin n → ℂ), ‖star y ⬝ᵥ (G *ᵥ ∑ j, u j • c j)‖ ^ 2 ≤
      C * (star y ⬝ᵥ (G *ᵥ y)).re * (star u ⬝ᵥ (S.map (↑) *ᵥ u)).re) (y : Fin p → ℂ) :
    (star (G *ᵥ y) ⬝ᵥ (fibreKer S⁻¹ c *ᵥ (G *ᵥ y))).re ≤ C * (star y ⬝ᵥ (G *ᵥ y)).re := by
  set x := G *ᵥ y
  set v : Fin n → ℂ := fun j => star (c j) ⬝ᵥ x
  set Wc : Matrix (Fin n) (Fin n) ℂ := (S⁻¹).map (↑)
  set Sc : Matrix (Fin n) (Fin n) ℂ := S.map (↑)
  set u := Wc *ᵥ v
  set q := star v ⬝ᵥ (Wc *ᵥ v)
  have hWsym : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hSsym]
  have hWc : Wcᴴ = Wc := by
    ext j k
    simp only [Wc, conjTranspose_apply, map_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← transpose_apply (S⁻¹) k j, hWsym]
  have hWS : Wc * Sc = 1 := by
    show (S⁻¹).map Complex.ofRealHom * S.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, nonsing_inv_mul _ hS]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have e1 : star x ⬝ᵥ (fibreKer S⁻¹ c *ᵥ x) = q := quad_fibreKer _ _ _
  have e2 : star u ⬝ᵥ (Sc *ᵥ u) = q := by
    simp only [u, star_mulVec, hWc, q]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hWS, Matrix.one_mul]
  have e3 : star y ⬝ᵥ (G *ᵥ ∑ j, u j • c j) = (starRingEnd ℂ) q := by
    rw [← conj_form hGh]
    congr 1
    have : star (∑ j, u j • c j) ⬝ᵥ x = star u ⬝ᵥ v := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul,
        v, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
    simp only [u, star_mulVec, hWc, q]
    rw [← dotProduct_mulVec]
  have h := hchr y u
  rw [e3, e2, Complex.norm_conj] at h
  rw [e1]
  have hq : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
    have := Complex.abs_re_le_norm q
    nlinarith [abs_nonneg q.re, sq_abs q.re]
  have hA := hGy y
  rcases le_or_gt q.re 0 with hq0 | hq0
  · exact hq0.trans (mul_nonneg hC hA)
  · have : q.re * q.re ≤ (C * (star y ⬝ᵥ (G *ᵥ y)).re) * q.re := by nlinarith
    exact le_of_mul_le_mul_right this hq0

/-- **The pointwise upper bound** `Re tr(MG⁻¹MK_T) ≤ C Re tr((G⁻¹M)²)`, from the Christoffel bound on fibres. -/
theorem trace_fibreKer_le {G M : Matrix (Fin p) (Fin p) ℂ} (hG : G.PosDef) (hM : M.IsHermitian)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsUnit S.det) (hSsym : Sᵀ = S) (c : Fin n → Fin p → ℂ) {C : ℝ}
    (hC : 0 ≤ C)
    (hchr : ∀ (y : Fin p → ℂ) (u : Fin n → ℂ), ‖star y ⬝ᵥ (G *ᵥ ∑ j, u j • c j)‖ ^ 2 ≤
      C * (star y ⬝ᵥ (G *ᵥ y)).re * (star u ⬝ᵥ (S.map (↑) *ᵥ u)).re) :
    (M * G⁻¹ * M * fibreKer S⁻¹ c).trace.re ≤ C * (G⁻¹ * M * G⁻¹ * M).trace.re :=
  trace_le_of_loewner hG hM (loewner_of_quad hG (fibreKer_quad_le hG.1 hS hSsym c hC
    (fun y => (Complex.nonneg_iff.1 (hG.posSemidef.dotProduct_mulVec_nonneg y)).1) hchr))

end Bessel

end MLEJets.Periodic
