import MLEJets.Bridge.P1CorVerifyPeriodicTaperSharp
import MLEJets.Bridge.P1CorVerifyPeriodicRealifyOp

/-!
# `cor:verify`(b), periodic designs, part 32: the whitened taper test matrix and its operator bound

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.472-478). The test matrix `U` has one column per
block `k_m = (2π/L)m` (`m ∈ K`) and direction `r ∈ Fin p`: the whitened tapered vector
`v^{k_m}_{D(k_m)S_me_r}`, columns enumerated by an equivalence `Fin M ≃ K × Fin p`. For coefficients `c`,
`Uc = Σ_m v^{k_m}_{D(k_m)S_mz_m}` with `z_{m,r} = c_{(m,r)}` (`taperCols_mulVec`), so the sharp bound
`taperGram_sharp_op` is the operator bound `Re((Uc)^*Σ(Uc)) ≤ g|c|²` (`taperCols_op_le`), the input of
`trace_info_ge_test_complex_op'`.

Pattern-level (`MLEJets.Periodic.PerPattern`):
* `taperVecY_sum`: `v_y` is linear in `y`;
* `taperCols`, `zOf`; **`taperCols_mulVec`**, `sum_normSq_zOf`;
* `quad_specCov_eq`: `(Uc)^*Σ_C(Uc) = Σ_{jj'}\bar V_jV_{j'}Σ_{jj'}`;
* **`taperCols_op_le`**: block Gram bound `⇒` operator bound `Re((Uc)^*Σ(Uc)) ≤ g|c|²`;
* **`taperCols_info_ge`**: `(Re tr(𝔅U^*Σ̇U))²/(g²·2Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)` for the whitened taper test matrix;
* `blkSym` (`𝔅 = ⊕_m𝔅_m`), **`trace_blkSym_mul`**, `blkSym_isHermitian`, **`trace_blkSym_sq`** (`tr𝔅² = Σ_mtr𝔅_m²`);
* `covForm`, `blockX` (`X_{m,sr} = w_s^*Σ_gw_r`), `quad_blockX`, **`trace_blockX`**, **`trace_blkSym_taperCols`**
  (`tr(𝔅U^*Σ_gU) = Σ_mtr(𝔅_mX_m)`), `qErr`, **`trace_blockX_approx`** (per-block numerator `≈` its `q = 0` form).

General (namespace `MLEJets.Periodic`): **`trace_herm_mul`**: `tr(BX) = Σ_iλ_iu_i^*Xu_i` (spectral theorem).

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `v_y` is linear in `y`. -/
lemma taperVecY_sum (h : ℝ) (χ : E → ℂ) (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → Fin p → ℂ) (j : Fin n) :
    P.taperVecY h χ k rr lam (∑ i ∈ s, c i • y i) j = ∑ i ∈ s, c i * P.taperVecY h χ k rr lam (y i) j := by
  simp only [taperVecY, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring

/-- **The whitened taper test matrix**: column `i ↦ (m, r) = e i` is `v^{k_m}_{D(k_m)S_me_r}`. -/
def taperCols (h : ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ} (e : Fin M ≃ K × Fin p) :
    Matrix (Fin n) (Fin M) ℂ :=
  Matrix.of fun j i => P.taperVecY h χ (WithLp.ofLp (lat L (e i).1)) rr lam
    (P.Dph h (WithLp.ofLp (lat L (e i).1)) *ᵥ (S (e i).1 *ᵥ Pi.single (e i).2 1)) j

/-- The block coefficients `z_{m,r} = c_{e⁻¹(m,r)}` (`0` off `K`). -/
def zOf (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) (c : Fin M → ℂ) (m : Fin d → ℤ) : Fin p → ℂ :=
  fun r => if hm : m ∈ K then c (e.symm (⟨m, hm⟩, r)) else 0

lemma zOf_eq_sum (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) (c : Fin M → ℂ) (m : K) :
    zOf K e c m = ∑ r, c (e.symm (m, r)) • Pi.single r 1 := by
  funext s
  simp only [zOf, m.2, dite_true, Subtype.coe_eta, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- **`Uc = Σ_m v^{k_m}_{D(k_m)S_mz_m}`**. -/
theorem taperCols_mulVec (h : ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (c : Fin M → ℂ) :
    P.taperCols h χ L rr lam K S e *ᵥ c = fun j => ∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
      (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ zOf K e c m)) j := by
  funext j
  simp only [mulVec, dotProduct, taperCols, Matrix.of_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [zOf_eq_sum, mulVec_sum, mulVec_sum]
  simp only [mulVec_smul]
  rw [P.taperVecY_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Equiv.apply_symm_apply]
  ring

lemma sum_normSq_zOf (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p) (c : Fin M → ℂ) :
    ∑ m ∈ K, (star (zOf K e c m) ⬝ᵥ zOf K e c m).re = ∑ i, ‖c i‖ ^ 2 := by
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MLEJets.Periodic.re_star_dot_self]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [zOf, m.2, dite_true, Subtype.coe_eta]

/-- The Hermitian form of the complexified covariance on a vector `V`. -/
lemma quad_specCov_eq {n : ℕ} (Sg : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℂ) :
    star V ⬝ᵥ (Sg.map (fun x : ℝ => (x : ℂ)) *ᵥ V) =
      ∑ j, ∑ j', (starRingEnd ℂ) (V j) * V j' * (Sg j j' : ℂ) := by
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

/-- **From the block Gram bound to the operator bound on the test matrix**: if
`Re(V_z^*Σ_gV_z) ≤ g·Σ_{m∈K}|z_m|²` for every block family `z` (`V_z = Σ_mv^{k_m}_{D(k_m)S_mz_m}`; this is the form
of `taperGram_sharp_op`), then `Re((Uc)^*Σ_g(Uc)) ≤ g|c|²` for the whitened taper test matrix `U`. -/
theorem taperCols_op_le (h : ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (Sg : Matrix (Fin n) (Fin n) ℝ) {g : ℝ}
    (hG : ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') * (Sg j j' : ℂ)).re ≤
        g * ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re)
    {M : ℕ} (e : Fin M ≃ K × Fin p) (c : Fin M → ℂ) :
    (star (P.taperCols h χ L rr lam K S e *ᵥ c) ⬝ᵥ
      (Sg.map (fun x : ℝ => (x : ℂ)) *ᵥ (P.taperCols h χ L rr lam K S e *ᵥ c))).re ≤ g * ∑ i, ‖c i‖ ^ 2 := by
  rw [quad_specCov_eq, ← sum_normSq_zOf K e c, P.taperCols_mulVec]
  exact hG (zOf K e c)

/-- **The lower half of `thm:gdperiodic` for the whitened taper test matrix**: under the block Gram bound of
`taperCols_op_le` with `Σ_g = Σ` (`g > 0`), for real symmetric `Σ̇` and Hermitian `𝔅` with `Re tr(𝔅²) > 0`,
`(Re tr(𝔅U^*Σ̇U))²/(g²·2Re tr(𝔅²)) ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)`. With `g = C_ηA^{-2} + E_h|K|p/c` from `taperGram_sharp_op`
this is the information lower bound with the sharp constant. -/
theorem taperCols_info_ge (h : ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (K : Finset (Fin d → ℤ)) (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {Sg Sd : Matrix (Fin n) (Fin n) ℝ}
    (hSg : Sg.PosDef) (hSd : Sdᵀ = Sd) {g : ℝ} (hg0 : 0 < g)
    (hG : ∀ z : (Fin d → ℤ) → Fin p → ℂ,
      (∑ j, ∑ j', (starRingEnd ℂ) (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j) *
        (∑ m ∈ K, P.taperVecY h χ (WithLp.ofLp (lat L m)) rr lam
          (P.Dph h (WithLp.ofLp (lat L m)) *ᵥ (S m *ᵥ z m)) j') * (Sg j j' : ℂ)).re ≤
        g * ∑ m ∈ K, (star (z m) ⬝ᵥ z m).re)
    {M : ℕ} (e : Fin M ≃ K × Fin p) {Bc : Matrix (Fin M) (Fin M) ℂ} (hB : Bc.IsHermitian)
    (hBt : 0 < (Bc * Bc).trace.re) :
    (Bc * ((P.taperCols h χ L rr lam K S e)ᴴ * Sd.map (fun x : ℝ => (x : ℂ)) *
        P.taperCols h χ L rr lam K S e)).trace.re ^ 2 / (g ^ 2 * (2 * (Bc * Bc).trace.re)) ≤
      (Sg⁻¹ * Sd * Sg⁻¹ * Sd).trace :=
  MLEJets.Periodic.Lower.trace_info_ge_test_complex_op' hSg hSd _ hB hg0
    (P.taperCols_op_le h χ L rr lam K S Sg hG e) hBt

/-- **The block-diagonal symbol** `𝔅 = ⊕_{m∈K}𝔅_m` in the column enumeration `e : Fin M ≃ K × Fin p`. -/
def blkSym (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i i' => if (e i).1 = (e i').1 then Bm (e i).1 (e i).2 (e i').2 else 0

/-- `tr(𝔅X) = Σ_{m∈K}Σ_{r,s}𝔅_{m,rs}X_{(m,s),(m,r)}`. -/
theorem trace_blkSym_mul (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) (X : Matrix (Fin M) (Fin M) ℂ) :
    (blkSym K e Bm * X).trace =
      ∑ m ∈ K, ∑ r, ∑ s, Bm m r s * if hm : m ∈ K then X (e.symm (⟨m, hm⟩, s)) (e.symm (⟨m, hm⟩, r)) else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blkSym, Matrix.of_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, ← Finset.sum_coe_sort K]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, m.2, dite_true, Subtype.coe_eta, ite_mul, zero_mul]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    have : ¬ (m = m') := fun h => hm' h.symm
    simp [this]
  · simp

/-- `𝔅` is Hermitian when every block is. -/
lemma blkSym_isHermitian (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p)
    {Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ} (hB : ∀ m, (Bm m).IsHermitian) :
    (blkSym K e Bm).IsHermitian := by
  ext i i'
  simp only [blkSym, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : (e i).1 = (e i').1
  · simp only [h, ite_true]
    exact congrFun (congrFun (hB (e i').1) (e i).2) (e i').2
  · have h' : ¬ (e i').1 = (e i).1 := Ne.symm h
    simp only [h, h', ite_false, star_zero]

/-- `tr(𝔅²) = Σ_{m∈K}tr(𝔅_m²)`. -/
theorem trace_blkSym_sq (K : Finset (Fin d → ℤ)) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) :
    (blkSym K e Bm * blkSym K e Bm).trace = ∑ m ∈ K, (Bm m * Bm m).trace := by
  rw [trace_blkSym_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [hm, dite_true, blkSym, Matrix.of_apply, Equiv.apply_symm_apply, ite_true, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]

end MLEJets.Periodic.PerPattern

namespace MLEJets.Periodic

open Matrix

/-- **Trace against a Hermitian matrix as a sum of quadratic forms**: `tr(BX) = Σ_iλ_i u_i^*Xu_i` with
`B = Σ_iλ_iu_iu_i^*` the spectral decomposition. With `X = W^*Σ̇W` this turns the per-block numerator
`tr(𝔅_mX_m)` into quadratic forms `(Wu_i)^*Σ̇(Wu_i)` of single tapered vectors (`taperQuad_gv`). -/
theorem trace_herm_mul {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} (hB : B.IsHermitian)
    (X : Matrix n n ℂ) :
    (B * X).trace = ∑ i, ((hB.eigenvalues i : ℝ) : ℂ) *
      (star (fun r => (hB.eigenvectorUnitary : Matrix n n ℂ) r i) ⬝ᵥ
        (X *ᵥ fun r => (hB.eigenvectorUnitary : Matrix n n ℂ) r i)) := by
  set U : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hB' : B = U * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star U := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have e1 : (B * X).trace = (U * diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star U * X).trace :=
    congrArg (fun C => (C * X).trace) hB'
  calc (B * X).trace = (U * (diagonal (RCLike.ofReal ∘ hB.eigenvalues) * (star U * X))).trace := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = (diagonal (RCLike.ofReal ∘ hB.eigenvalues) * (star U * X) * U).trace := Matrix.trace_mul_comm _ _
    _ = _ := by
        rw [Matrix.mul_assoc]
        simp only [Matrix.trace, Matrix.diag]
        simp only [diagonal_mul]
        simp only [Function.comp_apply, Matrix.mul_apply, dotProduct,
          mulVec, Pi.star_apply, Matrix.star_apply, RCLike.star_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [U]
        have e2 : (RCLike.ofReal (hB.eigenvalues i) : ℂ) = ((hB.eigenvalues i : ℝ) : ℂ) := rfl
        rw [e2]
        ring

end MLEJets.Periodic

namespace MLEJets.Periodic.PerPattern

open MeasureTheory Complex Set GaussianLean.Taper GaussianLean.Poisson Matrix
open scoped Real RealInnerProductSpace

variable {d p : ℕ} (P : PerPattern d p)

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Hermitian form `V^*Σ_gV` of the covariance `Σ_g = specCov[g]` of the design. -/
def covForm (h : ℝ) (g : (Fin d → ℝ) → ℝ) {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    (V : Fin n → ℂ) : ℂ :=
  ∑ j, ∑ j', (starRingEnd ℂ) (V j) * V j' *
    (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
      (fun ω => g (WithLp.ofLp ω)) j j' : ℂ)

/-- The per-block matrix `X_{sr} = w_s^*Σ_gw_r` of the whitened tapered vectors `w_r = v^k_{D(k)S e_r}`. -/
def blockX (h : ℝ) (g : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p)
    (lam : Fin n → Fin d → ℤ) (S : Matrix (Fin p) (Fin p) ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun s r => ∑ j, ∑ j', (starRingEnd ℂ) (P.taperVecY h χ k rr lam (P.Dph h k *ᵥ (S *ᵥ Pi.single s 1)) j) *
    P.taperVecY h χ k rr lam (P.Dph h k *ᵥ (S *ᵥ Pi.single r 1)) j' *
    (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
      (fun ω => g (WithLp.ofLp ω)) j j' : ℂ)

/-- `u^*Xu = (v_{D(k)Su})^*Σ_g v_{D(k)Su}`. -/
lemma quad_blockX (h : ℝ) (g : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p)
    (lam : Fin n → Fin d → ℤ) (S : Matrix (Fin p) (Fin p) ℂ) (u : Fin p → ℂ) :
    star u ⬝ᵥ (P.blockX h g χ k rr lam S *ᵥ u) =
      P.covForm h g rr lam (P.taperVecY h χ k rr lam (P.Dph h k *ᵥ (S *ᵥ u))) := by
  have hu : u = ∑ r, u r • Pi.single r 1 := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  have hV : P.taperVecY h χ k rr lam (P.Dph h k *ᵥ (S *ᵥ u)) =
      fun j => ∑ r, u r * P.taperVecY h χ k rr lam (P.Dph h k *ᵥ (S *ᵥ Pi.single r 1)) j := by
    funext j
    conv_lhs => rw [hu]
    rw [mulVec_sum, mulVec_sum]
    simp only [mulVec_smul]
    exact P.taperVecY_sum h χ k rr lam _ _ _ j
  rw [hV]
  simp only [covForm, blockX, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  have hswap : ∀ T : Fin p → Fin p → Fin n → Fin n → ℂ,
      ∑ s, ∑ r, ∑ j, ∑ j', T s r j j' = ∑ j, ∑ j', ∑ r, ∑ s, T s r j j' := by
    intro T
    calc ∑ s, ∑ r, ∑ j, ∑ j', T s r j j' = ∑ s, ∑ j, ∑ r, ∑ j', T s r j j' :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s, ∑ j, ∑ j', ∑ r, T s r j j' :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ s, ∑ j', ∑ r, T s r j j' := Finset.sum_comm
      _ = ∑ j, ∑ j', ∑ s, ∑ r, T s r j j' := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ j', ∑ r, ∑ s, T s r j j' :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => Finset.sum_comm
  refine (hswap _).trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_)
  ring

/-- **The per-block numerator as quadratic forms**: `tr(𝔅X) = Σ_iλ_i(v_{D(k)Su_i})^*Σ_g v_{D(k)Su_i}` for Hermitian
`𝔅 = Σλ_iu_iu_i^*`; each term is the single-block quadratic form of `taperQuad_approx` (`taperQuad_gv`). -/
theorem trace_blockX (h : ℝ) (g : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (k : Fin d → ℝ) {n : ℕ} (rr : Fin n → Fin p)
    (lam : Fin n → Fin d → ℤ) (S : Matrix (Fin p) (Fin p) ℂ) {Bk : Matrix (Fin p) (Fin p) ℂ}
    (hB : Bk.IsHermitian) :
    (Bk * P.blockX h g χ k rr lam S).trace = ∑ i, ((hB.eigenvalues i : ℝ) : ℂ) *
      P.covForm h g rr lam (P.taperVecY h χ k rr lam
        (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) r i))) := by
  rw [MLEJets.Periodic.trace_herm_mul hB]
  simp only [P.quad_blockX]


/-- **The numerator of the test splits over the blocks**: for the whitened taper test matrix `U` and the
block-diagonal symbol `𝔅 = ⊕_m𝔅_m`, `tr(𝔅U^*Σ_gU) = Σ_{m∈K}tr(𝔅_mX_m)`, `X_m = blockX` at `k_m`. -/
theorem trace_blkSym_taperCols (h : ℝ) (g : (Fin d → ℝ) → ℝ) (χ : E → ℂ) (L : ℝ) {n : ℕ}
    (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ) (K : Finset (Fin d → ℤ))
    (S : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) {M : ℕ} (e : Fin M ≃ K × Fin p)
    (Bm : (Fin d → ℤ) → Matrix (Fin p) (Fin p) ℂ) :
    (blkSym K e Bm * ((P.taperCols h χ L rr lam K S e)ᴴ *
        (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (rr j) (lam j)) : E))
          (fun ω => g (WithLp.ofLp ω))).map (fun x : ℝ => (x : ℂ)) * P.taperCols h χ L rr lam K S e)).trace =
      ∑ m ∈ K, (Bm m * P.blockX h g χ (WithLp.ofLp (lat L m)) rr lam (S m)).trace := by
  rw [trace_blkSym_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [hm, dite_true, Matrix.trace, Matrix.diag, Matrix.mul_apply (M := Bm m)]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [blockX, taperCols, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.map_apply,
    Equiv.apply_symm_apply, RCLike.star_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  ring


/-- The error weight of `taperQuad_approx` for a coefficient vector `y` (to be multiplied by `∫|f|`):
`‖y‖₁e(‖y‖₁m + ‖y‖₁e) + ‖y‖₁m‖y‖₁e`, `m = A^{-1}C_χ`, `e = A^{-1}C_χ(c₀/h)^{-(N-r)}‖Bᵀ‖_F^{r/2}C_{r,d}`. -/
def qErr (h r N Cχ : ℝ) (y : Fin p → ℂ) : ℝ :=
  nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) *
      (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))) *
    (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) + nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
      (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d)))) +
    nrm1 y * ((h ^ d * |P.B.det|)⁻¹ * Cχ) * (nrm1 y * ((h ^ d * |P.B.det|)⁻¹ *
      (Cχ * (π / (2 * √(frob P.Bᵀ)) / h) ^ (-(N - r)) * (√(frob P.Bᵀ) ^ r * GaussianLean.foldOneConst 1 r d))))

/-- **The per-block numerator, reduced to the `q = 0` form** (l.474-476): for a Hermitian block symbol
`𝔅_k = Σ_iλ_iu_iu_i^*` and `y_i = D(k)Su_i`,
`|Re tr(𝔅_kX_k) - Σ_iλ_i∫_CA^{-2}|𝓕χ(-(ω-k))|²Re(y'_i^*G'_h[f](ω)y'_i)| ≤ Σ_i|λ_i|·qErr(y_i)∫|f|`,
generic in the (score-weighted) density `f` (for `f = s_vf₀` the hypotheses are those of `taperQuad_gv`). -/
theorem trace_blockX_approx {h r N Cχ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : (d : ℝ) < r) (hrN : r ≤ N)
    {n : ℕ} (rr : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hfe : ∀ v, f (-v) = f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|) {χ : E → ℂ} (hc : Continuous χ) (hN : (d : ℝ) < N)
    (hg : Decay χ N) (hFc : Continuous (angFT χ)) (hCχ : 0 ≤ Cχ) (hF : ∀ ξ, ‖angFT χ ξ‖ ≤ Cχ * (1 + ‖ξ‖) ^ (-N))
    (hcov : ∀ r₀ l, χ (WithLp.toLp 2 (P.tpt h r₀ l)) ≠ 0 → ∃ j, rr j = r₀ ∧ lam j = l)
    (hinj : ∀ i j, rr i = rr j → lam i = lam j → i = j) {k : Fin d → ℝ}
    (hk : ‖(WithLp.toLp 2 k : E)‖ ≤ π / (2 * √(frob P.Bᵀ)) / h) (S : Matrix (Fin p) (Fin p) ℂ)
    {Bk : Matrix (Fin p) (Fin p) ℂ} (hB : Bk.IsHermitian) :
    |(Bk * P.blockX h f χ k rr lam S).trace.re - ∑ i, hB.eigenvalues i *
        ∫ ω in P.cell h, (h ^ d * |P.B.det|)⁻¹ ^ 2 * ‖angFT χ (-WithLp.toLp 2 (ω - k))‖ ^ 2 *
          (star ((P.Dph h k)ᴴ *ᵥ (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))) ⬝ᵥ
            (P.Gp h f ω *ᵥ ((P.Dph h k)ᴴ *ᵥ
              (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i))))).re| ≤
      ∑ i, |hB.eigenvalues i| * (P.qErr h r N Cχ
        (P.Dph h k *ᵥ (S *ᵥ fun r => (hB.eigenvectorUnitary : Matrix _ _ ℂ) r i)) * ∫ ω, |f ω|) := by
  rw [P.trace_blockX h f χ k rr lam S hB, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Complex.re_ofReal_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (P.taperQuad_approx hh hh1 hr hrN rr lam hfm hfi hfe hs hc hN hg hFc hCχ hF
    hcov hinj hk _) (abs_nonneg _)

end MLEJets.Periodic.PerPattern
