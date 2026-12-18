import AsymptoticStats.MorreyWithin
import GaussianLean.Densities.Jacobi

/-!
# Matrix calculus within a set (entrywise Fréchet derivatives)

Matrix fields `S : E → Matrix (Fin k) (Fin k) ℝ` on a real normed space `E`, differentiated **entrywise within a set
`K`** (`MatDerivWithin S S' K w`: every entry `w ↦ S w a b` has the derivative `S' a b : E →L[ℝ] ℝ` within `K` at
`w`), the format of `AsymptoticStats.MatC1On`. Derivatives are read through `AsymptoticStats.dirMat S' v`, the matrix of
the directional derivatives along `v`.

## Main results

* `MatDerivWithin.congr_dir`: a derivative is determined by its directional matrices.
* `MatDerivWithin.matLin`: `w ↦ L (S w)` for a fixed linear `L` (congruences `B S Bᵀ`, transposes, ...),
  `dirMat (matLin L S') v = L (dirMat S' v)`.
* `MatDerivWithin.add`, `.sub`, `.mul` (`dirMat = S (dirMat T') + (dirMat S') T`), `.const`, `.smul_scalar`.
* `MatDerivWithin.inv`: `w ↦ (S w)⁻¹`, `dirMat = -S⁻¹ (dirMat S') S⁻¹` (via `hasFDerivAt_ringInverse`).
* `MatDerivWithin.congr_inv`: `w ↦ B (S w)⁻¹ Bᵀ`, `dirMat = -B S⁻¹ (dirMat S') S⁻¹ Bᵀ`.
* `MatDerivWithin.hasFDerivWithinAt_trace`, `.hasFDerivWithinAt_det` (Jacobi, `tr(adj S · Ṡ)`),
  `.hasFDerivWithinAt_logDet` (`tr(S⁻¹ Ṡ)`), all through `trDer G S'` with `trDer G S' v = tr(G · dirMat S' v)`.
* Continuity on `K`: `MatDerivWithin.continuousWithinAt`, `continuousOn_inv_entry` (entries of `S⁻¹`),
  `continuousOn_matLinW`, `continuousOn_mulDer`, `continuousOn_invDer`, `continuousOn_trDer`.

All class 1 (no `sorry`, no `axiom`).
-/

namespace AsymptoticStats

open Matrix Set Filter Topology
open AsymptoticStats (dirMat)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-! ### Entrywise derivatives and directional matrices -/

/-- **Entrywise derivative within `K`**: every entry `w ↦ S w a b` has derivative `S' a b` within `K` at `w`. -/
def MatDerivWithin (S : E → Matrix (Fin k) (Fin k) ℝ) (S' : Fin k → Fin k → E →L[ℝ] ℝ) (K : Set E) (w : E) :
    Prop :=
  ∀ a b, HasFDerivWithinAt (fun x => S x a b) (S' a b) K w

/-- Entries of a directional matrix. -/
@[simp] lemma dirMat_apply (A : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) (a b : Fin k) : dirMat A v a b = A a b v := rfl

/-- Families of linear forms are determined by their directional matrices. -/
lemma ext_of_dirMat {A B : Fin k → Fin k → E →L[ℝ] ℝ} (h : ∀ v, dirMat A v = dirMat B v) : A = B := by
  funext a b; ext v; exact congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M a b) (h v)

/-- A derivative may be replaced by any family with the same directional matrices. -/
lemma MatDerivWithin.congr_dir {S : E → Matrix (Fin k) (Fin k) ℝ} {S' T' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    {w : E} (h : MatDerivWithin S S' K w) (h' : ∀ v, dirMat T' v = dirMat S' v) : MatDerivWithin S T' K w := by
  rw [ext_of_dirMat h']; exact h

/-- Restriction to a smaller set. -/
lemma MatDerivWithin.mono {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : Fin k → Fin k → E →L[ℝ] ℝ} {K K' : Set E}
    {w : E} (h : MatDerivWithin S S' K w) (hK : K' ⊆ K) : MatDerivWithin S S' K' w :=
  fun a b => (h a b).mono hK

/-- Agreement on `K` (and at `w`) does not change the derivative within `K`. -/
lemma MatDerivWithin.congr_fun {S T : E → Matrix (Fin k) (Fin k) ℝ} {S' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    {w : E} (h : MatDerivWithin S S' K w) (hST : ∀ x ∈ K, T x = S x) (hw : T w = S w) :
    MatDerivWithin T S' K w :=
  fun a b => (h a b).congr (fun x hx => by rw [hST x hx]) (by rw [hw])

/-- Entrywise continuity within `K`. -/
lemma MatDerivWithin.continuousWithinAt {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} {w : E} (h : MatDerivWithin S S' K w) (a b : Fin k) :
    ContinuousWithinAt (fun x => S x a b) K w :=
  (h a b).continuousWithinAt

/-- A directional matrix as a combination of the matrix units. -/
lemma dirMat_eq_sum (A : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) :
    dirMat A v = ∑ c, ∑ d, A c d v • single c d (1 : ℝ) := by
  conv_lhs => rw [matrix_eq_sum_single (dirMat A v)]
  simp [smul_single]

/-- Entries of a linear image of a matrix through the matrix units. -/
lemma linMap_apply (L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (a b : Fin k) : L M a b = ∑ c, ∑ d, L (single c d 1) a b * M c d := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have e : ∀ c d, single c d (M c d) = M c d • single c d (1 : ℝ) := fun c d => by simp [smul_single]
  simp only [e, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-! ### Linear images, sums, products -/

/-- The derivative of `w ↦ L (S w)` for a fixed linear map `L` of matrices. -/
noncomputable def matLin (L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ)
    (A : Fin k → Fin k → E →L[ℝ] ℝ) : Fin k → Fin k → E →L[ℝ] ℝ :=
  fun a b => ∑ c, ∑ d, L (single c d 1) a b • A c d

/-- `dirMat (matLin L A) v = L (dirMat A v)`. -/
lemma dirMat_matLin (L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ) (A : Fin k → Fin k → E →L[ℝ] ℝ)
    (v : E) : dirMat (matLin L A) v = L (dirMat A v) := by
  ext a b
  rw [linMap_apply]
  simp [matLin, sum_apply]

/-- **Linear images**: `w ↦ L (S w)` has derivative `matLin L S'`. -/
lemma MatDerivWithin.matLin {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    {w : E} (h : MatDerivWithin S S' K w) (L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ) :
    MatDerivWithin (fun x => L (S x)) (AsymptoticStats.matLin L S') K w := by
  intro a b
  have e : (fun x => L (S x) a b) = fun x => ∑ c, ∑ d, L (single c d 1) a b * S x c d :=
    funext fun x => linMap_apply L (S x) a b
  rw [e]
  refine HasFDerivWithinAt.fun_sum fun c _ => HasFDerivWithinAt.fun_sum fun d _ => ?_
  exact (h c d).const_mul _

/-- Constant fields have derivative `0`. -/
lemma matDerivWithin_const (B : Matrix (Fin k) (Fin k) ℝ) (K : Set E) (w : E) :
    MatDerivWithin (fun _ => B) (fun _ _ => (0 : E →L[ℝ] ℝ)) K w :=
  fun _ _ => hasFDerivWithinAt_const _ _ _

/-- Sums. -/
lemma MatDerivWithin.add {S T : E → Matrix (Fin k) (Fin k) ℝ} {S' T' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    {w : E} (hS : MatDerivWithin S S' K w) (hT : MatDerivWithin T T' K w) :
    MatDerivWithin (fun x => S x + T x) (S' + T') K w :=
  fun a b => (hS a b).add (hT a b)

/-- Differences. -/
lemma MatDerivWithin.sub {S T : E → Matrix (Fin k) (Fin k) ℝ} {S' T' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    {w : E} (hS : MatDerivWithin S S' K w) (hT : MatDerivWithin T T' K w) :
    MatDerivWithin (fun x => S x - T x) (S' - T') K w :=
  fun a b => (hS a b).sub (hT a b)

lemma dirMat_add (A B : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) : dirMat (A + B) v = dirMat A v + dirMat B v := by
  ext a b; simp

lemma dirMat_sub (A B : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) : dirMat (A - B) v = dirMat A v - dirMat B v := by
  ext a b; simp

lemma dirMat_neg (A : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) : dirMat (-A) v = -dirMat A v := by
  ext a b; simp

/-- **Scalar field times a fixed matrix**: `w ↦ f w • B` has derivative `f' • B`. -/
lemma matDerivWithin_smul_const {f : E → ℝ} {f' : E →L[ℝ] ℝ} {K : Set E} {w : E}
    (hf : HasFDerivWithinAt f f' K w) (B : Matrix (Fin k) (Fin k) ℝ) :
    MatDerivWithin (fun x => f x • B) (fun a b => B a b • f') K w := by
  intro a b
  simpa [mul_comm] using hf.mul_const (B a b)

lemma dirMat_smul_const (f' : E →L[ℝ] ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (v : E) :
    dirMat (fun a b => B a b • f') v = f' v • B := by
  ext a b; simp [mul_comm]

/-- The derivative of a product `S T`, at the values `P = S w`, `Q = T w`. -/
noncomputable def mulDer (P Q : Matrix (Fin k) (Fin k) ℝ) (S' T' : Fin k → Fin k → E →L[ℝ] ℝ) :
    Fin k → Fin k → E →L[ℝ] ℝ :=
  fun a b => ∑ c, (P a c • T' c b + Q c b • S' a c)

/-- `dirMat (mulDer P Q S' T') v = P (dirMat T' v) + (dirMat S' v) Q`. -/
lemma dirMat_mulDer (P Q : Matrix (Fin k) (Fin k) ℝ) (S' T' : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) :
    dirMat (mulDer P Q S' T') v = P * dirMat T' v + dirMat S' v * Q := by
  ext a b
  simp [mulDer, sum_apply, Matrix.mul_apply, Finset.sum_add_distrib, mul_comm]

/-- **Products**. -/
lemma MatDerivWithin.mul {S T : E → Matrix (Fin k) (Fin k) ℝ} {S' T' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    {w : E} (hS : MatDerivWithin S S' K w) (hT : MatDerivWithin T T' K w) :
    MatDerivWithin (fun x => S x * T x) (mulDer (S w) (T w) S' T') K w := by
  intro a b
  simp only [Matrix.mul_apply]
  exact HasFDerivWithinAt.fun_sum fun c _ => (hS a c).mul (hT c b)

/-! ### The inverse -/

/-- The derivative of `S⁻¹` at the value `P = S w`. -/
noncomputable def invDer (P : Matrix (Fin k) (Fin k) ℝ) (S' : Fin k → Fin k → E →L[ℝ] ℝ) :
    Fin k → Fin k → E →L[ℝ] ℝ :=
  fun a b => ∑ c, ∑ d, (-(P⁻¹ a c * P⁻¹ d b)) • S' c d

/-- `dirMat (invDer P S') v = -P⁻¹ (dirMat S' v) P⁻¹`. -/
lemma dirMat_invDer (P : Matrix (Fin k) (Fin k) ℝ) (S' : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) :
    dirMat (invDer P S') v = -(P⁻¹ * dirMat S' v * P⁻¹) := by
  ext a b
  simp only [invDer, dirMat_apply, sum_apply, smul_apply, smul_eq_mul,
    Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

section Inverse

open scoped Matrix.Norms.Operator

/-- Under the operator norm, entrywise derivatives give the matrix-valued derivative. -/
private lemma hasFDerivWithinAt_matrix {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} {w : E} (h : MatDerivWithin S S' K w) :
    HasFDerivWithinAt S (∑ c, ∑ d, (S' c d).smulRight (single c d (1 : ℝ))) K w := by
  have e : S = fun x => ∑ c, ∑ d, S x c d • single c d (1 : ℝ) := by
    funext x
    conv_lhs => rw [matrix_eq_sum_single (S x)]
    simp [smul_single]
  rw [e]
  refine HasFDerivWithinAt.fun_sum fun c _ => HasFDerivWithinAt.fun_sum fun d _ => ?_
  exact (h c d).smul_const _

/-- **Derivative of the inverse within `K`**: if `S w` is invertible, `w ↦ (S w)⁻¹` has entrywise derivative
`invDer (S w) S'` (`dirMat = -S⁻¹ Ṡ S⁻¹`). -/
theorem MatDerivWithin.inv {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    {w : E} (h : MatDerivWithin S S' K w) (hu : IsUnit (S w).det) :
    MatDerivWithin (fun x => (S x)⁻¹) (invDer (S w) S') K w := by
  have hU : IsUnit (S w) := (Matrix.isUnit_iff_isUnit_det _).2 hu
  have hI := hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit
  rw [hU.unit_spec] at hI
  have hR := hI.comp_hasFDerivWithinAt w (hasFDerivWithinAt_matrix h)
  intro a b
  let ev : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hE := (LinearMap.toContinuousLinearMap ev).hasFDerivAt.comp_hasFDerivWithinAt w hR
  have hfun : ((LinearMap.toContinuousLinearMap ev) ∘ (Ring.inverse ∘ S)) = fun x => (S x)⁻¹ a b := by
    funext x; simp only [Function.comp_apply, nonsing_inv_eq_ringInverse]; rfl
  rw [hfun] at hE
  convert hE using 1
  ext v
  have hd : (∑ c, ∑ d, (S' c d).smulRight (single c d (1 : ℝ))) v = dirMat S' v := by
    rw [dirMat_eq_sum]; simp [sum_apply]
  change dirMat (invDer (S w) S') v a b = ev ((-(ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin k) (Fin k) ℝ)
    (↑hU.unit⁻¹) ↑hU.unit⁻¹)) ((∑ c, ∑ d, (S' c d).smulRight (single c d (1 : ℝ))) v))
  rw [hd, dirMat_invDer]
  simp [ev, Matrix.mul_assoc, Matrix.coe_units_inv]
  rfl

end Inverse

/-- **Congruence of the inverse**: `w ↦ B (S w)⁻¹ Bᵀ`, `dirMat = -B S⁻¹ Ṡ S⁻¹ Bᵀ`. -/
theorem MatDerivWithin.congr_inv {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} {w : E} (h : MatDerivWithin S S' K w) (hu : IsUnit (S w).det) (B : Matrix (Fin k) (Fin k) ℝ) :
    ∃ T' : Fin k → Fin k → E →L[ℝ] ℝ, MatDerivWithin (fun x => B * (S x)⁻¹ * Bᵀ) T' K w ∧
      ∀ v, dirMat T' v = -(B * (S w)⁻¹ * dirMat S' v * (S w)⁻¹ * Bᵀ) := by
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    (LinearMap.mulRight ℝ Bᵀ).comp (LinearMap.mulLeft ℝ B)
  refine ⟨AsymptoticStats.matLin L (invDer (S w) S'), ?_, fun v => ?_⟩
  · have := (h.inv hu).matLin L
    simpa [L, Matrix.mul_assoc] using this
  · rw [dirMat_matLin, dirMat_invDer]
    simp [L, Matrix.mul_assoc]

/-! ### Scalar functions: trace, determinant, log-determinant -/

/-- The linear form `v ↦ tr(G · dirMat S' v)`. -/
noncomputable def trDer (G : Matrix (Fin k) (Fin k) ℝ) (S' : Fin k → Fin k → E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  ∑ c, ∑ d, G d c • S' c d

lemma trDer_apply (G : Matrix (Fin k) (Fin k) ℝ) (S' : Fin k → Fin k → E →L[ℝ] ℝ) (v : E) :
    trDer G S' v = (G * dirMat S' v).trace := by
  simp only [trDer, sum_apply, smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, dirMat_apply]
  rw [Finset.sum_comm]

/-- **Trace**: `w ↦ tr(G · S w)` has derivative `trDer G S'`. -/
lemma MatDerivWithin.hasFDerivWithinAt_trace {S : E → Matrix (Fin k) (Fin k) ℝ}
    {S' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E} {w : E} (h : MatDerivWithin S S' K w)
    (G : Matrix (Fin k) (Fin k) ℝ) :
    HasFDerivWithinAt (fun x => (G * S x).trace) (trDer G S') K w := by
  have e : (fun x => (G * S x).trace) = fun x => ∑ c, ∑ d, G d c * S x c d := by
    funext x
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
  rw [e]
  exact HasFDerivWithinAt.fun_sum fun c _ => HasFDerivWithinAt.fun_sum fun d _ => (h c d).const_mul _

/-- **Jacobi's formula within `K`**: `w ↦ det (S w)` has derivative `v ↦ tr(adj(S w) · Ṡ(v))`. -/
theorem MatDerivWithin.hasFDerivWithinAt_det {S : E → Matrix (Fin k) (Fin k) ℝ}
    {S' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E} {w : E} (h : MatDerivWithin S S' K w) :
    HasFDerivWithinAt (fun x => (S x).det) (trDer (adjugate (S w)) S') K w := by
  have hfun : (fun x => (S x).det) = fun x => ∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, S x (σ i) i := by
    funext x; rw [det_apply']
  rw [hfun]
  have hσ : ∀ σ : Equiv.Perm (Fin k), HasFDerivWithinAt (fun x => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, S x (σ i) i)
      (((Equiv.Perm.sign σ : ℤ) : ℝ) • ∑ i, (∏ j ∈ Finset.univ.erase i, S w (σ j) j) • S' (σ i) i) K w :=
    fun σ => (HasFDerivWithinAt.finsetProd (u := Finset.univ) (g := fun i x => S x (σ i) i)
      (fun i _ => h (σ i) i)).const_mul _
  convert HasFDerivWithinAt.fun_sum (u := Finset.univ) fun σ _ => hσ σ using 1
  ext v
  rw [trDer_apply, ← GaussianLean.Density.sum_det_updateCol_eq_trace]
  simp only [GaussianLean.Density.det_updateCol_eq_sum, sum_apply,
    smul_apply, smul_eq_mul, dirMat_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Log-determinant within `K`**: if `det (S w) > 0`, `w ↦ log det (S w)` has derivative `v ↦ tr(S⁻¹ Ṡ(v))`. -/
theorem MatDerivWithin.hasFDerivWithinAt_logDet {S : E → Matrix (Fin k) (Fin k) ℝ}
    {S' : Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E} {w : E} (h : MatDerivWithin S S' K w) (hpos : 0 < (S w).det) :
    HasFDerivWithinAt (fun x => Real.log (S x).det) (trDer (S w)⁻¹ S') K w := by
  have := h.hasFDerivWithinAt_det.log hpos.ne'
  convert this using 1
  ext v
  rw [smul_apply, trDer_apply, trDer_apply, Matrix.inv_def, Matrix.smul_mul, trace_smul,
    smul_eq_mul, smul_eq_mul, Ring.inverse_eq_inv']

/-! ### Continuity of the derivatives on `K` -/

/-- Entries of `S⁻¹` are continuous on `K` when `S` is differentiable within `K` on `K` with invertible values. -/
lemma continuousOn_inv_entry {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} (h : ∀ w ∈ K, MatDerivWithin S (S' w) K w) (hu : ∀ w ∈ K, IsUnit (S w).det) (a b : Fin k) :
    ContinuousOn (fun x => (S x)⁻¹ a b) K :=
  fun w hw => ((h w hw).inv (hu w hw) a b).continuousWithinAt

/-- Entries of `S` are continuous on `K`. -/
lemma continuousOn_entry {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} (h : ∀ w ∈ K, MatDerivWithin S (S' w) K w) (a b : Fin k) :
    ContinuousOn (fun x => S x a b) K :=
  fun w hw => (h w hw a b).continuousWithinAt

/-- **Continuity of `matLin` with a varying linear map**: if the coefficients `L w (single c d 1) a b` and the
derivatives `S' w c d` are continuous on `K`, so is `w ↦ matLin (L w) (S' w) a b`. -/
lemma continuousOn_matLinW {L : E → Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ}
    {S' : E → Fin k → Fin k → E →L[ℝ] ℝ} {K : Set E}
    (hL : ∀ a b c d, ContinuousOn (fun w => L w (single c d 1) a b) K)
    (hS : ∀ c d, ContinuousOn (fun w => S' w c d) K) (a b : Fin k) :
    ContinuousOn (fun w => AsymptoticStats.matLin (L w) (S' w) a b) K := by
  simp only [AsymptoticStats.matLin]
  exact continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ => (hL a b c d).smul (hS c d)

/-- Continuity of product derivatives. -/
lemma continuousOn_mulDer {P Q : E → Matrix (Fin k) (Fin k) ℝ} {S' T' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} (hP : ∀ a b, ContinuousOn (fun w => P w a b) K) (hQ : ∀ a b, ContinuousOn (fun w => Q w a b) K)
    (hS : ∀ a b, ContinuousOn (fun w => S' w a b) K) (hT : ∀ a b, ContinuousOn (fun w => T' w a b) K) (a b : Fin k) :
    ContinuousOn (fun w => mulDer (P w) (Q w) (S' w) (T' w) a b) K := by
  simp only [mulDer]
  exact continuousOn_finsetSum _ fun c _ => ((hP a c).smul (hT c b)).add ((hQ c b).smul (hS a c))

/-- Continuity of inverse derivatives. -/
lemma continuousOn_invDer {S : E → Matrix (Fin k) (Fin k) ℝ} {S' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} (h : ∀ w ∈ K, MatDerivWithin S (S' w) K w) (hu : ∀ w ∈ K, IsUnit (S w).det)
    (hS : ∀ a b, ContinuousOn (fun w => S' w a b) K) (a b : Fin k) :
    ContinuousOn (fun w => invDer (S w) (S' w) a b) K := by
  simp only [invDer]
  refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ => ?_
  exact (((continuousOn_inv_entry h hu a c).mul (continuousOn_inv_entry h hu d b)).neg).smul (hS c d)

/-- Continuity of `trDer`. -/
lemma continuousOn_trDer {G : E → Matrix (Fin k) (Fin k) ℝ} {S' : E → Fin k → Fin k → E →L[ℝ] ℝ}
    {K : Set E} (hG : ∀ a b, ContinuousOn (fun w => G w a b) K) (hS : ∀ a b, ContinuousOn (fun w => S' w a b) K) :
    ContinuousOn (fun w => trDer (G w) (S' w)) K := by
  simp only [trDer]
  exact continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ => (hG d c).smul (hS c d)

end AsymptoticStats
