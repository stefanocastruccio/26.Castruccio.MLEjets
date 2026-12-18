import GaussianLean.Traces.LoewnerHS

/-!
# Loewner monotonicity of inverses, block bounds for `tr Σ⁻¹`, signal fractions

General matrix facts (MLE-jets paper, `supp/part2.tex`: `lem:pd-mono`, the proof of `prop:densitycounter`,
and the triangle step of the proof of `prop:density`(a)). All real matrices, `Σ ≻ 0`.

* `dot_sub_quad_le_inv_quad`: variational formula `2x·y - yᵀΣy ≤ xᵀΣ⁻¹x` (equality at `y = Σ⁻¹x`).
* `posSemidef_inv_sub_inv`: `Σ ⪰ Σ' ≻ 0 ⇒ Σ'⁻¹ ⪰ Σ⁻¹` (Loewner antitonicity of the inverse).
* `trace_inv_mul_inv_antitone` (**`lem:pd-mono`**): `Σ ⪰ Σ' ≻ 0`, `B` symmetric
  ⇒ `tr(Σ⁻¹BΣ⁻¹B) ≤ tr(Σ'⁻¹BΣ'⁻¹B)`.
* `quad_inv_compress_le`, `trace_inv_compress_le`: for an isometry `P` (`PᵀP = 1`),
  `(PᵀΣP)⁻¹ ⪯ PᵀΣ⁻¹P` in quadratic and trace form (the diagonal block of `Σ⁻¹` dominates the inverse of the
  diagonal block: inverse of a Schur complement).
* `trace_inv_ge_sum_compress`, `trace_signal_frac_le_sum_blocks`: for a resolution of the identity by isometries
  (`∑ PᵢPᵢᵀ = 1`), `∑ᵢ tr((PᵢᵀΣPᵢ)⁻¹) ≤ tr Σ⁻¹` and, for `Σ = F + sI`,
  `tr(FΣ⁻¹) ≤ ∑ᵢ tr(Fᵢ(Fᵢ + sI)⁻¹)`, `Fᵢ = PᵢᵀFPᵢ` (subadditivity of the signal fraction over blocks).
* `selMat`, `selMat_isometry`, `selMat_sum`, `selMat_compress`: coordinate blocks of a partition of the
  observations, `σ : (Σ i, Fin (m i)) ≃ Fin n`; `trace_signal_frac_le_sum_submatrix`.
* `trace_signal_frac_le_card`: `tr(GGᵀ(GGᵀ + sI)⁻¹) ≤ m` for `G : n × m` (a signal covariance of rank `≤ m`),
  `trace_signal_frac_le_card_of_factor`: the same for `EKEᵀ`, `K ⪰ 0` of size `m` (repeated locations).
* `trace_inv_sq_add_le`: `tr(Σ⁻¹(A+B)Σ⁻¹(A+B)) ≤ (1+δ)tr(Σ⁻¹AΣ⁻¹A) + (1+δ⁻¹)tr(Σ⁻¹BΣ⁻¹B)`.

All class 1.
-/

namespace GaussianLean

open Matrix
open scoped MatrixOrder

variable {n m : ℕ}

private lemma isUnit_det_of_posDef {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : IsUnit S.det :=
  isUnit_iff_ne_zero.2 hS.det_pos.ne'

private lemma dot_sym {S : Matrix (Fin n) (Fin n) ℝ} (hSt : Sᵀ = S) (a b : Fin n → ℝ) :
    a ⬝ᵥ (S *ᵥ b) = b ⬝ᵥ (S *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hSt, dotProduct_comm]

private lemma quad_nonneg {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a : Fin n → ℝ) :
    0 ≤ a ⬝ᵥ (S *ᵥ a) := by
  simpa using (posSemidef_iff_dotProduct_mulVec.1 hS).2 a

/-- **Variational formula for `xᵀΣ⁻¹x`**: `2x·y - yᵀΣy ≤ xᵀΣ⁻¹x` for `Σ ≻ 0`. -/
theorem dot_sub_quad_le_inv_quad {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x y : Fin n → ℝ) :
    2 * (x ⬝ᵥ y) - y ⬝ᵥ (S *ᵥ y) ≤ x ⬝ᵥ (S⁻¹ *ᵥ x) := by
  have hu := isUnit_det_of_posDef hS
  have hSt : Sᵀ = S := posSemidef_transpose_eq hS.posSemidef
  set z := S⁻¹ *ᵥ x with hz
  have hSz : S *ᵥ z = x := by rw [hz, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have h := quad_nonneg hS.posSemidef (y - z)
  have e1 : z ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ x := by rw [dot_sym hSt, hSz]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hSz, e1] at h
  have e2 : x ⬝ᵥ z = z ⬝ᵥ x := dotProduct_comm _ _
  rw [dotProduct_comm x y]
  linarith

/-- Equality in the variational formula at `y = Σ⁻¹x`. -/
theorem dot_sub_quad_inv_eq {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : Fin n → ℝ) :
    2 * (x ⬝ᵥ (S⁻¹ *ᵥ x)) - (S⁻¹ *ᵥ x) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ x)) = x ⬝ᵥ (S⁻¹ *ᵥ x) := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_posDef hS), one_mulVec, dotProduct_comm (S⁻¹ *ᵥ x) x]
  ring

/-- **Loewner antitonicity of the inverse**: `Σ ⪰ Σ' ≻ 0 ⇒ Σ'⁻¹ - Σ⁻¹ ⪰ 0`. -/
theorem posSemidef_inv_sub_inv {S S' : Matrix (Fin n) (Fin n) ℝ} (hS' : S'.PosDef)
    (hle : (S - S').PosSemidef) : (S'⁻¹ - S⁻¹).PosSemidef := by
  have hS : S.PosDef := by simpa using hS'.add_posSemidef hle
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨hS'.inv.isHermitian.sub hS.inv.isHermitian, fun x => ?_⟩
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
  set z := S⁻¹ *ᵥ x
  have h1 := dot_sub_quad_inv_eq hS x
  have h2 := dot_sub_quad_le_inv_quad hS' x z
  have h3 := quad_nonneg hle z
  simp only [sub_mulVec, dotProduct_sub] at h3
  linarith

/-- **`lem:pd-mono`** (monotonicity of the trace): if `Σ ⪰ Σ' ≻ 0` and `B` is symmetric,
`tr(Σ⁻¹BΣ⁻¹B) ≤ tr(Σ'⁻¹BΣ'⁻¹B)`. -/
theorem trace_inv_mul_inv_antitone {S S' B : Matrix (Fin n) (Fin n) ℝ} (hS' : S'.PosDef)
    (hle : (S - S').PosSemidef) (hB : Bᵀ = B) :
    (S⁻¹ * B * S⁻¹ * B).trace ≤ (S'⁻¹ * B * S'⁻¹ * B).trace := by
  have hS : S.PosDef := by simpa using hS'.add_posSemidef hle
  have h := trace_sq_mono hB hS.inv.posSemidef (posSemidef_inv_sub_inv hS' hle)
  have e : ∀ X : Matrix (Fin n) (Fin n) ℝ, (B * X * B * X).trace = (X * B * X * B).trace := fun X => by
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  rwa [e, e] at h

/-- `xᵀ(PᵀAP)y = (Px)ᵀA(Py)`. -/
lemma dotProduct_compress (A : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin m) ℝ) (x y : Fin m → ℝ) :
    x ⬝ᵥ ((Pᵀ * A * P) *ᵥ y) = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- An isometry `PᵀP = 1` compresses a positive definite matrix to a positive definite one. -/
lemma posDef_compress {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {P : Matrix (Fin n) (Fin m) ℝ}
    (hP : Pᵀ * P = 1) : (Pᵀ * S * P).PosDef := by
  have hinj : Function.Injective P.mulVec := fun x y hxy => by
    have := congrArg (fun v => Pᵀ *ᵥ v) hxy
    simpa only [mulVec_mulVec, hP, one_mulVec] using this
  simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same hinj

/-- **Inverse of a compression**: for `PᵀP = 1`, `xᵀ(PᵀΣP)⁻¹x ≤ (Px)ᵀΣ⁻¹(Px)`. -/
theorem quad_inv_compress_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {P : Matrix (Fin n) (Fin m) ℝ}
    (hP : Pᵀ * P = 1) (x : Fin m → ℝ) :
    x ⬝ᵥ ((Pᵀ * S * P)⁻¹ *ᵥ x) ≤ (P *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (P *ᵥ x)) := by
  have hT := posDef_compress hS hP
  set z := (Pᵀ * S * P)⁻¹ *ᵥ x
  have h1 := dot_sub_quad_inv_eq hT x
  have h2 := dot_sub_quad_le_inv_quad hS (P *ᵥ x) (P *ᵥ z)
  have e1 : (P *ᵥ x) ⬝ᵥ (P *ᵥ z) = x ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hP, one_mulVec]
  have e2 : z ⬝ᵥ ((Pᵀ * S * P) *ᵥ z) = (P *ᵥ z) ⬝ᵥ (S *ᵥ (P *ᵥ z)) := dotProduct_compress S P z z
  rw [e1] at h2
  linarith

private lemma trace_eq_sum_quad {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    A.trace = ∑ j, Pi.single j (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j 1) := by
  simp [Matrix.trace]

/-- **Trace form**: for `PᵀP = 1`, `tr((PᵀΣP)⁻¹) ≤ tr(PᵀΣ⁻¹P)`. -/
theorem trace_inv_compress_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {P : Matrix (Fin n) (Fin m) ℝ}
    (hP : Pᵀ * P = 1) : ((Pᵀ * S * P)⁻¹).trace ≤ (Pᵀ * S⁻¹ * P).trace := by
  rw [trace_eq_sum_quad, trace_eq_sum_quad]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [dotProduct_compress]
  exact quad_inv_compress_le hS hP _

/-- **Blocks of `tr Σ⁻¹`**: for isometries `Pᵢ` with `∑ PᵢPᵢᵀ = 1`, `∑ᵢ tr((PᵢᵀΣPᵢ)⁻¹) ≤ tr Σ⁻¹`. -/
theorem trace_inv_ge_sum_compress {p : ℕ} {m : Fin p → ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (P : ∀ i, Matrix (Fin n) (Fin (m i)) ℝ) (hP : ∀ i, (P i)ᵀ * P i = 1) (hsum : ∑ i, P i * (P i)ᵀ = 1) :
    ∑ i, (((P i)ᵀ * S * P i)⁻¹).trace ≤ (S⁻¹).trace := by
  have e : (S⁻¹).trace = ∑ i, ((P i)ᵀ * S⁻¹ * P i).trace := by
    conv_lhs => rw [← Matrix.mul_one S⁻¹, ← hsum, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [e]
  exact Finset.sum_le_sum fun i _ => trace_inv_compress_le hS (hP i)

/-- `tr(G(G + sI)⁻¹) = k - s·tr((G + sI)⁻¹)` for `G ⪰ 0`, `s > 0`. -/
lemma trace_signal_frac_eq {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosSemidef) {s : ℝ} (hs : 0 < s) :
    (G * (G + s • 1)⁻¹).trace = k - s * ((G + s • 1)⁻¹).trace := by
  have hA : (G + s • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := PosDef.posSemidef_add hG (PosDef.one.smul hs)
  have hu := isUnit_det_of_posDef hA
  have e : G * (G + s • 1)⁻¹ = 1 - s • (G + s • 1)⁻¹ := by
    rw [show G * (G + s • 1)⁻¹ = ((G + s • 1) - s • 1) * (G + s • 1)⁻¹ by rw [add_sub_cancel_right]]
    rw [Matrix.sub_mul, mul_nonsing_inv _ hu, Matrix.smul_mul, Matrix.one_mul]
  rw [e, trace_sub, trace_one, trace_smul, Fintype.card_fin, smul_eq_mul]

/-- **Subadditivity of the signal fraction over blocks**: `F ⪰ 0`, `s > 0`, isometries `Pᵢ` with
`∑ PᵢPᵢᵀ = 1`: `tr(F(F + sI)⁻¹) ≤ ∑ᵢ tr(Fᵢ(Fᵢ + sI)⁻¹)`, `Fᵢ = PᵢᵀFPᵢ`. -/
theorem trace_signal_frac_le_sum_blocks {p : ℕ} {m : Fin p → ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosSemidef) {s : ℝ} (hs : 0 < s)
    (P : ∀ i, Matrix (Fin n) (Fin (m i)) ℝ) (hP : ∀ i, (P i)ᵀ * P i = 1) (hsum : ∑ i, P i * (P i)ᵀ = 1) :
    (F * (F + s • 1)⁻¹).trace ≤
      ∑ i, ((P i)ᵀ * F * P i * ((P i)ᵀ * F * P i + s • 1)⁻¹).trace := by
  have hS : (F + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.posSemidef_add hF (PosDef.one.smul hs)
  have hblk : ∀ i, (P i)ᵀ * (F + s • 1) * P i = (P i)ᵀ * F * P i + s • 1 := fun i => by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP]
  have hinv := trace_inv_ge_sum_compress hS P hP hsum
  simp only [hblk] at hinv
  have hn : (n : ℝ) = ∑ i, (m i : ℝ) := by
    have := congrArg Matrix.trace hsum
    rw [trace_sum, trace_one, Fintype.card_fin] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm, hP, trace_one, Fintype.card_fin]
  rw [trace_signal_frac_eq hF hs]
  have hFi : ∀ i, ((P i)ᵀ * F * P i).PosSemidef := fun i => by
    simpa [conjTranspose_eq_transpose_of_trivial] using hF.conjTranspose_mul_mul_same (P i)
  simp only [fun i => trace_signal_frac_eq (hFi i) hs]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hn]
  nlinarith

/-! ## Coordinate blocks -/

/-- The selection matrix of block `i` of a partition `σ : (Σ i, Fin (m i)) ≃ Fin n` of the indices. -/
def selMat {p : ℕ} {m : Fin p → ℕ} (σ : (Σ i, Fin (m i)) ≃ Fin n) (i : Fin p) : Matrix (Fin n) (Fin (m i)) ℝ :=
  Matrix.of fun j k => if j = σ ⟨i, k⟩ then 1 else 0

lemma selMat_isometry {p : ℕ} {m : Fin p → ℕ} (σ : (Σ i, Fin (m i)) ≃ Fin n) (i : Fin p) :
    (selMat σ i)ᵀ * selMat σ i = 1 := by
  ext k l
  rw [Matrix.mul_apply]
  simp only [transpose_apply, selMat, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  by_cases h : k = l
  · subst h; simp [Matrix.one_apply_eq]
  · have : σ ⟨i, k⟩ ≠ σ ⟨i, l⟩ := fun e => h (by simpa using σ.injective e)
    rw [Matrix.one_apply_ne h]; simp [Ne.symm this]

lemma selMat_sum {p : ℕ} {m : Fin p → ℕ} (σ : (Σ i, Fin (m i)) ≃ Fin n) :
    ∑ i, selMat σ i * (selMat σ i)ᵀ = 1 := by
  ext j j'
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, transpose_apply, selMat, of_apply, mul_ite, mul_one, mul_zero]
  rw [← Fintype.sum_sigma (fun x : (Σ i, Fin (m i)) => if j' = σ x then (if j = σ x then (1 : ℝ) else 0) else 0)]
  rw [Equiv.sum_comp σ (fun y => if j' = y then (if j = y then (1 : ℝ) else 0) else 0)]
  rw [Finset.sum_ite_eq, Matrix.one_apply]
  simp

lemma selMat_compress {p : ℕ} {m : Fin p → ℕ} (σ : (Σ i, Fin (m i)) ≃ Fin n) (i : Fin p)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (selMat σ i)ᵀ * A * selMat σ i = A.submatrix (fun k => σ ⟨i, k⟩) (fun k => σ ⟨i, k⟩) := by
  ext k l
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, selMat, of_apply, submatrix_apply]
  simp [Finset.sum_ite_eq', ite_mul]

/-- **Subadditivity over coordinate blocks** (the step of `prop:densitycounter`): for a partition of the
observations, `tr(Σ_fΣ⁻¹) ≤ ∑ᵢ tr(Σ_{f,ii}Σ_{ii}⁻¹)` with `Σ = Σ_f + sI`. -/
theorem trace_signal_frac_le_sum_submatrix {p : ℕ} {m : Fin p → ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosSemidef) {s : ℝ} (hs : 0 < s) (σ : (Σ i, Fin (m i)) ≃ Fin n) :
    (F * (F + s • 1)⁻¹).trace ≤
      ∑ i, (F.submatrix (fun k => σ ⟨i, k⟩) (fun k => σ ⟨i, k⟩) *
        (F.submatrix (fun k => σ ⟨i, k⟩) (fun k => σ ⟨i, k⟩) + s • 1)⁻¹).trace := by
  have h := trace_signal_frac_le_sum_blocks hF hs (selMat σ) (selMat_isometry σ) (selMat_sum σ)
  simpa only [selMat_compress] using h

/-! ## Signal fraction of a low-rank signal -/

/-- **Rank bound**: `tr(GGᵀ(GGᵀ + sI)⁻¹) ≤ m` for `G : n × m`, `s > 0`. -/
theorem trace_signal_frac_le_card (G : Matrix (Fin n) (Fin m) ℝ) {s : ℝ} (hs : 0 < s) :
    (G * Gᵀ * (G * Gᵀ + s • 1)⁻¹).trace ≤ (m : ℝ) := by
  have hGG : (G * Gᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G
  have hGG' : (Gᵀ * G).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self G
  have hA : (G * Gᵀ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.posSemidef_add hGG (PosDef.one.smul hs)
  have hB : (Gᵀ * G + s • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := PosDef.posSemidef_add hGG' (PosDef.one.smul hs)
  have huA := isUnit_det_of_posDef hA
  have huB := isUnit_det_of_posDef hB
  have hAG : (G * Gᵀ + s • 1) * G = G * (Gᵀ * G + s • 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have hpush : (G * Gᵀ + s • 1)⁻¹ * G = G * (Gᵀ * G + s • 1)⁻¹ := by
    calc (G * Gᵀ + s • 1)⁻¹ * G
        = (G * Gᵀ + s • 1)⁻¹ * ((G * Gᵀ + s • 1) * G) * (Gᵀ * G + s • 1)⁻¹ := by
          rw [hAG, Matrix.mul_assoc, Matrix.mul_assoc G, mul_nonsing_inv _ huB, Matrix.mul_one]
      _ = G * (Gᵀ * G + s • 1)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ huA, Matrix.one_mul]
  have e : (G * Gᵀ * (G * Gᵀ + s • 1)⁻¹).trace = (Gᵀ * G * (Gᵀ * G + s • 1)⁻¹).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hpush, ← Matrix.mul_assoc]
  rw [e, trace_signal_frac_eq hGG' hs]
  have := hB.inv.posSemidef.trace_nonneg
  nlinarith

/-- **Repeated locations**: if `F = EKEᵀ` with `K ⪰ 0` of size `m` (the signal covariance of observations at
`m` distinct locations, `E` the incidence matrix), `tr(F(F + sI)⁻¹) ≤ m`. -/
theorem trace_signal_frac_le_card_of_factor (E : Matrix (Fin n) (Fin m) ℝ) {K : Matrix (Fin m) (Fin m) ℝ}
    (hK : K.PosSemidef) {s : ℝ} (hs : 0 < s) :
    (E * K * Eᵀ * (E * K * Eᵀ + s • 1)⁻¹).trace ≤ (m : ℝ) := by
  have h := trace_signal_frac_le_card (E * CFC.sqrt K) hs
  have e : E * CFC.sqrt K * (E * CFC.sqrt K)ᵀ = E * K * Eᵀ := by
    rw [transpose_mul, transpose_sqrt, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt K),
      CFC.sqrt_mul_sqrt_self K hK.nonneg, Matrix.mul_assoc]
  rwa [e] at h

/-! ## Triangle inequality for the whitened Hilbert–Schmidt norm -/

/-- `tr(Σ⁻¹(A+B)Σ⁻¹(A+B)) ≤ (1+δ)tr(Σ⁻¹AΣ⁻¹A) + (1+δ⁻¹)tr(Σ⁻¹BΣ⁻¹B)` for `Σ ≻ 0`, `A`, `B` symmetric, `δ > 0`
(`‖X+Y‖² ≤ (1+δ)‖X‖² + (1+δ⁻¹)‖Y‖²` for `X = Σ^{-1/2}AΣ^{-1/2}`). -/
theorem trace_inv_sq_add_le {S A B : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hA : Aᵀ = A) (hB : Bᵀ = B)
    {δ : ℝ} (hδ : 0 < δ) :
    (S⁻¹ * (A + B) * S⁻¹ * (A + B)).trace ≤
      (1 + δ) * (S⁻¹ * A * S⁻¹ * A).trace + (1 + δ⁻¹) * (S⁻¹ * B * S⁻¹ * B).trace := by
  set Si := S⁻¹
  have hSi : Si.PosSemidef := hS.inv.posSemidef
  have hSit : Siᵀ = Si := posSemidef_transpose_eq hSi
  let q : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ := fun X Y => (Si * X * Si * Y).trace
  have hpos : ∀ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ = X → 0 ≤ q X X := fun X hX => by
    have h := trace_mul_nonneg_of_posSemidef hSi (by simpa [hX] using posSemidef_congr hSi X)
    simpa only [q, Matrix.mul_assoc] using h
  have hsym : q B A = q A B := by
    simp only [q]
    rw [Matrix.mul_assoc (Si * B), trace_mul_comm (Si * B), ← Matrix.mul_assoc]
  have hX : (δ • A - B)ᵀ = δ • A - B := by rw [transpose_sub, transpose_smul, hA, hB]
  have h0 := hpos _ hX
  have exp1 : q (δ • A - B) (δ • A - B) = δ ^ 2 * q A A - δ * q A B - δ * q B A + q B B := by
    simp only [q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub, trace_smul,
      smul_eq_mul]
    ring
  have exp2 : q (A + B) (A + B) = q A A + q A B + q B A + q B B := by
    simp only [q, Matrix.mul_add, Matrix.add_mul, trace_add]; ring
  have hAA := hpos A hA
  have hBB := hpos B hB
  show q (A + B) (A + B) ≤ (1 + δ) * q A A + (1 + δ⁻¹) * q B B
  rw [exp2, hsym]
  rw [exp1, hsym] at h0
  have key : 2 * q A B ≤ δ * q A A + δ⁻¹ * q B B := by
    have h1 : 2 * δ * q A B ≤ δ ^ 2 * q A A + q B B := by linarith
    have h2 : δ * (2 * q A B) ≤ δ * (δ * q A A + δ⁻¹ * q B B) := by
      rw [mul_add, ← mul_assoc δ δ⁻¹, mul_inv_cancel₀ hδ.ne', one_mul]; nlinarith
    exact le_of_mul_le_mul_left h2 hδ
  nlinarith

end GaussianLean
