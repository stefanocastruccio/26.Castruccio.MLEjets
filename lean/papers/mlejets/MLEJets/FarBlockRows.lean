import MLEJets.GridTaper.FarBlockGrid

/-!
# (FR2) blocks `FarBlock` for an arbitrary statistic (any design, with noise), from normalized bounds

Paper: `supp/tool_far.tex`, (FR2) in the proof of `cor:far`, and `lem:nlsparse`(a) (irregular designs, measurement
error). General: the design and the statistic are arbitrary; only the normalized operator-norm bounds are assumed.
This generalizes `MLEJets.FarGrid.farBlockGrid` / `farBlockGrid_split` (grid, no noise) to any real rows `W`, any
truth `Σ₀`, candidate signal `Σ_sig` and noise `Σ_n ⪰ 0`.

With `Δ(D) = diag(D^{-1/2})`:

* `smul_diag_sub_of_normalized_norm`: `‖Δ(D) A Δ(D)‖ ≤ ε'` (`A` symmetric) gives `ε'D - A ⪰ 0`.
* **`farBlockOfNormalized`**: a `FarBlock Σ₀ Σ_sig Σ_n ε ε'` with rows `W` (indexed by any finite `κ`, reindexed by
  `Fin #κ`) and nominal variances `d₀`, `d_g`, from `‖Δ(d₀)WΣ₀WᵀΔ(d₀) - I‖ ≤ ε + ε'`,
  `‖Δ(d_g)WΣ_sigWᵀΔ(d_g) - I‖ ≤ ε`, `Σ_n ⪰ 0`, `‖Δ(d₀)WΣ_nWᵀΔ(d₀)‖ ≤ ε'`, `ε + ε' < 1` (`W` injective is derived).
* **`farBlockRows_split`**: the split `𝒦₊ = {x_k ≥ -1}`, `𝒦₋ = {x_k < -1}` (`lem:nlaffinity`) for complex statistics
  `X_k = ∑_i w_{k,i}Y_i` (`k ∈ 𝒦`, rows `Re X_k`, `Im X_k`, `realRows`) with nominal variances `D₀(k)`, `D_g(k)` and
  `x_k = log(D_g(k)/D₀(k))`: the two blocks, the order conditions, the labels and `log(d_g/d₀) = x_k` on `𝒦₊`, given
  the normalized bounds on every `S ⊆ 𝒦`. These are exactly the fields `bp, bm, hplus, hminus, kp, km, hkp, hkm,
  hcard, hx` of `FarBlockData`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace GaussianLean

open Matrix
open scoped Matrix.Norms.L2Operator

/-- `Δ(D) = diag(D^{-1/2})`. -/
def nrmDiag {κ : Type*} [DecidableEq κ] (D : κ → ℝ) : Matrix κ κ ℝ := diagonal fun i => (Real.sqrt (D i))⁻¹

lemma nrmDiag_mul_diagonal_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {D : κ → ℝ} (hD : ∀ i, 0 < D i) :
    nrmDiag D * diagonal D * nrmDiag D = 1 := by
  rw [nrmDiag, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have h := Real.mul_self_sqrt (hD i).le
  have hs : Real.sqrt (D i) ≠ 0 := (Real.sqrt_pos.2 (hD i)).ne'
  field_simp
  linarith

/-- **Upper bracket from a normalized norm bound**: `A` symmetric, `D > 0`, `‖Δ(D)AΔ(D)‖ ≤ ε'` give `ε'D - A ⪰ 0`. -/
theorem smul_diag_sub_of_normalized_norm {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℝ}
    (hA : A.IsHermitian) {D : κ → ℝ} (hD : ∀ i, 0 < D i) {ε' : ℝ} (h : ‖nrmDiag D * A * nrmDiag D‖ ≤ ε') :
    (ε' • diagonal D - A).PosSemidef := by
  have hH : (A + diagonal D).IsHermitian := hA.add (isHermitian_diagonal D)
  have hN : ‖diagonal (fun i => (Real.sqrt (D i))⁻¹) * (A + diagonal D) *
      diagonal (fun i => (Real.sqrt (D i))⁻¹) - 1‖ ≤ ε' := by
    have e : diagonal (fun i => (Real.sqrt (D i))⁻¹) * (A + diagonal D) * diagonal (fun i => (Real.sqrt (D i))⁻¹) - 1
        = nrmDiag D * A * nrmDiag D := by
      rw [Matrix.mul_add, Matrix.add_mul]
      change nrmDiag D * A * nrmDiag D + nrmDiag D * diagonal D * nrmDiag D - 1 = _
      rw [nrmDiag_mul_diagonal_mul hD, add_sub_cancel_right]
    rw [e]; exact h
  have := (bracket_of_normalized hH hD hN).1
  have e2 : (1 + ε') • diagonal D - (A + diagonal D) = ε' • diagonal D - A := by
    rw [add_smul, one_smul]; abel
  rwa [e2] at this

lemma isHermitian_mul_mul_transpose {κ ι : Type*} [Fintype ι] (W : Matrix κ ι ℝ) {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) : (W * S * Wᵀ).IsHermitian := by
  have := isHermitian_mul_mul_conjTranspose W hS
  simpa [conjTranspose_eq_transpose_of_trivial] using this

/-- **A `FarBlock` from normalized bounds** (FR2 on one block, any design, noise included). -/
def farBlockOfNormalized {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix κ (Fin n) ℝ)
    {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian) (hSsig : Ssig.IsHermitian) (hSn : Sn.PosSemidef)
    {d₀ dg : κ → ℝ} (hd₀ : ∀ i, 0 < d₀ i) (hdg : ∀ i, 0 < dg i) {ε ε' : ℝ} (hε1 : ε + ε' < 1)
    (hN₀ : ‖nrmDiag d₀ * (W * S₀ * Wᵀ) * nrmDiag d₀ - 1‖ ≤ ε + ε')
    (hNg : ‖nrmDiag dg * (W * Ssig * Wᵀ) * nrmDiag dg - 1‖ ≤ ε)
    (hNn : ‖nrmDiag d₀ * (W * Sn * Wᵀ) * nrmDiag d₀‖ ≤ ε') :
    FarBlock S₀ Ssig Sn ε ε' :=
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hdiag : ∀ F : κ → ℝ, diagonal (F ∘ e) = (diagonal F).submatrix e e :=
    fun F => (submatrix_diagonal_equiv _ e).symm
  have hb₀ := bracket_of_normalized (isHermitian_mul_mul_transpose W hS₀) hd₀ hN₀
  have hbg := bracket_of_normalized (isHermitian_mul_mul_transpose W hSsig) hdg hNg
  have hbn := smul_diag_sub_of_normalized_norm (isHermitian_mul_mul_transpose W hSn.isHermitian) hd₀ hNn
  have hl₀ : (W.submatrix e id * S₀ * (W.submatrix e id)ᵀ - (1 - (ε + ε')) • diagonal (d₀ ∘ e)).PosSemidef := by
    rw [MLEJets.FarGrid.submatrix_mul_mul_transpose, hdiag, MLEJets.FarGrid.submatrix_sub_smul,
      posSemidef_submatrix_equiv]
    exact hb₀.2
  { m := Fintype.card κ
    W := W.submatrix e id
    hW := MLEJets.FarGrid.vecMul_injective_of_lower _ _ (fun p => hd₀ (e p)) (by linarith) hl₀
    d₀ := d₀ ∘ e
    dg := dg ∘ e
    hd₀ := fun p => hd₀ (e p)
    hdg := fun p => hdg (e p)
    hA₀u := by
      rw [MLEJets.FarGrid.submatrix_mul_mul_transpose, hdiag, MLEJets.FarGrid.smul_submatrix_sub,
        posSemidef_submatrix_equiv]
      exact hb₀.1
    hA₀l := hl₀
    hsu := by
      rw [MLEJets.FarGrid.submatrix_mul_mul_transpose, hdiag, MLEJets.FarGrid.smul_submatrix_sub,
        posSemidef_submatrix_equiv]
      exact hbg.1
    hsl := by
      rw [MLEJets.FarGrid.submatrix_mul_mul_transpose, hdiag, MLEJets.FarGrid.submatrix_sub_smul,
        posSemidef_submatrix_equiv]
      exact hbg.2
    hn0 := by
      rw [MLEJets.FarGrid.submatrix_mul_mul_transpose, posSemidef_submatrix_equiv]
      have := hSn.mul_mul_conjTranspose_same W
      simpa [conjTranspose_eq_transpose_of_trivial] using this
    hn := by
      rw [MLEJets.FarGrid.submatrix_mul_mul_transpose, hdiag, MLEJets.FarGrid.smul_submatrix_sub,
        posSemidef_submatrix_equiv]
      exact hbn }

@[simp] lemma farBlockOfNormalized_d₀ {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix κ (Fin n) ℝ)
    {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian) (hSsig : Ssig.IsHermitian) (hSn : Sn.PosSemidef)
    {d₀ dg : κ → ℝ} (hd₀ : ∀ i, 0 < d₀ i) (hdg : ∀ i, 0 < dg i) {ε ε' : ℝ} (hε1 : ε + ε' < 1)
    (hN₀ hNg hNn) :
    (farBlockOfNormalized W hS₀ hSsig hSn hd₀ hdg hε1 hN₀ hNg hNn).d₀ = d₀ ∘ (Fintype.equivFin κ).symm := rfl

@[simp] lemma farBlockOfNormalized_dg {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix κ (Fin n) ℝ)
    {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian) (hSsig : Ssig.IsHermitian) (hSn : Sn.PosSemidef)
    {d₀ dg : κ → ℝ} (hd₀ : ∀ i, 0 < d₀ i) (hdg : ∀ i, 0 < dg i) {ε ε' : ℝ} (hε1 : ε + ε' < 1)
    (hN₀ hNg hNn) :
    (farBlockOfNormalized W hS₀ hSsig hSn hd₀ hdg hε1 hN₀ hNg hNn).dg = dg ∘ (Fintype.equivFin κ).symm := rfl

@[simp] lemma farBlockOfNormalized_m {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (W : Matrix κ (Fin n) ℝ)
    {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsHermitian) (hSsig : Ssig.IsHermitian) (hSn : Sn.PosSemidef)
    {d₀ dg : κ → ℝ} (hd₀ : ∀ i, 0 < d₀ i) (hdg : ∀ i, 0 < dg i) {ε ε' : ℝ} (hε1 : ε + ε' < 1)
    (hN₀ hNg hNn) :
    (farBlockOfNormalized W hS₀ hSsig hSn hd₀ hdg hε1 hN₀ hNg hNn).m = Fintype.card κ := rfl

/-! ### The split `𝒦₊ / 𝒦₋` for complex statistics -/

section Split

variable {κ' : Type*} [DecidableEq κ']

/-- Rows of the statistic restricted to `S`: `(Re X_k, Im X_k)_{k ∈ S}`. -/
def rowsOn {n : ℕ} (w : κ' → Fin n → ℂ) (S : Finset κ') : Matrix (S ⊕ S) (Fin n) ℝ :=
  realRows fun k : S => w k

/-- Nominal variances on both copies of `S`. -/
def nomOn (D : κ' → ℝ) (S : Finset κ') : S ⊕ S → ℝ := Sum.elim (fun k => D k) (fun k => D k)

/-- The label of a row of the block on `S`. -/
def rowLab (S : Finset κ') (i : Fin (Fintype.card (S ⊕ S))) : κ' :=
  Sum.elim (fun k : S => (k : κ')) (fun k : S => (k : κ')) ((Fintype.equivFin (S ⊕ S)).symm i)

lemma card_rowLab (S : Finset κ') (k : κ') :
    (Finset.univ.filter fun i => rowLab S i = k).card = if k ∈ S then 2 else 0 := by
  rw [Finset.card_filter]
  have e1 := (Fintype.equivFin (S ⊕ S)).symm.sum_comp (fun p => if Sum.elim (fun k : S => (k : κ'))
    (fun k : S => (k : κ')) p = k then 1 else 0)
  have e2 : ∑ x : S, (if (x : κ') = k then 1 else 0) = if k ∈ S then 1 else 0 := by
    rw [Finset.sum_coe_sort S (fun x => if x = k then 1 else 0), Finset.sum_ite_eq']
  unfold rowLab
  rw [e1, Fintype.sum_sum_type]
  calc _ = (if k ∈ S then 1 else 0) + (if k ∈ S then 1 else 0) := congrArg₂ (· + ·) e2 e2
    _ = _ := by split_ifs <;> rfl

lemma nomOn_eq (D : κ' → ℝ) (S : Finset κ') (i : Fin (Fintype.card (S ⊕ S))) :
    nomOn D S ((Fintype.equivFin (S ⊕ S)).symm i) = D (rowLab S i) := by
  unfold rowLab nomOn
  cases (Fintype.equivFin (S ⊕ S)).symm i <;> rfl

lemma rowLab_mem (S : Finset κ') (i : Fin (Fintype.card (S ⊕ S))) : rowLab S i ∈ S := by
  unfold rowLab
  cases (Fintype.equivFin (S ⊕ S)).symm i <;> simp

/-- **(FR2) with the split `𝒦₊ / 𝒦₋`, any design, noise included**: complex statistics `X_k = ∑_i w_{k,i}Y_i`
(`k ∈ 𝒦`), nominal variances `D₀ > 0`, `D_g > 0` per label, `x_k = log(D_g(k)/D₀(k))`, and on every `S ⊆ 𝒦` the
normalized bounds of `farBlockOfNormalized` for the rows `(Re X_k, Im X_k)_{k∈S}`. Then the two blocks on
`𝒦₊ = {x_k ≥ -1}`, `𝒦₋ = {x_k < -1}` satisfy all the (FR2) fields of `FarBlockData`. -/
theorem farBlockRows_split {n : ℕ} (w : κ' → Fin n → ℂ) {S₀ Ssig Sn : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.IsHermitian) (hSsig : Ssig.IsHermitian) (hSn : Sn.PosSemidef) (K : Finset κ') {D₀ Dg : κ' → ℝ}
    (hD₀ : ∀ k, 0 < D₀ k) (hDg : ∀ k, 0 < Dg k) {ε ε' : ℝ} (hε1 : ε + ε' < 1)
    (hN : ∀ S ⊆ K,
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * S₀ * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S) - 1‖ ≤ ε + ε' ∧
      ‖nrmDiag (nomOn Dg S) * (rowsOn w S * Ssig * (rowsOn w S)ᵀ) * nrmDiag (nomOn Dg S) - 1‖ ≤ ε ∧
      ‖nrmDiag (nomOn D₀ S) * (rowsOn w S * Sn * (rowsOn w S)ᵀ) * nrmDiag (nomOn D₀ S)‖ ≤ ε') :
    ∃ bp bm : FarBlock S₀ Ssig Sn ε ε',
      (∀ i, bp.d₀ i ≤ Real.exp 1 * bp.dg i) ∧ (∀ j, bm.dg j ≤ Real.exp (-1) * bm.d₀ j) ∧
      ∃ (kp : Fin bp.m → κ') (km : Fin bm.m → κ'), (∀ i, kp i ∈ K) ∧ (∀ j, km j ∈ K) ∧
        (∀ k ∈ K, (Finset.univ.filter fun i => kp i = k).card + (Finset.univ.filter fun j => km j = k).card = 2) ∧
        ∀ i, Real.log (bp.dg i / bp.d₀ i) = Real.log (Dg (kp i) / D₀ (kp i)) := by
  set x : κ' → ℝ := fun k => Real.log (Dg k / D₀ k)
  set Kp := K.filter fun k => -1 ≤ x k
  set Km := K.filter fun k => x k < -1
  have hpos : ∀ (D : κ' → ℝ), (∀ k, 0 < D k) → ∀ (S : Finset κ') (p : S ⊕ S), 0 < nomOn D S p :=
    fun D hD S p => by cases p <;> exact hD _
  have hNp := hN Kp (Finset.filter_subset _ _)
  have hNm := hN Km (Finset.filter_subset _ _)
  let bp := farBlockOfNormalized (rowsOn w Kp) hS₀ hSsig hSn (hpos D₀ hD₀ Kp) (hpos Dg hDg Kp) hε1
    hNp.1 hNp.2.1 hNp.2.2
  let bm := farBlockOfNormalized (rowsOn w Km) hS₀ hSsig hSn (hpos D₀ hD₀ Km) (hpos Dg hDg Km) hε1
    hNm.1 hNm.2.1 hNm.2.2
  have hx : ∀ k, Real.exp (x k) = Dg k / D₀ k := fun k => Real.exp_log (div_pos (hDg k) (hD₀ k))
  have hplus : ∀ i, bp.d₀ i ≤ Real.exp 1 * bp.dg i := by
    intro i
    change nomOn D₀ Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i) ≤
      Real.exp 1 * nomOn Dg Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i)
    erw [nomOn_eq, nomOn_eq]
    have hmem := (Finset.mem_filter.1 (rowLab_mem Kp i)).2
    set k := rowLab Kp i
    have h1 : Real.exp (-1) ≤ Dg k / D₀ k := by rw [← hx]; exact Real.exp_le_exp.2 hmem
    rw [le_div_iff₀ (hD₀ k)] at h1
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    rwa [← mul_assoc, ← Real.exp_add, show (1 : ℝ) + -1 = 0 by norm_num, Real.exp_zero, one_mul] at this
  have hminus : ∀ j, bm.dg j ≤ Real.exp (-1) * bm.d₀ j := by
    intro j
    change nomOn Dg Km ((Fintype.equivFin (Km ⊕ Km)).symm j) ≤
      Real.exp (-1) * nomOn D₀ Km ((Fintype.equivFin (Km ⊕ Km)).symm j)
    erw [nomOn_eq, nomOn_eq]
    have hmem := (Finset.mem_filter.1 (rowLab_mem Km j)).2
    set k := rowLab Km j
    have h1 : Dg k / D₀ k ≤ Real.exp (-1) := by rw [← hx]; exact Real.exp_le_exp.2 hmem.le
    rwa [div_le_iff₀ (hD₀ k)] at h1
  have hlog : ∀ i, Real.log (bp.dg i / bp.d₀ i) = x (rowLab Kp i) := by
    intro i
    change Real.log (nomOn Dg Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i) /
      nomOn D₀ Kp ((Fintype.equivFin (Kp ⊕ Kp)).symm i)) = _
    erw [nomOn_eq, nomOn_eq]
  have hcard : ∀ k ∈ K, (Finset.univ.filter fun i => rowLab Kp i = k).card +
      (Finset.univ.filter fun j => rowLab Km j = k).card = 2 := by
    intro k hk
    have hp : k ∈ Kp ↔ -1 ≤ x k := by simp only [Kp, Finset.mem_filter, hk, true_and]
    have hm' : k ∈ Km ↔ x k < -1 := by simp only [Km, Finset.mem_filter, hk, true_and]
    rw [card_rowLab, card_rowLab]
    by_cases hk' : -1 ≤ x k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hp.2 hk')), ite_eq_right_of_eq_false _ _ (eq_false fun h' => absurd (hm'.1 h') (not_lt.2 hk'))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => hk' (hp.1 h')), ite_eq_left_of_eq_true _ _ (eq_true (hm'.2 (lt_of_not_ge hk')))]
  exact ⟨bp, bm, hplus, hminus, rowLab Kp, rowLab Km,
    fun i => (Finset.mem_filter.1 (rowLab_mem Kp i)).1, fun j => (Finset.mem_filter.1 (rowLab_mem Km j)).1,
    hcard, hlog⟩

end Split

end GaussianLean
