import MLEJets.Bridge.ConditionsC

/-!
# The deterministic matrix core of the uniform residual estimate (proof of (d), derivatives)

Whitened coordinates of `η₀`: `E = E_{u,η}`, `E₀ = E_{0,η}`, `S = (I+E)⁻¹`, `S₀ = (I+E₀)⁻¹`, `Dₐ` the score matrices
at `(0,η₀)`, `B = ∑ₐ uₐDₐ`, `R = E - E₀ - B`, `Eₐ' = ∂_{u_a}E`, `Eₕ = ∂ₕE`, `E₀ₕ = ∂ₕE₀` (`h` a direction in the
affine hull of `H`). The directional derivatives of the whitened residual of (d3) are (`MLEJets.DeriveResWhite`)

* along `u_a`: the matrix `S Eₐ' S - Dₐ` and the constant `-½tr(S Eₐ' S E) + ½tr(Dₐ B)`;
* along `h`: the matrix `S Eₕ S - S₀ E₀ₕ S₀` and the constant `-½tr(S Eₕ S E) + ½tr(S₀ E₀ₕ S₀ E₀)`.

Along sequences, they tend to `0` (Hilbert–Schmidt norm for the matrices) from the bounds of the proof of (d)
(`tool_lik.tex`, `sec:lk-proofd`, with `sec:lk-proofc`): `‖S‖, ‖S₀‖ ≤ C` ((F1)), `‖E‖_HS, ‖E₀‖_HS, ‖E₀ₕ‖_HS ≤ C`,
`‖Dₐ‖_HS ≤ C`, `‖Dₐ‖_op → 0` and `‖B‖_op → 0` ((F2)), `‖Eₐ' - Dₐ‖_HS → 0` ((E), (N) mixed), `‖R‖_HS → 0`
(second-order Taylor in `(u,η)`), `‖Eₕ - E₀ₕ‖_HS → 0` ((N) mixed), `tr(Dₐ E₀) → 0` and `tr(A E₀ₕ) → 0` whenever
`‖A‖_op → 0` with `‖A‖_HS` bounded (the (F5)/(N) low/high-frequency split). The cancellations used:
`S E S - E = -S E(2+E)E S` (third-order term of the log-determinant), `S - S₀ = -S(B + R)S₀`, `SES = S - S²`.

## Main results

* `opNorm_sq_le_hs2`, `abs_trace_mul_le_hs2'` (Cauchy–Schwarz, any square matrices), `hs2_mul3_le`.
* `core_uMat`, `core_uConst`, `core_hMat`, `core_hConst`: the four limits.

All class 1 (no `sorry`, no `axiom`).
-/

namespace MLEJets.DeriveRes

open Filter Topology Matrix MLEJets.Bridge
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ### Hilbert–Schmidt tools -/

section HS

variable {k : ℕ}

lemma hs2_eq_sum (X : Matrix (Fin k) (Fin k) ℝ) : hs2 X = ∑ i, ∑ j, X i j ^ 2 := by
  simp only [hs2, trace, diag, Matrix.mul_apply, transpose_apply, sq]
  rw [Finset.sum_comm]

/-- `‖X‖²_op ≤ ‖X‖²_HS`. -/
lemma opNorm_sq_le_hs2 (X : Matrix (Fin k) (Fin k) ℝ) : ‖X‖ ^ 2 ≤ hs2 X := by
  have h := Matrix.l2_opNorm_le_frobenius_norm X
  have hf : (open scoped Matrix.Norms.Frobenius in ‖X‖) = Real.sqrt (hs2 X) := by
    rw [Matrix.frobenius_norm_def, hs2_eq_sum, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hf] at h
  calc ‖X‖ ^ 2 ≤ Real.sqrt (hs2 X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = hs2 X := Real.sq_sqrt (hs2_nonneg X)

/-- `‖X‖_op ≤ C` from `‖X‖²_HS ≤ C²`. -/
lemma opNorm_le_of_hs2 {X : Matrix (Fin k) (Fin k) ℝ} {C : ℝ} (hC : 0 ≤ C) (h : hs2 X ≤ C ^ 2) : ‖X‖ ≤ C :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) hC two_ne_zero).1 ((opNorm_sq_le_hs2 X).trans h)

/-- **Cauchy–Schwarz for the trace** (any square matrices): `|tr(XY)| ≤ ‖X‖_HS ‖Y‖_HS`. -/
lemma abs_trace_mul_le_hs2' (X Y : Matrix (Fin k) (Fin k) ℝ) :
    |(X * Y).trace| ≤ Real.sqrt (hs2 X) * Real.sqrt (hs2 Y) := by
  have e : (X * Y).trace = ∑ p : Fin k × Fin k, X p.1 p.2 * Y p.2 p.1 := by
    simp only [trace, diag, Matrix.mul_apply]; rw [← Finset.sum_product']; rfl
  have hX : hs2 X = ∑ p : Fin k × Fin k, X p.1 p.2 ^ 2 := by rw [hs2_eq_sum, ← Finset.sum_product']; rfl
  have hY : hs2 Y = ∑ p : Fin k × Fin k, Y p.2 p.1 ^ 2 := by
    rw [hs2_eq_sum, Finset.sum_comm, ← Finset.sum_product']; rfl
  rw [e, hX, hY, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

lemma hs2_smul (c : ℝ) (X : Matrix (Fin k) (Fin k) ℝ) : hs2 (c • X) = c ^ 2 * hs2 X := by
  simp only [hs2, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]; ring

end HS

/-! ### Asymptotic classes of matrix sequences -/

section Classes

variable {k : ℕ → ℕ}

/-- Hilbert–Schmidt small: `‖Xₙ‖²_HS → 0`. -/
def HSmall (X : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ) : Prop := Tendsto (fun n => hs2 (X n)) atTop (𝓝 0)

/-- Hilbert–Schmidt bounded: eventually `‖Xₙ‖²_HS ≤ C`. -/
def HBdd (X : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ) : Prop := ∃ C, ∀ᶠ n in atTop, hs2 (X n) ≤ C

/-- Operator-norm small: `‖Xₙ‖_op → 0`. -/
def OSmall (X : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ) : Prop := Tendsto (fun n => ‖X n‖) atTop (𝓝 0)

/-- Operator-norm bounded: eventually `‖Xₙ‖_op ≤ C`. -/
def OBdd (X : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ) : Prop := ∃ C, ∀ᶠ n in atTop, ‖X n‖ ≤ C

variable {X Y A : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ}

lemma HSmall.of_le (hY : HSmall Y) (h : ∀ᶠ n in atTop, hs2 (X n) ≤ hs2 (Y n)) : HSmall X :=
  squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) h hY

lemma HSmall.add (hX : HSmall X) (hY : HSmall Y) : HSmall (fun n => X n + Y n) := by
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _)
    (Eventually.of_forall fun n => hs2_add_le (X n) (Y n)) ?_
  simpa using (hX.const_mul 2).add (hY.const_mul 2)

lemma HSmall.neg (hX : HSmall X) : HSmall (fun n => -X n) := by
  simpa only [HSmall, hs2_neg] using hX

lemma HSmall.sub (hX : HSmall X) (hY : HSmall Y) : HSmall (fun n => X n - Y n) := by
  simpa [sub_eq_add_neg] using hX.add hY.neg

lemma HSmall.smul (hX : HSmall X) (c : ℝ) : HSmall (fun n => c • X n) := by
  simpa [HSmall, hs2_smul] using hX.const_mul (c ^ 2)

lemma HSmall.congr (hX : HSmall X) (h : ∀ᶠ n in atTop, X n = Y n) : HSmall Y :=
  hX.of_le (h.mono fun n hn => by rw [hn])

lemma HSmall.mul_left (hX : HSmall X) (hA : OBdd A) : HSmall (fun n => A n * X n) := by
  obtain ⟨C, hC⟩ := hA
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ (by simpa using hX.const_mul (C ^ 2))
  filter_upwards [hC] with n hn
  exact (hs2_mul_left _ _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (hs2_nonneg _))

lemma HSmall.mul_right (hX : HSmall X) (hA : OBdd A) : HSmall (fun n => X n * A n) := by
  obtain ⟨C, hC⟩ := hA
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ (by simpa using hX.mul_const (C ^ 2))
  filter_upwards [hC] with n hn
  exact (hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hn 2) (hs2_nonneg _))

lemma OSmall.mul_hBdd (hA : OSmall A) (hX : HBdd X) : HSmall (fun n => A n * X n) := by
  obtain ⟨C, hC⟩ := hX
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ (by simpa using (hA.pow 2).mul_const C)
  filter_upwards [hC] with n hn
  exact (hs2_mul_left _ _).trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _))

lemma OSmall.hBdd_mul (hA : OSmall A) (hX : HBdd X) : HSmall (fun n => X n * A n) := by
  obtain ⟨C, hC⟩ := hX
  refine squeeze_zero' (Eventually.of_forall fun n => hs2_nonneg _) ?_ (by simpa using (hA.pow 2).const_mul C)
  filter_upwards [hC] with n hn
  exact (hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

lemma HBdd.oBdd (hX : HBdd X) : OBdd X := by
  obtain ⟨C, hC⟩ := hX
  refine ⟨Real.sqrt (max C 0), hC.mono fun n hn => opNorm_le_of_hs2 (Real.sqrt_nonneg _) ?_⟩
  rw [Real.sq_sqrt (le_max_right _ _)]; exact hn.trans (le_max_left _ _)

lemma HSmall.hBdd (hX : HSmall X) : HBdd X :=
  ⟨1, (hX.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le⟩

lemma OSmall.oBdd (hX : OSmall X) : OBdd X :=
  ⟨1, (hX.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le⟩

lemma OBdd.mul (hX : OBdd X) (hY : OBdd Y) : OBdd (fun n => X n * Y n) := by
  obtain ⟨C, hC⟩ := hX; obtain ⟨D, hD⟩ := hY
  refine ⟨max C 0 * max D 0, ?_⟩
  filter_upwards [hC, hD] with n h1 h2
  exact (l2_opNorm_mul _ _).trans (mul_le_mul (h1.trans (le_max_left _ _)) (h2.trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))

lemma OBdd.add (hX : OBdd X) (hY : OBdd Y) : OBdd (fun n => X n + Y n) := by
  obtain ⟨C, hC⟩ := hX; obtain ⟨D, hD⟩ := hY
  exact ⟨C + D, by filter_upwards [hC, hD] with n h1 h2; exact (norm_add_le _ _).trans (add_le_add h1 h2)⟩

lemma OBdd.const (c : ℝ) : OBdd (fun n => (c • 1 : Matrix (Fin (k n)) (Fin (k n)) ℝ)) := by
  refine ⟨|c|, Eventually.of_forall fun n => ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) (by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp)

lemma HBdd.mul_left (hX : HBdd X) (hA : OBdd A) : HBdd (fun n => A n * X n) := by
  obtain ⟨C, hC⟩ := hX; obtain ⟨D, hD⟩ := hA
  refine ⟨D ^ 2 * C, ?_⟩
  filter_upwards [hC, hD] with n h1 h2
  exact (hs2_mul_left _ _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 2) h1 (hs2_nonneg _)
    (sq_nonneg _))

lemma HBdd.mul_right (hX : HBdd X) (hA : OBdd A) : HBdd (fun n => X n * A n) := by
  obtain ⟨C, hC⟩ := hX; obtain ⟨D, hD⟩ := hA
  refine ⟨C * D ^ 2, ?_⟩
  filter_upwards [hC, hD] with n h1 h2
  exact (hs2_mul_right _ _).trans (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _)
    ((hs2_nonneg _).trans h1))

lemma HBdd.add (hX : HBdd X) (hY : HBdd Y) : HBdd (fun n => X n + Y n) := by
  obtain ⟨C, hC⟩ := hX; obtain ⟨D, hD⟩ := hY
  exact ⟨2 * C + 2 * D, by
    filter_upwards [hC, hD] with n h1 h2; exact (hs2_add_le _ _).trans (by linarith)⟩

lemma OSmall.mul_oBdd (hX : OSmall X) (hA : OBdd A) : OSmall (fun n => X n * A n) := by
  obtain ⟨C, hC⟩ := hA
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using hX.mul_const (max C 0))
  filter_upwards [hC] with n hn
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (hn.trans (le_max_left _ _)) (norm_nonneg _))

lemma OSmall.oBdd_mul (hX : OSmall X) (hA : OBdd A) : OSmall (fun n => A n * X n) := by
  obtain ⟨C, hC⟩ := hA
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using hX.const_mul (max C 0))
  filter_upwards [hC] with n hn
  exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (hn.trans (le_max_left _ _)) (norm_nonneg _))

lemma OSmall.add (hX : OSmall X) (hY : OSmall Y) : OSmall (fun n => X n + Y n) := by
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (Eventually.of_forall fun n => norm_add_le _ _) ?_
  simpa using Filter.Tendsto.add hX hY

lemma OSmall.neg (hX : OSmall X) : OSmall (fun n => -X n) := by
  simpa only [OSmall, norm_neg] using hX

lemma HBdd.neg (hX : HBdd X) : HBdd (fun n => -X n) := by
  simpa only [HBdd, hs2_neg] using hX

/-- `tr(XₙYₙ) → 0` if `X` is Hilbert–Schmidt small and `Y` Hilbert–Schmidt bounded. -/
lemma HSmall.trace_mul (hX : HSmall X) (hY : HBdd Y) : Tendsto (fun n => (X n * Y n).trace) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hY
  have hs : Tendsto (fun n => Real.sqrt (hs2 (X n)) * Real.sqrt (max C 0)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hX).mul_const (Real.sqrt (max C 0))
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [hC] with n hn
  rw [Real.norm_eq_abs]
  exact (abs_trace_mul_le_hs2' _ _).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hn.trans (le_max_left _ _))) (Real.sqrt_nonneg _))

end Classes

/-! ### Algebraic identities -/

section Alg

variable {k : ℕ} {E E₀ Ea D B Eh E0h : Matrix (Fin k) (Fin k) ℝ}

lemma inv_mul_eq (h : IsUnit (1 + E).det) : (1 + E)⁻¹ * E = 1 - (1 + E)⁻¹ := by
  have := nonsing_inv_mul (1 + E) h; rw [Matrix.mul_add, Matrix.mul_one] at this
  calc (1 + E)⁻¹ * E = ((1 + E)⁻¹ + (1 + E)⁻¹ * E) - (1 + E)⁻¹ := by abel
    _ = 1 - (1 + E)⁻¹ := by rw [this]

lemma mul_inv_eq (h : IsUnit (1 + E).det) : E * (1 + E)⁻¹ = 1 - (1 + E)⁻¹ := by
  have := mul_nonsing_inv (1 + E) h; rw [Matrix.add_mul, Matrix.one_mul] at this
  calc E * (1 + E)⁻¹ = ((1 + E)⁻¹ + E * (1 + E)⁻¹) - (1 + E)⁻¹ := by abel
    _ = 1 - (1 + E)⁻¹ := by rw [this]

/-- `SES = S - S²`. -/
lemma sandwich_eq (h : IsUnit (1 + E).det) :
    (1 + E)⁻¹ * E * (1 + E)⁻¹ = (1 + E)⁻¹ - (1 + E)⁻¹ * (1 + E)⁻¹ := by
  rw [Matrix.mul_assoc, mul_inv_eq h, Matrix.mul_sub, Matrix.mul_one]

/-- **The third-order cancellation**: `SES - E = -S E (2+E) E S`. -/
lemma sandwich_sub_eq (h : IsUnit (1 + E).det) :
    (1 + E)⁻¹ * E * (1 + E)⁻¹ - E =
      -((1 + E)⁻¹ * E * ((2 : ℝ) • 1 + E) * E * (1 + E)⁻¹) := by
  have h1 := inv_mul_eq h; have h2 := mul_inv_eq h
  generalize (1 + E)⁻¹ = S at h1 h2 ⊢
  have e1 : S * E * ((2 : ℝ) • 1 + E) * E * S = (2 : ℝ) • ((S * E) * (E * S)) + (S * E) * E * (E * S) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  have e2 : (1 - S) * E * (1 - S) = E - E * S - S * E + S * (E * S) := by noncomm_ring
  rw [e1, h1, h2, e2, h1, h2, two_smul]
  noncomm_ring

/-- `S - S₀ = -S(E - E₀)S₀`. -/
lemma inv_sub_inv_eq (h : IsUnit (1 + E).det) (h0 : IsUnit (1 + E₀).det) :
    (1 + E)⁻¹ - (1 + E₀)⁻¹ = -((1 + E)⁻¹ * (E - E₀) * (1 + E₀)⁻¹) := by
  have e : E - E₀ = (1 + E) - (1 + E₀) := by abel
  rw [e, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ h, Matrix.one_mul,
    Matrix.mul_assoc, mul_nonsing_inv _ h0, Matrix.mul_one]
  abel

end Alg

/-! ### The four limits -/

section Core

variable {k : ℕ → ℕ} {E E₀ Ea D B Eh E0h : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ}

/-- **The `u`-derivative of the residual matrix**: `‖S Eₐ' S - Dₐ‖_HS → 0`. -/
theorem core_uMat (hdet : ∀ᶠ n in atTop, IsUnit (1 + E n).det) (hS : OBdd (fun n => (1 + E n)⁻¹))
    (hE : HBdd E) (hD : OSmall D) (hEa : HSmall (fun n => Ea n - D n)) :
    HSmall (fun n => (1 + E n)⁻¹ * Ea n * (1 + E n)⁻¹ - D n) := by
  have h1 := (hEa.mul_left hS).mul_right hS
  have h2 := ((hD.hBdd_mul hE).mul_left hS).mul_right hS
  have h3 := (hD.mul_hBdd hE).mul_right hS
  refine ((h1.sub h2).sub h3).congr ?_
  filter_upwards [hdet] with n hn
  exact (W_sub_eq hn).symm

/-- **The `u`-derivative of the residual constant**: `-½tr(S Eₐ' S E) + ½tr(Dₐ B) → 0`. -/
theorem core_uConst (hdet : ∀ᶠ n in atTop, IsUnit (1 + E n).det) (hS : OBdd (fun n => (1 + E n)⁻¹))
    (hE : HBdd E) (hD : OSmall D) (hDb : HBdd D) (hEa : HSmall (fun n => Ea n - D n))
    (hR : HSmall (fun n => E n - E₀ n - B n)) (hDE : Tendsto (fun n => (D n * E₀ n).trace) atTop (𝓝 0)) :
    Tendsto (fun n => -(1 / 2) * ((1 + E n)⁻¹ * Ea n * (1 + E n)⁻¹ * E n).trace +
      (1 / 2) * (D n * B n).trace) atTop (𝓝 0) := by
  have t1 := ((hEa.mul_left hS).mul_right hS).trace_mul hE
  have t2 := hR.trace_mul hDb
  have hSE : HBdd (fun n => (1 + E n)⁻¹ * E n) := hE.mul_left hS
  have t3 := ((hD.mul_hBdd hSE).mul_left hS).trace_mul (hE.mul_left ((OBdd.const 2).add hE.oBdd))
  have hlim := ((t1.add hDE).add t2).sub t3
  rw [show (0 : ℝ) = -(1 / 2) * (0 + 0 + 0 - 0) by norm_num]
  refine Tendsto.congr' ?_ (hlim.const_mul (-(1 / 2)))
  filter_upwards [hdet] with n hn
  have hsw := sandwich_sub_eq hn
  generalize (1 + E n)⁻¹ = S at hsw ⊢
  have e1 : (S * Ea n * S * E n).trace = (S * (Ea n - D n) * S * E n).trace + (D n * (S * E n * S)).trace := by
    rw [show S * Ea n * S * E n = S * (Ea n - D n) * S * E n + S * D n * S * E n by noncomm_ring, trace_add]
    congr 1
    rw [show S * D n * S * E n = S * (D n * (S * E n)) by simp only [Matrix.mul_assoc], trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : S * E n * S = E n - S * E n * ((2 : ℝ) • 1 + E n) * E n * S := by
    rw [sub_eq_iff_eq_add] at hsw; rw [hsw]; abel
  have e3 : (D n * (S * E n * ((2 : ℝ) • 1 + E n) * E n * S)).trace =
      (S * (D n * (S * E n)) * (((2 : ℝ) • 1 + E n) * E n)).trace := by
    rw [show D n * (S * E n * ((2 : ℝ) • 1 + E n) * E n * S) =
        (D n * S * E n * ((2 : ℝ) • 1 + E n) * E n) * S by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e4 : (D n * E n).trace = (D n * E₀ n).trace + (D n * B n).trace + ((E n - E₀ n - B n) * D n).trace := by
    rw [trace_mul_comm (E n - E₀ n - B n), ← trace_add, ← trace_add]; congr 1; noncomm_ring
  rw [e1, e2, Matrix.mul_sub (D n), trace_sub, e3, e4]
  ring

/-- `S - S₀ = -(S B S₀) - S R S₀` with `R = E - E₀ - B`. -/
lemma inv_sub_inv_eq' {k : ℕ} {E E₀ B : Matrix (Fin k) (Fin k) ℝ} (h : IsUnit (1 + E).det)
    (h0 : IsUnit (1 + E₀).det) :
    (1 + E)⁻¹ - (1 + E₀)⁻¹ = -((1 + E)⁻¹ * B * (1 + E₀)⁻¹) - (1 + E)⁻¹ * (E - E₀ - B) * (1 + E₀)⁻¹ := by
  rw [inv_sub_inv_eq h h0]; noncomm_ring

/-- **The nuisance derivative of the residual matrix**: `‖S Eₕ S - S₀ E₀ₕ S₀‖_HS → 0`. -/
theorem core_hMat (hdet : ∀ᶠ n in atTop, IsUnit (1 + E n).det) (hdet0 : ∀ᶠ n in atTop, IsUnit (1 + E₀ n).det)
    (hS : OBdd (fun n => (1 + E n)⁻¹)) (hS0 : OBdd (fun n => (1 + E₀ n)⁻¹)) (hE0h : HBdd E0h)
    (hEh : HSmall (fun n => Eh n - E0h n)) (hB : OSmall B) (hR : HSmall (fun n => E n - E₀ n - B n)) :
    HSmall (fun n => (1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ - (1 + E₀ n)⁻¹ * E0h n * (1 + E₀ n)⁻¹) := by
  have hSB : OSmall (fun n => (1 + E n)⁻¹ * B n) := hB.oBdd_mul hS
  have hSE : HBdd (fun n => (1 + E₀ n)⁻¹ * E0h n) := hE0h.mul_left hS0
  have T1 := (hEh.mul_left hS).mul_right hS
  have T2 := ((hSB.mul_hBdd hSE).mul_right hS)
  have T3 := ((hR.mul_left hS).mul_right hSE.oBdd).mul_right hS
  have T4 := (hSB.hBdd_mul hSE).mul_right hS0
  have T5 := ((hR.mul_left (hSE.mul_right hS).oBdd)).mul_right hS0
  refine ((((T1.sub T2).sub T3).sub T4).sub T5).congr ?_
  filter_upwards [hdet, hdet0] with n hn hn0
  have hΔ := inv_sub_inv_eq' (B := B n) hn hn0
  have e : (1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ - (1 + E₀ n)⁻¹ * E0h n * (1 + E₀ n)⁻¹ =
      (1 + E n)⁻¹ * (Eh n - E0h n) * (1 + E n)⁻¹ + ((1 + E n)⁻¹ - (1 + E₀ n)⁻¹) * E0h n * (1 + E n)⁻¹ +
        (1 + E₀ n)⁻¹ * E0h n * ((1 + E n)⁻¹ - (1 + E₀ n)⁻¹) := by noncomm_ring
  rw [e, hΔ]
  generalize (1 + E n)⁻¹ = S; generalize (1 + E₀ n)⁻¹ = S₀
  noncomm_ring

/-- **The nuisance derivative of the residual constant**:
`-½tr(S Eₕ S E) + ½tr(S₀ E₀ₕ S₀ E₀) → 0`, given that `tr(A E₀ₕ) → 0` whenever `‖A‖_op → 0` with `‖A‖_HS` bounded
(the low/high-frequency split). -/
theorem core_hConst (hdet : ∀ᶠ n in atTop, IsUnit (1 + E n).det) (hdet0 : ∀ᶠ n in atTop, IsUnit (1 + E₀ n).det)
    (hS : OBdd (fun n => (1 + E n)⁻¹)) (hS0 : OBdd (fun n => (1 + E₀ n)⁻¹)) (hE : HBdd E) (hE0h : HBdd E0h)
    (hEh : HSmall (fun n => Eh n - E0h n)) (hB : OSmall B) (hBb : HBdd B) (hR : HSmall (fun n => E n - E₀ n - B n))
    (hsplit : ∀ A : ∀ n, Matrix (Fin (k n)) (Fin (k n)) ℝ, OSmall A → HBdd A →
      Tendsto (fun n => (A n * E0h n).trace) atTop (𝓝 0)) :
    Tendsto (fun n => -(1 / 2) * ((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ * E n).trace +
      (1 / 2) * ((1 + E₀ n)⁻¹ * E0h n * (1 + E₀ n)⁻¹ * E₀ n).trace) atTop (𝓝 0) := by
  set S := fun n => (1 + E n)⁻¹
  set S₀ := fun n => (1 + E₀ n)⁻¹
  -- `A = -(SBS₀) + SBS₀S + S₀SBS₀`, `R' = ` the same with `R`
  set A := fun n => -(S n * B n * S₀ n) + S n * B n * S₀ n * S n + S₀ n * (S n * B n * S₀ n)
  set R' := fun n => -(S n * (E n - E₀ n - B n) * S₀ n) + S n * (E n - E₀ n - B n) * S₀ n * S n +
    S₀ n * (S n * (E n - E₀ n - B n) * S₀ n)
  have hSBS : OSmall (fun n => S n * B n * S₀ n) := (hB.oBdd_mul hS).mul_oBdd hS0
  have hA : OSmall A := OSmall.add (OSmall.add hSBS.neg (hSBS.mul_oBdd hS)) (hSBS.oBdd_mul hS0)
  have hSBSb : HBdd (fun n => S n * B n * S₀ n) := (hBb.mul_left hS).mul_right hS0
  have hAb : HBdd A := HBdd.add (HBdd.add hSBSb.neg (hSBSb.mul_right hS)) (hSBSb.mul_left hS0)
  have hSRS : HSmall (fun n => S n * (E n - E₀ n - B n) * S₀ n) := (hR.mul_left hS).mul_right hS0
  have hR' : HSmall R' := ((hSRS.neg.add (hSRS.mul_right hS)).add (hSRS.mul_left hS0))
  have hG : HBdd (fun n => S n * E n * S n) := (hE.mul_left hS).mul_right hS
  have t1 := hEh.trace_mul hG
  have t2 := hsplit A hA hAb
  have t3 := hR'.trace_mul hE0h
  have hlim := (t1.add t2).add t3
  rw [show (0 : ℝ) = -(1 / 2) * (0 + 0 + 0) by norm_num]
  refine Tendsto.congr' ?_ (hlim.const_mul (-(1 / 2)))
  filter_upwards [hdet, hdet0] with n hn hn0
  have hΔ := inv_sub_inv_eq' (B := B n) hn hn0
  have hG1 := sandwich_eq hn
  have hG0 := sandwich_eq hn0
  have c1 : ((1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ * E n).trace = (Eh n * (S n * E n * S n)).trace := by
    rw [show (1 + E n)⁻¹ * Eh n * (1 + E n)⁻¹ * E n = (1 + E n)⁻¹ * (Eh n * (1 + E n)⁻¹ * E n) by
      simp only [Matrix.mul_assoc], trace_mul_comm]; simp only [S, Matrix.mul_assoc]
  have c0 : ((1 + E₀ n)⁻¹ * E0h n * (1 + E₀ n)⁻¹ * E₀ n).trace = (E0h n * (S₀ n * E₀ n * S₀ n)).trace := by
    rw [show (1 + E₀ n)⁻¹ * E0h n * (1 + E₀ n)⁻¹ * E₀ n = (1 + E₀ n)⁻¹ * (E0h n * (1 + E₀ n)⁻¹ * E₀ n) by
      simp only [Matrix.mul_assoc], trace_mul_comm]; simp only [S₀, Matrix.mul_assoc]
  have key : E0h n * (S n * E n * S n) - E0h n * (S₀ n * E₀ n * S₀ n) = E0h n * A n + E0h n * R' n := by
    simp only [S, S₀, A, R'] at hΔ ⊢
    rw [hG1, hG0]
    have : (1 + E n)⁻¹ - (1 + E n)⁻¹ * (1 + E n)⁻¹ - ((1 + E₀ n)⁻¹ - (1 + E₀ n)⁻¹ * (1 + E₀ n)⁻¹) =
        ((1 + E n)⁻¹ - (1 + E₀ n)⁻¹) - ((1 + E n)⁻¹ - (1 + E₀ n)⁻¹) * (1 + E n)⁻¹ -
          (1 + E₀ n)⁻¹ * ((1 + E n)⁻¹ - (1 + E₀ n)⁻¹) := by noncomm_ring
    rw [← Matrix.mul_sub, this, hΔ]
    generalize (1 + E n)⁻¹ = X; generalize (1 + E₀ n)⁻¹ = Y
    noncomm_ring
  have ekey := congrArg Matrix.trace key
  rw [trace_sub, trace_add] at ekey
  rw [c1, c0, trace_mul_comm (E0h n) (A n), trace_mul_comm (E0h n) (R' n)] at *
  have : (Eh n * (S n * E n * S n)).trace = ((Eh n - E0h n) * (S n * E n * S n)).trace +
      (E0h n * (S n * E n * S n)).trace := by rw [← trace_add]; congr 1; noncomm_ring
  rw [this]
  linarith

end Core

end MLEJets.DeriveRes
