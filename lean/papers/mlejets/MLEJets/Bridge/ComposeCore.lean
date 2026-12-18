import MLEJets.Bridge.ConditionsC
import MLEJets.Bridge.IdentifyLikThm

/-!
# Composition, core: transporting bridge 1's matrix conditions to bridge 2's coordinates

Bridge 1 (`ConditionsA`, `ConditionsC`) works in the whitened coordinates of a representation `R : FinRep q N m`: a
square root `Vₙ` of `Σₙ(0,η₀)` with `Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,η})Φ` (`FinRep.WhitensCov`). Bridge 2
(`IdentifyExper`, `IdentifyP2`, `IdentifyP3`) whitens with the symmetric square root `Σₙ(0,η₀)^{-1/2}`. The two whitened
coordinate systems differ by the orthogonal matrix `Qₙ = Σₙ(0,η₀)^{-1/2}Vₙ` (`QₙQₙᵀ = I`), and every condition used by
the Gaussian likelihood theorems is invariant under the orthogonal conjugation `A ↦ QAQᵀ` (traces of products, spectral
norms, quadratic forms, inverses). This file proves:

* conjugation lemmas (`cj`, `trace_cj`, `cj_inv`, `norm_cj_le`, `dotProduct_cj_mulVec`, …) — class 1;
* `quad_of_eigen`: eigenvalues of `I + E` in `[c, C]` give `c xᵀx ≤ xᵀ(I + E)x ≤ C xᵀx` — class 1;
* `lanCond_of_conj` (**part (a) transfer**): `R.LocalM` and `E'ₙ(u) = QR.Eₙ(u)Qᵀ`, `D'ₙₐ = QR.DₙₐQᵀ` (the latter
  for large `n`) give (H1)–(H3) and `‖D'ₙₐ‖ → 0` for `E'`, `D'` — class 1;
* `nuisConds_of_conj` (**part (c) transfer**): `R.HypCM … η` and `WₙWₙᵀ = Q(I + E_{0,η})Qᵀ`,
  `WₙD'ₙₐWₙᵀ = QB_a(η)Qᵀ`, `Dₙₐ = QR.DₙₐQᵀ` (the last two for large `n`) give the spectral condition on `WₙWₙᵀ`, the
  trace bound on `(WₙWₙᵀ - I)²`, the score conditions `htrM`, `hshift` and the `W`-invariant information condition
  `tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` (`S = WWᵀ`, `B = WD'Wᵀ`) — class 1;
* `derivConsistent`, `FinRep.beta_eq_of_deriv`: the **consistency identity**
  `Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = Φᵀdiag(∂_{u_a}r_{0,η})Φ` (`= B_a(η)`) is *proved* from the representation identity `Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,η})Φ`, the fact that `Σ'ₐ` is the
  derivative of `t ↦ Σₙ(teₐ,η)` at `0` (`CovData.IsDeriv`-style hypothesis) and the differentiability of
  `u ↦ r_{u,η}` at `0` (part of (E) at `(0,η)`), by uniqueness of derivatives — class 1.
-/

namespace MLEJets.Bridge

open MeasureTheory Filter Topology Set Matrix AsymptoticStats GaussianLean.Skeleton.LK
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-! ### Orthogonal conjugation -/

section Conj

variable {k : ℕ}

/-- `Q` is orthogonal: `QᵀQ = I` and `QQᵀ = I`. -/
def IsOrth (Q : Matrix (Fin k) (Fin k) ℝ) : Prop := Qᵀ * Q = 1 ∧ Q * Qᵀ = 1

lemma isOrth_of_mul_transpose {Q : Matrix (Fin k) (Fin k) ℝ} (h : Q * Qᵀ = 1) : IsOrth Q :=
  ⟨mul_eq_one_comm.1 h, h⟩

/-- Orthogonal conjugation `QAQᵀ`. -/
def cj (Q A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ := Q * A * Qᵀ

variable {Q : Matrix (Fin k) (Fin k) ℝ}

lemma cj_mul (hQ : IsOrth Q) (A B : Matrix (Fin k) (Fin k) ℝ) : cj Q A * cj Q B = cj Q (A * B) := by
  simp only [cj]
  calc Q * A * Qᵀ * (Q * B * Qᵀ) = Q * A * (Qᵀ * Q) * B * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQ.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma cj_sub (Q A B : Matrix (Fin k) (Fin k) ℝ) : cj Q (A - B) = cj Q A - cj Q B := by
  simp only [cj, Matrix.mul_sub, Matrix.sub_mul]

lemma cj_add (Q A B : Matrix (Fin k) (Fin k) ℝ) : cj Q (A + B) = cj Q A + cj Q B := by
  simp only [cj, Matrix.mul_add, Matrix.add_mul]

lemma cj_one (hQ : IsOrth Q) : cj Q 1 = 1 := by simp only [cj, Matrix.mul_one, hQ.2]

lemma cj_smul (Q : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    cj Q (c • A) = c • cj Q A := by
  simp only [cj, Matrix.mul_smul, Matrix.smul_mul]

lemma cj_sum {ι : Type*} (s : Finset ι) (Q : Matrix (Fin k) (Fin k) ℝ) (A : ι → Matrix (Fin k) (Fin k) ℝ) :
    cj Q (∑ i ∈ s, A i) = ∑ i ∈ s, cj Q (A i) := by
  simp only [cj, Matrix.mul_sum, Matrix.sum_mul]

lemma trace_cj (hQ : IsOrth Q) (A : Matrix (Fin k) (Fin k) ℝ) : (cj Q A).trace = A.trace := by
  rw [cj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ.1, Matrix.one_mul]

lemma cj_transpose (Q A : Matrix (Fin k) (Fin k) ℝ) : (cj Q A)ᵀ = cj Q Aᵀ := by
  simp only [cj, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

lemma inv_of_isOrth (hQ : IsOrth Q) : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQ.1

lemma inv_transpose_of_isOrth (hQ : IsOrth Q) : (Qᵀ)⁻¹ = Q := Matrix.inv_eq_left_inv hQ.2

lemma cj_inv (hQ : IsOrth Q) (A : Matrix (Fin k) (Fin k) ℝ) : (cj Q A)⁻¹ = cj Q A⁻¹ := by
  rw [cj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_of_isOrth hQ, inv_transpose_of_isOrth hQ, cj,
    Matrix.mul_assoc]

lemma norm_cj_le (hQ : IsOrth Q) (A : Matrix (Fin k) (Fin k) ℝ) : ‖cj Q A‖ ≤ ‖A‖ := by
  have h1 : ‖Q‖ ≤ 1 := norm_le_one_of_iso Q hQ.1
  have h2 : ‖Qᵀ‖ ≤ 1 := norm_le_one_of_iso Qᵀ (by rw [Matrix.transpose_transpose]; exact hQ.2)
  calc ‖cj Q A‖ ≤ ‖Q * A‖ * ‖Qᵀ‖ := norm_mul_le _ _
    _ ≤ ‖Q‖ * ‖A‖ * ‖Qᵀ‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

lemma dotProduct_cj_mulVec (Q A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) :
    x ⬝ᵥ (cj Q A *ᵥ x) = (Qᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Qᵀ *ᵥ x)) := by
  rw [cj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma dotProduct_transpose_mulVec_self (hQ : IsOrth Q) (x : Fin k → ℝ) :
    (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    hQ.2, Matrix.one_mulVec]

/-- `tr(XᵀX)` is invariant under orthogonal conjugation. -/
lemma trace_transpose_mul_cj (hQ : IsOrth Q) (X : Matrix (Fin k) (Fin k) ℝ) :
    ((cj Q X)ᵀ * cj Q X).trace = (Xᵀ * X).trace := by
  rw [cj_transpose, cj_mul hQ, trace_cj hQ]

lemma trace_mul_self_cj (hQ : IsOrth Q) (X : Matrix (Fin k) (Fin k) ℝ) :
    (cj Q X * cj Q X).trace = (X * X).trace := by
  rw [cj_mul hQ, trace_cj hQ]

end Conj

/-! ### Quadratic-form bounds from eigenvalue bounds -/

/-- **Eigenvalues to quadratic forms**: if every eigenvalue of `I + E` lies in `[c, C]`, then
`c xᵀx ≤ xᵀ(I + E)x ≤ C xᵀx` (spectral theorem). -/
lemma quad_of_eigen {k : ℕ} {E : Matrix (Fin k) (Fin k) ℝ} (hE : E.IsHermitian) {c C : ℝ}
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) (x : Fin k → ℝ) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + E) *ᵥ x) ∧ x ⬝ᵥ ((1 + E) *ᵥ x) ≤ C * (x ⬝ᵥ x) := by
  obtain ⟨hspec, hVV⟩ := GaussianLean.real_spectral E hE
  set V : Matrix (Fin k) (Fin k) ℝ := (hE.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  have hO : IsOrth V := ⟨hVV, mul_eq_one_comm.1 hVV⟩
  have h1E : 1 + E = cj V (diagonal fun i => 1 + hE.eigenvalues i) := by
    have e1 : (1 : Matrix (Fin k) (Fin k) ℝ) + E = cj V 1 + cj V (diagonal fun i => hE.eigenvalues i) := by
      rw [cj_one hO]; conv_lhs => rw [hspec]
      rfl
    rw [e1, ← cj_add, ← diagonal_one, diagonal_add]
  set w := Vᵀ *ᵥ x
  have hq : x ⬝ᵥ ((1 + E) *ᵥ x) = ∑ i, (1 + hE.eigenvalues i) * (w i * w i) := by
    rw [h1E, dotProduct_cj_mulVec]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hn : x ⬝ᵥ x = ∑ i, w i * w i := by
    rw [← dotProduct_transpose_mulVec_self hO x]; rfl
  rw [hq, hn, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (mul_self_nonneg _)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (mul_self_nonneg _)

/-! ### Part (a): transfer of (H1)–(H3) -/

section Transfer

variable {q : ℕ} {N : Type*} {m : ℕ → ℕ}

/-- **Part (a) transfer.** If the local hypotheses hold in matrix form for `R` (`R.LocalM`) and `E'`, `D'` are the
orthogonal conjugates of `R.E`, `R.D` (`E'ₙ(u) = QₙR.Eₙ(u)Qₙᵀ` for all `n`, `D'ₙₐ = QₙR.DₙₐQₙᵀ` for large `n`), then
(H1)–(H3) hold for `E'`, `D'` and `‖D'ₙₐ‖ → 0`. -/
theorem lanCond_of_conj (R : FinRep q N m) (hL : R.LocalM) (Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hQ : ∀ n, IsOrth (Q n)) {E' : ∀ n, (Fin q → ℝ) → Matrix (Fin (m n)) (Fin (m n)) ℝ}
    {D' : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ} (hE : ∀ n u, E' n u = cj (Q n) (R.E n u))
    (hD : ∀ᶠ n in atTop, ∀ a, D' n a = cj (Q n) (R.D n a)) :
    LANCond E' D' ∧ ∀ a, Tendsto (fun n => ‖D' n a‖) atTop (𝓝 0) := by
  obtain ⟨h1, h2, ⟨C, hC⟩, hn⟩ := R.conditions_a_of_hyps hL
  refine ⟨⟨fun u hu => ?_, fun u hu => ?_, ?_⟩, fun a => ?_⟩
  · exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [hE]; exact norm_cj_le (hQ n) _) (h1 u hu)
  · refine (h2 u hu).congr' ?_
    filter_upwards [hD] with n hn
    have e : gRem E' D' n (u n) = cj (Q n) (gRem R.E R.D n (u n)) := by
      simp only [gRem, gLin, hE, hn, ← cj_smul, ← cj_sum, ← cj_sub]
    rw [e, trace_mul_self_cj (hQ n)]
  · refine FinRep.exists_forall_le_of_eventually (fun n a => (D' n a * D' n a).trace) ⟨C, ?_⟩
    filter_upwards [hD] with n hn a
    rw [hn, trace_mul_self_cj (hQ n)]
    exact hC n a
  · refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (hn a)
    filter_upwards [hD] with n hn
    rw [hn]; exact norm_cj_le (hQ n) _

end Transfer

/-! ### Part (c): transfer of the nuisance conditions -/

section TransferC

variable {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}

/-- **Part (c) transfer.** Let the hypotheses of `thm:lk-main`(c) at `η` hold in matrix form for `R`
(`R.HypCM lam w C₀ d η`), and let `Wₙ` (invertible), `D'ₙₐ`, `Dₙₐ` be such that, for an orthogonal `Qₙ`,
`WₙWₙᵀ = Qₙ(I + E_{0,η})Qₙᵀ` (all `n`), and for large `n`, `WₙD'ₙₐWₙᵀ = QₙB_a(η)Qₙᵀ` and `Dₙₐ = QₙR.DₙₐQₙᵀ`. Then:
the spectral condition `c₁xᵀx ≤ xᵀWₙWₙᵀx ≤ C₁xᵀx` (eventually, `c₁ > 0`); `tr((WₙWₙᵀ - I)²) ≤ C'` (eventually);
`tr(Mₙₐ²) → 0` for `Mₙₐ = W⁻ᵀD'ₐW⁻¹ - Dₐ`; `tr D'ₐ - tr(W⁻ᵀD'ₐW⁻¹) → 0`; and, with `S = WWᵀ`, `B = WD'Wᵀ`,
`tr((S⁻¹Bₐ - Dₐ)ᵀ(S⁻¹Bₐ - Dₐ)) → 0` (through `S⁻¹B - D = S⁻¹(B - D) - S⁻¹ED` in `R`'s coordinates). -/
theorem nuisConds_of_conj (R : FinRep q N m) {lam : ∀ n, Fin (R.K n) → ℝ} {w : ℝ → ℝ} {C₀ : ℝ} {d : ℕ} {η : N}
    (h : R.HypCM lam w C₀ d η) (Q : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (hQ : ∀ n, IsOrth (Q n))
    (W : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ) (D' D : ∀ n, Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hW : ∀ n, IsUnit (W n).det) (hS : ∀ n, W n * (W n)ᵀ = cj (Q n) (1 + R.Eeta n η))
    (hB : ∀ᶠ n in atTop, ∀ a, W n * D' n a * (W n)ᵀ = cj (Q n) (R.Beta n a η))
    (hD : ∀ᶠ n in atTop, ∀ a, D n a = cj (Q n) (R.D n a)) :
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ∧ x ⬝ᵥ ((W n * (W n)ᵀ) *ᵥ x) ≤ C₁ * (x ⬝ᵥ x)) ∧
    (∃ C' : ℝ, ∀ᶠ n in atTop, ((W n * (W n)ᵀ - 1) * (W n * (W n)ᵀ - 1)).trace ≤ C') ∧
    (∀ a, Tendsto (fun n => ((((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a) *
      (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ - D n a)).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (D' n a).trace - (((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹).trace) atTop (𝓝 0)) ∧
    (∀ a, Tendsto (fun n => (((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D n a)ᵀ *
      ((W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D n a)).trace) atTop (𝓝 0)) := by
  obtain ⟨hi, hii, -, ⟨c, C, hc, hev⟩, ⟨CE, hCE⟩⟩ := R.conditions_c_of_hyps h
  obtain ⟨⟨h2, h3, h4, hE⟩, h5, hw, -, hN⟩ := h
  -- the base-point covariance in the `η₀`-coordinates of `R`
  have hSi : ∀ n, (W n * (W n)ᵀ)⁻¹ = cj (Q n) (1 + R.Eeta n η)⁻¹ := fun n => by rw [hS, cj_inv (hQ n)]
  have hM : ∀ᶠ n in atTop, ∀ a, ((W n)⁻¹)ᵀ * D' n a * (W n)⁻¹ =
      cj (Q n) ((1 + R.Eeta n η)⁻¹ * R.Beta n a η * (1 + R.Eeta n η)⁻¹) := by
    filter_upwards [hB] with n hBn a
    rw [(FinRep.D'_identities (hW n) rfl (hBn a)).1, hSi, cj_mul (hQ n), cj_mul (hQ n)]
  refine ⟨⟨c, C, hc, ?_⟩, ⟨CE, ?_⟩, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · filter_upwards [hev] with n hn x
    rw [hS, dotProduct_cj_mulVec, ← dotProduct_transpose_mulVec_self (hQ n) x]
    exact quad_of_eigen (E := R.Eeta n η) (symMat_isHermitian _ _) hn _
  · filter_upwards [hCE] with n hn
    have e : W n * (W n)ᵀ - 1 = cj (Q n) (R.Eeta n η) := by
      rw [hS, cj_add, cj_one (hQ n), add_sub_cancel_left]
    rw [e, trace_mul_self_cj (hQ n)]
    exact hn
  · refine (hi a).congr' ?_
    filter_upwards [hM, hD] with n hMn hDn
    rw [hMn a, hDn a, ← cj_sub, trace_mul_self_cj (hQ n)]
  · refine (hii a).congr' ?_
    filter_upwards [hM, hB] with n hMn hBn
    rw [hMn a, (FinRep.D'_identities (hW n) rfl (hBn a)).2, hSi, cj_mul (hQ n), trace_cj (hQ n),
      trace_cj (hQ n)]
  · -- the `W`-invariant information condition
    have hBD := R.tendsto_trace_Beta_sub h3 h4 h5 hw hN a
    have hDn := R.tendsto_norm_D h2 a
    have hbound : Tendsto (fun n => 2 * (c⁻¹ ^ 2 * ((R.Beta n a η - R.D n a) * (R.Beta n a η - R.D n a)).trace) +
        2 * (c⁻¹ ^ 2 * (|CE| * ‖R.D n a‖ ^ 2))) atTop (𝓝 0) := by
      have := ((hBD.const_mul (c⁻¹ ^ 2)).const_mul 2).add
        (((hDn.pow 2).const_mul |CE|).const_mul (c⁻¹ ^ 2) |>.const_mul 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => trace_transpose_mul_self_nonneg' _) ?_ hbound
    filter_upwards [hev, hB, hD, hCE] with n hn hBn hDn' hCEn
    set E := R.Eeta n η
    have hEh : E.IsHermitian := symMat_isHermitian _ _
    have hlo : ∀ i, c ≤ 1 + hEh.eigenvalues i := fun i => (hn i).1
    have hU := isUnit_det_one_add hEh hc hlo
    have hnorm := norm_inv_one_add_le hEh hc hlo
    set Y := (1 + E)⁻¹ * R.Beta n a η - R.D n a
    have hY : (W n * (W n)ᵀ)⁻¹ * (W n * D' n a * (W n)ᵀ) - D n a = cj (Q n) Y := by
      rw [hSi, hBn a, hDn' a, cj_mul (hQ n), ← cj_sub]
    have hYe : Y = (1 + E)⁻¹ * (R.Beta n a η - R.D n a) - (1 + E)⁻¹ * (E * R.D n a) := by
      have h1 : (1 + E)⁻¹ * ((1 + E) * R.D n a) = R.D n a := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.one_mul]
      have h2 : R.D n a + E * R.D n a = (1 + E) * R.D n a := by rw [Matrix.add_mul, Matrix.one_mul]
      rw [Matrix.mul_sub, sub_sub, ← Matrix.mul_add, h2, h1]
    have hc2 : ‖(1 + E)⁻¹‖ ^ 2 ≤ c⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hsymBD : (R.Beta n a η - R.D n a)ᵀ = R.Beta n a η - R.D n a := by
      rw [Matrix.transpose_sub, R.Beta_symm, R.D_symm]
    have hA : hs2 ((1 + E)⁻¹ * (R.Beta n a η - R.D n a)) ≤
        c⁻¹ ^ 2 * ((R.Beta n a η - R.D n a) * (R.Beta n a η - R.D n a)).trace := by
      refine (hs2_mul_left _ _).trans ?_
      rw [← hs2_of_symm hsymBD]
      exact mul_le_mul_of_nonneg_right hc2 (hs2_nonneg _)
    have hED : hs2 (E * R.D n a) ≤ |CE| * ‖R.D n a‖ ^ 2 := by
      refine (hs2_mul_right _ _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [hs2_of_symm (R.Eeta_symm n η)]
      exact hCEn.trans (le_abs_self _)
    have hB' : hs2 ((1 + E)⁻¹ * (E * R.D n a)) ≤ c⁻¹ ^ 2 * (|CE| * ‖R.D n a‖ ^ 2) :=
      (hs2_mul_left _ _).trans (mul_le_mul hc2 hED (hs2_nonneg _) (sq_nonneg _))
    rw [hY, trace_transpose_mul_cj (hQ n)]
    show hs2 Y ≤ _
    rw [hYe]
    refine (hs2_sub_le _ _).trans ?_
    linarith

end TransferC

/-! ### Change of whitening -/

section Rewhiten

variable {k : ℕ}

/-- `(BV)(V⁻¹XV⁻ᵀ)(BV)ᵀ = BXBᵀ` for invertible `V`. -/
lemma conj_cancel {B V : Matrix (Fin k) (Fin k) ℝ} (hV : IsUnit V.det) (X : Matrix (Fin k) (Fin k) ℝ) :
    (B * V) * (V⁻¹ * X * (V⁻¹)ᵀ) * (B * V)ᵀ = B * X * Bᵀ := by
  have h1 : V * V⁻¹ = 1 := mul_nonsing_inv V hV
  have h2 : (V⁻¹)ᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc (B * V) * (V⁻¹ * X * (V⁻¹)ᵀ) * (B * V)ᵀ = B * (V * V⁻¹) * X * ((V⁻¹)ᵀ * Vᵀ) * Bᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = B * X * Bᵀ := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]

/-- If `BSBᵀ = I` and `VVᵀ = S`, then `Q = BV` is orthogonal. -/
lemma isOrth_whiten {B V S : Matrix (Fin k) (Fin k) ℝ} (hB : B * S * Bᵀ = 1) (hV : V * Vᵀ = S) :
    IsOrth (B * V) := by
  refine isOrth_of_mul_transpose ?_
  rw [Matrix.transpose_mul, ← hB, ← hV]
  simp only [Matrix.mul_assoc]

end Rewhiten

/-! ### The consistency identity `V⁻¹Σ'V⁻ᵀ = Φᵀdiag(∂r)Φ` -/

lemma symMat_apply {K k : ℕ} (Φ : Matrix (Fin K) (Fin k) ℝ) (g : Fin K → ℝ) (i l : Fin k) :
    symMat Φ g i l = ∑ j, Φ j i * g j * Φ j l := by
  simp [symMat, Matrix.mul_apply, Matrix.diagonal]

/-- **Consistency of the derivative matrices**, by uniqueness of derivatives: if
`V⁻¹Σ(u)V⁻ᵀ = I + Φᵀdiag(r(u))Φ` for all `u`, `Σ'` is the derivative of `t ↦ Σ(teₐ)` at `0` (spectral norm on
matrices), and each `u ↦ r(u)ⱼ` has Fréchet derivative `Drⱼ` at `0`, then `V⁻¹Σ'V⁻ᵀ = Φᵀdiag(Drⱼ eₐ)Φ`. -/
theorem derivConsistent {k K q : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) (Φ : Matrix (Fin K) (Fin k) ℝ)
    (Sig : (Fin q → ℝ) → Matrix (Fin k) (Fin k) ℝ) (dS : Matrix (Fin k) (Fin k) ℝ) (r : (Fin q → ℝ) → Fin K → ℝ)
    (Dr : Fin K → ((Fin q → ℝ) →L[ℝ] ℝ)) (a : Fin q)
    (hrep : ∀ u, V⁻¹ * Sig u * (V⁻¹)ᵀ = 1 + symMat Φ (r u))
    (hd : HasDerivAt (fun t : ℝ => Sig (t • Pi.single a 1)) dS 0)
    (hr : ∀ j, HasFDerivAt (fun v => r v j) (Dr j) 0) :
    V⁻¹ * dS * (V⁻¹)ᵀ = symMat Φ (fun j => Dr j (Pi.single a 1)) := by
  ext i l
  let ℓ : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => (V⁻¹ * A * (V⁻¹)ᵀ) i l
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp }
  have h1 : HasDerivAt (fun t : ℝ => ℓ (Sig (t • Pi.single a 1))) (ℓ dS) 0 :=
    (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hj : ∀ j, HasDerivAt (fun t : ℝ => r (t • Pi.single a 1) j) (Dr j (Pi.single a 1)) 0 := fun j => by
    have := (hr j).comp_hasDerivAt_of_eq (x := (0 : ℝ))
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ))) (by simp)
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) i l +
      ∑ j, Φ j i * r (t • Pi.single a 1) j * Φ j l) (∑ j, Φ j i * Dr j (Pi.single a 1) * Φ j l) 0 := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hj j).const_mul (Φ j i)).mul_const (Φ j l)
    exact hs.const_add _
  have e : (fun t : ℝ => ℓ (Sig (t • Pi.single a 1))) = fun t : ℝ => (1 : Matrix (Fin k) (Fin k) ℝ) i l +
      ∑ j, Φ j i * r (t • Pi.single a 1) j * Φ j l := by
    funext t
    show (V⁻¹ * Sig (t • Pi.single a 1) * (V⁻¹)ᵀ) i l = _
    rw [hrep, Matrix.add_apply, symMat_apply]
  rw [e] at h1
  rw [symMat_apply]
  exact h1.unique h2

/-- **Consistency for a representation** (`FinRep`): if `Vₙ⁻¹Σₙ(u,η)Vₙ⁻ᵀ = I + Φᵀdiag(r_{u,η})Φ` for all `u`,
`Σ'ₐ(η)` is the derivative of `t ↦ Σₙ(teₐ,η)` at `0`, and (E) holds at `(0,η)` for large `n` (it contains the
differentiability of `u ↦ r_{u,η}` at `0`, `FinRep.Ept`), then for large `n`, `Vₙ⁻¹Σ'ₐ(η)Vₙ⁻ᵀ = B_a(η)`
(`FinRep.Beta`). -/
theorem FinRep.beta_eq_of_deriv {q : ℕ} {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {m : ℕ → ℕ}
    (R : FinRep q N m) {η : N} (Sig : ∀ n, (Fin q → ℝ) → N → Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (dSig : ∀ n, N → Fin q → Matrix (Fin (m n)) (Fin (m n)) ℝ) (V : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hrep : ∀ n u, (V n)⁻¹ * Sig n u η * ((V n)⁻¹)ᵀ = 1 + symMat (R.Φ n) (R.r n u η))
    (hd : ∀ n a, HasDerivAt (fun t : ℝ => Sig n (t • Pi.single a 1) η) (dSig n η a) 0)
    (hE : ∀ᶠ n in atTop, R.Ept n 0 η) :
    ∀ᶠ n in atTop, ∀ a, (V n)⁻¹ * dSig n η a * ((V n)⁻¹)ᵀ = R.Beta n a η := by
  filter_upwards [hE] with n hn a
  exact derivConsistent (V n) (R.Φ n) (fun u => Sig n u η) (dSig n η a) (fun u => R.r n u η)
    (R.Dr n 0 η) a (hrep n) (hd n a) fun j => (hn j).1

end MLEJets.Bridge
