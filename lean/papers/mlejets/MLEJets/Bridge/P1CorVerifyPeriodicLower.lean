import MLEJets.Bridge.P1CorVerifyPeriodicUpperInfo
import GaussianLean.Traces.LoewnerHS
import GaussianLean.Traces.SpecCovTraceBounds
import GaussianLean.Covering.BallCountSchur

/-!
# `cor:verify`(b), periodic designs, part 11: the matrix backbone of the lower half

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, *lower bound* (l.465-478): the test operator
`B = Ũ𝔅Ũ^*` built from test vectors `ũ_{k,j}` (columns of `A`) and a symmetric (block-diagonal) symbol `𝔅` gives, by the
Cauchy–Schwarz inequality in the Hilbert–Schmidt inner product, `⟨ΠSΠ, B⟩²_HS ≤ tr(ΠSΠS)·‖B‖²_HS`,
`⟨ΠSΠ, B⟩_HS = tr(𝔅AᵀΣ̇A)` and `‖B‖²_HS = tr(𝔅𝒢𝔅𝒢)`, `𝒢 = AᵀΣA` the Gram matrix of the test vectors; and
`tr(𝔅𝒢𝔅𝒢) ≤ g²tr(𝔅²)` when `𝒢 ⪯ gI` (block decay and the Schur test give `g`).

General (namespace `MLEJets.Periodic`, real matrices, `k` design points, `m` test vectors):
* **`trace_test_sq_le`**: `tr(𝔅AᵀΣ̇A)² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)·tr(𝔅𝒢𝔅𝒢)` (from `abs_trace_inv_mul_le_sqrt` with
  `C = ΣA𝔅AᵀΣ`);
* **`trace_test_sq_le_op`**: the same with `tr(𝔅𝒢𝔅𝒢) ≤ g²tr(𝔅²)` for `0 ⪯ 𝒢 ⪯ gI` (`trace_sq_mono`);
* **`trace_info_ge_test`**: `tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≥ tr(𝔅AᵀΣ̇A)²/(g²tr(𝔅²))`, the lower bound of `lem:lower` with a matrix
  symbol;
* `trace_blockDiag`: for a block-diagonal `𝔅 = ⊕_k𝔅_k`, `tr(𝔅X) = Σ_k tr(𝔅_kX_{kk})` (`⟨ΠSΠ,B⟩_HS = Σ_k tr(𝔅'(k)Σ_k)`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Matrix

section Lower

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Hilbert–Schmidt test with a matrix symbol**: `tr(𝔅AᵀΣ̇A)² ≤ tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)·tr(𝔅𝒢𝔅𝒢)`, `𝒢 = AᵀΣA`. -/
theorem trace_test_sq_le {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (A : Matrix (Fin k) ι ℝ) {Bm : Matrix ι ι ℝ} (hB : Bmᵀ = Bm) :
    (Bm * (Aᵀ * Sd * A)).trace ^ 2 ≤
      (S⁻¹ * Sd * S⁻¹ * Sd).trace * (Bm * (Aᵀ * S * A) * Bm * (Aᵀ * S * A)).trace := by
  have hST : Sᵀ = S := by simpa [GaussianLean.conjT] using hS.isHermitian.eq
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit
  set C := S * A * Bm * Aᵀ * S
  have hC : Cᵀ = C := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, hST, hB, Matrix.mul_assoc]
  have h := GaussianLean.abs_trace_inv_mul_le_sqrt hS hSd hC
  have hSi : S⁻¹ * S = 1 := nonsing_inv_mul S hdet
  have e1 : (S⁻¹ * Sd * S⁻¹ * C).trace = (Bm * (Aᵀ * Sd * A)).trace := by
    calc (S⁻¹ * Sd * S⁻¹ * C).trace = (S⁻¹ * Sd * (S⁻¹ * S) * (A * Bm * Aᵀ) * S).trace := by
          simp only [C, Matrix.mul_assoc]
      _ = (S⁻¹ * (Sd * (A * Bm * Aᵀ) * S)).trace := by rw [hSi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = ((Sd * (A * Bm * Aᵀ) * S) * S⁻¹).trace := trace_mul_comm _ _
      _ = (Sd * A * (Bm * Aᵀ)).trace := by
          rw [Matrix.mul_assoc _ S, mul_nonsing_inv S hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Bm * Aᵀ * (Sd * A)).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  have e2 : (S⁻¹ * C * S⁻¹ * C).trace = (Bm * (Aᵀ * S * A) * Bm * (Aᵀ * S * A)).trace := by
    calc (S⁻¹ * C * S⁻¹ * C).trace =
          ((S⁻¹ * S) * A * Bm * Aᵀ * S * (S⁻¹ * S) * A * Bm * Aᵀ * S).trace := by
          simp only [C, Matrix.mul_assoc]
      _ = (A * (Bm * Aᵀ * S * A * Bm * Aᵀ * S)).trace := by
          rw [hSi]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((Bm * Aᵀ * S * A * Bm * Aᵀ * S) * A).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1, e2] at h
  have ha := GaussianLean.trace_inv_mul_self_nonneg hS hSd
  have hc := GaussianLean.trace_inv_mul_self_nonneg hS hC
  rw [e2] at hc
  calc (Bm * (Aᵀ * Sd * A)).trace ^ 2 = |(Bm * (Aᵀ * Sd * A)).trace| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt (S⁻¹ * Sd * S⁻¹ * Sd).trace *
          Real.sqrt (Bm * (Aᵀ * S * A) * Bm * (Aᵀ * S * A)).trace) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]

lemma posSemidef_transpose_eq' {G : Matrix ι ι ℝ} (hG : G.PosSemidef) : Gᵀ = G := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq

/-- **Loewner monotonicity of `tr(DGDG)`** for any finite index type (`trace_sq_mono` for `Fin k`). -/
lemma trace_sq_mono_gen {D G H : Matrix ι ι ℝ} (hD : Dᵀ = D) (hG : G.PosSemidef)
    (hGH : (H - G).PosSemidef) : (D * G * D * G).trace ≤ (D * H * D * H).trace := by
  have hH : H.PosSemidef := by simpa using hGH.add hG
  have c1 : (D * G * D).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, hD] using hG.mul_mul_conjTranspose_same D
  have c2 : (D * H * D).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial, hD] using hH.mul_mul_conjTranspose_same D
  have h1 := GaussianLean.trace_mul_nonneg_of_posSemidef c1 hGH
  have h2 := GaussianLean.trace_mul_nonneg_of_posSemidef c2 hGH
  have e : (D * G * D * H).trace = (D * H * D * G).trace := by
    calc (D * G * D * H).trace = (D * G * D * H)ᵀ.trace := (trace_transpose _).symm
      _ = (H * D * G * D).trace := by
        simp only [Matrix.transpose_mul, hD, posSemidef_transpose_eq' hG, posSemidef_transpose_eq' hH,
          Matrix.mul_assoc]
      _ = (D * H * D * G).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_sub, trace_sub] at h1 h2
  linarith

/-- **The test with an operator bound on the Gram matrix**: if `0 ⪯ 𝒢 = AᵀΣA ⪯ gI`,
`tr(𝔅AᵀΣ̇A)² ≤ g²·tr(Σ⁻¹Σ̇Σ⁻¹Σ̇)·tr(𝔅²)`. -/
theorem trace_test_sq_le_op {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (A : Matrix (Fin k) ι ℝ) {Bm : Matrix ι ι ℝ} (hB : Bmᵀ = Bm) {g : ℝ}
    (hg : (g • 1 - Aᵀ * S * A).PosSemidef) :
    (Bm * (Aᵀ * Sd * A)).trace ^ 2 ≤ g ^ 2 * (S⁻¹ * Sd * S⁻¹ * Sd).trace * (Bm * Bm).trace := by
  have hG : (Aᵀ * S * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.posSemidef.conjTranspose_mul_mul_same A
  have h1 := trace_test_sq_le hS hSd A hB
  have h2 := trace_sq_mono_gen hB hG hg
  have e : (Bm * (g • 1) * Bm * (g • 1)).trace = g ^ 2 * (Bm * Bm).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_smul, smul_eq_mul]; ring
  rw [e] at h2
  have ha := GaussianLean.trace_inv_mul_self_nonneg hS hSd
  calc _ ≤ _ := h1
    _ ≤ (S⁻¹ * Sd * S⁻¹ * Sd).trace * (g ^ 2 * (Bm * Bm).trace) := mul_le_mul_of_nonneg_left h2 ha
    _ = _ := by ring

/-- **`lem:lower` with a matrix symbol**: `tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≥ tr(𝔅AᵀΣ̇A)²/(g²tr(𝔅²))` for `0 ⪯ AᵀΣA ⪯ gI`, `g > 0`,
`tr(𝔅²) > 0`. -/
theorem trace_info_ge_test {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (A : Matrix (Fin k) ι ℝ) {Bm : Matrix ι ι ℝ} (hB : Bmᵀ = Bm) {g : ℝ} (hg0 : 0 < g)
    (hg : (g • 1 - Aᵀ * S * A).PosSemidef) (hBt : 0 < (Bm * Bm).trace) :
    (Bm * (Aᵀ * Sd * A)).trace ^ 2 / (g ^ 2 * (Bm * Bm).trace) ≤ (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
  have h := trace_test_sq_le_op hS hSd A hB hg
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **The test against a block-diagonal symbol**: `tr((⊕_o𝔅_o)X) = Σ_o tr(𝔅_oX_{oo})`
(`⟨ΠSΠ, B⟩_HS = Σ_k tr(𝔅'(k)Σ_k)`). -/
lemma trace_blockDiagonal_mul {o r : Type*} [Fintype o] [DecidableEq o] [Fintype r] [DecidableEq r]
    (Bk : o → Matrix r r ℝ) (X : Matrix (r × o) (r × o) ℝ) :
    (blockDiagonal Bk * X).trace = ∑ b, (Bk b * Matrix.of fun i j => X (i, b) (j, b)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]

/-- **Schur's test in the Loewner order, signed entries**: a real symmetric `A` with `Σ_k|A_{jk}| ≤ R` for every `j`
satisfies `R·I - A ⪰ 0` (`posSemidef_smul_one_sub_of_rowsum` applied to `|A|` and `|x|`). -/
theorem posSemidef_smul_one_sub_of_abs_rowsum (A : Matrix ι ι ℝ) (hsym : Aᵀ = A) {R : ℝ}
    (hrow : ∀ j, ∑ k, |A j k| ≤ R) : (R • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  have habs := GaussianLean.posSemidef_smul_one_sub_of_rowsum (Matrix.of fun j k => |A j k|)
    (by ext j k; simp only [transpose_apply, of_apply]; rw [← transpose_apply A j k, hsym])
    (fun j k => abs_nonneg _) (R := R) hrow
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.sub ?_ ?_
    · simp [IsHermitian]
    · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hsym
  · have h := habs.dotProduct_mulVec_nonneg (fun j => |x j|)
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h ⊢
    have e : (fun j => |x j|) ⬝ᵥ (fun j => |x j|) = x ⬝ᵥ x := by
      simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ => abs_mul_abs_self _
    rw [e] at h
    refine le_trans ?_ h
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    calc x j * (A j k * x k) ≤ |x j * (A j k * x k)| := le_abs_self _
      _ = |x j| * (|A j k| * |x k|) := by rw [abs_mul, abs_mul]

/-- **`lem:lower` with a matrix symbol and the Schur test**: if the Gram matrix `𝒢 = AᵀΣA` of the test vectors has
absolute row sums `≤ g`, then `tr(Σ⁻¹Σ̇Σ⁻¹Σ̇) ≥ tr(𝔅AᵀΣ̇A)²/(g²tr(𝔅²))`. -/
theorem trace_info_ge_test_rowsum {S Sd : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (hSd : Sdᵀ = Sd)
    (A : Matrix (Fin k) ι ℝ) {Bm : Matrix ι ι ℝ} (hB : Bmᵀ = Bm) {g : ℝ} (hg0 : 0 < g)
    (hrow : ∀ j, ∑ l, |(Aᵀ * S * A) j l| ≤ g) (hBt : 0 < (Bm * Bm).trace) :
    (Bm * (Aᵀ * Sd * A)).trace ^ 2 / (g ^ 2 * (Bm * Bm).trace) ≤ (S⁻¹ * Sd * S⁻¹ * Sd).trace := by
  have hST : Sᵀ = S := by simpa [GaussianLean.conjT] using hS.isHermitian.eq
  refine trace_info_ge_test hS hSd A hB hg0 (posSemidef_smul_one_sub_of_abs_rowsum _ ?_ hrow) hBt
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hST, Matrix.mul_assoc]

end Lower

end MLEJets.Periodic

namespace MLEJets.Periodic

open MeasureTheory Matrix

variable {d p : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

namespace PerPattern

variable (P : PerPattern d p)

/-- **The Gram matrix of real test vectors in fibre form**: for coefficient columns `A_{·i}` on the design
`t_j = h(x_{r_j} + Bλ_j)`, `(AᵀΣ[f]A)_{il} = ∫_{C_{h,Λ}} Re(φ_i^*G_h[f]φ_l)`, `φ_i = Σ_jA_{ji}c_j` (the fibre of the
test vector `Σ_jA_{ji}e_{t_j}`). -/
theorem testGram_cell {h : ℝ} (hh : h ≠ 0) {n : ℕ} (r : Fin n → Fin p) (lam : Fin n → Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hF : ∀ y : Fin d → ℝ, Integrable fun v => Real.cos (v ⬝ᵥ y) * f v)
    (hs : ∀ ω, Summable fun k => |f (P.als h ω k)|)
    (hint : ∀ j k, Integrable (fun ω => bil (P.G h f ω) (P.cf h (r j) (lam j) ω) (P.cf h (r k) (lam k) ω))
      (volume.restrict (P.cell h)))
    {ι : Type*} [Fintype ι] (A : Matrix (Fin n) ι ℝ) (i l : ι) :
    (Aᵀ * GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
        (fun ω => f (WithLp.ofLp ω)) * A) i l =
      ∫ ω in P.cell h, bil (P.G h f ω) (∑ j, (A j i : ℂ) • P.cf h (r j) (lam j) ω)
        (∑ k, (A k l : ℂ) • P.cf h (r k) (lam k) ω) := by
  have h1 := dot_mulVec_of_integral (volume.restrict (P.cell h))
    (GaussianLean.specCov volume (fun j => (WithLp.toLp 2 (P.tpt h (r j) (lam j)) : E))
      (fun ω => f (WithLp.ofLp ω))) (fun ω => P.G h f ω) (fun j ω => P.cf h (r j) (lam j) ω)
    (fun j k => P.specCov_cell hh r lam hF hs j k) hint (fun j => A j i) (fun k => A k l)
  rw [← h1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end PerPattern

end MLEJets.Periodic
