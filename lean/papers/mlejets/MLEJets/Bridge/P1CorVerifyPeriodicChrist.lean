import MLEJets.Bridge.P1CorVerifyPeriodicShell

/-!
# `cor:verify`(b), periodic designs: the matrix layer of the upper half (matrix Christoffel bound)

Paper: `supp/part1.tex`, proof of `thm:gdperiodic`, "Upper bound" (l.458-466): `tr(ΠS̃ΠS̃) ≤ ∫tr(M_hG_h⁻¹M_hK_T)`,
`K_T ≤ (1+ε)|D|(2π)^{-d}G_h⁻¹`, proved from `|y^*G_hc(ω)|² ≤ (1+ε)(2π)^{-d}‖ψ‖²y^*G_hy‖φ‖²` with
`y^*G_hc(ω) = Σ_qφ(ω_q)\bar z_qf(ω_q)` and the Cauchy–Schwarz inequality over the aliases.

General (namespace `MLEJets.Periodic`):
* `trace_conj_eq_sum`: `tr(BXB^*) = Σ_i w_i^*Xw_i`, `w_i = (B_{i·})^*`.
* **`trace_le_of_loewner`**: for `G ≻ 0`, `M` Hermitian and `K ≤ cG⁻¹` (as Hermitian forms, real parts),
  `Re tr(MG⁻¹MK) ≤ c Re tr{(G⁻¹M)²}`: the matrix Christoffel bound turns the Bessel upper bound
  `∫tr(M_hG_h⁻¹M_hK_T)` into `c∫tr{(G_h⁻¹M_h)²}`.
* **`loewner_of_quad`**: `(Gy)^*K(Gy) ≤ c·y^*Gy` for all `y` gives `K ≤ cG⁻¹` (the form in which the paper proves the
  bound: `y^*G_hK_TG_hy = Σ_i|y^*G_hc_i|²`).
* `tsum_mul_sq_le` (Cauchy–Schwarz for series), **`alias_cs`**: `|Σ_qf_qφ_q\bar z_q|² ≤ (Σ_qf_q|z_q|²)(Σ_qf_q|φ_q|²)`.
* **`alias_christoffel`** (`PerPattern`): `|Σ_qf(ω_q)φ_q\bar z_q(y)|² ≤ y^*G_h(ω)y·Σ_qf(ω_q)|φ_q|²`: the reduction of
  the matrix Christoffel bound to the alias-summed scalar bound `Σ_qf(ω_q)|φ(ω_q)|² ≤ (1+ε)|D|(2π)^{-d}‖φ‖²`.

No `sorry`, no `axiom`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace MLEJets.Periodic

open Real MeasureTheory Matrix Set GaussianLean Filter Topology
open scoped ComplexOrder

section Herm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `tr(BXB^*) = Σ_i w_i^*Xw_i` with `w_i = star (B i)`. -/
lemma trace_conj_eq_sum (B X : Matrix n n ℂ) :
    (B * X * Bᴴ).trace = ∑ i, star (star (B i)) ⬝ᵥ (X *ᵥ star (B i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_star, Matrix.diag, Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The Loewner step of the upper bound**: for `G ≻ 0`, `M` Hermitian and `Re x^*Kx ≤ c Re x^*G⁻¹x`,
`Re tr(MG⁻¹MK) ≤ c Re tr(G⁻¹MG⁻¹M)`. -/
theorem trace_le_of_loewner {G M K : Matrix n n ℂ} (hG : G.PosDef) (hM : M.IsHermitian) {c : ℝ}
    (hK : ∀ x : n → ℂ, (star x ⬝ᵥ (K *ᵥ x)).re ≤ c * (star x ⬝ᵥ (G⁻¹ *ᵥ x)).re) :
    (M * G⁻¹ * M * K).trace.re ≤ c * (G⁻¹ * M * G⁻¹ * M).trace.re := by
  obtain ⟨W, -, hinv⟩ := posDef_whiten hG
  set B := Wᴴ * M
  have hB : Bᴴ = M * W := by
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq]
  have e1 : (M * G⁻¹ * M * K).trace = (B * K * Bᴴ).trace := by
    rw [hinv, hB]
    calc (M * (W * Wᴴ) * M * K).trace = ((M * W) * (Wᴴ * M * K)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Wᴴ * M * K) * (M * W)).trace := trace_mul_comm _ _
      _ = _ := by simp only [B, Matrix.mul_assoc]
  have e2 : (G⁻¹ * M * G⁻¹ * M).trace = (B * G⁻¹ * Bᴴ).trace := by
    rw [hB]
    nth_rewrite 1 [hinv]
    calc (W * Wᴴ * M * G⁻¹ * M).trace = (W * (Wᴴ * M * G⁻¹ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Wᴴ * M * G⁻¹ * M) * W).trace := trace_mul_comm _ _
      _ = _ := by simp only [B, Matrix.mul_assoc]
  rw [e1, e2, trace_conj_eq_sum, trace_conj_eq_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hK _

/-- **`K ≤ cG⁻¹` from the form `(Gy)^*K(Gy) ≤ c·y^*Gy`** (substitute `y = G⁻¹x`). -/
theorem loewner_of_quad {G K : Matrix n n ℂ} (hG : G.PosDef) {c : ℝ}
    (h : ∀ y : n → ℂ, (star (G *ᵥ y) ⬝ᵥ (K *ᵥ (G *ᵥ y))).re ≤ c * (star y ⬝ᵥ (G *ᵥ y)).re) (x : n → ℂ) :
    (star x ⬝ᵥ (K *ᵥ x)).re ≤ c * (star x ⬝ᵥ (G⁻¹ *ᵥ x)).re := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit
  have hx : G *ᵥ (G⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv G hdet, one_mulVec]
  have := h (G⁻¹ *ᵥ x)
  rw [hx] at this
  have e : star (G⁻¹ *ᵥ x) ⬝ᵥ x = star x ⬝ᵥ (G⁻¹ *ᵥ x) := by
    rw [star_mulVec, ← dotProduct_mulVec, hG.isHermitian.inv.eq]
  rwa [e] at this

end Herm

/-- **Cauchy–Schwarz for series**: `(Σab)² ≤ (Σa²)(Σb²)`, with `Σab` summable. -/
theorem tsum_mul_sq_le {ι : Type*} {a b : ι → ℝ} (ha : Summable fun i => a i ^ 2) (hb : Summable fun i => b i ^ 2) :
    Summable (fun i => a i * b i) ∧ (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := by
  have hab : Summable fun i => a i * b i := by
    refine Summable.of_norm_bounded ((ha.add hb).div_const 2) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (a i), sq_abs (b i), sq_nonneg (|a i| - |b i|)]
  refine ⟨hab, ?_⟩
  have ht : Tendsto (fun s : Finset ι => (∑ i ∈ s, a i * b i) ^ 2) atTop (𝓝 ((∑' i, a i * b i) ^ 2)) :=
    by have h := hab.hasSum; unfold HasSum at h; exact h.pow 2
  refine le_of_tendsto' ht fun s => ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq s a b).trans ?_
  exact mul_le_mul (ha.sum_le_tsum s fun i _ => sq_nonneg _) (hb.sum_le_tsum s fun i _ => sq_nonneg _)
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (tsum_nonneg fun i => sq_nonneg _)

/-- **Cauchy–Schwarz over the aliases**: `|Σ_qf_qφ_q\bar z_q|² ≤ (Σ_qf_q|z_q|²)(Σ_qf_q|φ_q|²)` for `f ≥ 0`. -/
theorem alias_cs {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (φ z : ι → ℂ)
    (hz : Summable fun i => f i * ‖z i‖ ^ 2) (hφ : Summable fun i => f i * ‖φ i‖ ^ 2) :
    ‖∑' i, (f i : ℂ) * (φ i * (starRingEnd ℂ) (z i))‖ ^ 2 ≤
      (∑' i, f i * ‖z i‖ ^ 2) * ∑' i, f i * ‖φ i‖ ^ 2 := by
  set a : ι → ℝ := fun i => √(f i) * ‖z i‖
  set b : ι → ℝ := fun i => √(f i) * ‖φ i‖
  have ea : ∀ i, a i ^ 2 = f i * ‖z i‖ ^ 2 := fun i => by simp only [a, mul_pow, Real.sq_sqrt (hf i)]
  have eb : ∀ i, b i ^ 2 = f i * ‖φ i‖ ^ 2 := fun i => by simp only [b, mul_pow, Real.sq_sqrt (hf i)]
  have ha : Summable fun i => a i ^ 2 := by simpa only [ea] using hz
  have hb : Summable fun i => b i ^ 2 := by simpa only [eb] using hφ
  obtain ⟨hab, hcs⟩ := tsum_mul_sq_le ha hb
  have en : ∀ i, ‖(f i : ℂ) * (φ i * (starRingEnd ℂ) (z i))‖ = a i * b i := by
    intro i
    simp only [a, b, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf i), Complex.norm_conj]
    have := Real.mul_self_sqrt (hf i)
    calc f i * (‖φ i‖ * ‖z i‖) = (√(f i) * √(f i)) * (‖φ i‖ * ‖z i‖) := by rw [this]
      _ = _ := by ring
  have hn : Summable fun i => ‖(f i : ℂ) * (φ i * (starRingEnd ℂ) (z i))‖ := by simpa only [en] using hab
  have h1 : ‖∑' i, (f i : ℂ) * (φ i * (starRingEnd ℂ) (z i))‖ ≤ ∑' i, a i * b i := by
    refine (norm_tsum_le_tsum_norm hn).trans (le_of_eq ?_)
    exact tsum_congr en
  have h0 := norm_nonneg (∑' i, (f i : ℂ) * (φ i * (starRingEnd ℂ) (z i)))
  calc _ ≤ (∑' i, a i * b i) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := hcs
    _ = _ := by simp only [ea, eb]

namespace PerPattern

variable {d p : ℕ} (P : PerPattern d p)

/-- **The alias Cauchy–Schwarz step of the matrix Christoffel bound** (l.461-463):
`|Σ_qf(ω_q)φ_q\bar z_q(y)|² ≤ (y^*G_h(ω)y)·Σ_qf(ω_q)|φ_q|²`. With `φ_q = φ(ω_q)` the left side is `|y^*G_hc_φ(ω)|²`,
so an alias-summed scalar Christoffel bound `Σ_qf(ω_q)|φ(ω_q)|² ≤ c‖φ‖²` gives, through `loewner_of_quad`,
`K_T ≤ cG_h⁻¹`. -/
theorem alias_christoffel {h : ℝ} {f : (Fin d → ℝ) → ℝ} {ω : Fin d → ℝ} (hs : Summable fun k => f (P.als h ω k))
    (hf : ∀ k, 0 ≤ f (P.als h ω k)) (φ : (Fin d → ℤ) → ℂ)
    (hφ : Summable fun k => f (P.als h ω k) * ‖φ k‖ ^ 2) (y : Fin p → ℂ) :
    ‖∑' k, (f (P.als h ω k) : ℂ) * (φ k * (starRingEnd ℂ) (P.zq h ω k y))‖ ^ 2 ≤
      (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re * ∑' k, f (P.als h ω k) * ‖φ k‖ ^ 2 := by
  have hz : Summable fun k => f (P.als h ω k) * ‖P.zq h ω k y‖ ^ 2 := by
    simpa only [Complex.normSq_eq_norm_sq] using P.summable_quad hs y
  have e : (star y ⬝ᵥ (P.G h f ω *ᵥ y)).re = ∑' k, f (P.als h ω k) * ‖P.zq h ω k y‖ ^ 2 := by
    rw [P.quad_G hs y, Complex.ofReal_re]
    simp only [Complex.normSq_eq_norm_sq]
  rw [e]
  exact alias_cs (fun k => f (P.als h ω k)) hf φ (fun k => P.zq h ω k y) hz hφ

end PerPattern

end MLEJets.Periodic
