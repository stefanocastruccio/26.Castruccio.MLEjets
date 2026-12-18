import AsymptoticStats.Contiguity

/-!
# Gaussian mutual contiguity under a spectral condition

`AsymptoticStats.Contiguity` proves mutual contiguity of `N(0, I)` and `N(0, I + Eₙ)` when `‖Eₙ‖ ≤ ½` (spectral norm)
and `tr(Eₙ²)` is bounded. Here the smallness of `Eₙ` in operator norm is replaced by a two-sided spectral condition:
every eigenvalue of `I + Eₙ` lies in `[c, C]` with `c > 0` (so `Eₙ` may have eigenvalues of order one, only its
Hilbert–Schmidt norm has to stay bounded).

## Main results

* `posDef_one_add_of_eigenvalues`: `I + E` is positive definite if its eigenvalues are `≥ c > 0`;
* `eigenvalues_one_add_mem_of_quad`: a quadratic-form bound `c xᵀx ≤ xᵀ(I + E)x ≤ C xᵀx` gives every eigenvalue of
  `I + E` in `[c, C]`;
* `toReal_klDiv_gaussian_one_add_le_of_eigen`, `klDiv_gaussian_one_add_le_of_eigen`,
  `klDiv_gaussian_one_add_le_of_eigen'` (**KL bounds**): if every eigenvalue of `I + E` lies in `[c, C]`, `c > 0`, then
  `KL(N(0,I+E) ‖ N(0,I)) ≤ tr(E²)/(2c)` and `KL(N(0,I) ‖ N(0,I+E)) ≤ C tr(E²)/(2c²)`;
* `mutContig_multivariateGaussian_one_add_of_eigen` (**Gaussian contiguity, spectral form**): `Eₙ` symmetric,
  eventually every eigenvalue of `I + Eₙ` in `[c, C]` (`c > 0`) and `tr(Eₙ²) ≤ C'` ⇒ `N(0,I)` and `N(0,I+Eₙ)` are
  mutually contiguous;
* `mutContig_multivariateGaussian_of_quad` (**general covariances**): `Sₙ` symmetric with, eventually,
  `c xᵀx ≤ xᵀSₙx ≤ C xᵀx` for all `x` (spectrum in `[c, C]`, `c > 0`) and `tr((Sₙ - I)²) ≤ C'` ⇒ `N(0,I)` and
  `N(0,Sₙ)` are mutually contiguous.

These statements generalise `mutContig_multivariateGaussian_one_add` (where `‖E‖ ≤ ½` gives the spectrum in `[½, 3/2]`).
The KL bound and the contiguity statement in eigenvalue form are the same as `MLEJets.Bridge.toReal_klDiv_one_add_le_of_eigen`
and `MLEJets.Bridge.mutContig_one_add_of_eigen` (paper-specific file), restated here in the general library under
different names.
-/

open MeasureTheory Filter ProbabilityTheory InformationTheory Matrix
open scoped Topology ENNReal

namespace AsymptoticStats

section Spectral

variable {k : ℕ} {E : Matrix (Fin k) (Fin k) ℝ}

/-- `I + E` is positive definite when every eigenvalue of `I + E` is at least `c > 0`. -/
theorem posDef_one_add_of_eigenvalues (hE : E.IsHermitian) {c : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i) : (1 + E).PosDef := by
  rw [one_add_eq_specFun hE]
  exact posDef_specFun hE fun i => lt_of_lt_of_le hc (h i)

/-- **Eigenvalues from a quadratic-form bound.** If `c xᵀx ≤ xᵀ(I + E)x ≤ C xᵀx` for every `x`, then every eigenvalue
`1 + λᵢ` of `I + E` lies in `[c, C]` (test on the unit eigenvectors). -/
theorem eigenvalues_one_add_mem_of_quad (hE : E.IsHermitian) {c C : ℝ}
    (h : ∀ x : Fin k → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + E) *ᵥ x) ∧ x ⬝ᵥ ((1 + E) *ᵥ x) ≤ C * (x ⬝ᵥ x)) (i : Fin k) :
    c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C := by
  set v : Fin k → ℝ := ⇑(hE.eigenvectorBasis i)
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

/-- **KL bounds under a spectral condition** (real form): if every eigenvalue of `I + E` lies in `[c, C]`, `c > 0`,
then `KL(N(0,I+E) ‖ N(0,I)) ≤ tr(E²)/(2c)` and `KL(N(0,I) ‖ N(0,I+E)) ≤ C tr(E²)/(2c²)`
(via `klDiv_multivariateGaussian_comparable` in an eigenbasis of `E`). -/
theorem toReal_klDiv_gaussian_one_add_le_of_eigen (hE : E.IsHermitian) {c C : ℝ}
    (hc : 0 < c) (h : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) :
    (klDiv (multivariateGaussian 0 (1 + E)) (multivariateGaussian 0 1)).toReal ≤ (E * E).trace / (2 * c) ∧
      (klDiv (multivariateGaussian 0 1) (multivariateGaussian 0 (1 + E))).toReal ≤
        C * (E * E).trace / (2 * c ^ 2) := by
  obtain ⟨hspec, hVV⟩ := GaussianLean.real_spectral E hE
  set V : Matrix (Fin k) (Fin k) ℝ := (hE.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  set lam : Fin k → ℝ := fun i => 1 + hE.eigenvalues i
  have hB0 : Vᵀ * 1 * Vᵀᵀ = 1 := by rw [transpose_transpose, Matrix.mul_one, hVV]
  have hB1 : Vᵀ * (1 + E) * Vᵀᵀ = diagonal lam := by
    rw [transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hVV]
    conv_lhs => rw [hspec]
    rw [show Vᵀ * (V * diagonal (fun i => hE.eigenvalues i) * Vᵀ) * V =
      (Vᵀ * V) * diagonal (fun i => hE.eigenvalues i) * (Vᵀ * V) by simp only [Matrix.mul_assoc], hVV,
      Matrix.one_mul, Matrix.mul_one, ← diagonal_one, diagonal_add]
  have hB : IsUnit Vᵀ := GaussianLean.isUnit_of_congr_one hB0
  have hcmp := GaussianLean.klDiv_multivariateGaussian_comparable 1 (1 + E) Vᵀ Matrix.PosDef.one
    (posDef_one_add_of_eigenvalues hE hc fun i => (h i).1) hB lam hc (fun i => h i) hB0 hB1
  have hS : ∑ i, (lam i - 1) ^ 2 = (E * E).trace := by
    rw [trace_mul_self_eq_sum_sq hE]; simp [lam]
  rw [hS] at hcmp
  obtain ⟨-, h2, -, h4⟩ := hcmp
  refine ⟨h2.trans (le_of_eq (by ring)), h4.trans (le_of_eq ?_)⟩
  rcases eq_or_ne C 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **KL bound under a spectral condition**: if every eigenvalue of `I + E` lies in `[c, C]`, `c > 0`, then
`KL(N(0,I+E) ‖ N(0,I)) ≤ tr(E²)/(2c)`. -/
theorem klDiv_gaussian_one_add_le_of_eigen (hE : E.IsHermitian) {c C : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) :
    klDiv (multivariateGaussian 0 (1 + E)) (multivariateGaussian 0 1) ≤
      ENNReal.ofReal ((E * E).trace / (2 * c)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top 1 (1 + E) Matrix.PosDef.one
    (posDef_one_add_of_eigenvalues hE hc fun i => (h i).1))]
  exact ENNReal.ofReal_le_ofReal (toReal_klDiv_gaussian_one_add_le_of_eigen hE hc h).1

/-- **KL bound under a spectral condition** (reverse direction): if every eigenvalue of `I + E` lies in `[c, C]`,
`c > 0`, then `KL(N(0,I) ‖ N(0,I+E)) ≤ C tr(E²)/(2c²)`. -/
theorem klDiv_gaussian_one_add_le_of_eigen' (hE : E.IsHermitian) {c C : ℝ} (hc : 0 < c)
    (h : ∀ i, c ≤ 1 + hE.eigenvalues i ∧ 1 + hE.eigenvalues i ≤ C) :
    klDiv (multivariateGaussian 0 1) (multivariateGaussian 0 (1 + E)) ≤
      ENNReal.ofReal (C * (E * E).trace / (2 * c ^ 2)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top (1 + E) 1
    (posDef_one_add_of_eigenvalues hE hc fun i => (h i).1) Matrix.PosDef.one)]
  exact ENNReal.ofReal_le_ofReal (toReal_klDiv_gaussian_one_add_le_of_eigen hE hc h).2

end Spectral

section Contig

/-- **Gaussian contiguity, spectral form.** Let `Eₙ` be symmetric `mₙ × mₙ` matrices such that, eventually, every
eigenvalue of `I + Eₙ` lies in `[c, C]` (`c > 0`) and `tr(Eₙ²) ≤ C'`. Then `N(0, I)` and `N(0, I + Eₙ)` on `ℝ^{mₙ}`
are mutually contiguous (KL criterion `mutContig_of_klDiv_le` with the bounds
`klDiv_gaussian_one_add_le_of_eigen(')`). -/
theorem mutContig_multivariateGaussian_one_add_of_eigen {m : ℕ → ℕ} (E : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hE : ∀ n, (E n).IsHermitian) {c C : ℝ} (hc : 0 < c)
    (heig : ∀ᶠ n in atTop, ∀ i, c ≤ 1 + (hE n).eigenvalues i ∧ 1 + (hE n).eigenvalues i ≤ C) {C' : ℝ}
    (htr : ∀ᶠ n in atTop, (E n * E n).trace ≤ C') :
    MutContig (Ω := fun n => EuclideanSpace ℝ (Fin (m n))) (fun _ => multivariateGaussian 0 1)
      (fun n => multivariateGaussian 0 (1 + E n)) := by
  refine mutContig_of_klDiv_le _ _ (K := ENNReal.ofReal (|C'| / (2 * c) + |C| * |C'| / (2 * c ^ 2)))
    ENNReal.ofReal_ne_top ?_ ?_
  · filter_upwards [heig, htr] with n hn ht
    refine (klDiv_gaussian_one_add_le_of_eigen (hE n) hc hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have : (E n * E n).trace / (2 * c) ≤ |C'| / (2 * c) := by
      gcongr; exact ht.trans (le_abs_self _)
    have : 0 ≤ |C| * |C'| / (2 * c ^ 2) := by positivity
    linarith
  · filter_upwards [heig, htr] with n hn ht
    refine (klDiv_gaussian_one_add_le_of_eigen' (hE n) hc hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 := trace_mul_self_nonneg (hE n)
    have : C * (E n * E n).trace / (2 * c ^ 2) ≤ |C| * |C'| / (2 * c ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc C * (E n * E n).trace ≤ |C| * (E n * E n).trace := mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |C| * |C'| := mul_le_mul_of_nonneg_left (ht.trans (le_abs_self _)) (abs_nonneg _)
    have : 0 ≤ |C'| / (2 * c) := by positivity
    linarith

/-- **Gaussian contiguity for general covariances.** Let `Sₙ` be symmetric `mₙ × mₙ` matrices such that, eventually,
`c xᵀx ≤ xᵀSₙx ≤ C xᵀx` for every `x` (spectrum of `Sₙ` in `[c, C]`, `c > 0`) and `tr((Sₙ - I)²) ≤ C'`. Then
`N(0, I)` and `N(0, Sₙ)` on `ℝ^{mₙ}` are mutually contiguous (apply
`mutContig_multivariateGaussian_one_add_of_eigen` to `Eₙ = Sₙ - I`). -/
theorem mutContig_multivariateGaussian_of_quad {m : ℕ → ℕ} (S : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ)
    (hS : ∀ n, (S n)ᵀ = S n) {c C : ℝ} (hc : 0 < c)
    (hq : ∀ᶠ n in atTop, ∀ x : Fin (m n) → ℝ,
      c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S n *ᵥ x) ∧ x ⬝ᵥ (S n *ᵥ x) ≤ C * (x ⬝ᵥ x)) {C' : ℝ}
    (htr : ∀ᶠ n in atTop, ((S n - 1) * (S n - 1)).trace ≤ C') :
    MutContig (Ω := fun n => EuclideanSpace ℝ (Fin (m n))) (fun _ => multivariateGaussian 0 1)
      (fun n => multivariateGaussian 0 (S n)) := by
  have hE : ∀ n, (S n - 1).IsHermitian := fun n =>
    isHermitian_iff_isSymm.2 (by rw [IsSymm, Matrix.transpose_sub, hS, Matrix.transpose_one])
  have e : ∀ n, 1 + (S n - 1) = S n := fun n => add_sub_cancel _ _
  have heig : ∀ᶠ n in atTop, ∀ i, c ≤ 1 + (hE n).eigenvalues i ∧ 1 + (hE n).eigenvalues i ≤ C :=
    hq.mono fun n hn => eigenvalues_one_add_mem_of_quad (hE n) (fun x => by rw [e]; exact hn x)
  have h := mutContig_multivariateGaussian_one_add_of_eigen (fun n => S n - 1) hE hc heig htr
  simp only [e] at h
  exact h

end Contig

end AsymptoticStats
